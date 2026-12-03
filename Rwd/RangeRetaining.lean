/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth
public import Rwd.LowDepth

/-!
# Range-Retaining Triple Contraction

This file formalizes range-retaining triple contraction for closed planar step lists of closed
Tukey depth at most `d` (`d ≥ 3`):

1. **Strict origin-enclosing triples and perturbation preservation**
   (`StepList.IsStrictEnclosingTriple`, `StepList.strictEnclosingTripleCount`,
   `StepList.exists_generalPosition_openDepth_strictTriples_of_hasClosedDepth`):
   strict origin-enclosing triples are invariant under linear equivalences and relabelings,
   form a subset of bad triples, and are preserved under sufficiently small perturbations.
2. **Sharp fixed-depth count without simplicity**
   (`StepList.HasMarkedSupportingChordMass`, `StepList.card_hasMarkedSupportingChordMass_le`):
   for any `n ≥ 3`, `d ≥ 3`, marked subset `J` with `|J| ≤ d`, and `∑ |x_i| ≤ 2 T` (`T > 0`),
   at most `n! · min(1, 2 d (3 + log (d (d - 1))) / (n - 1))` permutations admit a strictly
   supporting chord with `J`-marked forward ends and complementary horizontal `ℓ¹` mass at least
   `T / d`. No simplicity or general-position hypothesis is required.
3. **Range-retaining product bound and triple-rich exact threshold**
   (`StepList.treatProb_le_rangeRetaining`,
   `StepList.treatProb_le_two_div_of_strictEnclosingTriples`):
   for `3 ≤ n`, `3 ≤ d`, `10 * t < n`, and `N = n - 2 * t`,
   `s.treatProb ≤ min(1, 2 F(d) / (N - 1)) * exp(-65 t B / (54 n (n - 1) (n - 2))) / (1 - 10t/n)`,
   yielding `s.treatProb ≤ 2 / (n - 1)` for all `n ≥ 24` whenever
   `B / ((n - 1) (n - 2)) ≥ 20 log (12 F(d))`.
-/

@[expose] public section

namespace Rwd

/-! ### Strict Origin-Enclosing Triples and Perturbation Preservation -/

namespace StepList

/-- An unordered triple `t ⊆ Fin n` *strictly encloses the origin* if `|t| = 3` and its three
steps positively span `ℝ²` (equivalently, `0` lies in the two-dimensional interior of their
convex hull). -/
def IsStrictEnclosingTriple {n : ℕ} (s : StepList n) (t : Finset (Fin n)) : Prop :=
  t.card = 3 ∧
    ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t,
      0 < det2 (s.steps u) (s.steps v) ∧
      0 < det2 (s.steps v) (s.steps w) ∧
      0 < det2 (s.steps w) (s.steps u)

open Classical in
/-- Number of unordered triples in `Fin n` that strictly enclose the origin. -/
noncomputable def strictEnclosingTripleCount {n : ℕ} (s : StepList n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter s.IsStrictEnclosingTriple).card

lemma IsStrictEnclosingTriple.isBadTriple {n : ℕ} {s : StepList n} {t : Finset (Fin n)}
    (h : s.IsStrictEnclosingTriple t) : s.IsBadTriple t :=
  ⟨h.1, Or.inr h.2⟩

lemma strictEnclosingTripleCount_le_card_badTriples {n : ℕ} (s : StepList n) :
    s.strictEnclosingTripleCount ≤
      Nat.card {u : Finset (Fin n) //
        u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold strictEnclosingTripleCount
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨hu3, hst⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu3, hst.isBadTriple⟩

private lemma det2_linearEquiv (A : Plane ≃ₗ[ℝ] Plane) (u v : Plane) :
    det2 (A u) (A v) = det2 (A (1, 0)) (A (0, 1)) * det2 u v := by
  have hA : ∀ x : Plane, A x = x.1 • A (1, 0) + x.2 • A (0, 1) := fun x ↦ by
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  rw [hA u, hA v]
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det2_linearEquiv_ne_zero (A : Plane ≃ₗ[ℝ] Plane) :
    det2 (A (1, 0)) (A (0, 1)) ≠ 0 := by
  intro h0
  have h1 := det2_linearEquiv A (A.symm (1, 0)) (A.symm (0, 1))
  rw [A.apply_symm_apply, A.apply_symm_apply, h0, zero_mul] at h1
  norm_num [det2] at h1

lemma isStrictEnclosingTriple_mapLinear {n : ℕ} (s : StepList n) (A : Plane ≃ₗ[ℝ] Plane)
    (t : Finset (Fin n)) :
    (s.mapLinear A).IsStrictEnclosingTriple t ↔ s.IsStrictEnclosingTriple t := by
  let D : ℝ := det2 (A (1, 0)) (A (0, 1))
  have hD : D ≠ 0 := det2_linearEquiv_ne_zero A
  have hdet : ∀ a b : Fin n, det2 ((s.mapLinear A).steps a) ((s.mapLinear A).steps b) =
      D * det2 (s.steps a) (s.steps b) := fun a b ↦ det2_linearEquiv A (s.steps a) (s.steps b)
  rcases lt_or_gt_of_ne hD with hDneg | hDpos
  · constructor
    · rintro ⟨hcard, u, hu, v, hv, w, hw, huv, hvw, hwu⟩
      refine ⟨hcard, u, hu, w, hw, v, hv, ?_, ?_, ?_⟩
      · rw [hdet] at hwu
        have h1 : det2 (s.steps w) (s.steps u) < 0 := by nlinarith
        have hskew : det2 (s.steps u) (s.steps w) = -det2 (s.steps w) (s.steps u) := by
          simp [det2]; ring
        linarith
      · rw [hdet] at hvw
        have h1 : det2 (s.steps v) (s.steps w) < 0 := by nlinarith
        have hskew : det2 (s.steps w) (s.steps v) = -det2 (s.steps v) (s.steps w) := by
          simp [det2]; ring
        linarith
      · rw [hdet] at huv
        have h1 : det2 (s.steps u) (s.steps v) < 0 := by nlinarith
        have hskew : det2 (s.steps v) (s.steps u) = -det2 (s.steps u) (s.steps v) := by
          simp [det2]; ring
        linarith
    · rintro ⟨hcard, u, hu, v, hv, w, hw, huv, hvw, hwu⟩
      refine ⟨hcard, u, hu, w, hw, v, hv, ?_, ?_, ?_⟩
      · rw [hdet]
        have hskew : det2 (s.steps u) (s.steps w) = -det2 (s.steps w) (s.steps u) := by
          simp [det2]; ring
        nlinarith
      · rw [hdet]
        have hskew : det2 (s.steps w) (s.steps v) = -det2 (s.steps v) (s.steps w) := by
          simp [det2]; ring
        nlinarith
      · rw [hdet]
        have hskew : det2 (s.steps v) (s.steps u) = -det2 (s.steps u) (s.steps v) := by
          simp [det2]; ring
        nlinarith
  · constructor
    · rintro ⟨hcard, u, hu, v, hv, w, hw, huv, hvw, hwu⟩
      rw [hdet] at huv hvw hwu
      exact ⟨hcard, u, hu, v, hv, w, hw, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hcard, u, hu, v, hv, w, hw, huv, hvw, hwu⟩
      refine ⟨hcard, u, hu, v, hv, w, hw, ?_, ?_, ?_⟩ <;> rw [hdet] <;> nlinarith

lemma strictEnclosingTripleCount_mapLinear {n : ℕ} (s : StepList n) (A : Plane ≃ₗ[ℝ] Plane) :
    (s.mapLinear A).strictEnclosingTripleCount = s.strictEnclosingTripleCount := by
  classical
  unfold strictEnclosingTripleCount
  congr 1
  ext t
  simp [isStrictEnclosingTriple_mapLinear]

lemma strictEnclosingTripleCount_relabel {n : ℕ} (s : StepList n) (σ : Equiv.Perm (Fin n)) :
    (s.relabel σ).strictEnclosingTripleCount = s.strictEnclosingTripleCount := by
  classical
  unfold strictEnclosingTripleCount
  refine Finset.card_bij (fun t _ ↦ t.image σ) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht3, hst⟩ := Finset.mem_filter.mp ht
    have htcard : t.card = 3 := (Finset.mem_powersetCard.mp ht3).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.injective, htcard]
    · obtain ⟨_, u, hu, v, hv, w, hw, huv, hvw, hwu⟩ := hst
      exact ⟨by rw [Finset.card_image_of_injective _ σ.injective, htcard],
        σ u, Finset.mem_image_of_mem σ hu,
        σ v, Finset.mem_image_of_mem σ hv,
        σ w, Finset.mem_image_of_mem σ hw, huv, hvw, hwu⟩
  · intro t₁ _ t₂ _ h
    ext x
    have := Finset.ext_iff.mp h (σ x)
    simpa [Finset.mem_image, σ.injective.eq_iff] using this
  · intro t' ht'
    obtain ⟨ht3, hst⟩ := Finset.mem_filter.mp ht'
    have htcard : t'.card = 3 := (Finset.mem_powersetCard.mp ht3).2
    refine ⟨t'.image σ.symm, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.symm.injective, htcard]
    · obtain ⟨_, u, hu, v, hv, w, hw, huv, hvw, hwu⟩ := hst
      refine ⟨by rw [Finset.card_image_of_injective _ σ.symm.injective, htcard],
        σ.symm u, Finset.mem_image_of_mem σ.symm hu,
        σ.symm v, Finset.mem_image_of_mem σ.symm hv,
        σ.symm w, Finset.mem_image_of_mem σ.symm hw, ?_, ?_, ?_⟩
      · simpa [StepList.relabel] using huv
      · simpa [StepList.relabel] using hvw
      · simpa [StepList.relabel] using hwu
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩

/-- Small coordinatewise perturbations preserve all strictly positive pairwise determinants,
and hence preserve every strictly origin-enclosing triple. -/
lemma exists_pos_strictEnclosingTriple_of_close {n : ℕ} (s : StepList n) :
    ∃ δ > 0, ∀ s' : StepList n,
      (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
        |(s'.steps i).2 - (s.steps i).2| < δ) →
      s.strictEnclosingTripleCount ≤ s'.strictEnclosingTripleCount := by
  classical
  let PosPairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ 0 < det2 (s.steps p.1) (s.steps p.2)
  let M : ℝ := 1 + ∑ i : Fin n, (|(s.steps i).1| + |(s.steps i).2|)
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ i : Fin n, (|(s.steps i).1| + |(s.steps i).2|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hM_pos : 0 < M := by linarith
  have hle_M : ∀ i : Fin n, |(s.steps i).1| ≤ M ∧ |(s.steps i).2| ≤ M := fun i ↦ by
    have hi : |(s.steps i).1| + |(s.steps i).2| ≤
        ∑ j : Fin n, (|(s.steps j).1| + |(s.steps j).2|) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ |(s.steps j).1| + |(s.steps j).2|)
        (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    exact ⟨by linarith [abs_nonneg (s.steps i).2], by linarith [abs_nonneg (s.steps i).1]⟩
  by_cases hne : PosPairs.Nonempty
  · obtain ⟨p₀, hp₀, hp₀_min⟩ :=
      Finset.exists_min_image PosPairs (fun p ↦ det2 (s.steps p.1) (s.steps p.2)) hne
    let m₀ : ℝ := det2 (s.steps p₀.1) (s.steps p₀.2)
    have hm₀_pos : 0 < m₀ := (Finset.mem_filter.mp hp₀).2
    let δ : ℝ := min 1 (m₀ / (8 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hm₀_pos (by linarith))
    refine ⟨δ, hδ_pos, fun s' hclose ↦ ?_⟩
    have hdet_pos : ∀ i j : Fin n, 0 < det2 (s.steps i) (s.steps j) →
        0 < det2 (s'.steps i) (s'.steps j) := fun i j hij ↦ by
      have hm_le : m₀ ≤ det2 (s.steps i) (s.steps j) :=
        hp₀_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      let dx₁ : ℝ := (s'.steps i).1 - (s.steps i).1
      let dy₁ : ℝ := (s'.steps i).2 - (s.steps i).2
      let dx₂ : ℝ := (s'.steps j).1 - (s.steps j).1
      let dy₂ : ℝ := (s'.steps j).2 - (s.steps j).2
      have hdx₁ : |dx₁| < δ := (hclose i).1
      have hdy₁ : |dy₁| < δ := (hclose i).2
      have hdx₂ : |dx₂| < δ := (hclose j).1
      have hdy₂ : |dy₂| < δ := (hclose j).2
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδm : δ ≤ m₀ / (8 * M) := min_le_right _ _
      have hdiff_eq : det2 (s'.steps i) (s'.steps j) - det2 (s.steps i) (s.steps j) =
          (s.steps i).1 * dy₂ + dx₁ * (s.steps j).2 + dx₁ * dy₂ -
          (s.steps i).2 * dx₂ - dy₁ * (s.steps j).1 - dy₁ * dx₂ := by
        dsimp only [det2, dx₁, dy₁, dx₂, dy₂]; ring
      have h1 : |(s.steps i).1 * dy₂| ≤ M * δ := by
        rw [abs_mul]; exact mul_le_mul (hle_M i).1 hdy₂.le (abs_nonneg _) hM_pos.le
      have h2 : |dx₁ * (s.steps j).2| ≤ M * δ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hle_M j).2 hdx₁.le (abs_nonneg _) hM_pos.le
      have h3 : |dx₁ * dy₂| ≤ M * δ := by
        rw [abs_mul]
        have hle1 : |dx₁| ≤ 1 := le_trans hdx₁.le hδ1
        have hle2 : |dx₁| * |dy₂| ≤ 1 * δ := mul_le_mul hle1 hdy₂.le (abs_nonneg _) zero_le_one
        nlinarith [hM_ge1, hδ_pos]
      have h4 : |(s.steps i).2 * dx₂| ≤ M * δ := by
        rw [abs_mul]; exact mul_le_mul (hle_M i).2 hdx₂.le (abs_nonneg _) hM_pos.le
      have h5 : |dy₁ * (s.steps j).1| ≤ M * δ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hle_M j).1 hdy₁.le (abs_nonneg _) hM_pos.le
      have h6 : |dy₁ * dx₂| ≤ M * δ := by
        rw [abs_mul]
        have hle1 : |dy₁| ≤ 1 := le_trans hdy₁.le hδ1
        have hle2 : |dy₁| * |dx₂| ≤ 1 * δ := mul_le_mul hle1 hdx₂.le (abs_nonneg _) zero_le_one
        nlinarith [hM_ge1, hδ_pos]
      have hbound :
          |det2 (s'.steps i) (s'.steps j) - det2 (s.steps i) (s.steps j)| ≤ 6 * M * δ := by
        rw [hdiff_eq]
        have ha1 := abs_sub ((s.steps i).1 * dy₂ + dx₁ * (s.steps j).2 + dx₁ * dy₂ -
          (s.steps i).2 * dx₂ - dy₁ * (s.steps j).1) (dy₁ * dx₂)
        have ha2 := abs_sub ((s.steps i).1 * dy₂ + dx₁ * (s.steps j).2 + dx₁ * dy₂ -
          (s.steps i).2 * dx₂) (dy₁ * (s.steps j).1)
        have ha3 := abs_sub ((s.steps i).1 * dy₂ + dx₁ * (s.steps j).2 + dx₁ * dy₂)
          ((s.steps i).2 * dx₂)
        have ha4 := abs_add_le ((s.steps i).1 * dy₂ + dx₁ * (s.steps j).2) (dx₁ * dy₂)
        have ha5 := abs_add_le ((s.steps i).1 * dy₂) (dx₁ * (s.steps j).2)
        linarith
      have h6M : 6 * M * δ ≤ 6 / 8 * m₀ := by
        have hmul : 8 * M * δ ≤ m₀ := by
          have := (le_div_iff₀ (show (0 : ℝ) < 8 * M by linarith)).mp hδm
          linarith
        linarith
      have hneg := neg_le_of_abs_le hbound
      linarith
    unfold strictEnclosingTripleCount
    refine Finset.card_le_card fun t ht ↦ ?_
    obtain ⟨ht3, hcard, u, hu, v, hv, w, hw, huv, hvw, hwu⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht3, hcard, u, hu, v, hv, w, hw,
      hdet_pos u v huv, hdet_pos v w hvw, hdet_pos w u hwu⟩
  · refine ⟨1, zero_lt_one, fun s' _ ↦ ?_⟩
    have hzero : s.strictEnclosingTripleCount = 0 := by
      unfold strictEnclosingTripleCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ hst
      obtain ⟨_, u, _, v, _, _, _, huv, _, _⟩ := hst
      exact hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    rw [hzero]
    exact Nat.zero_le _

/-- Reduce any closed Tukey-depth-`d` list (`3 ≤ n`) to a general-position list with `d'`
(`1 ≤ d' ≤ d`, `d' < n`) strictly positive `x`-steps and `n - d'` strictly negative `x`-steps,
without decreasing `treatProb` or `strictEnclosingTripleCount`. -/
lemma exists_generalPosition_openDepth_strictTriples_of_hasClosedDepth {n d : ℕ} (hn : 3 ≤ n)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    ∃ (d' : ℕ) (s' : StepList n),
      1 ≤ d' ∧ d' ≤ d ∧ d' < n ∧ s.treatProb ≤ s'.treatProb ∧
      s.strictEnclosingTripleCount ≤ s'.strictEnclosingTripleCount ∧
      s'.IsGeneralPosition ∧
      (∀ i : Fin n, i.val < d' → 0 < (s'.steps i).1) ∧
      (∀ i : Fin n, d' ≤ i.val → (s'.steps i).1 < 0) := by
  classical
  obtain ⟨U, ℓ, hUcard, ⟨a, haU, ha_pos⟩, hle⟩ := hdepth
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < ℓ (s.steps i)
  have hPU : P ⊆ U := fun i hi ↦ by
    by_contra hiU
    linarith [(Finset.mem_filter.mp hi).2, hle i hiU]
  have hd'_pos : 1 ≤ P.card := Finset.one_le_card.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩⟩
  have hd'_le : P.card ≤ d := le_trans (Finset.card_le_card hPU) hUcard
  have hd'_lt : P.card < n := by
    by_contra hge
    have hPle : P.card ≤ n := by simpa using Finset.card_le_univ P
    have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by rw [Fintype.card_fin]; omega)
    have hsum_pos : 0 < ∑ i : Fin n, ℓ (s.steps i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨a, Finset.mem_univ _⟩
      have hiP : i ∈ P := by rw [hPuniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hiP).2
    have hsum_zero : ∑ i : Fin n, ℓ (s.steps i) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    linarith
  obtain ⟨A, hA⟩ : ∃ A : Plane ≃ₗ[ℝ] Plane, ∀ v : Plane, (A v).1 = ℓ v := by
    let c₁ : ℝ := ℓ (1, 0)
    let c₂ : ℝ := ℓ (0, 1)
    have hℓ_eq : ∀ v : Plane, ℓ v = c₁ * v.1 + c₂ * v.2 := fun v ↦ by
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; dsimp [c₁, c₂]; ring
    have hc_nz : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by
      intro h0
      have hc1 : c₁ = 0 := by nlinarith
      have hc2 : c₂ = 0 := by nlinarith
      have hza := hℓ_eq (s.steps a)
      rw [hc1, hc2] at hza
      linarith
    let D : ℝ := c₁ ^ 2 + c₂ ^ 2
    refine ⟨{
      toFun := fun v ↦ (c₁ * v.1 + c₂ * v.2, -c₂ * v.1 + c₁ * v.2)
      invFun := fun w ↦ ((c₁ * w.1 - c₂ * w.2) / D, (c₂ * w.1 + c₁ * w.2) / D)
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun r v ↦ by ext <;> simp <;> ring
      left_inv := fun v ↦ by
        ext <;> dsimp [D] <;> field_simp [hc_nz] <;> ring
      right_inv := fun w ↦ by
        ext <;> dsimp [D] <;> field_simp [hc_nz] <;> ring }, fun v ↦ ?_⟩
    simp [hℓ_eq v]
  let s1 : StepList n := s.mapLinear A
  have hs1_prob : s1.treatProb = s.treatProb := s.treatProb_mapLinear A
  have hs1_B : s1.strictEnclosingTripleCount = s.strictEnclosingTripleCount :=
    s.strictEnclosingTripleCount_mapLinear A
  let d' : ℕ := P.card
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hI_card : I.card = P.card := by
    have : I.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  let Ic : Finset (Fin n) := Iᶜ
  let Pc : Finset (Fin n) := Pᶜ
  have hIc_card : Ic.card = Pc.card := by
    rw [Finset.card_compl, Finset.card_compl, hI_card]
  let ePos : I ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hI_card])
  let eNeg : Ic ≃ Pc := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hIc_card])
  let eSplitI : Fin n ≃ I ⊕ Ic :=
    { toFun := fun i ↦ if hi : i ∈ I then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ I := Finset.mem_compl.mp hi
          simp [hni] }
  let eSplitP : Fin n ≃ P ⊕ Pc :=
    { toFun := fun i ↦ if hi : i ∈ P then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ P <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hnp : i ∉ P := Finset.mem_compl.mp hi
          simp [hnp] }
  let σ : Equiv.Perm (Fin n) := eSplitI.trans ((Equiv.sumCongr ePos eNeg).trans eSplitP.symm)
  have hσ_mem : ∀ i : Fin n, i.val < d' ↔ σ i ∈ P := fun i ↦ by
    by_cases hi : i ∈ I
    · have hi' : i.val < d' := (Finset.mem_filter.mp hi).2
      have h1 : σ i = (ePos ⟨i, hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      exact ⟨fun _ ↦ (ePos ⟨i, hi⟩).property, fun _ ↦ hi'⟩
    · have hi' : ¬ i.val < d' := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h1 : σ i = (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      have hnot : (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ P :=
        Finset.mem_compl.mp (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).property
      exact ⟨fun h ↦ absurd h hi', fun h ↦ absurd h hnot⟩
  let s2 : StepList n := s1.relabel σ
  have hs2_prob : s2.treatProb = s.treatProb := by
    rw [s1.treatProb_relabel σ, hs1_prob]
  have hs2_B : s2.strictEnclosingTripleCount = s.strictEnclosingTripleCount := by
    rw [s1.strictEnclosingTripleCount_relabel σ, hs1_B]
  have hup2 : ∀ i : Fin n, i.val < d' → 0 < (s2.steps i).1 := fun i hi ↦ by
    change 0 < (A (s.steps (σ i))).1
    rw [hA]
    exact (Finset.mem_filter.mp ((hσ_mem i).mp hi)).2
  have hdown2 : ∀ i : Fin n, d' ≤ i.val → (s2.steps i).1 ≤ 0 := fun i hi ↦ by
    change (A (s.steps (σ i))).1 ≤ 0
    rw [hA]
    have hnot : σ i ∉ P := fun h ↦ (not_lt.mpr hi) ((hσ_mem i).mpr h)
    exact not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := s2.exists_pos_treatProb_le_of_close hn
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := s2.exists_pos_strictEnclosingTriple_of_close
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨s', hs'_close, hup', hdown', hgp'⟩ :=
    StepList.exists_perturb_openDepth_generalPosition hn hd'_pos hd'_lt s2 hup2 hdown2 hδ
  have hs'_close₁ : ∀ i : Fin n, |(s'.steps i).1 - (s2.steps i).1| < δ₁ ∧
      |(s'.steps i).2 - (s2.steps i).2| < δ₁ := fun i ↦
    ⟨lt_of_lt_of_le (hs'_close i).1 (min_le_left _ _),
     lt_of_lt_of_le (hs'_close i).2 (min_le_left _ _)⟩
  have hs'_close₂ : ∀ i : Fin n, |(s'.steps i).1 - (s2.steps i).1| < δ₂ ∧
      |(s'.steps i).2 - (s2.steps i).2| < δ₂ := fun i ↦
    ⟨lt_of_lt_of_le (hs'_close i).1 (min_le_right _ _),
     lt_of_lt_of_le (hs'_close i).2 (min_le_right _ _)⟩
  refine ⟨d', s', hd'_pos, hd'_le, hd'_lt, ?_, ?_, hgp', hup', hdown'⟩
  · rw [← hs2_prob]; exact hclose₁ s' hs'_close₁
  · rw [← hs2_B]; exact hclose₂ s' hs'_close₂

/-! ### Sharp Fixed-Depth Count Without Simplicity Hypothesis -/

/-- A permutation `π` satisfies the *marked supporting chord and complementary horizontal mass*
test for a marked subset `J : Finset (Fin n)` and threshold `c : ℝ` if there exist distinct
vertices `p ≠ q` forming a strictly supporting chord whose forward arc starts and ends in `J`,
and whose complementary arc has horizontal `ℓ¹` mass at least `c`. -/
def HasMarkedSupportingChordMass {n : ℕ} (s : StepList n) (J : Finset (Fin n)) (c : ℝ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ π p ∈ J ∧ π ((finRotate n)⁻¹ q) ∈ J ∧
    ((∀ j : Fin n, j ≠ p → j ≠ q →
      det2 (s.waypoint π q.val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val) < 0) ∨
     (∀ j : Fin n, j ≠ p → j ≠ q →
      0 < det2 (s.waypoint π q.val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val))) ∧
    c ≤ ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
          |(s.steps (π i)).1|

open Classical in
/-- **Sharp Fixed-Depth Count Without Simplicity**: for any `n ≥ 3`, `d ≥ 3`, arbitrary step list
`s : StepList n`, marked set `J` with `|J| ≤ d`, and `T > 0` with `∑ |x_i| ≤ 2 T`, at most
`n! · min(1, 2 d (3 + log (d (d - 1))) / (n - 1))` permutations satisfy the marked supporting chord
and complementary horizontal mass test with threshold `T / d`. -/
theorem card_hasMarkedSupportingChordMass_le {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (s : StepList n) (J : Finset (Fin n)) (hJ : J.card ≤ d) {T : ℝ} (hT : 0 < T)
    (habs : ∑ i : Fin n, |(s.steps i).1| ≤ 2 * T) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.HasMarkedSupportingChordMass J (T / (d : ℝ)) π).card : ℝ) ≤
      (n.factorial : ℝ) *
        min (1 : ℝ)
          (2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / ((n : ℝ) - 1)) := by
  have : NeZero n := ⟨by omega⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · rw [mul_one]
    have hle : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s.HasMarkedSupportingChordMass J (T / (d : ℝ)) π).card ≤ n.factorial := by
      calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
        _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hle
  -- Relabel `s` so that `J` becomes `{i : Fin n | i.val < J.card}`.
  let d' : ℕ := J.card
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hd'_le_n : d' ≤ n := by simpa [d'] using Finset.card_le_univ J
  have hA_card : A.card = d' := by
    have : A.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  have hAc_card : (Aᶜ : Finset (Fin n)).card = (Jᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hA_card]
  let e1 : {i : Fin n // i ∈ A} ≃ {i : Fin n // i ∈ J} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hA_card, d'])
  let e2 : {i : Fin n // i ∉ A} ≃ {i : Fin n // i ∉ J} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i : Fin n // i ∉ A} = (Aᶜ : Finset (Fin n)).card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      have h2 : Fintype.card {i : Fin n // i ∉ J} = (Jᶜ : Finset (Fin n)).card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [h1, h2, hAc_card])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ A then (e1 ⟨i, hi⟩).val else (e2 ⟨i, hi⟩).val
      invFun := fun j ↦ if hj : j ∈ J then (e1.symm ⟨j, hj⟩).val else (e2.symm ⟨j, hj⟩).val
      left_inv := fun i ↦ by
        by_cases hi : i ∈ A
        · simp [hi, (e1 ⟨i, hi⟩).property]
        · simp [hi, (e2 ⟨i, hi⟩).property]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ J
        · simp [hj, (e1.symm ⟨j, hj⟩).property]
        · simp [hj, (e2.symm ⟨j, hj⟩).property] }
  have hσ_mem : ∀ i : Fin n, σ i ∈ J ↔ i.val < d' := fun i ↦ by
    by_cases hi : i ∈ A
    · have hi' : i.val < d' := (Finset.mem_filter.mp hi).2
      simp [σ, hi, hi', (e1 ⟨i, hi⟩).property]
    · have hi' : ¬ i.val < d' := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [σ, hi, hi', (e2 ⟨i, hi⟩).property]
  let s' : StepList n := s.relabel σ
  have hs'_abs : ∑ i : Fin n, |(s'.steps i).1| ≤ 2 * T := by
    have heq : ∑ i : Fin n, |(s'.steps i).1| = ∑ i : Fin n, |(s.steps i).1| :=
      Equiv.sum_comp σ (fun i ↦ |(s.steps i).1|)
    rw [heq]; exact habs
  have hbij_rel :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s.HasMarkedSupportingChordMass J (T / (d : ℝ)) π).card =
      (Finset.univ.filter fun π' : Equiv.Perm (Fin n) ↦
        s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π').card := by
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨p, q, hpq, hpJ, hqJ, hsupp, hmass⟩ := (Finset.mem_filter.mp hπ).2
      have hwp : ∀ m : ℕ, s'.waypoint (σ⁻¹ * π) m = s.waypoint π m := fun m ↦ by
        dsimp only [s']; rw [StepList.waypoint_relabel, mul_inv_cancel_left]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, q, hpq, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ_mem _).mp (by simpa using hpJ)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ_mem _).mp (by simpa using hqJ)⟩
      · simpa only [hwp] using hsupp
      · simpa [s', StepList.relabel] using hmass
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π' hπ'
      obtain ⟨p, q, hpq, hpA, hqA, hsupp, hmass⟩ := (Finset.mem_filter.mp hπ').2
      have hwp : ∀ m : ℕ, s.waypoint (σ * π') m = s'.waypoint π' m := fun m ↦ by
        dsimp only [s']; rw [StepList.waypoint_relabel]
      refine ⟨σ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, q, hpq, ?_, ?_, ?_, ?_⟩,
        inv_mul_cancel_left σ π'⟩
      · exact (hσ_mem _).mpr (Finset.mem_filter.mp hpA).2
      · exact (hσ_mem _).mpr (Finset.mem_filter.mp hqA).2
      · simpa only [hwp] using hsupp
      · simpa [s', StepList.relabel] using hmass
  rw [hbij_rel]
  -- Now bound the relabeled set via the exact `(side, p, k)` cover and 3-way subset bound.
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let E : Finset (Fin n) → Prop := fun S ↦ T ≤ (d : ℝ) * ∑ i ∈ Sᶜ, |(s'.steps i).1|
  let Cover : Bool → Fin n → Fin n → Finset (Equiv.Perm (Fin n)) := fun side p k ↦
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      HasSupportingChordAt s' d' side p k π ∧
      E ((Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image (π * Equiv.addRight p))
  let NonZero : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val
  have hsub_cover :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π) ⊆
      ({false, true} : Finset Bool).biUnion fun side ↦
        Finset.univ.biUnion fun p : Fin n ↦
          NonZero.biUnion fun k : Fin n ↦ Cover side p k := by
    intro π hπ
    obtain ⟨p, q, hpq, hpA, hqA, hsupp, hmass⟩ := (Finset.mem_filter.mp hπ).2
    have hp : (π p).val < d' := (Finset.mem_filter.mp hpA).2
    have hq : (π ((finRotate n)⁻¹ q)).val < d' := (Finset.mem_filter.mp hqA).2
    let k : Fin n := q - p
    have hk_ne0 : k ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h ↦ hk_ne0 (Fin.ext h))
    have hpk : p + k = q := add_sub_cancel p q
    have hk_val : k.val = (q.val + n - p.val) % n := fin_val_sub_eq_mod q p
    have hE : E ((Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image
        (π * Equiv.addRight p)) := by
      dsimp only [E]
      have hsum_eq :
          ∑ i ∈ ((Finset.univ.filter fun j : Fin n ↦ j.val < k.val).image
              (π * Equiv.addRight p))ᶜ, |(s'.steps i).1| =
          ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
            |(s'.steps (π i)).1| := by
        refine Finset.sum_bij (fun e _ ↦ π⁻¹ e) ?_ ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_compl.mp he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt
          push Not at hlt
          apply he'
          refine Finset.mem_image.mpr ⟨π⁻¹ e - p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [fin_val_sub_eq_mod, hk_val]; exact hlt
          · change π ((π⁻¹ e - p) + p) = e
            rw [sub_add_cancel]; exact π.apply_symm_apply e
        · intro e₁ _ e₂ _ h; exact π⁻¹.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨π i, Finset.mem_compl.mpr ?_, Equiv.symm_apply_apply π i⟩
          intro hmem
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
          have hji : j + p = i := π.injective hjeq
          have hj_eq : j = i - p := eq_sub_of_add_eq hji
          rw [hj_eq, fin_val_sub_eq_mod, hk_val] at hjk
          omega
        · intro e _; simp
      rw [hsum_eq]
      exact (div_le_iff₀ hd_pos).mp hmass |> fun h ↦ by linarith
    rcases hsupp with hsuppL | hsuppR
    · refine Finset.mem_biUnion.mpr ⟨false, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp, by rwa [hpk], fun j hjp hjpk ↦ by
            rw [hpk] at hjpk ⊢; simpa using hsuppL j hjp hjpk⟩, hE⟩⟩⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨true, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp, by rwa [hpk], fun j hjp hjpk ↦ by
            rw [hpk] at hjpk ⊢; simpa using hsuppR j hjp hjpk⟩, hE⟩⟩⟩⟩
  have hshift_card : ∀ (side : Bool) (p k : Fin n), (Cover side p k).card = (Cover side 0 k).card :=
    fun side p k ↦ by
      refine Finset.card_bij (fun π _ ↦ π * Equiv.addRight p) ?_ ?_ ?_
      · intro π hπ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hasSupportingChordAt_iff_shift (by omega) s' d' side p k π).mp hsc, ?_⟩
        have hadd0 : (π * Equiv.addRight p) * Equiv.addRight (0 : Fin n) =
            π * Equiv.addRight p := by
          ext x; simp
        rwa [hadd0]
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hτ).2
        refine ⟨τ * (Equiv.addRight p)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          inv_mul_cancel_right τ _⟩
        · rw [hasSupportingChordAt_iff_shift (by omega) s' d' side p k, inv_mul_cancel_right]
          exact hsc
        · rw [inv_mul_cancel_right]
          have hadd0 : τ * Equiv.addRight (0 : Fin n) = τ := by ext x; simp
          rwa [← hadd0]
  let kOne : Fin n := ⟨1, by omega⟩
  let GeTwo : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val
  have hsplit_k : NonZero = insert kOne GeTwo := by
    ext k; simp only [NonZero, GeTwo, kOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]; omega
  have hkOne_not : kOne ∉ GeTwo := by simp [GeTwo, kOne]
  have hcover_le :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π).card ≤
      2 * n * d * (n - 2).factorial +
      n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
    have h1 :
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π).card ≤
        ∑ side ∈ ({false, true} : Finset Bool), n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
      calc _ ≤ (({false, true} : Finset Bool).biUnion fun side ↦
              Finset.univ.biUnion fun p : Fin n ↦
                NonZero.biUnion fun k : Fin n ↦ Cover side p k).card :=
            Finset.card_le_card hsub_cover
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              (Finset.univ.biUnion fun p : Fin n ↦
                NonZero.biUnion fun k : Fin n ↦ Cover side p k).card := Finset.card_biUnion_le
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              ∑ p : Fin n, (NonZero.biUnion fun k : Fin n ↦ Cover side p k).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              ∑ p : Fin n, ∑ k ∈ NonZero, (Cover side p k).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
        _ = ∑ side ∈ ({false, true} : Finset Bool), n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
            refine Finset.sum_congr rfl fun side _ ↦ ?_
            simp [hshift_card side]
    have h1_le : ∀ side : Bool, (Cover side 0 kOne).card ≤ d * (n - 2).factorial := fun side ↦ by
      have hsc := card_supportingChord_one_le (d' := d') hn s' side
      refine le_trans (Finset.card_le_card fun π hπ ↦ ?_)
        (le_trans hsc (Nat.mul_le_mul_right _ hJ))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.1⟩
    calc _ ≤ ∑ side ∈ ({false, true} : Finset Bool), n * ∑ k ∈ NonZero, (Cover side 0 k).card := h1
      _ = (∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card) +
            n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun side _ ↦ ?_
          rw [hsplit_k, Finset.sum_insert hkOne_not, mul_add]
      _ ≤ 2 * n * d * (n - 2).factorial +
            n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
          refine add_le_add ?_ le_rfl
          calc ∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card
              ≤ ∑ _side ∈ ({false, true} : Finset Bool), n * (d * (n - 2).factorial) :=
                Finset.sum_le_sum fun side _ ↦ Nat.mul_le_mul_left n (h1_le side)
            _ = 2 * n * d * (n - 2).factorial := by simp [mul_assoc]
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c₁ : ℝ := ((d : ℝ) - 1) / 2
  let c₂ : ℝ := 2 * (d : ℝ)
  have hc₁_ge1 : 1 ≤ c₁ := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [c₁]; linarith
  have hc₂_ge1 : 1 ≤ c₂ := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [c₂]; linarith
  have hcover_k_le : ∀ (side : Bool) (k : Fin n), 2 ≤ k.val →
      ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
          (min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ)) +
           min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ))) := by
    intro side k hk2
    have hkn : k.val < n := k.isLt
    let P_E : Finset (Finset (Fin n)) :=
      (Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter E
    have hpart_k : (Cover side 0 k).card ≤
        ∑ S ∈ P_E, ((S ∩ A).card - 1) * ((k.val - 2).factorial * (n - k.val - 1).factorial) := by
      have hsub_u : Cover side 0 k ⊆ P_E.biUnion fun S ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s' d' side 0 k π := by
        intro π hπ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hπ).2
        have hadd0 : π * Equiv.addRight (0 : Fin n) = π := by ext x; simp
        rw [hadd0] at hE
        let S := (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π
        have hScard : S.card = k.val := by
          calc S.card
              = (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).card :=
                Finset.card_image_of_injective _ π.injective
            _ = (Finset.range k.val).card := by
                refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro _ _ _ _ h; exact Fin.ext h
                · intro j hj
                  have hj' := Finset.mem_range.mp hj
                  exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
            _ = k.val := Finset.card_range k.val
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hE⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsc⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hScard : S.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have h1 := card_supportingChord_subset_le d' hn k hk2 s' side S hScard
      dsimp only at h1
      let e₁ : Fin k.val ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let w : Plane := ∑ i ∈ S, s'.steps i
      let z : Fin k.val → ℝ :=
        fun j ↦ (if side then (-1 : ℝ) else 1) * det2 w (s'.steps (e₁ j).val)
      let M : Finset (Fin k.val) := Finset.univ.filter fun j : Fin k.val ↦ (e₁ j).val.val < d'
      have hz_sum : ∑ j : Fin k.val, z j = 0 := by
        have hsum1 : ∑ j : Fin k.val, z j =
            (if side then (-1 : ℝ) else 1) * det2 w (∑ j : Fin k.val, s'.steps (e₁ j).val) := by
          simp only [z, ← Finset.mul_sum]; congr 1
          change ∑ j : Fin k.val, det2Linear w (s'.steps (e₁ j).val) =
            det2Linear w (∑ j : Fin k.val, s'.steps (e₁ j).val)
          rw [map_sum]
        have hsum2 : ∑ j : Fin k.val, s'.steps (e₁ j).val = w := by
          dsimp only [w]
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv e₁ (fun j ↦ s'.steps (e₁ j).val)
            (fun i : S ↦ s'.steps i.val) (fun _ ↦ rfl)
        have hdet0 : det2 w w = 0 := by simp [det2]; ring
        rw [hsum1, hsum2, hdet0, mul_zero]
      have hM_card : M.card = (S ∩ A).card := by
        refine Finset.card_bij (fun j _ ↦ (e₁ j).val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_inter.mpr ⟨(e₁ j).property,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
        · intro _ _ _ _ h; exact e₁.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiA⟩ := Finset.mem_inter.mp hi
          refine ⟨e₁.symm ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [(Finset.mem_filter.mp hiA).2]
          · simp
      have hgap := card_markedEnds_negRoot_le hk2 M z hz_sum
      rw [hM_card] at hgap
      calc _ ≤ ((S ∩ A).card - 1) * (k.val - 2).factorial * (n - k.val - 1).factorial :=
            le_trans h1 (Nat.mul_le_mul_right _ hgap)
        _ = ((S ∩ A).card - 1) * ((k.val - 2).factorial * (n - k.val - 1).factorial) := by ring
    let Ssum : ℝ := ∑ S ∈ P_E, (((S ∩ A).card - 1 : ℕ) : ℝ)
    let r : ℝ := ((k.val - 1 : ℕ) : ℝ)
    let j : ℝ := ((n - k.val : ℕ) : ℝ)
    have hr_pos : 0 < r := by dsimp [r]; exact_mod_cast (by omega : 0 < k.val - 1)
    have hj_pos : 0 < j := by dsimp [j]; exact_mod_cast (by omega : 0 < n - k.val)
    have hrj_eq : r + j = (m : ℝ) := by
      have : (k.val - 1) + (n - k.val) = m := by omega
      dsimp [r, j]; exact_mod_cast this
    have hA1 : Ssum ≤ (d : ℝ) * ((n - 1).choose (k.val - 1) : ℝ) := by
      have hnat : ∑ S ∈ P_E, ((S ∩ A).card - 1) ≤ d * (n - 1).choose (k.val - 1) := by
        calc ∑ S ∈ P_E, ((S ∩ A).card - 1)
            ≤ ∑ S ∈ P_E, (S ∩ A).card := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ 1
          _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), (S ∩ A).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = A.card * (n - 1).choose (k.val - 1) := sum_powersetCard_inter_card (by omega) A
          _ = d' * (n - 1).choose (k.val - 1) := by rw [hA_card]
          _ ≤ d * (n - 1).choose (k.val - 1) := Nat.mul_le_mul_right _ hJ
      dsimp [Ssum]; exact_mod_cast hnat
    have hA2 : Ssum ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((n - 2).choose (k.val - 2) : ℝ) := by
      have h2nat : 2 * ∑ S ∈ P_E, ((S ∩ A).card - 1) ≤
          d * (d - 1) * (n - 2).choose (k.val - 2) := by
        calc 2 * ∑ S ∈ P_E, ((S ∩ A).card - 1)
            = ∑ S ∈ P_E, 2 * ((S ∩ A).card - 1) := by rw [Finset.mul_sum]
          _ ≤ ∑ S ∈ P_E, (S ∩ A).card * ((S ∩ A).card - 1) := by
              refine Finset.sum_le_sum fun S _ ↦ ?_
              rcases Nat.lt_or_ge (S ∩ A).card 2 with hlt | hge
              · have : (S ∩ A).card - 1 = 0 := by omega
                simp [this]
              · exact Nat.mul_le_mul_right _ hge
          _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                (S ∩ A).card * ((S ∩ A).card - 1) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = A.card * (A.card - 1) * (n - 2).choose (k.val - 2) :=
              sum_powersetCard_inter_card_falling2 hk2 A
          _ = d' * (d' - 1) * (n - 2).choose (k.val - 2) := by rw [hA_card]
          _ ≤ d * (d - 1) * (n - 2).choose (k.val - 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hJ (Nat.sub_le_sub_right hJ 1))
      have h2R : 2 * Ssum ≤ (d : ℝ) * ((d : ℝ) - 1) * ((n - 2).choose (k.val - 2) : ℝ) := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have := (show ((2 * ∑ S ∈ P_E, ((S ∩ A).card - 1) : ℕ) : ℝ) ≤
          ((d * (d - 1) * (n - 2).choose (k.val - 2) : ℕ) : ℝ) by exact_mod_cast h2nat)
        push_cast at this
        simpa [Ssum, hcast, mul_assoc] using this
      linarith
    have hA3 : Ssum ≤ 2 * (d : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ) := by
      have hstep1 : T * Ssum ≤ (d : ℝ) *
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
            ((S ∩ A).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
        calc T * Ssum = ∑ S ∈ P_E, T * (((S ∩ A).card - 1 : ℕ) : ℝ) := by rw [Finset.mul_sum]
          _ ≤ ∑ S ∈ P_E, ((d : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1|) * ((S ∩ A).card : ℝ) := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hES : T ≤ (d : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := (Finset.mem_filter.mp hS).2
              have hsub : (((S ∩ A).card - 1 : ℕ) : ℝ) ≤ ((S ∩ A).card : ℝ) := by
                exact_mod_cast Nat.sub_le _ 1
              exact mul_le_mul hES hsub (Nat.cast_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          _ = (d : ℝ) * ∑ S ∈ P_E, ((S ∩ A).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (d : ℝ) * ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                ((S ∩ A).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                (Nat.cast_nonneg _)
      have hdouble :
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
            ((S ∩ A).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| =
          ∑ a ∈ A, ∑ b ∈ Finset.univ.erase a,
            |(s'.steps b).1| * (((Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter
              fun S ↦ a ∈ S ∧ b ∉ S).card : ℝ) := by
        have hrew : ∀ S : Finset (Fin n),
            ((S ∩ A).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| =
            ∑ a ∈ A, ∑ b ∈ Finset.univ.erase a,
              if a ∈ S ∧ b ∉ S then |(s'.steps b).1| else 0 := fun S ↦ by
          have hcard_eq : ((S ∩ A).card : ℝ) = ∑ a ∈ A, if a ∈ S then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole, Finset.inter_comm, Finset.filter_mem_eq_inter]
          rw [hcard_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases haS : a ∈ S
          · simp only [haS, ↓reduceIte, one_mul, true_and]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext b
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              and_true]
            exact ⟨fun hb ↦ ⟨fun hba ↦ hb (hba ▸ haS), hb⟩, fun h ↦ h.2⟩
          · simp [haS]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      have hdouble_le :
          ∑ a ∈ A, ∑ b ∈ Finset.univ.erase a,
            |(s'.steps b).1| * (((Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter
              fun S ↦ a ∈ S ∧ b ∉ S).card : ℝ) ≤
          (d : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
        calc _ = ∑ a ∈ A, ∑ b ∈ Finset.univ.erase a,
              |(s'.steps b).1| * ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
              have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
              rw [card_powersetCard_mem_notMem (by omega) hab]
          _ = ∑ a ∈ A, (∑ b ∈ Finset.univ.erase a, |(s'.steps b).1|) *
                ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ _a ∈ A, (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact le_trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a Finset.univ)
                  fun _ _ _ ↦ abs_nonneg _)
                hs'_abs
          _ = (d' : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
              simp [hA_card, mul_assoc]
          _ ≤ (d : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
              have hJ_R : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hJ
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hJ_R (by positivity)) (Nat.cast_nonneg _)
      have hTA : T * Ssum ≤ T * (2 * (d : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ)) := by
        calc T * Ssum ≤ (d : ℝ) * ((d : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ)) :=
              le_trans hstep1 (mul_le_mul_of_nonneg_left (hdouble ▸ hdouble_le) (Nat.cast_nonneg _))
          _ = T * (2 * (d : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ)) := by ring
      exact le_of_mul_le_mul_left hTA hT
    let W : ℝ := ((k.val - 2).factorial : ℝ) * ((n - k.val - 1).factorial : ℝ)
    have hW_nonneg : 0 ≤ W := by positivity
    have hfac_m : m.factorial = m * (n - 2).factorial := by
      have h1 : m = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_r : (k.val - 1).factorial = (k.val - 1) * (k.val - 2).factorial := by
      have h1 : k.val - 1 = (k.val - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_j : (n - k.val).factorial = (n - k.val) * (n - k.val - 1).factorial := by
      have h1 : n - k.val = (n - k.val - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hB1 : ((n - 1).choose (k.val - 1) : ℝ) * W = (m.factorial : ℝ) / (r * j) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ n - 1 by omega)
      have hsub : n - 1 - (k.val - 1) = n - k.val := by omega
      rw [hsub, hfac_r, hfac_j] at hch
      rw [eq_div_iff (mul_pos hr_pos hj_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) hch
      push_cast at hcast
      dsimp [W, r, j, m] at hcast ⊢; linarith
    have hB2 : ((n - 2).choose (k.val - 2) : ℝ) * W = (m.factorial : ℝ) / ((m : ℝ) * j) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 2 ≤ n - 2 by omega)
      have hsub : n - 2 - (k.val - 2) = n - k.val := by omega
      rw [hsub, hfac_j] at hch
      rw [eq_div_iff (mul_pos hm_pos hj_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) (congrArg (m * ·) hch)
      rw [← hfac_m] at hcast
      push_cast at hcast
      dsimp [W, j, m] at hcast ⊢; linarith
    have hB3 : ((n - 2).choose (k.val - 1) : ℝ) * W = (m.factorial : ℝ) / ((m : ℝ) * r) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ n - 2 by omega)
      have hsub : n - 2 - (k.val - 1) = n - k.val - 1 := by omega
      rw [hsub, hfac_r] at hch
      rw [eq_div_iff (mul_pos hm_pos hr_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) (congrArg (m * ·) hch)
      rw [← hfac_m] at hcast
      push_cast at hcast
      dsimp [W, r, m] at hcast ⊢; linarith
    have hpart_R : ((Cover side 0 k).card : ℝ) ≤ Ssum * W := by
      have hcast : ((Cover side 0 k).card : ℝ) ≤
          ∑ S ∈ P_E, (((S ∩ A).card - 1 : ℕ) : ℝ) * W := by
        simpa [W] using (show ((Cover side 0 k).card : ℝ) ≤ _ by exact_mod_cast hpart_k)
      rwa [← Finset.sum_mul] at hcast
    have hAW1 : Ssum * W ≤ ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (1 / r + 1 / j) := by
      calc Ssum * W ≤ (d : ℝ) * ((n - 1).choose (k.val - 1) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA1 hW_nonneg
        _ = (d : ℝ) * (((n - 1).choose (k.val - 1) : ℝ) * W) := by ring
        _ = (d : ℝ) * ((m.factorial : ℝ) / (r * j)) := by rw [hB1]
        _ = ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (1 / r + 1 / j) := by
            field_simp [hm_pos.ne', hr_pos.ne', hj_pos.ne']; rw [← hrj_eq]; ring
    have hAW2 : Ssum * W ≤ ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (c₁ / j) := by
      calc Ssum * W ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((n - 2).choose (k.val - 2) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA2 hW_nonneg
        _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (((n - 2).choose (k.val - 2) : ℝ) * W) := by ring
        _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((m.factorial : ℝ) / ((m : ℝ) * j)) := by rw [hB2]
        _ = ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (c₁ / j) := by dsimp [c₁]; ring
    have hAW3 : Ssum * W ≤ ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (c₂ / r) := by
      calc Ssum * W ≤ 2 * (d : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA3 hW_nonneg
        _ = 2 * (d : ℝ) ^ 2 * (((n - 2).choose (k.val - 1) : ℝ) * W) := by ring
        _ = 2 * (d : ℝ) ^ 2 * ((m.factorial : ℝ) / ((m : ℝ) * r)) := by rw [hB3]
        _ = ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (c₂ / r) := by dsimp [c₂]; ring
    have hpref_nonneg : 0 ≤ (m.factorial : ℝ) * (d : ℝ) / (m : ℝ) := by positivity
    have hAW_min : Ssum * W ≤ ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
        min (1 / r + 1 / j) (min (c₁ / j) (c₂ / r)) := by
      rw [mul_min_of_nonneg _ _ hpref_nonneg, mul_min_of_nonneg _ _ hpref_nonneg]
      exact le_min hAW1 (le_min hAW2 hAW3)
    have hmed := min_three_le_add_min (c₁ := c₁) (c₂ := c₂) hr_pos hj_pos
    rw [hrj_eq] at hmed
    exact le_trans hpart_R (le_trans hAW_min (mul_le_mul_of_nonneg_left hmed hpref_nonneg))
  have hsum_side : ∀ side : Bool,
      ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) * (2 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) := by
    intro side
    have hsum1 : ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
          ((∑ k ∈ GeTwo, min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ))) +
           (∑ k ∈ GeTwo, min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ hcover_k_le side k (Finset.mem_filter.mp hk).2
    have hre1 : ∑ k ∈ GeTwo, min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ)) =
        ∑ r ∈ Finset.Ico 1 m, min ((1 : ℝ) / (r : ℝ)) (c₁ / (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k.val - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' := Finset.mem_Ico.mp hr
        exact ⟨⟨r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by simp⟩
      · intro _ _; rfl
    have hre2 : ∑ k ∈ GeTwo, min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ)) =
        ∑ j ∈ Finset.Ico 1 m, min ((1 : ℝ) / (j : ℝ)) (c₂ / (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ n - k.val) ?_ ?_ ?_ ?_
      · intro k hk
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h
        have h1 := k₁.isLt; have h2 := k₂.isLt
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        exact ⟨⟨n - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro _ _; rfl
    have hI1 := sum_Ico_min_inv_le (by omega : 1 ≤ m) hc₁_ge1
    have hI2 := sum_Ico_min_inv_le (by omega : 1 ≤ m) hc₂_ge1
    have hlog_add : Real.log c₁ + Real.log c₂ = Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      congr 1; dsimp [c₁, c₂]; ring
    calc ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ)
        ≤ ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
            ((1 + Real.log c₁) + (1 + Real.log c₂)) := by
          refine le_trans hsum1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [hre1, hre2]; linarith
      _ = ((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
            (2 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) := by
          rw [← hlog_add]; ring
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
    have h1 : n = m + 1 := by omega
    have hnat : n.factorial = n * m.factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    exact_mod_cast hnat
  have hfac_m2 : (m.factorial : ℝ) = (m : ℝ) * ((n - 2).factorial : ℝ) := by
    have h1 : m = (n - 2) + 1 := by omega
    have hnat : m.factorial = m * (n - 2).factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    exact_mod_cast hnat
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π).card : ℝ) ≤
      2 * (n : ℝ) * (d : ℝ) * ((n - 2).factorial : ℝ) +
      (n : ℝ) * ∑ side ∈ ({false, true} : Finset Bool),
        ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) := by
    exact_mod_cast hcover_le
  have hsum_two : ∑ side ∈ ({false, true} : Finset Bool),
      ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
      2 * (((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
        (2 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) := by
    calc _ ≤ ∑ _side ∈ ({false, true} : Finset Bool),
          (((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
            (2 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) :=
          Finset.sum_le_sum fun side _ ↦ hsum_side side
      _ = _ := by simp [two_mul]
  have hterm1 : 2 * (n : ℝ) * (d : ℝ) * ((n - 2).factorial : ℝ) =
      (n.factorial : ℝ) * (2 * (d : ℝ) / (m : ℝ)) := by
    rw [hfac_n, hfac_m2]; field_simp [hm_pos.ne']
  calc ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          s'.HasMarkedSupportingChordMass A (T / (d : ℝ)) π).card : ℝ)
      ≤ 2 * (n : ℝ) * (d : ℝ) * ((n - 2).factorial : ℝ) +
        (n : ℝ) * (2 * (((m.factorial : ℝ) * (d : ℝ) / (m : ℝ)) *
          (2 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
          linarith [mul_le_mul_of_nonneg_left hsum_two (Nat.cast_nonneg n)]
    _ = (n.factorial : ℝ) *
          (2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / (m : ℝ)) := by
          rw [hterm1, hfac_n]; ring
    _ = (n.factorial : ℝ) *
          (2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / ((n : ℝ) - 1)) := by
          rw [hm_eq]

/-! ### Range-Retaining Triple Contraction Product Bound -/

/-- A strictly monotone map `f : Fin N → Fin n` preserves strict cyclic betweenness. -/
private lemma strictMono_preserves_cyclic_between {N n : ℕ} [NeZero N] [NeZero n]
    (f : Fin N → Fin n) (hf : StrictMono f) {a c j : Fin N}
    (h1 : 0 < (j - a).val) (h2 : (j - a).val < (c - a).val) :
    0 < (f j - f a).val ∧ (f j - f a).val < (f c - f a).val := by
  have hja := fin_val_sub_eq_mod j a
  have hca := fin_val_sub_eq_mod c a
  have hfja := fin_val_sub_eq_mod (f j) (f a)
  have hfca := fin_val_sub_eq_mod (f c) (f a)
  have haN := a.isLt; have hcN := c.isLt; have hjN := j.isLt
  have hfa := (f a).isLt; have hfc := (f c).isLt; have hfj := (f j).isLt
  have hne_ja : j ≠ a := fun h ↦ by subst h; simp at h1
  have hne_ca : c ≠ a := fun h ↦ by subst h; simp at h2
  have hne_jc : j ≠ c := fun h ↦ by subst h; omega
  rcases lt_or_gt_of_ne (fun h : a.val = c.val ↦ hne_ca (Fin.ext h.symm)) with hac | hca_lt
  · have hca_v : (c - a).val = c.val - a.val := by
      rw [hca]; have : c.val + N - a.val = N + (c.val - a.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have haj : a.val < j.val := by
      by_contra hle; push Not at hle
      have hjlt : j.val < a.val := lt_of_le_of_ne hle (fun h ↦ hne_ja (Fin.ext h))
      have hja_v : (j - a).val = j.val + N - a.val := by
        rw [hja, Nat.mod_eq_of_lt (by omega)]
      omega
    have hjc : j.val < c.val := by
      have hja_v : (j - a).val = j.val - a.val := by
        rw [hja]; have : j.val + N - a.val = N + (j.val - a.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hfa_fj : (f a).val < (f j).val := hf (show a < j from haj)
    have hfj_fc : (f j).val < (f c).val := hf (show j < c from hjc)
    have h1' : (f j - f a).val = (f j).val - (f a).val := by
      rw [hfja]; have : (f j).val + n - (f a).val = n + ((f j).val - (f a).val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2' : (f c - f a).val = (f c).val - (f a).val := by
      rw [hfca]; have : (f c).val + n - (f a).val = n + ((f c).val - (f a).val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hca_v : (c - a).val = c.val + N - a.val := by
      rw [hca, Nat.mod_eq_of_lt (by omega)]
    have hfc_fa : (f c).val < (f a).val := hf (show c < a from hca_lt)
    have h2' : (f c - f a).val = (f c).val + n - (f a).val := by
      rw [hfca, Nat.mod_eq_of_lt (by omega)]
    rcases lt_or_gt_of_ne (fun h : j.val = a.val ↦ hne_ja (Fin.ext h)) with hja_lt | haj_lt
    · have hja_v : (j - a).val = j.val + N - a.val := by
        rw [hja, Nat.mod_eq_of_lt (by omega)]
      have hjc : j.val < c.val := by omega
      have hfj_fc : (f j).val < (f c).val := hf (show j < c from hjc)
      have h1' : (f j - f a).val = (f j).val + n - (f a).val := by
        rw [hfja, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hfa_fj : (f a).val < (f j).val := hf (show a < j from haj_lt)
      have h1' : (f j - f a).val = (f j).val - (f a).val := by
        rw [hfja]; have : (f j).val + n - (f a).val = n + ((f j).val - (f a).val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega

/-- General-position case (`t ≥ 1`, `10 * t < n`) of the range-retaining product bound. -/
private lemma treatProb_le_rangeRetaining_gp {n d d' t : ℕ} (hd : 3 ≤ d)
    (hd'd : d' ≤ d) (ht1 : 1 ≤ t) (ht10 : 10 * t < n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d' → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d' ≤ i.val → (s.steps i).1 < 0) :
    s.treatProb ≤
      min (1 : ℝ)
        (2 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) /
          (((n - 2 * t : ℕ) : ℝ) - 1)) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) /
        (1 - 10 * (t : ℝ) / (n : ℝ)) := by
  classical
  have hn11 : 11 ≤ n := by omega
  have ht : 3 * t ≤ n := by omega
  let N : ℕ := n - 2 * t
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  -- Define the range-retaining good quadruple predicate on `(π, τ, g, r)`.
  let GoodQuad (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin N))
      (g : Fin t → Equiv.Perm (Fin 3)) (r : Fin n) : Prop :=
    let σ := π * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r
    s.IsSimpleWalk σ ∧
    ∃ (side : Bool) (p q kL kR : Fin n),
      p ≠ q ∧
      (σ p).val < d' ∧ (σ ((finRotate n)⁻¹ q)).val < d' ∧
      3 * t ≤ (layoutBase ht τ (p + r)).val ∧
      3 * t ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val ∧
      (∃ jL : Fin N, (kL + r).val = unitPos τ jL.val) ∧
      (∃ jR : Fin N, (kR + r).val = unitPos τ jR.val) ∧
      (∀ j : Fin n, (s.waypoint σ kL.val).1 ≤ (s.waypoint σ j.val).1) ∧
      (∀ j : Fin n, (s.waypoint σ j.val).1 ≤ (s.waypoint σ kR.val).1) ∧
      ((kL - p).val = 0 ∨ (q - p).val ≤ (kL - p).val) ∧
      ((kR - p).val = 0 ∨ (q - p).val ≤ (kR - p).val) ∧
      ∀ j : Fin n, j ≠ p → j ≠ q →
        (if side then (-1 : ℝ) else 1) *
          det2 (s.waypoint σ q.val - s.waypoint σ p.val)
            (s.waypoint σ j.val - s.waypoint σ p.val) < 0
  -- Lower bound: each simple walk retains all 4 witnesses for at least `n - 10 * t` shifts `r`.
  have hLHS :
      (n - 10 * t) * N.factorial * 6 ^ t * (Finset.univ.filter s.IsSimpleWalk).card ≤
        ∑ π : Equiv.Perm (Fin n),
          ∑ τ : Equiv.Perm (Fin N),
            ∑ g : Fin t → Equiv.Perm (Fin 3),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
    have hreidx : ∀ (τ : Equiv.Perm (Fin N)) (g : Fin t → Equiv.Perm (Fin 3)),
        (n - 10 * t) * (Finset.univ.filter s.IsSimpleWalk).card ≤
          ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
      intro τ g
      let e (r : Fin n) : Equiv.Perm (Fin n) :=
        StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r
      have hswap_r :
          ∑ π : Equiv.Perm (Fin n), (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card =
          ∑ σ : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hinner_r : ∀ r : Fin n,
            ∑ π : Equiv.Perm (Fin n), (if GoodQuad π τ g r then 1 else 0) =
            ∑ σ : Equiv.Perm (Fin n), (if GoodQuad (σ * (e r)⁻¹) τ g r then 1 else 0) := fun r ↦ by
          refine Fintype.sum_equiv (Equiv.mulRight (e r)) _ _ fun π ↦ ?_
          simp [mul_assoc]
        simp_rw [hinner_r]
        exact Finset.sum_comm
      rw [hswap_r]
      have hpos_lt : ∀ j : Fin N, unitPos τ j.val < n := fun j ↦ by
        have h1 := unitPos_succ_fin τ j
        have h2 := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
        have hw : 1 ≤ unitWidth t (τ j) := by unfold unitWidth; split_ifs <;> omega
        omega
      let TripleSlots : Finset (Fin n) :=
        Finset.univ.filter fun x : Fin n ↦ (layoutBase ht τ x).val < 3 * t
      have hTS_card : TripleSlots.card = 3 * t := by
        have : TripleSlots.card = (Finset.range (3 * t)).card := by
          refine Finset.card_bij (fun x _ ↦ (layoutBase ht τ x).val) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          · intro x₁ _ x₂ _ h; exact (layoutBase ht τ).injective (Fin.ext h)
          · intro m hm
            have hm' := Finset.mem_range.mp hm
            refine ⟨(layoutBase ht τ).symm ⟨m, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [hm']
            · simp
        rw [this, Finset.card_range]
      let UnitVerts : Finset (Fin n) :=
        Finset.univ.image (fun j : Fin N ↦ (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n))
      have hUV_card : UnitVerts.card = N := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ h
          exact (unitPos_strictMono τ).injective (congrArg Fin.val h)
      let ErasedVerts : Finset (Fin n) := Finset.univ \ UnitVerts
      have hEV_card : ErasedVerts.card = 2 * t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hUV_card]
        dsimp [N]; omega
      have hper_σ : ∀ σ ∈ Finset.univ.filter s.IsSimpleWalk,
          n - 10 * t ≤ (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card := by
        intro σ hσ
        have hsimp : s.IsSimpleWalk σ := (Finset.mem_filter.mp hσ).2
        obtain ⟨p, q, kL, kR, hpq, hp, hq, _, hsup, hkL_min, hkR_max, hkL_c, hkR_c, _⟩ :=
          s.exists_supporting_chord_marked_ends_extrema (by omega) hgp hup hdown σ hsimp
        obtain ⟨side, hside⟩ : ∃ side : Bool, ∀ j : Fin n, j ≠ p → j ≠ q →
            (if side then (-1 : ℝ) else 1) *
              det2 (s.waypoint σ q.val - s.waypoint σ p.val)
                (s.waypoint σ j.val - s.waypoint σ p.val) < 0 := by
          rcases hsup with hneg | hpos
          · exact ⟨false, fun j hjp hjq ↦ by simpa using hneg j hjp hjq⟩
          · exact ⟨true, fun j hjp hjq ↦ by simp only [↓reduceIte]; linarith [hpos j hjp hjq]⟩
        let e₁ : Fin n := p
        let e₂ : Fin n := (finRotate n)⁻¹ q
        let BadR : Finset (Fin n) :=
          TripleSlots.image (fun x ↦ x - e₁) ∪ TripleSlots.image (fun x ↦ x - e₂) ∪
          ErasedVerts.image (fun x ↦ x - kL) ∪ ErasedVerts.image (fun x ↦ x - kR)
        have hBadR_le : BadR.card ≤ 10 * t := by
          have h1 := Finset.card_union_le
            (TripleSlots.image (fun x ↦ x - e₁) ∪ TripleSlots.image (fun x ↦ x - e₂) ∪
              ErasedVerts.image (fun x ↦ x - kL))
            (ErasedVerts.image (fun x ↦ x - kR))
          have h2 := Finset.card_union_le
            (TripleSlots.image (fun x ↦ x - e₁) ∪ TripleSlots.image (fun x ↦ x - e₂))
            (ErasedVerts.image (fun x ↦ x - kL))
          have h3 := Finset.card_union_le
            (TripleSlots.image (fun x ↦ x - e₁)) (TripleSlots.image (fun x ↦ x - e₂))
          have hi1 : (TripleSlots.image (fun x ↦ x - e₁)).card ≤ 3 * t :=
            le_trans Finset.card_image_le hTS_card.le
          have hi2 : (TripleSlots.image (fun x ↦ x - e₂)).card ≤ 3 * t :=
            le_trans Finset.card_image_le hTS_card.le
          have hi3 : (ErasedVerts.image (fun x ↦ x - kL)).card ≤ 2 * t :=
            le_trans Finset.card_image_le hEV_card.le
          have hi4 : (ErasedVerts.image (fun x ↦ x - kR)).card ≤ 2 * t :=
            le_trans Finset.card_image_le hEV_card.le
          dsimp only [BadR]; omega
        have hGood_sub : Finset.univ \ BadR ⊆
            Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r := by
          intro r hr
          have hr_not : r ∉ BadR := (Finset.mem_sdiff.mp hr).2
          have h1 : 3 * t ≤ (layoutBase ht τ (p + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨p + r,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)))
            dsimp [e₁]; abel
          have h2 : 3 * t ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(finRotate n)⁻¹ q + r,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)))
            dsimp [e₂]; abel
          have h3 : ∃ jL : Fin N, (kL + r).val = unitPos τ jL.val := by
            have hmem : kL + r ∈ UnitVerts := by
              by_contra hnot
              apply hr_not
              refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨kL + r,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, by abel⟩))
            obtain ⟨jL, _, hjL⟩ := Finset.mem_image.mp hmem
            exact ⟨jL, (congrArg Fin.val hjL).symm⟩
          have h4 : ∃ jR : Fin N, (kR + r).val = unitPos τ jR.val := by
            have hmem : kR + r ∈ UnitVerts := by
              by_contra hnot
              apply hr_not
              refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨kR + r,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, by abel⟩)
            obtain ⟨jR, _, hjR⟩ := Finset.mem_image.mp hmem
            exact ⟨jR, (congrArg Fin.val hjR).symm⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hσ_eq :
              σ * (e r)⁻¹ * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r = σ := by
            dsimp only [e]; group
          dsimp only [GoodQuad]
          rw [hσ_eq]
          exact ⟨hsimp, side, p, q, kL, kR, hpq, hp, hq, h1, h2, h3, h4,
            hkL_min, hkR_max, hkL_c, hkR_c, hside⟩
        calc n - 10 * t ≤ n - BadR.card := Nat.sub_le_sub_left hBadR_le n
          _ = (Finset.univ \ BadR).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hGood_sub
      calc (n - 10 * t) * (Finset.univ.filter s.IsSimpleWalk).card
          = ∑ _σ ∈ Finset.univ.filter s.IsSimpleWalk, (n - 10 * t) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ Finset.univ.filter s.IsSimpleWalk,
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_sum hper_σ
        _ ≤ ∑ σ : Equiv.Perm (Fin n),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hcard_G : Fintype.card (Fin t → Equiv.Perm (Fin 3)) = 6 ^ t := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; norm_num
    have hcard_N : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hsum_comm :
        (∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card) =
        ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
    rw [hsum_comm]
    calc (n - 10 * t) * N.factorial * 6 ^ t * (Finset.univ.filter s.IsSimpleWalk).card
        = ∑ _τ : Equiv.Perm (Fin N), ∑ _g : Fin t → Equiv.Perm (Fin 3),
            (n - 10 * t) * (Finset.univ.filter s.IsSimpleWalk).card := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_G, hcard_N, smul_eq_mul]
            ring
      _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card :=
          Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hreidx τ g
  -- Upper bound for each fixed `π`: factor into contracted chord+mass test on `τ` and
  -- local bad-triple avoidance on `g`.
  let Mbound : ℝ :=
    min (1 : ℝ) (2 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) / ((N : ℝ) - 1))
  have hM_nonneg : 0 ≤ Mbound := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
      apply Real.log_nonneg
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact le_min zero_le_one (by positivity)
  have hRHS_per_π : ∀ π : Equiv.Perm (Fin n),
      ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
      ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
    intro π
    let sCon : StepList N := contractStepList ht (by omega) s hgp π
    let JCon : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ 0 < (sCon.steps u).1
    -- Every positive unit contains at least one original positive label, so `JCon.card ≤ d' ≤ d`.
    have hJCon_le : JCon.card ≤ d := by
      have hpos_in_unit : ∀ u ∈ JCon, ∃ i : Fin n, i.val < d' ∧
          (if hu : u.val < t then
            i = π ⟨3 * u.val, by omega⟩ ∨ i = π ⟨3 * u.val + 1, by omega⟩ ∨
              i = π ⟨3 * u.val + 2, by omega⟩
          else
            i = π ⟨2 * t + u.val, by have := u.isLt; omega⟩) := fun u hu ↦ by
        have hpos : 0 < (sCon.steps u).1 := (Finset.mem_filter.mp hu).2
        by_cases hlt : u.val < t
        · simp only [sCon, contractStepList, hlt, ↓reduceDIte, Prod.fst_add] at hpos
          by_contra hnone
          push Not at hnone
          have h0 : (s.steps (π ⟨3 * u.val, by omega⟩)).1 < 0 :=
            hdown _ (not_lt.mp fun h ↦ hnone _ h (by simp [hlt]))
          have h1 : (s.steps (π ⟨3 * u.val + 1, by omega⟩)).1 < 0 :=
            hdown _ (not_lt.mp fun h ↦ hnone _ h (by simp [hlt]))
          have h2 : (s.steps (π ⟨3 * u.val + 2, by omega⟩)).1 < 0 :=
            hdown _ (not_lt.mp fun h ↦ hnone _ h (by simp [hlt]))
          linarith
        · simp only [sCon, contractStepList, hlt, ↓reduceDIte] at hpos
          refine ⟨π ⟨2 * t + u.val, by have := u.isLt; omega⟩, ?_, by simp [hlt]⟩
          by_contra hge; push Not at hge
          linarith [hdown _ hge]
      let f : Fin N → ℕ := fun u ↦
        if hu : u ∈ JCon then (Classical.choose (hpos_in_unit u hu)).val else 0
      have hcard_le : JCon.card ≤ (Finset.range d').card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro u hu
          have hu' : u ∈ JCon := Finset.mem_coe.mp hu
          simp only [f, hu', ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
          exact (Classical.choose_spec (hpos_in_unit u hu')).1
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ JCon := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ JCon := Finset.mem_coe.mp hu₂
          simp only [f, hu₁', hu₂', ↓reduceDIte] at heq
          have hfin : Classical.choose (hpos_in_unit u₁ hu₁') =
              Classical.choose (hpos_in_unit u₂ hu₂') := Fin.ext heq
          have hs₁ := (Classical.choose_spec (hpos_in_unit u₁ hu₁')).2
          have hs₂ := (Classical.choose_spec (hpos_in_unit u₂ hu₂')).2
          generalize Classical.choose (hpos_in_unit u₁ hu₁') = c₁ at hfin hs₁
          generalize Classical.choose (hpos_in_unit u₂ hu₂') = c₂ at hfin hs₂
          subst hfin
          by_cases h1 : u₁.val < t <;> by_cases h2 : u₂.val < t
          · simp only [h1, ↓reduceDIte] at hs₁
            simp only [h2, ↓reduceDIte] at hs₂
            rcases hs₁ with ha | ha | ha <;> rcases hs₂ with hb | hb | hb <;>
              (have hv := congrArg Fin.val (π.injective (ha.symm.trans hb));
                dsimp at hv; exact Fin.ext (by omega))
          · simp only [h1, ↓reduceDIte] at hs₁
            simp only [h2, ↓reduceDIte] at hs₂
            rcases hs₁ with ha | ha | ha <;>
              (have hv := congrArg Fin.val (π.injective (ha.symm.trans hs₂));
                dsimp at hv; omega)
          · simp only [h1, ↓reduceDIte] at hs₁
            simp only [h2, ↓reduceDIte] at hs₂
            rcases hs₂ with hb | hb | hb <;>
              (have hv := congrArg Fin.val (π.injective (hs₁.symm.trans hb));
                dsimp at hv; omega)
          · simp only [h1, ↓reduceDIte] at hs₁
            simp only [h2, ↓reduceDIte] at hs₂
            have hv := congrArg Fin.val (π.injective (hs₁.symm.trans hs₂))
            dsimp at hv
            exact Fin.ext (by omega)
      rw [Finset.card_range] at hcard_le
      exact le_trans hcard_le hd'd
    let T' : ℝ := ∑ u ∈ JCon, (sCon.steps u).1
    have hsum_abs_con : ∑ u : Fin N, |(sCon.steps u).1| = 2 * T' := by
      have hsplit : ∑ u : Fin N, |(sCon.steps u).1| =
          (∑ u ∈ JCon, |(sCon.steps u).1|) + (∑ u ∈ JConᶜ, |(sCon.steps u).1|) := by
        rw [Finset.sum_add_sum_compl]
      have h1 : ∑ u ∈ JCon, |(sCon.steps u).1| = T' :=
        Finset.sum_congr rfl fun u hu ↦ abs_of_pos (Finset.mem_filter.mp hu).2
      have h2 : ∑ u ∈ JConᶜ, |(sCon.steps u).1| = T' := by
        have hneg : ∑ u ∈ JConᶜ, |(sCon.steps u).1| = -(∑ u ∈ JConᶜ, (sCon.steps u).1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hle : (sCon.steps u).1 ≤ 0 := not_lt.mp fun hpos ↦
            (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
          exact abs_of_nonpos hle
        have htot : (∑ u ∈ JCon, (sCon.steps u).1) + (∑ u ∈ JConᶜ, (sCon.steps u).1) = 0 := by
          rw [Finset.sum_add_sum_compl, ← Prod.fst_sum, sCon.sum_eq_zero]; rfl
        linarith
      rw [hsplit, h1, h2]; ring
    let GoodTau : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun τ ↦
      sCon.HasMarkedSupportingChordMass JCon (T' / (d : ℝ)) τ
    let GoodG : Finset (Fin t → Equiv.Perm (Fin 3)) := Finset.univ.filter fun g ↦
      ∀ rb : Fin t, ¬ s.IsBadTripleOrder
        ((π * StepList.permBlock ht g) ⟨3 * rb.val, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 1, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 2, by omega⟩)
    have hQuad_imp : ∀ τ g r, GoodQuad π τ g r → τ ∈ GoodTau ∧ g ∈ GoodG := by
      intro τ g r hq
      obtain ⟨hsimp, side, p, q, kL, kR, hpq, hp_mark, hq_mark, hp_sing, hq_sing,
        ⟨jL, hjL⟩, ⟨jR, hjR⟩, hkL_min, hkR_max, hkL_c, hkR_c, hsup⟩ := hq
      let σ₀ : Equiv.Perm (Fin n) := π * StepList.permBlock ht g * layoutBase ht τ
      let σ : Equiv.Perm (Fin n) := σ₀ * Equiv.addRight r
      have hsimp₀ : s.IsSimpleWalk σ₀ := (isSimpleWalk_comp_addRight s σ₀ r).mp hsimp
      constructor
      · -- Supporting chord and complementary horizontal mass descend to `τ` on `sCon`.
        obtain ⟨a, ha_ge, ha_pos⟩ := layoutBase_singleton_of_ge ht τ (p + r) hp_sing
        obtain ⟨b, hb_ge, hb_pos⟩ := layoutBase_singleton_of_ge ht τ ((finRotate n)⁻¹ q + r) hq_sing
        let c : Fin N := finRotate N b
        have hrot_inv_n : ∀ x : Fin n, (finRotate n)⁻¹ x = x - ⟨1, by omega⟩ := fun x ↦ by
          apply (finRotate n).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega),
            sub_add_cancel]
        have hq_pos : (q + r).val = unitPos τ c.val := by
          have hb_step := unitPos_succ_fin τ b
          simp only [unitWidth, hb_ge, ↓reduceIte] at hb_step
          have hqr_eq : q + r = ((finRotate n)⁻¹ q + r) + ⟨1, by omega⟩ := by
            rw [hrot_inv_n]; abel
          have hval_add : (q + r).val = (unitPos τ b.val + 1) % n := by
            rw [hqr_eq, Fin.val_add, hb_pos]
          by_cases hblast : b.val + 1 < N
          · have hc_val : c.val = b.val + 1 := by
              dsimp only [c]; rw [finRotate_eq_add_one (by omega), Fin.val_add]
              exact Nat.mod_eq_of_lt hblast
            have hlt_n : unitPos τ b.val + 1 < n := by
              have h1 := unitPos_strictMono τ (show b < c by rw [Fin.lt_def]; omega)
              dsimp only at h1
              have h2 := unitPos_le_n ht τ (show c.val + 1 ≤ n - 2 * t by omega)
              have h3 := unitPos_succ_fin τ c
              have hw : 1 ≤ unitWidth t (τ c) := by unfold unitWidth; split_ifs <;> omega
              omega
            rw [hval_add, Nat.mod_eq_of_lt hlt_n, hc_val, hb_step]
          · have hbe : b.val + 1 = N := by have := b.isLt; omega
            have hc0 : c.val = 0 := by
              dsimp only [c]; rw [finRotate_eq_add_one (by omega), Fin.val_add]
              change (b.val + 1) % N = 0; rw [hbe, Nat.mod_self]
            have htot : unitPos τ N = n := by
              have h1 := expandListBase_take_length ht τ N le_rfl
              rw [List.take_of_length_le (by simp [N])] at h1
              exact h1.symm.trans (expandListBase_length ht τ)
            rw [hval_add, ← hb_step, hbe, htot, Nat.mod_self, hc0]
            unfold unitPos
            have : (Finset.univ.filter fun i : Fin N ↦ i.val < 0) = ∅ := by ext i; simp
            rw [this, Finset.sum_empty]
        have hac : a ≠ c := by
          intro hEq
          apply hpq
          have h1 : p + r = q + r := Fin.ext (by rw [ha_pos, hq_pos, hEq])
          exact add_right_cancel h1
        have hpos_lt : ∀ j : Fin N, unitPos τ j.val < n := fun j ↦ by
          have h1 := unitPos_succ_fin τ j
          have h2 := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
          have hw : 1 ≤ unitWidth t (τ j) := by unfold unitWidth; split_ifs <;> omega
          omega
        have hwp_rel : ∀ j : Fin N,
            sCon.waypoint τ j.val =
              s.waypoint σ (-r + ⟨unitPos τ j.val, hpos_lt j⟩ : Fin n).val -
                s.waypoint σ (-r).val := by
          intro j
          rw [← waypoint_contract_eq ht (by omega) s hgp π τ g j.val j.isLt.le]
          change s.waypoint σ₀ (unitPos τ j.val) = _
          have hσ0_eq : σ₀ = σ * Equiv.addRight (-r) := by
            apply Equiv.ext; intro x; simp [σ]
          rw [hσ0_eq]
          exact (waypoint_shift_sub (by omega) s σ (-r) (unitPos τ j.val) (hpos_lt j)).symm
        have hτa_mem : τ a ∈ JCon := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [sCon, contractStepList, ha_ge, ↓reduceDIte]
          have h1 := (layoutBase_singleton ht τ a ha_ge).2
          have ha_fin : (⟨unitPos τ a.val, (layoutBase_singleton ht τ a ha_ge).1⟩ : Fin n) =
              p + r := Fin.ext ha_pos.symm
          have h2 : σ p = π ⟨2 * t + (τ a).val, by have := (τ a).isLt; omega⟩ := by
            change π (StepList.permBlock ht g (layoutBase ht τ (p + r))) = _
            rw [← ha_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
          rw [← h2]
          exact hup (σ p) hp_mark
        have hcb : (finRotate N)⁻¹ c = b := by
          dsimp only [c]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        have hτb_mem : τ ((finRotate N)⁻¹ c) ∈ JCon := by
          rw [hcb]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [sCon, contractStepList, hb_ge, ↓reduceDIte]
          have h1 := (layoutBase_singleton ht τ b hb_ge).2
          have hb_fin : (⟨unitPos τ b.val, (layoutBase_singleton ht τ b hb_ge).1⟩ : Fin n) =
              (finRotate n)⁻¹ q + r := Fin.ext hb_pos.symm
          have h2 : σ ((finRotate n)⁻¹ q) =
              π ⟨2 * t + (τ b).val, by have := (τ b).isLt; omega⟩ := by
            change π (StepList.permBlock ht g (layoutBase ht τ ((finRotate n)⁻¹ q + r))) = _
            rw [← hb_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
          rw [← h2]
          exact hup (σ ((finRotate n)⁻¹ q)) hq_mark
        have hpa : (-r + ⟨unitPos τ a.val, hpos_lt a⟩ : Fin n) = p := by
          have h1 : (⟨unitPos τ a.val, hpos_lt a⟩ : Fin n) = p + r := Fin.ext ha_pos.symm
          rw [h1]; abel
        have hqc : (-r + ⟨unitPos τ c.val, hpos_lt c⟩ : Fin n) = q := by
          have h1 : (⟨unitPos τ c.val, hpos_lt c⟩ : Fin n) = q + r := Fin.ext hq_pos.symm
          rw [h1]; abel
        have hsupp_con :
            (∀ j : Fin N, j ≠ a → j ≠ c →
              det2 (sCon.waypoint τ c.val - sCon.waypoint τ a.val)
                (sCon.waypoint τ j.val - sCon.waypoint τ a.val) < 0) ∨
            (∀ j : Fin N, j ≠ a → j ≠ c →
              0 < det2 (sCon.waypoint τ c.val - sCon.waypoint τ a.val)
                (sCon.waypoint τ j.val - sCon.waypoint τ a.val)) := by
          have hside_con : ∀ j : Fin N, j ≠ a → j ≠ c →
              (if side then (-1 : ℝ) else 1) *
                det2 (sCon.waypoint τ c.val - sCon.waypoint τ a.val)
                  (sCon.waypoint τ j.val - sCon.waypoint τ a.val) < 0 := fun j hja hjc ↦ by
            rw [hwp_rel c, hwp_rel a, hwp_rel j, hpa, hqc,
              sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
            let j' : Fin n := -r + ⟨unitPos τ j.val, hpos_lt j⟩
            have hj'p : j' ≠ p := fun h ↦ hja ((unitPos_strictMono τ).injective (by
              have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                  ⟨unitPos τ a.val, hpos_lt a⟩ := by
                have := congrArg (fun x : Fin n ↦ x + r) (h.trans hpa.symm)
                simpa [j'] using this
              exact congrArg Fin.val h1))
            have hj'q : j' ≠ q := fun h ↦ hjc ((unitPos_strictMono τ).injective (by
              have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                  ⟨unitPos τ c.val, hpos_lt c⟩ := by
                have := congrArg (fun x : Fin n ↦ x + r) (h.trans hqc.symm)
                simpa [j'] using this
              exact congrArg Fin.val h1))
            exact hsup j' hj'p hj'q
          cases side
          · exact Or.inl fun j hja hjc ↦ by simpa using hside_con j hja hjc
          · exact Or.inr fun j hja hjc ↦ by
              have h := hside_con j hja hjc
              simp only [↓reduceIte] at h
              linarith
        -- Retained extrema `jL, jR` lie on the complementary arc of `(a, c)` in `Fin N` and
        -- bound all contracted waypoints, forcing complementary mass ≥ `T' / d`.
        let fPos : Fin N → Fin n := fun j ↦ ⟨unitPos τ j.val, hpos_lt j⟩
        have hfPos_mono : StrictMono fPos := fun u v huv ↦ unitPos_strictMono τ huv
        have hfa_eq : fPos a = p + r := Fin.ext ha_pos.symm
        have hfc_eq : fPos c = q + r := Fin.ext hq_pos.symm
        have hfjL_eq : fPos jL = kL + r := Fin.ext hjL.symm
        have hfjR_eq : fPos jR = kR + r := Fin.ext hjR.symm
        have hjL_comp : (jL - a).val = 0 ∨ (c - a).val ≤ (jL - a).val := by
          by_contra hnot
          push Not at hnot
          have hbet := strictMono_preserves_cyclic_between fPos hfPos_mono
            (Nat.pos_of_ne_zero hnot.1) hnot.2
          rw [hfa_eq, hfc_eq, hfjL_eq, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at hbet
          rcases hkL_c with h0 | hge <;> omega
        have hjR_comp : (jR - a).val = 0 ∨ (c - a).val ≤ (jR - a).val := by
          by_contra hnot
          push Not at hnot
          have hbet := strictMono_preserves_cyclic_between fPos hfPos_mono
            (Nat.pos_of_ne_zero hnot.1) hnot.2
          rw [hfa_eq, hfc_eq, hfjR_eq, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at hbet
          rcases hkR_c with h0 | hge <;> omega
        have hjL_min : ∀ j : Fin N, (sCon.waypoint τ jL.val).1 ≤ (sCon.waypoint τ j.val).1 :=
          fun j ↦ by
            rw [hwp_rel jL, hwp_rel j]
            have hkL_eq : (-r + ⟨unitPos τ jL.val, hpos_lt jL⟩ : Fin n) = kL := by
              have h1 : (⟨unitPos τ jL.val, hpos_lt jL⟩ : Fin n) = kL + r := Fin.ext hjL.symm
              rw [h1]; abel
            rw [hkL_eq]
            have hle := hkL_min (-r + ⟨unitPos τ j.val, hpos_lt j⟩)
            simp only [Prod.fst_sub]; linarith
        have hjR_max : ∀ j : Fin N, (sCon.waypoint τ j.val).1 ≤ (sCon.waypoint τ jR.val).1 :=
          fun j ↦ by
            rw [hwp_rel j, hwp_rel jR]
            have hkR_eq : (-r + ⟨unitPos τ jR.val, hpos_lt jR⟩ : Fin n) = kR := by
              have h1 : (⟨unitPos τ jR.val, hpos_lt jR⟩ : Fin n) = kR + r := Fin.ext hjR.symm
              rw [h1]; abel
            rw [hkR_eq]
            have hle := hkR_max (-r + ⟨unitPos τ j.val, hpos_lt j⟩)
            simp only [Prod.fst_sub]; linarith
        have hmass_con :
            T' / (d : ℝ) ≤
              ∑ i : Fin N with (c.val + N - a.val) % N ≤ (i.val + N - a.val) % N,
                |(sCon.steps (τ i)).1| := by
          let τ' : Equiv.Perm (Fin N) := τ * Equiv.addRight a
          let k_arc : Fin N := c - a
          have hk_val : k_arc.val = (c.val + N - a.val) % N := fin_val_sub_eq_mod c a
          let aL : ℕ := if (jL - a).val = 0 then N else (jL - a).val
          let bR : ℕ := if (jR - a).val = 0 then N else (jR - a).val
          have haL_ge : k_arc.val ≤ aL := by
            dsimp [aL]; split_ifs with h0
            · omega
            · exact hjL_comp.resolve_left h0
          have hbR_ge : k_arc.val ≤ bR := by
            dsimp [bR]; split_ifs with h0
            · omega
            · exact hjR_comp.resolve_left h0
          have hwp_aL : sCon.waypoint τ' aL = sCon.waypoint τ jL.val - sCon.waypoint τ a.val := by
            dsimp [aL]; split_ifs with h0
            · rw [sCon.waypoint_self, ← sCon.waypoint_zero (π := τ')]
              have h1 : jL = a := sub_eq_zero.mp (Fin.ext h0)
              rw [h1, sub_self, sCon.waypoint_zero]
            · have := (waypoint_shift_sub (by omega) sCon τ a (jL - a).val (jL - a).isLt).symm
              rwa [add_sub_cancel] at this
          have hwp_bR : sCon.waypoint τ' bR = sCon.waypoint τ jR.val - sCon.waypoint τ a.val := by
            dsimp [bR]; split_ifs with h0
            · rw [sCon.waypoint_self, ← sCon.waypoint_zero (π := τ')]
              have h1 : jR = a := sub_eq_zero.mp (Fin.ext h0)
              rw [h1, sub_self, sCon.waypoint_zero]
            · have := (waypoint_shift_sub (by omega) sCon τ a (jR - a).val (jR - a).isLt).symm
              rwa [add_sub_cancel] at this
          have hspan_le : (sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1 ≤
              ∑ j : Fin N with k_arc.val ≤ j.val, |(sCon.steps (τ' j)).1| := by
            have hdiff : (sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1 =
                (sCon.waypoint τ' bR).1 - (sCon.waypoint τ' aL).1 := by
              rw [hwp_aL, hwp_bR]; simp
            have hwp_x : ∀ m : ℕ, (sCon.waypoint τ' m).1 =
                ∑ j : Fin N with j.val < m, (sCon.steps (τ' j)).1 := fun m ↦ by
              unfold waypoint; rw [Prod.fst_sum]
            rw [hdiff, hwp_x bR, hwp_x aL]
            rcases le_total aL bR with hab | hba
            · have hsub : (∑ j : Fin N with j.val < bR, (sCon.steps (τ' j)).1) -
                  (∑ j : Fin N with j.val < aL, (sCon.steps (τ' j)).1) =
                  ∑ j : Fin N with aL ≤ j.val ∧ j.val < bR, (sCon.steps (τ' j)).1 := by
                have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ j.val < aL)
                    (Finset.univ.filter fun j : Fin N ↦ aL ≤ j.val ∧ j.val < bR) := by
                  rw [Finset.disjoint_left]; intro j h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
                have hunion : (Finset.univ.filter fun j : Fin N ↦ j.val < bR) =
                    (Finset.univ.filter fun j : Fin N ↦ j.val < aL) ∪
                    (Finset.univ.filter fun j : Fin N ↦ aL ≤ j.val ∧ j.val < bR) := by
                  ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  omega
                rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
              rw [hsub]
              calc _ ≤ ∑ j : Fin N with aL ≤ j.val ∧ j.val < bR, |(sCon.steps (τ' j)).1| :=
                    Finset.sum_le_sum fun _ _ ↦ le_abs_self _
                _ ≤ ∑ j : Fin N with k_arc.val ≤ j.val, |(sCon.steps (τ' j)).1| :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
                      fun _ _ _ ↦ abs_nonneg _
            · have hsub : (∑ j : Fin N with j.val < bR, (sCon.steps (τ' j)).1) -
                  (∑ j : Fin N with j.val < aL, (sCon.steps (τ' j)).1) =
                  -(∑ j : Fin N with bR ≤ j.val ∧ j.val < aL, (sCon.steps (τ' j)).1) := by
                have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ j.val < bR)
                    (Finset.univ.filter fun j : Fin N ↦ bR ≤ j.val ∧ j.val < aL) := by
                  rw [Finset.disjoint_left]; intro j h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
                have hunion : (Finset.univ.filter fun j : Fin N ↦ j.val < aL) =
                    (Finset.univ.filter fun j : Fin N ↦ j.val < bR) ∪
                    (Finset.univ.filter fun j : Fin N ↦ bR ≤ j.val ∧ j.val < aL) := by
                  ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  omega
                rw [hunion, Finset.sum_union hdisj]; ring
              rw [hsub, ← Finset.sum_neg_distrib]
              calc _ ≤ ∑ j : Fin N with bR ≤ j.val ∧ j.val < aL, |(sCon.steps (τ' j)).1| :=
                    Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
                _ ≤ ∑ j : Fin N with k_arc.val ≤ j.val, |(sCon.steps (τ' j)).1| :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
                      fun _ _ _ ↦ abs_nonneg _
          have hstep_le : ∀ u : Fin N,
              (sCon.steps u).1 ≤ (sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1 := by
            intro u
            let idx : Fin N := τ⁻¹ u
            have hst : sCon.steps u =
                sCon.waypoint τ (idx.val + 1) - sCon.waypoint τ idx.val := by
              rw [sCon.waypoint_succ τ idx, add_sub_cancel_left]; simp [idx]
            have hV1 : sCon.waypoint τ (idx.val + 1) = sCon.waypoint τ (finRotate N idx).val := by
              rw [finRotate_eq_add_one (by omega)]
              by_cases hlast : idx.val + 1 = N
              · have h0 : (idx + ⟨1, by omega⟩).val = 0 := by rw [Fin.val_add]; simp [hlast]
                rw [h0, hlast, sCon.waypoint_self, sCon.waypoint_zero]
              · have h1 : (idx + ⟨1, by omega⟩).val = idx.val + 1 := by
                  rw [Fin.val_add]; exact Nat.mod_eq_of_lt (by dsimp; omega)
                rw [h1]
            have hx_eq : (sCon.steps u).1 =
                (sCon.waypoint τ (finRotate N idx).val).1 - (sCon.waypoint τ idx.val).1 := by
              rw [hst, hV1]; simp
            rw [hx_eq]
            linarith [hjR_max (finRotate N idx), hjL_min idx]
          have hspan_nonneg : 0 ≤ (sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1 := by
            linarith [hjR_max jL]
          have hT'_le : T' ≤
              (d : ℝ) * ((sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1) := by
            calc T' ≤ ∑ _u ∈ JCon, ((sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1) :=
                  Finset.sum_le_sum fun u _ ↦ hstep_le u
              _ = (JCon.card : ℝ) * ((sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (d : ℝ) * ((sCon.waypoint τ jR.val).1 - (sCon.waypoint τ jL.val).1) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hJCon_le) hspan_nonneg
          have hreindex : ∑ j : Fin N with k_arc.val ≤ j.val, |(sCon.steps (τ' j)).1| =
              ∑ i : Fin N with (c.val + N - a.val) % N ≤ (i.val + N - a.val) % N,
                |(sCon.steps (τ i)).1| := by
            refine Finset.sum_bij (fun j _ ↦ j + a) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hsub : ((j + a).val + N - a.val) % N = j.val := by
                rw [← fin_val_sub_eq_mod (j + a) a, add_sub_cancel_right]
              rw [hsub, ← hk_val]; exact hj
            · intro j₁ _ j₂ _ h; exact add_right_cancel h
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨i - a, ?_, sub_add_cancel i a⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [fin_val_sub_eq_mod i a, hk_val]; exact hi
            · intro j _; rfl
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          rw [div_le_iff₀ hd_pos, ← hreindex]
          have h1 := le_trans hT'_le (mul_le_mul_of_nonneg_left hspan_le (Nat.cast_nonneg d))
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c, hac, hτa_mem, hτb_mem,
          hsupp_con, hmass_con⟩
      · -- Bad-triple avoidance on every block `rb : Fin t`.
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun rb ↦ ?_⟩
        let j : Fin N := τ.symm ⟨rb.val, by omega⟩
        have hτj : τ j = ⟨rb.val, by omega⟩ := Equiv.apply_symm_apply τ _
        have hj_lt : (τ j).val < t := by rw [hτj]; exact rb.isLt
        obtain ⟨hlt2, h0, h1, h2⟩ := layoutBase_triple ht τ j hj_lt
        intro hbad
        apply s.not_isSimpleWalk_of_isBadTripleOrder (by omega) σ₀ (unitPos τ j.val) hlt2 _ hsimp₀
        have heq0 : σ₀ ⟨unitPos τ j.val, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h0]; simp [hτj]
        have heq1 : σ₀ ⟨unitPos τ j.val + 1, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val + 1, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h1]; simp [hτj]
        have heq2 : σ₀ ⟨unitPos τ j.val + 2, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val + 2, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h2]; simp [hτj]
        rwa [heq0, heq1, heq2]
    have hnat_bound :
        (∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card) ≤
        n * GoodTau.card * GoodG.card := by
      have hterm : ∀ τ g,
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card ≤
            if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0 := fun τ g ↦ by
        split_ifs with h
        · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        · have hemp : (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro r hr
            exact h (hQuad_imp τ g r (Finset.mem_filter.mp hr).2)
          rw [hemp, Finset.card_empty]
      calc _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
                if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0 :=
            Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hterm τ g
        _ = ∑ τ ∈ GoodTau, ∑ _g ∈ GoodG, n := by
            have h1 : ∀ τ : Equiv.Perm (Fin N),
                (∑ g : Fin t → Equiv.Perm (Fin 3),
                  if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0) =
                if τ ∈ GoodTau then ∑ _g ∈ GoodG, n else 0 := fun τ ↦ by
              by_cases hτ : τ ∈ GoodTau <;> simp [hτ]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext τ; simp
        _ = n * GoodTau.card * GoodG.card := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
    have hTau_card : (GoodTau.card : ℝ) ≤ (N.factorial : ℝ) * Mbound := by
      by_cases hJne : JCon.Nonempty
      · have hT'_pos : 0 < T' :=
          Finset.sum_pos (fun u hu ↦ (Finset.mem_filter.mp hu).2) hJne
        have hres := sCon.card_hasMarkedSupportingChordMass_le hN3 hd JCon hJCon_le hT'_pos
          hsum_abs_con.le
        simpa [GoodTau, Mbound, mul_assoc] using hres
      · have hJempty : JCon = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJne
        have hGT_empty : GoodTau = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro τ hτ
          obtain ⟨_, _, _, hp, _, _, _⟩ := (Finset.mem_filter.mp hτ).2
          rw [hJempty] at hp
          exact Finset.notMem_empty _ hp
        rw [hGT_empty, Finset.card_empty, Nat.cast_zero]
        have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
          linarith
        have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
          apply Real.log_nonneg
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have hM_nonneg : 0 ≤ Mbound := le_min zero_le_one (by positivity)
        positivity
    have hG_card : (GoodG.card : ℝ) ≤ (6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
      s.card_block_avoid_le ht π
    calc ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ)
        ≤ (n : ℝ) * (GoodTau.card : ℝ) * (GoodG.card : ℝ) := by exact_mod_cast hnat_bound
      _ ≤ (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
            ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTau_card (by positivity)) hG_card
            (by positivity) (by positivity)
  -- Sum over `π` using `sum_two_thirds_pow_badBlockCount_le` and replace bad triples by `B`.
  have hsum_exp :
      ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) ≤
        (n.factorial : ℝ) *
          Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
    refine le_trans (s.sum_two_thirds_pow_badBlockCount_le (by omega) ht)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hBle : (s.strictEnclosingTripleCount : ℝ) ≤
        (Nat.card {u : Finset (Fin n) //
          u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) := by
      exact_mod_cast s.strictEnclosingTripleCount_le_card_badTriples
    have hden_pos : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    apply div_le_div_of_nonneg_right _ hden_pos.le
    nlinarith
  have hM_nonneg : 0 ≤ Mbound := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
      apply Real.log_nonneg
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact le_min zero_le_one (by positivity)
  have hcomb :
      ((n - 10 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
        ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
      ((6 : ℝ) ^ t * ((n.factorial : ℝ) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))))) := by
    have hLHS_R :
        ((n - 10 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
          ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        ∑ π : Equiv.Perm (Fin n),
          ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hLHS
      push_cast at h
      simpa [Nat.cast_sum] using h
    calc _ ≤ ∑ π : Equiv.Perm (Fin n),
              (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
              ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) :=
          le_trans hLHS_R (Finset.sum_le_sum fun π _ ↦ hRHS_per_π π)
      _ = (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
          ((6 : ℝ) ^ t * ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_exp (by positivity)) (by positivity)
  unfold StepList.treatProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have h6t_pos : (0 : ℝ) < (6 : ℝ) ^ t := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn10t_pos : (0 : ℝ) < ((n - 10 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 10 * t)
  have hret_eq : 1 - 10 * (t : ℝ) / (n : ℝ) = ((n - 10 * t : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 10 * t ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hn_pos.ne']
  rw [hret_eq, div_le_iff₀ hfac_pos]
  have h1 :
      ((n - 10 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
        ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      ((n - 10 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
        (Mbound *
          Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) /
          (((n - 10 * t : ℕ) : ℝ) / (n : ℝ)) * (n.factorial : ℝ)) := by
    refine le_trans hcomb (le_of_eq ?_)
    field_simp [hn10t_pos.ne', hn_pos.ne']
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- **Range-Retaining Triple Contraction Product Bound**: for every `n ≥ 3`, `d ≥ 3`, `10 * t < n`,
and admissible list `s : StepList n` with `s.HasClosedDepth d`, letting `N = n - 2 * t`,
`B = s.strictEnclosingTripleCount`, and `F(d) = d (3 + log (d (d - 1)))`,
`s.treatProb ≤ min(1, 2 F(d) / (N - 1)) * exp(-65 t B / (54 n (n - 1) (n - 2))) / (1 - 10t/n)`. -/
theorem treatProb_le_rangeRetaining {n d t : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (ht : 10 * t < n) (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤
      min (1 : ℝ)
        (2 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) /
          (((n - 2 * t : ℕ) : ℝ) - 1)) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) /
        (1 - 10 * (t : ℝ) / (n : ℝ)) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero,
      mul_one, sub_zero, div_one]
    refine le_min ?_ ?_
    · unfold StepList.treatProb
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [div_le_one hfac_pos]
      have hle : (Finset.univ.filter s.IsSimpleWalk).card ≤ n.factorial := by
        calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
          _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast hle
    · simpa [mul_assoc] using s.treatProb_le_fixedDepth hn hd hdepth
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    obtain ⟨d', s', _, hd'd, _, hprob, hBle, hgp, hup, hdown⟩ :=
      s.exists_generalPosition_openDepth_strictTriples_of_hasClosedDepth hn hdepth
    have hmain := treatProb_le_rangeRetaining_gp hd hd'd ht1 ht s' hgp hup hdown
    have hret_pos : (0 : ℝ) < 1 - 10 * (t : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h10 : 10 * (t : ℝ) < (n : ℝ) := by exact_mod_cast ht
      rw [sub_pos, div_lt_one hn_pos]
      exact h10
    have hN1_pos : (0 : ℝ) < ((n - 2 * t : ℕ) : ℝ) - 1 := by
      have : (3 : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 2 * t)
      linarith
    have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
      apply Real.log_nonneg
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hM_nonneg : 0 ≤ min (1 : ℝ)
        (2 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) /
          (((n - 2 * t : ℕ) : ℝ) - 1)) :=
      le_min zero_le_one (by positivity)
    have hexp_le :
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s'.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
      apply Real.exp_le_exp.mpr
      have hden_pos : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        positivity
      apply div_le_div_of_nonneg_right _ hden_pos.le
      have hBle_R : (s.strictEnclosingTripleCount : ℝ) ≤ (s'.strictEnclosingTripleCount : ℝ) := by
        exact_mod_cast hBle
      nlinarith
    calc s.treatProb ≤ s'.treatProb := hprob
      _ ≤ min (1 : ℝ)
            (2 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) /
              (((n - 2 * t : ℕ) : ℝ) - 1)) *
            Real.exp (-(65 : ℝ) * (t : ℝ) * (s'.strictEnclosingTripleCount : ℝ) /
              (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) /
            (1 - 10 * (t : ℝ) / (n : ℝ)) := hmain
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hM_nonneg) hret_pos.le

/-- **Triple-Rich Exact Conjecture Bound**: for every `n ≥ 24`, `d ≥ 3`, and admissible list
`s : StepList n` with `s.HasClosedDepth d`, if `B = s.strictEnclosingTripleCount` satisfies
`B / ((n - 1) (n - 2)) ≥ 20 log (12 F(d))` where `F(d) = d (3 + log (d (d - 1)))`, then
`s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_strictEnclosingTriples {n d : ℕ} (hn : 24 ≤ n) (hd : 3 ≤ d)
    (s : StepList n) (hdepth : s.HasClosedDepth d)
    (hB : 20 * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let t : ℕ := n / 12
  have ht10 : 10 * t < n := by dsimp [t]; omega
  have hprod := s.treatProb_le_rangeRetaining (by omega) hd ht10 hdepth
  let F : ℝ := (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))
  have hF_pos : 0 < F := by
    have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := Real.log_nonneg (by nlinarith)
    dsimp [F]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hN1_ge : ((n : ℝ) - 1) / 2 ≤ ((n - 2 * t : ℕ) : ℝ) - 1 := by
    have hnat : n + 1 ≤ 2 * (n - 2 * t) := by dsimp [t]; omega
    have hcast : (n : ℝ) + 1 ≤ 2 * ((n - 2 * t : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hN1_pos : (0 : ℝ) < ((n - 2 * t : ℕ) : ℝ) - 1 := by linarith
  have hret_ge : (1 : ℝ) / 6 ≤ 1 - 10 * (t : ℝ) / (n : ℝ) := by
    have hnat : 12 * t ≤ n := by dsimp [t]; omega
    have hcast : 12 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    have h1 : 10 * (t : ℝ) / (n : ℝ) ≤ 5 / 6 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  have hret_pos : (0 : ℝ) < 1 - 10 * (t : ℝ) / (n : ℝ) := by linarith
  have hpref_le :
      min (1 : ℝ) (2 * F / (((n - 2 * t : ℕ) : ℝ) - 1)) / (1 - 10 * (t : ℝ) / (n : ℝ)) ≤
      24 * F / ((n : ℝ) - 1) := by
    have h1 : min (1 : ℝ) (2 * F / (((n - 2 * t : ℕ) : ℝ) - 1)) ≤
        4 * F / ((n : ℝ) - 1) := by
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ hN1_pos hn1_pos]
      nlinarith
    calc _ ≤ (4 * F / ((n : ℝ) - 1)) / ((1 : ℝ) / 6) :=
          div_le_div₀ (by positivity) h1 (by norm_num) hret_ge
      _ = 24 * F / ((n : ℝ) - 1) := by ring
  have hexp_le :
      Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
      1 / (12 * F) := by
    have h12F_pos : 0 < 12 * F := by positivity
    have hlog_eq : Real.exp (-Real.log (12 * F)) = 1 / (12 * F) := by
      rw [Real.exp_neg, Real.exp_log h12F_pos, one_div]
    rw [← hlog_eq]
    apply Real.exp_le_exp.mpr
    have ht_ge : (n : ℝ) ≤ 24 * (t : ℝ) := by
      have hnat : n ≤ 24 * t := by dsimp [t]; omega
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
    have hB_nonneg : (0 : ℝ) ≤ (s.strictEnclosingTripleCount : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        (1 : ℝ) / 20 * ((s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
        65 * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [show (1 : ℝ) / 20 * ((s.strictEnclosingTripleCount : ℝ) /
          (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
          (s.strictEnclosingTripleCount : ℝ) / (20 * (((n : ℝ) - 1) * ((n : ℝ) - 2))) by
            field_simp [hn1_pos.ne', hn2_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hcoef : 54 * (n : ℝ) ≤ 20 * (65 * (t : ℝ)) := by linarith
      have hprod_nn : 0 ≤ (s.strictEnclosingTripleCount : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
        by positivity
      nlinarith
    have hstep2 : Real.log (12 * F) ≤
        (1 : ℝ) / 20 * ((s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
      dsimp [F] at hB ⊢; linarith
    have hneg_eq :
        -(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        -(65 * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
    rw [hneg_eq]
    linarith
  have hrewrite :
      min (1 : ℝ) (2 * F / (((n - 2 * t : ℕ) : ℝ) - 1)) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) /
        (1 - 10 * (t : ℝ) / (n : ℝ)) =
      (min (1 : ℝ) (2 * F / (((n - 2 * t : ℕ) : ℝ) - 1)) / (1 - 10 * (t : ℝ) / (n : ℝ))) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
  calc s.treatProb
      ≤ (min (1 : ℝ) (2 * F / (((n - 2 * t : ℕ) : ℝ) - 1)) / (1 - 10 * (t : ℝ) / (n : ℝ))) *
          Real.exp (-(65 : ℝ) * (t : ℝ) * (s.strictEnclosingTripleCount : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
        rw [← hrewrite]; exact hprod
    _ ≤ (24 * F / ((n : ℝ) - 1)) * (1 / (12 * F)) :=
        mul_le_mul hpref_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 2 / ((n : ℝ) - 1) := by field_simp [hF_pos.ne', hn1_pos.ne']; ring

end StepList

end Rwd
