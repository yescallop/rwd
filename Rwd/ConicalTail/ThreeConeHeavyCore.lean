/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.DeterministicMarkovCoreGeom
public import Rwd.ThreeRay.HexOrder

/-!
# Three-Cone Heavy-Core + Dust `2 / (n - 1)` Closure Theorem

Connects `DeterministicMarkovCore.treatProb_le_one_div_robustBadTriples` directly to explicit
3-cone and 3-ray geometric margin conditions:

1. **`abs_det2_le_l1Norm_mul`**: For all `u, Δ : Plane`, `|det2 u Δ| ≤ l1Norm u * l1Norm Δ`.
2. **`isRobustBadTriple_of_det2_margin`**: Any distinct core triple `(i, j, k)` whose step vectors
   `(va, vb, vc)` satisfy `0 < det2 va vc` and
   `2 * τ * l1Norm vc ≤ det2 vc vb ≤ det2 va vc - 2 * τ * l1Norm vc`,
   `2 * τ * l1Norm va ≤ det2 vb va ≤ det2 va vc - 2 * τ * l1Norm va`
   belongs to `robustBadTriples s H hH τ`.
3. **`card_robustBadTriples_ge_threeCone`**: Any pairwise-disjoint `A, B, C ⊆ Fin n` with
   `H = A ∪ B ∪ C` (`H.card = m`) satisfying the `τ`-margin inequalities on `A × B × C` yields
   `|A| * |B| * |C| ≤ (robustBadTriples s H hH τ).card`.
4. **`treatProb_le_two_div_of_threeCone_heavyCore`**: Unconditional `s.treatProb ≤ 2 / (n - 1)`
   whenever `|A| * |B| * |C| / ((m - 1)(m - 2)) ≥ max (44 log(n - 1)) (8 (log 2) M_dust(H) / τ)`.
5. **`treatProb_le_two_div_of_threeRay_heavyCore`**: Specialization to normalized 3-ray step lists
   (`OnNormRay`), where the `τ`-margin reduces to `2 * τ ≤ c_r ≤ min(a_i, b_j) - 2 * τ`, closing
   arbitrary unbalanced 3-ray populations with a balanced heavy core and small dust mass.
-/

@[expose] public section

namespace Rwd

namespace ThreeConeHeavyCore

open StepList DeterministicMarkovCore CutAndInsertBias HeavyCoreCoupling ThreeRayHex

/-- Elementary `ℓ¹` determinant bound: `|det2 u Δ| ≤ l1Norm u * l1Norm Δ`. -/
lemma abs_det2_le_l1Norm_mul (u Δ : Plane) :
    |det2 u Δ| ≤ l1Norm u * l1Norm Δ := by
  unfold det2 l1Norm
  have h1 : |u.1 * Δ.2 - u.2 * Δ.1| ≤ |u.1 * Δ.2| + |u.2 * Δ.1| := abs_sub _ _
  rw [abs_mul, abs_mul] at h1
  have hnn1 : 0 ≤ |u.1| * |Δ.1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnn2 : 0 ≤ |u.2| * |Δ.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- Antisymmetric version: `|det2 Δ u| ≤ l1Norm u * l1Norm Δ`. -/
lemma abs_det2_left_le_l1Norm_mul (Δ u : Plane) :
    |det2 Δ u| ≤ l1Norm u * l1Norm Δ := by
  have h : det2 Δ u = -det2 u Δ := by simp only [det2]; ring
  rw [h, abs_neg]
  exact abs_det2_le_l1Norm_mul u Δ

/-- **Explicit `det2`-Margin Criterion for `IsRobustBadTriple`**:
If `(i, j, k)` is a distinct triple in `Fin m` with step vectors `va, vb, vc` satisfying
`0 < det2 va vc` and `2 * τ`-margins on `det2 vc vb` and `det2 vb va`, then
`IsRobustBadTriple s H hH τ (i, j, k)`. -/
theorem isRobustBadTriple_of_det2_margin {n m : ℕ} (s : StepList n)
    (H : Finset (Fin n)) (hH : H.card = m) {τ : ℝ} (hτ : 0 < τ)
    (i j k : Fin m) (hdist : IsDistinctTriple (i, j, k))
    (hD : 0 < det2 (s.steps (H.orderIsoOfFin hH i).val) (s.steps (H.orderIsoOfFin hH k).val))
    (h1_lo : 2 * τ * l1Norm (s.steps (H.orderIsoOfFin hH k).val) ≤
      det2 (s.steps (H.orderIsoOfFin hH k).val) (s.steps (H.orderIsoOfFin hH j).val))
    (h1_hi : det2 (s.steps (H.orderIsoOfFin hH k).val) (s.steps (H.orderIsoOfFin hH j).val) +
      2 * τ * l1Norm (s.steps (H.orderIsoOfFin hH k).val) ≤
      det2 (s.steps (H.orderIsoOfFin hH i).val) (s.steps (H.orderIsoOfFin hH k).val))
    (h2_lo : 2 * τ * l1Norm (s.steps (H.orderIsoOfFin hH i).val) ≤
      det2 (s.steps (H.orderIsoOfFin hH j).val) (s.steps (H.orderIsoOfFin hH i).val))
    (h2_hi : det2 (s.steps (H.orderIsoOfFin hH j).val) (s.steps (H.orderIsoOfFin hH i).val) +
      2 * τ * l1Norm (s.steps (H.orderIsoOfFin hH i).val) ≤
      det2 (s.steps (H.orderIsoOfFin hH i).val) (s.steps (H.orderIsoOfFin hH k).val)) :
    IsRobustBadTriple s H hH τ (i, j, k) := by
  refine ⟨hdist, hD, fun Δ hΔ => ?_⟩
  set va := s.steps (H.orderIsoOfFin hH i).val
  set vb := s.steps (H.orderIsoOfFin hH j).val
  set vc := s.steps (H.orderIsoOfFin hH k).val
  have hadd1 : det2 vc (vb + Δ) = det2 vc vb + det2 vc Δ := by
    simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  have hadd2 : det2 (vb + Δ) va = det2 vb va + det2 Δ va := by
    simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  have hbd1 : |det2 vc Δ| ≤ 2 * τ * l1Norm vc := by
    calc |det2 vc Δ| ≤ l1Norm vc * l1Norm Δ := abs_det2_le_l1Norm_mul vc Δ
      _ ≤ l1Norm vc * (2 * τ) := mul_le_mul_of_nonneg_left hΔ (l1Norm_nonneg vc)
      _ = 2 * τ * l1Norm vc := by ring
  have hbd2 : |det2 Δ va| ≤ 2 * τ * l1Norm va := by
    calc |det2 Δ va| ≤ l1Norm va * l1Norm Δ := abs_det2_left_le_l1Norm_mul Δ va
      _ ≤ l1Norm va * (2 * τ) := mul_le_mul_of_nonneg_left hΔ (l1Norm_nonneg va)
      _ = 2 * τ * l1Norm va := by ring
  have ⟨h1a, h1b⟩ := abs_le.mp hbd1
  have ⟨h2a, h2b⟩ := abs_le.mp hbd2
  have _ := hτ
  rw [hadd1, hadd2]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Three-Cone Lower Bound on `robustBadTriples`**:
For any pairwise-disjoint `A, B, C : Finset (Fin n)` with `H = A ∪ B ∪ C` (`H.card = m`) where
every `(a, b, c) ∈ A × B × C` satisfies the `2 * τ`-margin inequalities,
`A.card * B.card * C.card ≤ (robustBadTriples s H hH τ).card`. -/
theorem card_robustBadTriples_ge_threeCone {n m : ℕ} (s : StepList n)
    (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hCA : Disjoint C A)
    (hH : (A ∪ B ∪ C).card = m) {τ : ℝ} (hτ : 0 < τ)
    (hD : ∀ a ∈ A, ∀ c ∈ C, 0 < det2 (s.steps a) (s.steps c))
    (h1_lo : ∀ b ∈ B, ∀ c ∈ C, 2 * τ * l1Norm (s.steps c) ≤ det2 (s.steps c) (s.steps b))
    (h1_hi : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      det2 (s.steps c) (s.steps b) + 2 * τ * l1Norm (s.steps c) ≤ det2 (s.steps a) (s.steps c))
    (h2_lo : ∀ a ∈ A, ∀ b ∈ B, 2 * τ * l1Norm (s.steps a) ≤ det2 (s.steps b) (s.steps a))
    (h2_hi : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      det2 (s.steps b) (s.steps a) + 2 * τ * l1Norm (s.steps a) ≤ det2 (s.steps a) (s.steps c)) :
    A.card * B.card * C.card ≤ (robustBadTriples s (A ∪ B ∪ C) hH τ).card := by
  classical
  by_cases hm0 : m = 0
  · have hA0 : A.card = 0 := by
      have : A.card ≤ (A ∪ B ∪ C).card :=
        Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
      omega
    rw [hA0]; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let H := A ∪ B ∪ C
  let iso := H.orderIsoOfFin hH
  have hmemA : ∀ a ∈ A, a ∈ H := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hmemB : ∀ b ∈ B, b ∈ H := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hb)
  have hmemC : ∀ c ∈ C, c ∈ H := fun c hc =>
    Finset.mem_union_right _ hc
  let idx : ∀ x : Fin n, x ∈ H → Fin m := fun x hx => iso.symm ⟨x, hx⟩
  have hidx_val : ∀ (x : Fin n) (hx : x ∈ H), (iso (idx x hx)).val = x := fun x hx => by
    dsimp only [idx]; rw [OrderIso.apply_symm_apply]
  let z : Fin m := ⟨0, hm_pos⟩
  let f : Fin n × Fin n × Fin n → Fin m × Fin m × Fin m := fun t =>
    if h : t.1 ∈ H ∧ t.2.1 ∈ H ∧ t.2.2 ∈ H then
      (idx t.1 h.1, idx t.2.1 h.2.1, idx t.2.2 h.2.2)
    else (z, z, z)
  have hcard_prod : (A ×ˢ (B ×ˢ C)).card = A.card * B.card * C.card := by
    rw [Finset.card_product, Finset.card_product, mul_assoc]
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t ht
    rcases Finset.mem_coe.mp ht with ht'
    rcases Finset.mem_product.mp ht' with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    have hmem : t.1 ∈ H ∧ t.2.1 ∈ H ∧ t.2.2 ∈ H := ⟨hmemA t.1 ha, hmemB t.2.1 hb, hmemC t.2.2 hc⟩
    have hf : f t = (idx t.1 hmem.1, idx t.2.1 hmem.2.1, idx t.2.2 hmem.2.2) := by
      dsimp only [f]; rw [dite_eq_left hmem]
    rw [Finset.mem_coe, hf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := hidx_val t.1 hmem.1
    have h2 := hidx_val t.2.1 hmem.2.1
    have h3 := hidx_val t.2.2 hmem.2.2
    have hdist : IsDistinctTriple (idx t.1 hmem.1, idx t.2.1 hmem.2.1, idx t.2.2 hmem.2.2) := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        have hv : t.1 = t.2.1 := h1.symm.trans ((congrArg (fun x => (iso x).val) heq).trans h2)
        exact Finset.disjoint_left.mp hAB ha (hv ▸ hb)
      · intro heq
        have hv : t.1 = t.2.2 := h1.symm.trans ((congrArg (fun x => (iso x).val) heq).trans h3)
        exact Finset.disjoint_left.mp hCA hc (hv.symm ▸ ha)
      · intro heq
        have hv : t.2.1 = t.2.2 := h2.symm.trans ((congrArg (fun x => (iso x).val) heq).trans h3)
        exact Finset.disjoint_left.mp hBC hb (hv ▸ hc)
    apply isRobustBadTriple_of_det2_margin s H hH hτ _ _ _ hdist
    · change 0 < det2 (s.steps (iso (idx t.1 hmem.1)).val) (s.steps (iso (idx t.2.2 hmem.2.2)).val)
      rw [h1, h3]; exact hD t.1 ha t.2.2 hc
    · change 2 * τ * l1Norm (s.steps (iso (idx t.2.2 hmem.2.2)).val) ≤
        det2 (s.steps (iso (idx t.2.2 hmem.2.2)).val) (s.steps (iso (idx t.2.1 hmem.2.1)).val)
      rw [h2, h3]; exact h1_lo t.2.1 hb t.2.2 hc
    · change
        det2 (s.steps (iso (idx t.2.2 hmem.2.2)).val) (s.steps (iso (idx t.2.1 hmem.2.1)).val) +
        2 * τ * l1Norm (s.steps (iso (idx t.2.2 hmem.2.2)).val) ≤
        det2 (s.steps (iso (idx t.1 hmem.1)).val) (s.steps (iso (idx t.2.2 hmem.2.2)).val)
      rw [h1, h2, h3]; exact h1_hi t.1 ha t.2.1 hb t.2.2 hc
    · change 2 * τ * l1Norm (s.steps (iso (idx t.1 hmem.1)).val) ≤
        det2 (s.steps (iso (idx t.2.1 hmem.2.1)).val) (s.steps (iso (idx t.1 hmem.1)).val)
      rw [h1, h2]; exact h2_lo t.1 ha t.2.1 hb
    · change det2 (s.steps (iso (idx t.2.1 hmem.2.1)).val) (s.steps (iso (idx t.1 hmem.1)).val) +
        2 * τ * l1Norm (s.steps (iso (idx t.1 hmem.1)).val) ≤
        det2 (s.steps (iso (idx t.1 hmem.1)).val) (s.steps (iso (idx t.2.2 hmem.2.2)).val)
      rw [h1, h2, h3]; exact h2_hi t.1 ha t.2.1 hb t.2.2 hc
  · intro t₁ ht₁ t₂ ht₂ hfeq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ht₁) with ⟨ha₁, hbc₁⟩
    rcases Finset.mem_product.mp hbc₁ with ⟨hb₁, hc₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ht₂) with ⟨ha₂, hbc₂⟩
    rcases Finset.mem_product.mp hbc₂ with ⟨hb₂, hc₂⟩
    have hm₁ : t₁.1 ∈ H ∧ t₁.2.1 ∈ H ∧ t₁.2.2 ∈ H :=
      ⟨hmemA t₁.1 ha₁, hmemB t₁.2.1 hb₁, hmemC t₁.2.2 hc₁⟩
    have hm₂ : t₂.1 ∈ H ∧ t₂.2.1 ∈ H ∧ t₂.2.2 ∈ H :=
      ⟨hmemA t₂.1 ha₂, hmemB t₂.2.1 hb₂, hmemC t₂.2.2 hc₂⟩
    dsimp only [f] at hfeq
    rw [dite_eq_left hm₁, dite_eq_left hm₂] at hfeq
    have h1 : idx t₁.1 hm₁.1 = idx t₂.1 hm₂.1 := congrArg Prod.fst hfeq
    have h2 : idx t₁.2.1 hm₁.2.1 = idx t₂.2.1 hm₂.2.1 := congrArg (fun x => x.2.1) hfeq
    have h3 : idx t₁.2.2 hm₁.2.2 = idx t₂.2.2 hm₂.2.2 := congrArg (fun x => x.2.2) hfeq
    have e1 : t₁.1 = t₂.1 :=
      (hidx_val t₁.1 hm₁.1).symm.trans
        ((congrArg (fun x => (iso x).val) h1).trans (hidx_val t₂.1 hm₂.1))
    have e2 : t₁.2.1 = t₂.2.1 :=
      (hidx_val t₁.2.1 hm₁.2.1).symm.trans
        ((congrArg (fun x => (iso x).val) h2).trans (hidx_val t₂.2.1 hm₂.2.1))
    have e3 : t₁.2.2 = t₂.2.2 :=
      (hidx_val t₁.2.2 hm₁.2.2).symm.trans
        ((congrArg (fun x => (iso x).val) h3).trans (hidx_val t₂.2.2 hm₂.2.2))
    exact Prod.ext e1 (Prod.ext e2 e3)

/-- **Three-Cone Heavy-Core + Dust `2 / (n - 1)` Closure Theorem**:
For any `s : StepList n` (`2 ≤ n`), pairwise-disjoint core cones `A, B, C ⊆ Fin n` with
`H = A ∪ B ∪ C` (`H.card = m ≥ 4`), and `τ > 0` satisfying the `2 * τ`-margin inequalities, if
`max (44 * log (n - 1)) (8 * log 2 * M_dust(H) / τ) ≤ |A| * |B| * |C| / ((m - 1)(m - 2))`,
then `s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeCone_heavyCore {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 4 ≤ m) (s : StepList n)
    (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hCA : Disjoint C A)
    (hH : (A ∪ B ∪ C).card = m) {τ : ℝ} (hτ : 0 < τ)
    (hD : ∀ a ∈ A, ∀ c ∈ C, 0 < det2 (s.steps a) (s.steps c))
    (h1_lo : ∀ b ∈ B, ∀ c ∈ C, 2 * τ * l1Norm (s.steps c) ≤ det2 (s.steps c) (s.steps b))
    (h1_hi : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      det2 (s.steps c) (s.steps b) + 2 * τ * l1Norm (s.steps c) ≤ det2 (s.steps a) (s.steps c))
    (h2_lo : ∀ a ∈ A, ∀ b ∈ B, 2 * τ * l1Norm (s.steps a) ≤ det2 (s.steps b) (s.steps a))
    (h2_hi : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      det2 (s.steps b) (s.steps a) + 2 * τ * l1Norm (s.steps a) ≤ det2 (s.steps a) (s.steps c))
    (hμ : 44 * Real.log ((n : ℝ) - 1) ≤
      ((A.card * B.card * C.card : ℕ) : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ))
    (hτ_cond : 8 * Real.log 2 * ((∑ j ∈ Finset.univ \ (A ∪ B ∪ C), l1Norm (s.steps j)) / τ) ≤
      ((A.card * B.card * C.card : ℕ) : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hge := card_robustBadTriples_ge_threeCone s A B C hAB hBC hCA hH hτ hD h1_lo h1_hi
    h2_lo h2_hi
  have hden_pos : (0 : ℝ) < (((m - 1) * (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < m - 1 by omega) (show 0 < m - 2 by omega)
  have hge_div : ((A.card * B.card * C.card : ℕ) : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) ≤
      ((robustBadTriples s (A ∪ B ∪ C) hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hge) hden_pos.le
  have h1 := treatProb_le_one_div_robustBadTriples hn hm s (A ∪ B ∪ C) hH hτ
    (hμ.trans hge_div) (hτ_cond.trans hge_div)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact h1.trans (div_le_div_of_nonneg_right (by norm_num) hn1_pos.le)

/-- **Normalized 3-Ray Heavy-Core + Dust `2 / (n - 1)` Closure Theorem**:
For any normalized 3-ray `s : StepList n` (`2 ≤ n`, `OnNormRay (τr i) (s.steps i)`) and core
subsets `A₀ ⊆ {τr = .A}`, `B₀ ⊆ {τr = .B}`, `C₀ ⊆ {τr = .C}` with total size `m ≥ 4` and `τ > 0`
satisfying `2 * τ ≤ c_r ≤ min(a_i, b_j) - 2 * τ` on `A₀ × B₀ × C₀`, if
`max (44 * log (n - 1)) (8 * log 2 * M_dust(H) / τ) ≤ |A₀| * |B₀| * |C₀| / ((m - 1)(m - 2))`,
then `s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeRay_heavyCore {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 4 ≤ m) (s : StepList n) (τr : Fin n → NormRay)
    (hray : ∀ i : Fin n, OnNormRay (τr i) (s.steps i))
    (A₀ B₀ C₀ : Finset (Fin n))
    (hA₀ : ∀ a ∈ A₀, τr a = .A) (hB₀ : ∀ b ∈ B₀, τr b = .B) (hC₀ : ∀ c ∈ C₀, τr c = .C)
    (hH : (A₀ ∪ C₀ ∪ B₀).card = m) {τ : ℝ} (hτ : 0 < τ)
    (hC_lo : ∀ c ∈ C₀, 2 * τ ≤ -(s.steps c).1)
    (hCA_hi : ∀ a ∈ A₀, ∀ c ∈ C₀, -(s.steps c).1 + 2 * τ ≤ (s.steps a).1)
    (hCB_hi : ∀ b ∈ B₀, ∀ c ∈ C₀, -(s.steps c).1 + 2 * τ ≤ (s.steps b).2)
    (hμ : 44 * Real.log ((n : ℝ) - 1) ≤
      ((A₀.card * C₀.card * B₀.card : ℕ) : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ))
    (hτ_cond : 8 * Real.log 2 * ((∑ j ∈ Finset.univ \ (A₀ ∪ C₀ ∪ B₀), l1Norm (s.steps j)) / τ) ≤
      ((A₀.card * C₀.card * B₀.card : ℕ) : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hAC : Disjoint A₀ C₀ := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    have h1 := hA₀ x hxA; have h2 := hC₀ x hxC; rw [h1] at h2; cases h2
  have hCB : Disjoint C₀ B₀ := by
    rw [Finset.disjoint_left]; intro x hxC hxB
    have h1 := hC₀ x hxC; have h2 := hB₀ x hxB; rw [h1] at h2; cases h2
  have hBA : Disjoint B₀ A₀ := by
    rw [Finset.disjoint_left]; intro x hxB hxA
    have h1 := hB₀ x hxB; have h2 := hA₀ x hxA; rw [h1] at h2; cases h2
  have hA_step : ∀ a ∈ A₀, 0 < (s.steps a).1 ∧ (s.steps a).2 = 0 := fun a ha => by
    have h := hray a; rw [hA₀ a ha] at h; simpa [OnNormRay] using h
  have hB_step : ∀ b ∈ B₀, (s.steps b).1 = 0 ∧ 0 < (s.steps b).2 := fun b hb => by
    have h := hray b; rw [hB₀ b hb] at h; simpa [OnNormRay] using h
  have hC_step : ∀ c ∈ C₀, (s.steps c).1 < 0 ∧ (s.steps c).2 = (s.steps c).1 := fun c hc => by
    have h := hray c; rw [hC₀ c hc] at h; simpa [OnNormRay] using h
  refine treatProb_le_two_div_of_threeCone_heavyCore hn hm s A₀ C₀ B₀ hAC hCB hBA hH hτ
    ?_ ?_ ?_ ?_ ?_ hμ hτ_cond
  · intro a ha b hb
    obtain ⟨ha1, ha2⟩ := hA_step a ha; obtain ⟨hb1, hb2⟩ := hB_step b hb
    simp only [det2, ha2, hb1, mul_zero, sub_zero]; exact mul_pos ha1 hb2
  · intro c hc b hb
    obtain ⟨hb1, hb2⟩ := hB_step b hb; obtain ⟨hc1, hce⟩ := hC_step c hc
    have hcl := hC_lo c hc
    unfold det2 l1Norm
    rw [hb1, abs_zero, zero_add, abs_of_pos hb2]
    nlinarith
  · intro a ha c hc b hb
    obtain ⟨ha1, ha2⟩ := hA_step a ha; obtain ⟨hb1, hb2⟩ := hB_step b hb
    obtain ⟨hc1, hce⟩ := hC_step c hc; have hhi := hCA_hi a ha c hc
    unfold det2 l1Norm
    rw [ha2, hb1, abs_zero, zero_add, abs_of_pos hb2]
    nlinarith
  · intro a ha c hc
    obtain ⟨ha1, ha2⟩ := hA_step a ha; obtain ⟨hc1, hce⟩ := hC_step c hc
    have hcl := hC_lo c hc
    unfold det2 l1Norm
    rw [ha2, abs_zero, add_zero, abs_of_pos ha1]
    nlinarith
  · intro a ha c hc b hb
    obtain ⟨ha1, ha2⟩ := hA_step a ha; obtain ⟨hb1, hb2⟩ := hB_step b hb
    obtain ⟨hc1, hce⟩ := hC_step c hc; have hhi := hCB_hi b hb c hc
    unfold det2 l1Norm
    rw [ha2, hb1, abs_zero, add_zero, abs_of_pos ha1]
    nlinarith

end ThreeConeHeavyCore

end Rwd
