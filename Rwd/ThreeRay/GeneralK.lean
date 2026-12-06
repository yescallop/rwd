/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.Unbalanced

/-!
# Exact `2 / (n - 1)` Bound for General-Depth Three-Ray Step Lists `(k, a, b)`

This module generalizes the turning-angle + Chebyshev–Raney decoupling proof of
`Rwd.ThreeRayUnbalanced` from depth `k = 3` to **arbitrary** depth `k ≥ 3`:
for every `k ≥ 3`, `nB ≥ 2`, and `nC ≥ k^2 * k! * 2^k * nB`, every zero-sum step list
`s : StepList (nB + nC + k)` supported on three rays `uA, uB, uC` (`det2 uB uC ≠ 0`) with
`k` positive steps on `uA`, `nB` on `uB`, and `nC` on `uC` satisfies the exact conjecture:
`s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Normalized General-Depth Three-Ray Step List and Generic Perturbation -/

/-- Normalized three-ray step list `(k, nB, nC)` in `(u, v)` coordinates:
- indices `0 .. nB - 1` (`B`): `(b j, b j)`
- indices `nB .. nB + nC - 1` (`C`): `(c r, -c r)`
- indices `nB + nC .. nB + nC + k - 1` (`A`): `(-2 * a l, 0)`. -/
def threeRayStepListK {k nB nC : ℕ}
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1) :
    StepList (nB + nC + k) where
  steps i :=
    if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
    else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)
  nonzero i := by
    split_ifs with h
    · simp only [bcSteps]
      split_ifs with h1
      · intro heq; have := congrArg Prod.fst heq; simp at this; linarith [hb ⟨i.val, h1⟩]
      · intro heq; have := congrArg Prod.fst heq; simp at this; linarith [hc ⟨i.val - nB, by omega⟩]
    · intro heq; have := congrArg Prod.fst heq; simp at this
      linarith [ha ⟨i.val - (nB + nC), by have := i.isLt; omega⟩]
  sum_eq_zero := by
    have hsplit : (Finset.univ : Finset (Fin (nB + nC + k))) =
        (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB) ∪
        ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
         (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hd1 : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB)
        ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
         (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC)
        (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have hsB : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC + k) => i.val < nB),
        (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
          else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
        ((1 : ℝ), (1 : ℝ)) := by
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC + k) => i.val < nB),
          (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
            else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
          ∑ j : Fin nB, (b j, b j) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have h1 := (Finset.mem_filter.mp hi).2
            have h2 : i.val < nB + nC := by omega
            simp [bcSteps, h1, h2])
      rw [hbij]; ext <;> simp [Prod.fst_sum, Prod.snd_sum, hb_sum]
    have hsC : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC),
        (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
          else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
        ((1 : ℝ), (-1 : ℝ)) := by
      have hbij : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC),
          (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
            else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
          ∑ r : Fin nC, (c r, -c r) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r _ => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            have hnot : ¬ i.val < nB := by omega
            simp [bcSteps, hnot, h2])
      rw [hbij]; ext <;> simp [Prod.fst_sum, Prod.snd_sum, hc_sum]
    have hsA : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC + k) => nB + nC ≤ i.val),
        (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
          else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
        ((-2 : ℝ), (0 : ℝ)) := by
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC + k) => nB + nC ≤ i.val),
          (if h : i.val < nB + nC then bcSteps b c ⟨i.val, h⟩
            else (-2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩, 0)) =
          ∑ l : Fin k, (-2 * a l, (0 : ℝ)) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - (nB + nC), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun l _ => ⟨⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have h2 := (Finset.mem_filter.mp hi).2
            have hnot : ¬ i.val < nB + nC := by omega
            simp [hnot])
      rw [hbij]; ext
      · simp [Prod.fst_sum, ← Finset.mul_sum, ha_sum]
      · simp [Prod.snd_sum]
    rw [hsB, hsC, hsA]; ext <;> norm_num

/-- Ray classification for `threeRayStepListK`: `0 = B`, `1 = C`, `2 = A`. -/
def threeRayTypeK (k nB nC : ℕ) (x : Fin (nB + nC + k)) : Fin 3 :=
  if x.val < nB then 0
  else if x.val < nB + nC then 1
  else 2

/-- Number of cyclic transitions from ray `r₁` to ray `r₂` in a general-depth three-ray walk. -/
def threeRayTransCountK (k nB nC : ℕ) [NeZero (nB + nC + k)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (r₁ r₂ : Fin 3) : ℕ :=
  (Finset.univ.filter fun t : Fin (nB + nC + k) =>
    threeRayTypeK k nB nC (π t) = r₁ ∧ threeRayTypeK k nB nC (π (t + 1)) = r₂).card

/-- Generic subset-sum condition for `(a, b, c)` on `(k, nB, nC)`:
no nontrivial `(B, C)` or `(A, C)` partial sum vanishes. -/
structure IsGenericThreeRayK {k nB nC : ℕ}
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ) : Prop where
  bc_ne : ∀ (S : Finset (Fin nB)) (T : Finset (Fin nC)),
    (S ≠ ∅ ∨ T ≠ ∅) → (S ≠ Finset.univ ∨ T ≠ Finset.univ) →
    ∑ j ∈ S, b j ≠ ∑ r ∈ T, c r
  ac_ne : ∀ (R : Finset (Fin k)) (T : Finset (Fin nC)),
    R.Nonempty → R ≠ Finset.univ → T.Nonempty → T ≠ Finset.univ →
    ∑ i ∈ R, a i ≠ ∑ r ∈ T, c r

/-- Perturb `b` (fixing `c`) within `δ` to avoid all `∑_S b = ∑_T c` hyperplanes:
any finite set of nonzero linear forms on `{x : Fin m → ℝ | ∑ x = 1}` has a point arbitrarily
close to any positive normalized vector. -/
private lemma exists_simplex_avoid_finset {m : ℕ} (_hm : 2 ≤ m)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1)
    {δ : ℝ} (hδ : 0 < δ) (F : Finset (Finset (Fin m) × ℝ))
    (hF : ∀ p ∈ F, p.1 ≠ ∅ ∧ p.1 ≠ Finset.univ) :
    ∃ x' : Fin m → ℝ, (∀ i, 0 < x' i) ∧ (∑ i, x' i = 1) ∧
      (∀ i, |x' i - x i| < δ) ∧ (∀ p ∈ F, ∑ i ∈ p.1, x' i ≠ p.2) := by
  classical
  -- Induct on `F`:
  induction F using Finset.induction_on generalizing x δ with
  | empty => exact ⟨x, hx, hx_sum, fun i => by simpa using hδ, fun _ hp => by simp at hp⟩
  | @insert p F hp_not ih =>
    -- First avoid `F` with margin `δ / 2`:
    obtain ⟨x₁, hx₁, hx₁_sum, hclose₁, havoid₁⟩ :=
      ih x hx hx_sum (by linarith : 0 < δ / 2) (fun q hq => hF q (Finset.mem_insert_of_mem hq))
    -- Find margin `ε > 0` keeping `x₁` positive, within `δ / 2` of `x₁`, and avoiding `F`:
    let epsF : Finset ℝ :=
      {δ / 2} ∪
      (Finset.univ.image fun i : Fin m => x₁ i) ∪
      (F.image fun q => |∑ i ∈ q.1, x₁ i - q.2| / 2)
    have heps_ne : epsF.Nonempty := ⟨δ / 2, by simp [epsF]⟩
    let ε := epsF.min' heps_ne
    have hε_pos : 0 < ε := by
      have hmem := epsF.min'_mem heps_ne
      simp only [epsF, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hmem
      rcases hmem with (heq | ⟨i, heq⟩) | ⟨q, hq, heq⟩
      · change ε = δ / 2 at heq; linarith
      · change x₁ i = ε at heq; rw [← heq]; exact hx₁ i
      · change |∑ i ∈ q.1, x₁ i - q.2| / 2 = ε at heq
        rw [← heq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (havoid₁ q hq))) two_pos
    have hε_le_d : ε ≤ δ / 2 := epsF.min'_le _ (by simp [epsF])
    have hε_le_x : ∀ i : Fin m, ε ≤ x₁ i := fun i =>
      epsF.min'_le _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hε_le_F : ∀ q ∈ F, ε ≤ |∑ i ∈ q.1, x₁ i - q.2| / 2 := fun q hq =>
      epsF.min'_le _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    -- Pick `i₁ ∈ p.1` and `i₂ ∉ p.1` (exist since `p.1 ≠ ∅` and `p.1 ≠ univ`):
    have ⟨hp_ne, hp_nu⟩ := hF p (Finset.mem_insert_self p F)
    obtain ⟨i₁, hi₁⟩ := Finset.ne_empty_iff_nonempty.mp hp_ne
    obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin m, i₂ ∉ p.1 := by
      by_contra hall; push Not at hall; apply hp_nu; ext i; simp [hall i]
    have hi12 : i₁ ≠ i₂ := fun h => hi₂ (h ▸ hi₁)
    -- If `∑_{p.1} x₁ ≠ p.2` already, take `t = 0`; else take `t = ε / 2`!
    let t : ℝ := if ∑ i ∈ p.1, x₁ i = p.2 then ε / 2 else 0
    have ht_nn : 0 ≤ t := by simp only [t]; split_ifs <;> linarith
    have ht_lt : t < ε := by simp only [t]; split_ifs <;> linarith
    let x' : Fin m → ℝ := fun i =>
      if i = i₁ then x₁ i + t else if i = i₂ then x₁ i - t else x₁ i
    refine ⟨x', ?_, ?_, ?_, ?_⟩
    · intro i; simp only [x']; split_ifs with h1 h2
      · linarith [hx₁ i]
      · linarith [hε_le_x i]
      · exact hx₁ i
    · have hdiff : ∑ i : Fin m, (x' i - x₁ i) = 0 := by
        have hsupp : ∀ i : Fin m, i ∉ ({i₁, i₂} : Finset (Fin m)) → x' i - x₁ i = 0 := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [x', hi.1, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin m)))
          (fun i _ hi => hsupp i hi), Finset.sum_pair hi12]
        simp [x', hi12.symm]
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    · intro i
      have hdx : |x' i - x₁ i| ≤ t := by
        simp only [x']; split_ifs <;> simp [abs_of_nonneg ht_nn, ht_nn]
      have htri : |x' i - x i| ≤ |x' i - x₁ i| + |x₁ i - x i| := by
        have : x' i - x i = (x' i - x₁ i) + (x₁ i - x i) := by ring
        rw [this]; exact abs_add_le _ _
      linarith [hclose₁ i]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqF
      · -- For `q = p`: `∑_{p.1} x' = ∑_{p.1} x₁ + t ≠ p.2`!
        have hsum_p : ∑ i ∈ q.1, (x' i - x₁ i) = t := by
          rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hi₁)]
          · simp [x']
          · intro i hi hne
            have hne1 : i ≠ i₁ := by simpa using hne
            have hne2 : i ≠ i₂ := fun h => hi₂ (h ▸ hi)
            simp [x', hne1, hne2]
        rw [Finset.sum_sub_distrib] at hsum_p
        simp only [t] at hsum_p
        split_ifs at hsum_p with heq
        · linarith
        · intro heq'; exact heq (by linarith)
      · -- For `q ∈ F`: `|∑_{q.1} (x' - x₁)| ≤ 2 * t < 2 * ε ≤ |∑_{q.1} x₁ - q.2|`!
        have hdiff_q : |∑ i ∈ q.1, x' i - ∑ i ∈ q.1, x₁ i| ≤ 2 * t := by
          rw [← Finset.sum_sub_distrib]
          have hsupp : ∀ i ∈ q.1, i ∉ ({i₁, i₂} : Finset (Fin m)) → x' i - x₁ i = 0 := by
            intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [x', hi.1, hi.2]
          rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := q.1) (s₂ := {i₁, i₂}))
            (fun i hi hni => hsupp i hi (fun h => hni (Finset.mem_inter.mpr ⟨hi, h⟩)))]
          have hle_sum : |∑ i ∈ q.1 ∩ {i₁, i₂}, (x' i - x₁ i)| ≤
              ∑ i ∈ q.1 ∩ {i₁, i₂}, |x' i - x₁ i| := Finset.abs_sum_le_sum_abs _ _
          have hle_t : ∑ i ∈ q.1 ∩ {i₁, i₂}, |x' i - x₁ i| ≤ ∑ _i ∈ q.1 ∩ {i₁, i₂}, t :=
            Finset.sum_le_sum fun i _ => by
              simp only [x']; split_ifs <;> simp [abs_of_nonneg ht_nn, ht_nn]
          have hcard : (q.1 ∩ {i₁, i₂}).card ≤ 2 :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_pair hi12])
          have hcast : ((q.1 ∩ {i₁, i₂}).card : ℝ) ≤ 2 := by exact_mod_cast hcard
          rw [Finset.sum_const, nsmul_eq_mul] at hle_t
          nlinarith
        intro heq
        have hge := hε_le_F q hqF
        rw [heq] at hdiff_q
        rw [abs_sub_comm] at hdiff_q
        linarith

/-- Fixed-ray generic perturbation for general depth `k ≥ 2`, `nB ≥ 2`, `nC ≥ 2`. -/
theorem exists_generic_threeRayK_close {k nB nC : ℕ} (hk : 2 ≤ k) (hB : 2 ≤ nB)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a' : Fin k → ℝ) (b' : Fin nB → ℝ),
      (∀ i, 0 < a' i) ∧ (∀ j, 0 < b' j) ∧
      (∑ i, a' i = 1) ∧ (∑ j, b' j = 1) ∧
      (∀ i, |a' i - a i| < δ) ∧ (∀ j, |b' j - b j| < δ) ∧
      IsGenericThreeRayK a' b' c := by
  classical
  -- Keep `c` fixed! Perturb `b` to avoid `{∑_T c}` and perturb `a` to avoid `{∑_T c}`!
  let nontrivB := (Finset.univ : Finset (Finset (Fin nB))).filter fun S => S ≠ ∅ ∧ S ≠ Finset.univ
  let valsC : Finset ℝ := (Finset.univ : Finset (Finset (Fin nC))).image fun T => ∑ r ∈ T, c r
  let FB := nontrivB ×ˢ valsC
  obtain ⟨b', hb', hb'_sum, hcb, havoidB⟩ := exists_simplex_avoid_finset hB b hb hb_sum hδ FB
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
  let nontrivA := (Finset.univ : Finset (Finset (Fin k))).filter fun R => R ≠ ∅ ∧ R ≠ Finset.univ
  let FA := nontrivA ×ˢ valsC
  obtain ⟨a', ha', ha'_sum, hca, havoidA⟩ := exists_simplex_avoid_finset hk a ha ha_sum hδ FA
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
  refine ⟨a', b', ha', hb', ha'_sum, hb'_sum, hca, hcb, ?_, ?_⟩
  · intro S T hne hnu
    by_cases hS0 : S = ∅
    · have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp (hne.resolve_left (not_not.mpr hS0))
      rw [hS0, Finset.sum_empty]
      exact ne_of_lt (Finset.sum_pos (fun r _ => hc r) hTne)
    · by_cases hSu : S = Finset.univ
      · have hTnu : T ≠ Finset.univ := hnu.resolve_left (not_not.mpr hSu)
        rw [hSu, hb'_sum]
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin nC, r₀ ∉ T := by
          by_contra hall; push Not at hall; apply hTnu; ext r; simp [hall r]
        have hlt : ∑ r ∈ T, c r < ∑ r : Fin nC, c r :=
          Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ r₀) hr₀
            (hc r₀) (fun r _ _ => le_of_lt (hc r))
        exact ne_of_gt (by linarith)
      · exact havoidB (S, ∑ r ∈ T, c r) (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0, hSu⟩,
           Finset.mem_image_of_mem _ (Finset.mem_univ T)⟩)
  · intro R T hRne hRnu _ _
    exact havoidA (R, ∑ r ∈ T, c r) (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_empty_iff_nonempty.mpr hRne, hRnu⟩,
       Finset.mem_image_of_mem _ (Finset.mem_univ T)⟩)


/-! ### Section 2: Turning-Angle Identity and Extreme Vertices for General `k` (Lemmas 2–3) -/

/-- **General-`k` Turning-Angle Identity**:
every CW simple permutation `π` for `threeRayStepListK` satisfies `n_AB - n_BA = 1`. -/
lemma transCountK_AB_sub_BA_eq_one {k nB nC : ℕ} (hn : 3 ≤ nB + nC + k) [NeZero (nB + nC + k)]
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hcw : IsCwSimple hn (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    (threeRayTransCountK k nB nC π 2 0 : ℤ) - (threeRayTransCountK k nB nC π 0 2 : ℤ) = 1 := by
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  rw [SimplePoly.turningSum_ofStepList hn s π hsimp] at hturn
  have hflow : ∀ r : Fin 3,
      ∑ r' : Fin 3, threeRayTransCountK k nB nC π r r' =
      ∑ r' : Fin 3, threeRayTransCountK k nB nC π r' r := by
    intro r
    have h1 : ∑ r' : Fin 3, threeRayTransCountK k nB nC π r r' =
        (Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π t) = r).card := by
      unfold threeRayTransCountK
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.2.symm.trans (Finset.mem_filter.mp ht2).2.2)
    have h2 : ∑ r' : Fin 3, threeRayTransCountK k nB nC π r' r =
        (Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π (t + 1)) = r).card := by
      unfold threeRayTransCountK
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.1.symm.trans (Finset.mem_filter.mp ht2).2.1)
    rw [h1, h2]
    refine Finset.card_bij (fun t _ => t - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
    · intro t ht; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sub_add_cancel]; exact (Finset.mem_filter.mp ht).2
    · intro t ht
      exact ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
        add_sub_cancel_right t 1⟩
  have hflow0 := hflow 0
  have hflow2 := hflow 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hflow0 hflow2
  have hstep_angle : ∀ t : Fin (nB + nC + k),
      turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
        match threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1)) with
        | 0, 1 => -(Real.pi / 2)
        | 1, 0 => Real.pi / 2
        | 1, 2 => -(3 * Real.pi / 4)
        | 2, 1 => 3 * Real.pi / 4
        | 2, 0 => -(3 * Real.pi / 4)
        | 0, 2 => 3 * Real.pi / 4
        | _, _ => 0 := by
    intro t
    have hdir : ∀ x : Fin (nB + nC + k),
        ∃ cpos : ℝ, 0 < cpos ∧ s.steps x =
          match threeRayTypeK k nB nC x with
          | 0 => cpos • ((1, 1) : Plane)
          | 1 => cpos • ((1, -1) : Plane)
          | 2 => cpos • ((-2, 0) : Plane) := by
      intro x
      by_cases h1 : x.val < nB
      · have h2 : x.val < nB + nC := by omega
        refine ⟨b ⟨x.val, h1⟩, hb _, ?_⟩
        simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
          Prod.smul_mk, smul_eq_mul, mul_one]
      · by_cases h2 : x.val < nB + nC
        · refine ⟨c ⟨x.val - nB, by omega⟩, hc _, ?_⟩
          simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_one, mul_neg]
        · refine ⟨a ⟨x.val - (nB + nC), by have := x.isLt; omega⟩, ha _, ?_⟩
          simp only [s, threeRayStepListK, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_zero]
          ext
          · simp; ring
          · simp
    obtain ⟨c₁, hc₁, hs₁⟩ := hdir (π t)
    obtain ⟨c₂, hc₂, hs₂⟩ := hdir (π (t + 1))
    rw [hs₁, hs₂]
    have hself : ∀ u : Plane, u ≠ 0 → turnAngle u u = 0 := fun u hu => by
      simpa using turnAngle_eq_zero_of_pos_smul hu zero_lt_one
    rcases threeRayTypeK k nB nC (π t) with ⟨r₁, hr₁⟩
    rcases threeRayTypeK k nB nC (π (t + 1)) with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      (simp only [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂,
        turnAngle_BA, turnAngle_AC, turnAngle_CB, turnAngle_AB, turnAngle_CA, turnAngle_BC];
       try rfl)
    · exact hself (1, 1) (fun h => by norm_num [Prod.ext_iff] at h)
    · exact hself (1, -1) (fun h => by norm_num [Prod.ext_iff] at h)
    · exact hself (-2, 0) (fun h => by norm_num [Prod.ext_iff] at h)
  have hsum_val : ∑ t : Fin (nB + nC + k), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
      (-(Real.pi / 2)) * (threeRayTransCountK k nB nC π 0 1 : ℝ) +
      (Real.pi / 2) * (threeRayTransCountK k nB nC π 1 0 : ℝ) +
      (-(3 * Real.pi / 4)) * (threeRayTransCountK k nB nC π 1 2 : ℝ) +
      (3 * Real.pi / 4) * (threeRayTransCountK k nB nC π 2 1 : ℝ) +
      (-(3 * Real.pi / 4)) * (threeRayTransCountK k nB nC π 2 0 : ℝ) +
      (3 * Real.pi / 4) * (threeRayTransCountK k nB nC π 0 2 : ℝ) := by
    let w : Fin 3 × Fin 3 → ℝ := fun p =>
      match p.1, p.2 with
      | 0, 1 => -(Real.pi / 2)
      | 1, 0 => Real.pi / 2
      | 1, 2 => -(3 * Real.pi / 4)
      | 2, 1 => 3 * Real.pi / 4
      | 2, 0 => -(3 * Real.pi / 4)
      | 0, 2 => 3 * Real.pi / 4
      | _, _ => 0
    have hgroup : ∑ t : Fin (nB + nC + k), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
        ∑ p : Fin 3 × Fin 3, w p * (threeRayTransCountK k nB nC π p.1 p.2 : ℝ) := by
      have h1 : ∑ t : Fin (nB + nC + k), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
          ∑ t : Fin (nB + nC + k),
            w (threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1))) :=
        Finset.sum_congr rfl fun t _ => hstep_angle t
      rw [h1]
      trans ∑ p : Fin 3 × Fin 3,
          ∑ _t ∈ Finset.univ.filter (fun t : Fin (nB + nC + k) =>
            threeRayTypeK k nB nC (π t) = p.1 ∧ threeRayTypeK k nB nC (π (t + 1)) = p.2), w p
      · symm
        calc ∑ p : Fin 3 × Fin 3, ∑ _t ∈ Finset.univ.filter (fun t =>
                threeRayTypeK k nB nC (π t) = p.1 ∧
                threeRayTypeK k nB nC (π (t + 1)) = p.2), w p
            = ∑ p : Fin 3 × Fin 3, ∑ t ∈ Finset.univ.filter (fun t =>
                (threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1))) = p),
                w (threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1))) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              have hfeq : (Finset.univ.filter fun t : Fin (nB + nC + k) =>
                  threeRayTypeK k nB nC (π t) = p.1 ∧ threeRayTypeK k nB nC (π (t + 1)) = p.2) =
                (Finset.univ.filter fun t : Fin (nB + nC + k) =>
                  (threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1))) = p) := by
                ext t; simp [Prod.ext_iff]
              rw [hfeq]
              exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = ∑ t : Fin (nB + nC + k),
                w (threeRayTypeK k nB nC (π t), threeRayTypeK k nB nC (π (t + 1))) :=
              Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [hgroup, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, w]
    ring
  rw [hsum_val] at hturn
  have hf0R : (threeRayTransCountK k nB nC π 0 1 : ℝ) + (threeRayTransCountK k nB nC π 0 2 : ℝ) =
      (threeRayTransCountK k nB nC π 1 0 : ℝ) + (threeRayTransCountK k nB nC π 2 0 : ℝ) := by
    have : threeRayTransCountK k nB nC π 0 1 + threeRayTransCountK k nB nC π 0 2 =
        threeRayTransCountK k nB nC π 1 0 + threeRayTransCountK k nB nC π 2 0 := by omega
    exact_mod_cast this
  have hf2R : (threeRayTransCountK k nB nC π 2 0 : ℝ) + (threeRayTransCountK k nB nC π 2 1 : ℝ) =
      (threeRayTransCountK k nB nC π 0 2 : ℝ) + (threeRayTransCountK k nB nC π 1 2 : ℝ) := by
    have : threeRayTransCountK k nB nC π 2 0 + threeRayTransCountK k nB nC π 2 1 =
        threeRayTransCountK k nB nC π 0 2 + threeRayTransCountK k nB nC π 1 2 := by omega
    exact_mod_cast this
  have hreal : ((threeRayTransCountK k nB nC π 2 0 : ℝ) -
      (threeRayTransCountK k nB nC π 0 2 : ℝ)) * (-(2 * Real.pi)) = -(2 * Real.pi) := by
    linear_combination hturn + (Real.pi / 2) * hf0R - (3 * Real.pi / 4) * hf2R
  have hreal1 : (threeRayTransCountK k nB nC π 2 0 : ℝ) -
      (threeRayTransCountK k nB nC π 0 2 : ℝ) = 1 :=
    mul_right_cancel₀ (show -(2 * Real.pi) ≠ 0 by linarith [Real.pi_pos])
      (by simpa [one_mul] using hreal)
  exact_mod_cast hreal1

/-- **General-`k` Extreme-Vertex Condition `c₁`**:
every CW simple permutation `π` for `threeRayStepListK` has a min-`v` vertex `i_min` whose
incoming step is `C` (`1`) and whose outgoing step is `A` (`2`). -/
lemma cw_threeRayK_c1 {k nB nC : ℕ} (hn : 3 ≤ nB + nC + k) [NeZero (nB + nC + k)]
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hcw : IsCwSimple hn (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∃ i_min : Fin (nB + nC + k),
      (∀ j : Fin (nB + nC + k),
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i_min.val).2 ≤
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).2) ∧
      threeRayTypeK k nB nC (π (i_min - 1)) = 1 ∧
      threeRayTypeK k nB nC (π i_min) = 2 := by
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  let P := SimplePoly.ofStepList hn s π hsimp
  let τ : Fin (nB + nC + k) → ThreeRayType := fun i =>
    match threeRayTypeK k nB nC (π i) with
    | 0 => .B
    | 1 => .C
    | 2 => .A
  have hedge : ∀ j : Fin (nB + nC + k), P.edge j = s.steps (π j) := by
    intro j
    have h1val : (1 : Fin (nB + nC + k)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [P, SimplePoly.edge, SimplePoly.ofStepList]
    by_cases hlt : j.val + 1 < nB + nC + k
    · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
    · have hlast : j.val + 1 = nB + nC + k := by have := j.isLt; omega
      have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π j; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  have hτ : ∀ i : Fin (nB + nC + k), OnThreeRay (τ i) (P.edge i) := by
    intro i; rw [hedge i]
    by_cases h1 : (π i).val < nB
    · have h2 : (π i).val < nB + nC := by omega
      simp only [τ, s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
        OnThreeRay]
      exact ⟨hb _, trivial⟩
    · by_cases h2 : (π i).val < nB + nC
      · simp only [τ, s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
          OnThreeRay]
        exact ⟨hc _, trivial⟩
      · simp only [τ, s, threeRayStepListK, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte,
          OnThreeRay]
        exact ⟨by linarith [ha ⟨(π i).val - (nB + nC), by have := (π i).isLt; omega⟩], trivial⟩
  obtain ⟨i_min, hmin_v, _, hin_C, hcase⟩ := threeRay_min_vertex_dichotomy P τ hτ
  have hout_A : τ i_min = .A := by
    rcases hcase with ⟨hA, _⟩ | ⟨_, hpos⟩
    · exact hA
    · exfalso; have : -(2 * Real.pi) = 2 * Real.pi := hturn.symm.trans hpos; linarith [Real.pi_pos]
  refine ⟨i_min, fun j => hmin_v j, ?_, ?_⟩
  · rcases h : threeRayTypeK k nB nC (π (i_min - 1)) with ⟨r, hr⟩
    interval_cases r <;> simp [τ, h] at hin_C ⊢
  · rcases h : threeRayTypeK k nB nC (π i_min) with ⟨r, hr⟩
    interval_cases r <;> simp [τ, h] at hout_A ⊢

/-- **General-`k` Extreme-Vertex Condition `c₅`**:
every CW simple permutation `π` for `threeRayStepListK` has a min-`(u - v)` vertex `i₅` whose
incoming step is `A` (`2`) and whose outgoing step is `B` (`0`). -/
lemma cw_threeRayK_c5 {k nB nC : ℕ} (hn : 3 ≤ nB + nC + k) [NeZero (nB + nC + k)]
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hcw : IsCwSimple hn (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∃ i₅ : Fin (nB + nC + k),
      (∀ j : Fin (nB + nC + k),
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i₅.val).1 -
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i₅.val).2 ≤
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).1 -
        ((threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).2) ∧
      threeRayTypeK k nB nC (π (i₅ - 1)) = 2 ∧
      threeRayTypeK k nB nC (π i₅) = 0 := by
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  let P := SimplePoly.ofStepList hn s π hsimp
  let Q := P.mapLinear rot45Scale
  obtain ⟨i₅, hi₅⟩ := Q.exists_lexMin
  have hmin_uv : ∀ j : Fin (nB + nC + k),
      (P.v i₅).1 - (P.v i₅).2 ≤ (P.v j).1 - (P.v j).2 := fun j => by
    rcases hi₅ j with h | ⟨heq, _⟩
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at h; linarith
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at heq; linarith
  have hmin_upv : ∀ j : Fin (nB + nC + k),
      (P.v j).1 - (P.v j).2 = (P.v i₅).1 - (P.v i₅).2 →
      (P.v i₅).1 + (P.v i₅).2 ≤ (P.v j).1 + (P.v j).2 := fun j heq => by
    rcases hi₅ j with h | ⟨_, hle⟩
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at h; linarith
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at hle; exact hle
  have hedge : ∀ j : Fin (nB + nC + k), P.edge j = s.steps (π j) := by
    intro j
    have h1val : (1 : Fin (nB + nC + k)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [P, SimplePoly.edge, SimplePoly.ofStepList]
    by_cases hlt : j.val + 1 < nB + nC + k
    · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
    · have hlast : j.val + 1 = nB + nC + k := by have := j.isLt; omega
      have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π j; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  have hedge_sign : ∀ j : Fin (nB + nC + k),
      (threeRayTypeK k nB nC (π j) = 0 → 0 < (P.edge j).1 ∧ (P.edge j).2 = (P.edge j).1) ∧
      (threeRayTypeK k nB nC (π j) = 1 → 0 < (P.edge j).1 ∧ (P.edge j).2 = -(P.edge j).1) ∧
      (threeRayTypeK k nB nC (π j) = 2 → (P.edge j).1 < 0 ∧ (P.edge j).2 = 0) := by
    intro j; rw [hedge j]
    by_cases h1 : (π j).val < nB
    · have h2 : (π j).val < nB + nC := by omega
      simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact ⟨fun _ => ⟨hb _, trivial⟩, (fun h => by cases h), (fun h => by cases h)⟩
    · by_cases h2 : (π j).val < nB + nC
      · simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), fun _ => ⟨hc _, trivial⟩, (fun h => by cases h)⟩
      · simp only [s, threeRayStepListK, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), (fun h => by cases h),
          fun _ => ⟨by linarith [ha ⟨(π j).val - (nB + nC), by have := (π j).isLt; omega⟩],
            trivial⟩⟩
  have hin_A : threeRayTypeK k nB nC (π (i₅ - 1)) = 2 := by
    have hprev_uv := hmin_uv (i₅ - 1)
    have hsub : P.edge (i₅ - 1) = P.v i₅ - P.v (i₅ - 1) := by
      simp only [SimplePoly.edge, sub_add_cancel]
    rcases h : threeRayTypeK k nB nC (π (i₅ - 1)) with ⟨r, hr⟩
    interval_cases r
    · exfalso
      have ⟨hpos, heq⟩ := (hedge_sign (i₅ - 1)).1 h
      rw [hsub] at hpos heq
      have huv_eq : (P.v (i₅ - 1)).1 - (P.v (i₅ - 1)).2 = (P.v i₅).1 - (P.v i₅).2 := by
        simp only [Prod.fst_sub, Prod.snd_sub] at heq; linarith
      have hupv := hmin_upv (i₅ - 1) huv_eq
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos heq; linarith
    · exfalso
      have ⟨hpos, heq⟩ := (hedge_sign (i₅ - 1)).2.1 h
      rw [hsub] at hpos heq
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos heq; linarith
    · rfl
  have hout_B : threeRayTypeK k nB nC (π i₅) = 0 := by
    have hnext_uv := hmin_uv (i₅ + 1)
    rcases h : threeRayTypeK k nB nC (π i₅) with ⟨r, hr⟩
    interval_cases r
    · rfl
    · exfalso
      have ⟨hA1, hA2⟩ := (hedge_sign (i₅ - 1)).2.2 hin_A
      have ⟨hC1, hC2⟩ := (hedge_sign i₅).2.1 h
      have hdet_pos : 0 < det2 (Q.edge (i₅ - 1)) (Q.edge i₅) := by
        have hQe : ∀ j, Q.edge j = rot45Scale (P.edge j) := fun j => by
          simp [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
        rw [hQe, hQe, det2_rot45Scale]
        simp only [det2, hA2, hC2]; nlinarith
      have hQpos : Q.turningSum = 2 * Real.pi := Q.turningSum_eq_two_pi_of_lexMin_pos hi₅ hdet_pos
      have hQeq : Q.turningSum = P.turningSum := turningSum_mapRot45Scale P
      have : -(2 * Real.pi) = 2 * Real.pi := hturn.symm.trans (hQeq.symm.trans hQpos)
      linarith [Real.pi_pos]
    · exfalso
      have ⟨hA1, hA2⟩ := (hedge_sign i₅).2.2 h
      simp only [SimplePoly.edge, Prod.fst_sub, Prod.snd_sub] at hA1 hA2; linarith
  exact ⟨i₅, fun j => hmin_uv j, hin_A, hout_B⟩


/-! ### Section 3: General-`k` Chebyshev–Raney Product Bound and `|E₁|` Bound -/

/-- Weight vector `zACK` on `Fin (k + nC)`: `-a` on the lower block, `+c` on the upper block. -/
def zACK {k nC : ℕ} (a : Fin k → ℝ) (c : Fin nC → ℝ) : Fin (k + nC) → ℝ :=
  fun i => if h : i.val < k then -a ⟨i.val, h⟩ else c ⟨i.val - k, by omega⟩

/-- **General-`k` Chebyshev–Raney Product Bound**:
for any generic positive normalized `(a, b, c)` (`1 ≤ k, 1 ≤ nB, 1 ≤ nC`),
`nC! · ∑_{σC} |PosBC(σC)| · |PosACK(σC)| ≤ (nC + k - 1)! · (nB + nC - 1)!`. -/
theorem sum_posBC_mul_posACK_le {k nB nC : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (_hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    letI := Classical.decPred fun σ : Equiv.Perm (Fin (nB + nC)) =>
      ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j
    letI := Classical.decPred fun σ : Equiv.Perm (Fin (k + nC)) =>
      ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j
    nC.factorial * ∑ σC : Equiv.Perm (Fin nC),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
        upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + nC)) =>
        upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j).card ≤
      (nC + k - 1).factorial * (nB + nC - 1).factorial := by
  classical
  let evalX (x : Fin (nC + 1) → ℝ) (q : ℕ) : ℝ := x ⟨min q nC, by omega⟩
  have hevalX_eq : ∀ (σC : Equiv.Perm (Fin nC)) (q : ℕ), q ≤ nC →
      evalX (permPrefixVec c σC) q =
        ∑ r ∈ Finset.univ.filter fun r : Fin nC => r.val < q, c (σC r) := by
    intro σC q hq; simp only [evalX, Nat.min_eq_left hq, permPrefixVec]
  have hevalX_mono : ∀ {x y : Fin (nC + 1) → ℝ}, (∀ i, x i ≤ y i) →
      ∀ q, evalX x q ≤ evalX y q := fun hxy q => hxy _
  let idxBC := (Finset.powersetCard nC (Finset.univ : Finset (Fin (nB + nC)))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin nB)))
  let idxAC := (Finset.powersetCard nC (Finset.univ : Finset (Fin (k + nC)))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin k)))
  let fBC (x : Fin (nC + 1) → ℝ) : ℝ :=
    ((idxBC.filter fun p =>
      ∀ j : ℕ, 0 < j → j < nB + nC →
        evalX x (p.1.filter fun i : Fin (nB + nC) => i.val < j).card <
        ∑ l ∈ Finset.univ.filter fun l : Fin nB =>
            l.val < (p.1ᶜ.filter fun i : Fin (nB + nC) => i.val < j).card, b (p.2 l)).card : ℝ)
  let fAC (x : Fin (nC + 1) → ℝ) : ℝ :=
    ((idxAC.filter fun p =>
      ∀ j : ℕ, 0 < j → j < k + nC →
        ∑ l ∈ Finset.univ.filter fun l : Fin k =>
            l.val < (p.1ᶜ.filter fun i : Fin (k + nC) => i.val < j).card, a (p.2 l) <
        evalX x (p.1.filter fun i : Fin (k + nC) => i.val < j).card).card : ℝ)
  have hfBC_eq : ∀ σC : Equiv.Perm (Fin nC),
      fBC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
          upperSubPerm σ = σC ∧
          ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card : ℝ) := by
    intro σC; simp only [fBC]; congr 1
    refine Finset.card_bij
      (fun p hp => mergePerm p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2 p.2 σC) ?_ ?_ ?_
    · intro p hp
      have hcard : p.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mergePerm_upperSubPerm p.1 hcard p.2 σC, ?_⟩
      intro j hj0 hjn
      have hps := prefixSum_mergePerm p.1 hcard p.2 σC b (fun r => -c r) j
      have hz : (fun i : Fin (nB + nC) =>
          if h : i.val < nB then b ⟨i.val, h⟩ else -c ⟨i.val - nB, by omega⟩) = zBC b c := rfl
      rw [hz] at hps
      have hqle : (p.1.filter fun i : Fin (nB + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hcard)
      have hlt := hcond j hj0 hjn
      rw [hevalX_eq σC _ hqle] at hlt
      rw [hps, Finset.sum_neg_distrib]; linarith
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
      have hS : p₁.1 = p₂.1 := by
        ext i
        have hi := congrArg (fun τ : Equiv.Perm (Fin (nB + nC)) => nB ≤ (τ i).val) heq
        have hiff : ∀ (S : Finset (Fin (nB + nC))) (hS : S.card = nC) (σB : Equiv.Perm (Fin nB)),
            (nB ≤ (mergePerm S hS σB σC i).val) ↔ i ∈ S := fun S hS σB => by
          simp only [mergePerm, Equiv.ofBijective_apply]
          split_ifs with hmem
          · simp [hmem]
          · simp only [hmem, iff_false, not_le]; exact (σB _).isLt
        rw [← hiff p₁.1 h1 p₁.2, ← hiff p₂.1 h2 p₂.2, hi]
      have hσ : p₁.2 = p₂.2 := by
        have := congrArg lowerSubPerm heq
        rwa [mergePerm_lowerSubPerm, mergePerm_lowerSubPerm] at this
      exact Prod.ext hS hσ
    · intro σ hσ
      have ⟨hup, hpos⟩ := (Finset.mem_filter.mp hσ).2
      let S : Finset (Fin (nB + nC)) := Finset.univ.filter fun i => nB ≤ (σ i).val
      have hS : S.card = nC := by
        have hbij : S.card = (Finset.univ : Finset (Fin nC)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val - nB, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hval : (σ i₁).val = (σ i₂).val := by
              have := congrArg Fin.val heq; dsimp at this; omega
            exact σ.injective (Fin.ext hval)
          · intro r _
            let j : Fin (nB + nC) := ⟨nB + r.val, by omega⟩
            refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [j]
            · ext; simp [j]
        simpa using hbij
      have hmerge : mergePerm S hS (lowerSubPerm σ) σC = σ := by
        rw [← hup]; exact mergePerm_eq_self σ
      refine ⟨(S, lowerSubPerm σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩, ?_⟩, hmerge⟩
      intro j hj0 hjn
      have hqle : (S.filter fun i : Fin (nB + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hS)
      rw [hevalX_eq σC _ hqle]
      have hps := prefixSum_mergePerm S hS (lowerSubPerm σ) σC b (fun r => -c r) j
      have hz : (fun i : Fin (nB + nC) =>
          if h : i.val < nB then b ⟨i.val, h⟩ else -c ⟨i.val - nB, by omega⟩) = zBC b c := rfl
      dsimp only at hps; rw [hz, hmerge, Finset.sum_neg_distrib] at hps
      linarith [hpos j hj0 hjn]
  have hfAC_eq : ∀ σC : Equiv.Perm (Fin nC),
      fAC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (k + nC)) =>
          upperSubPerm σ = σC ∧
          ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j).card : ℝ) := by
    intro σC; simp only [fAC]; congr 1
    refine Finset.card_bij
      (fun p hp => mergePerm p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2 p.2 σC) ?_ ?_ ?_
    · intro p hp
      have hcard : p.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mergePerm_upperSubPerm p.1 hcard p.2 σC, ?_⟩
      intro j hj0 hjn
      have hps := prefixSum_mergePerm p.1 hcard p.2 σC (fun l => -a l) c j
      have hz : (fun i : Fin (k + nC) =>
          if h : i.val < k then -a ⟨i.val, h⟩ else c ⟨i.val - k, by omega⟩) = zACK a c := rfl
      rw [hz] at hps
      have hqle : (p.1.filter fun i : Fin (k + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hcard)
      have hlt := hcond j hj0 hjn
      rw [hevalX_eq σC _ hqle] at hlt
      rw [hps, Finset.sum_neg_distrib]; linarith
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
      have hS : p₁.1 = p₂.1 := by
        ext i
        have hi := congrArg (fun τ : Equiv.Perm (Fin (k + nC)) => k ≤ (τ i).val) heq
        have hiff : ∀ (S : Finset (Fin (k + nC))) (hS : S.card = nC) (σA : Equiv.Perm (Fin k)),
            (k ≤ (mergePerm S hS σA σC i).val) ↔ i ∈ S := fun S hS σA => by
          simp only [mergePerm, Equiv.ofBijective_apply]
          split_ifs with hmem
          · simp [hmem]
          · simp only [hmem, iff_false, not_le]; exact (σA _).isLt
        rw [← hiff p₁.1 h1 p₁.2, ← hiff p₂.1 h2 p₂.2, hi]
      have hσ : p₁.2 = p₂.2 := by
        have := congrArg lowerSubPerm heq
        rwa [mergePerm_lowerSubPerm, mergePerm_lowerSubPerm] at this
      exact Prod.ext hS hσ
    · intro σ hσ
      have ⟨hup, hpos⟩ := (Finset.mem_filter.mp hσ).2
      let S : Finset (Fin (k + nC)) := Finset.univ.filter fun i => k ≤ (σ i).val
      have hS : S.card = nC := by
        have hbij : S.card = (Finset.univ : Finset (Fin nC)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val - k, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hval : (σ i₁).val = (σ i₂).val := by
              have := congrArg Fin.val heq; dsimp at this; omega
            exact σ.injective (Fin.ext hval)
          · intro r _
            let j : Fin (k + nC) := ⟨k + r.val, by omega⟩
            refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [j]
            · ext; simp [j]
        simpa using hbij
      have hmerge : mergePerm S hS (lowerSubPerm σ) σC = σ := by
        rw [← hup]; exact mergePerm_eq_self σ
      refine ⟨(S, lowerSubPerm σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩, ?_⟩, hmerge⟩
      intro j hj0 hjn
      have hqle : (S.filter fun i : Fin (k + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hS)
      rw [hevalX_eq σC _ hqle]
      have hps := prefixSum_mergePerm S hS (lowerSubPerm σ) σC (fun l => -a l) c j
      have hz : (fun i : Fin (k + nC) =>
          if h : i.val < k then -a ⟨i.val, h⟩ else c ⟨i.val - k, by omega⟩) = zACK a c := rfl
      dsimp only at hps; rw [hz, hmerge, Finset.sum_neg_distrib] at hps
      linarith [hpos j hj0 hjn]
  have hfAC_mono : ∀ x y : Fin (nC + 1) → ℝ, (∀ i, x i ≤ y i) → fAC x ≤ fAC y := by
    intro x y hxy; simp only [fAC]; exact_mod_cast Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun j hj0 hjn => lt_of_lt_of_le (hp.2 j hj0 hjn) (hevalX_mono hxy _)⟩
  have hfBC_anti : ∀ x y : Fin (nC + 1) → ℝ, (∀ i, x i ≤ y i) → -fBC x ≤ -fBC y := by
    intro x y hxy; rw [neg_le_neg_iff]; simp only [fBC]
    exact_mod_cast Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun j hj0 hjn => lt_of_le_of_lt (hevalX_mono hxy _) (hp.2 j hj0 hjn)⟩
  have hcheb := chebyshev_perm_prefixSum nC c fAC (fun x => -fBC x) hfAC_mono hfBC_anti
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hcheb
  have hsum_BC : ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) =
      ((nB + nC - 1).factorial : ℝ) := by
    have h1 : ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
          ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card : ℝ) := by
      simp_rw [hfBC_eq]; norm_cast
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨upperSubPerm σ, rfl, h⟩⟩
      · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [h1]; congr 1
    refine card_posRoot_eq_factorial (by omega) (zBC b c) ?_ ?_
    · have hsplit : (Finset.univ : Finset (Fin (nB + nC))) =
          (Finset.univ.filter fun i : Fin (nB + nC) => i.val < nB) ∪
          (Finset.univ.filter fun i : Fin (nB + nC) => ¬ i.val < nB) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (nB + nC) => i.val < nB)
          (Finset.univ.filter fun i : Fin (nB + nC) => ¬ i.val < nB) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) => i.val < nB), zBC b c i =
          ∑ j : Fin nB, b j := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) => ¬ i.val < nB), zBC b c i =
          -(∑ r : Fin nC, c r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r _ => ⟨⟨nB + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      rw [hs1, hs2, hb_sum, hc_sum, add_neg_cancel]
    · intro S hSne hSuniv
      let SB : Finset (Fin nB) := Finset.univ.filter fun j => ⟨j.val, by omega⟩ ∈ S
      let SC : Finset (Fin nC) := Finset.univ.filter fun r => ⟨nB + r.val, by omega⟩ ∈ S
      have hsumS : ∑ i ∈ S, zBC b c i = (∑ j ∈ SB, b j) - (∑ r ∈ SC, c r) := by
        have hsplit : S = (S.filter fun i => i.val < nB) ∪ (S.filter fun i => ¬ i.val < nB) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (S.filter fun i => i.val < nB) (S.filter fun i => ¬ i.val < nB) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩)
            (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
        · refine Finset.sum_bij (fun i hi =>
              ⟨i.val - nB, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert h1 using 1; ext; dsimp; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun r hr => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hr).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      rw [hsumS, sub_ne_zero]
      have hne_empty : SB ≠ ∅ ∨ SC ≠ ∅ := by
        obtain ⟨i, hi⟩ := hSne
        by_cases hlt : i.val < nB
        · left; exact Finset.ne_empty_iff_nonempty.mpr
            ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        · right; exact Finset.ne_empty_iff_nonempty.mpr
            ⟨⟨i.val - nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              convert hi using 1; ext; dsimp; omega⟩⟩
      have hne_univ : SB ≠ Finset.univ ∨ SC ≠ Finset.univ := by
        by_contra hall; push Not at hall
        apply hSuniv; ext i; simp only [Finset.mem_univ, iff_true]
        by_cases hlt : i.val < nB
        · have : ⟨i.val, hlt⟩ ∈ SB := by rw [hall.1]; exact Finset.mem_univ _
          exact (Finset.mem_filter.mp this).2
        · have : ⟨i.val - nB, by omega⟩ ∈ SC := by rw [hall.2]; exact Finset.mem_univ _
          have hm := (Finset.mem_filter.mp this).2
          convert hm using 1; ext; dsimp; omega
      exact hgen.bc_ne SB SC hne_empty hne_univ
  have hsum_AC : ∑ σC : Equiv.Perm (Fin nC), fAC (permPrefixVec c σC) =
      ((nC + k - 1).factorial : ℝ) := by
    have h1 : ∑ σC : Equiv.Perm (Fin nC), fAC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (k + nC)) =>
          ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j).card : ℝ) := by
      simp_rw [hfAC_eq]; norm_cast
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨upperSubPerm σ, rfl, h⟩⟩
      · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [h1]; congr 1
    have hfac : k + nC - 1 = nC + k - 1 := by omega
    rw [← hfac]
    refine card_posRoot_eq_factorial (by omega) (zACK a c) ?_ ?_
    · have hsplit : (Finset.univ : Finset (Fin (k + nC))) =
          (Finset.univ.filter fun i : Fin (k + nC) => i.val < k) ∪
          (Finset.univ.filter fun i : Fin (k + nC) => ¬ i.val < k) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (k + nC) => i.val < k)
          (Finset.univ.filter fun i : Fin (k + nC) => ¬ i.val < k) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + nC) => i.val < k), zACK a c i =
          -(∑ l : Fin k, a l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l _ => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
          (fun i hi => by simp [zACK, (Finset.mem_filter.mp hi).2])
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + nC) => ¬ i.val < k), zACK a c i =
          ∑ r : Fin nC, c r := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - k, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r _ => ⟨⟨k + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by simp [zACK, (Finset.mem_filter.mp hi).2])
      rw [hs1, hs2, ha_sum, hc_sum, neg_add_cancel]
    · intro S hSne hSuniv
      let SA : Finset (Fin k) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
      let SC : Finset (Fin nC) := Finset.univ.filter fun r => ⟨k + r.val, by omega⟩ ∈ S
      have hsumS : ∑ i ∈ S, zACK a c i = (∑ r ∈ SC, c r) - (∑ l ∈ SA, a l) := by
        have hsplit : S = (S.filter fun i => i.val < k) ∪ (S.filter fun i => ¬ i.val < k) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (S.filter fun i => i.val < k) (S.filter fun i => ¬ i.val < k) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [hsplit, Finset.sum_union hdisj, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_bij (fun i hi =>
              ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert h1 using 1; ext; dsimp; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun r hr => ⟨⟨k + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hr).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by simp [zACK, (Finset.mem_filter.mp hi).2])
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
            (fun i hi => by simp [zACK, (Finset.mem_filter.mp hi).2])
      rw [hsumS, sub_ne_zero]
      by_cases hSA0 : SA = ∅
      · have hSCne : SC.Nonempty := by
          obtain ⟨i, hi⟩ := hSne
          by_cases hlt : i.val < k
          · exfalso; have : ⟨i.val, hlt⟩ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hSA0] at this; exact absurd this (by simp)
          · exact ⟨⟨i.val - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              convert hi using 1; ext; dsimp; omega⟩⟩
        rw [hSA0, Finset.sum_empty]
        exact ne_of_gt (Finset.sum_pos (fun r _ => hc r) hSCne)
      · by_cases hSC0 : SC = ∅
        · rw [hSC0, Finset.sum_empty]
          exact ne_of_lt (Finset.sum_pos (fun l _ => ha l) (Finset.ne_empty_iff_nonempty.mp hSA0))
        · by_cases hSAu : SA = Finset.univ
          · have hSCne_u : SC ≠ Finset.univ := by
              intro hSCu; apply hSuniv; ext i; simp only [Finset.mem_univ, iff_true]
              by_cases hlt : i.val < k
              · have : ⟨i.val, hlt⟩ ∈ SA := by rw [hSAu]; exact Finset.mem_univ _
                exact (Finset.mem_filter.mp this).2
              · have : ⟨i.val - k, by omega⟩ ∈ SC := by rw [hSCu]; exact Finset.mem_univ _
                have hm := (Finset.mem_filter.mp this).2
                convert hm using 1; ext; dsimp; omega
            rw [hSAu, ha_sum]
            have hlt1 : ∑ r ∈ SC, c r < ∑ r : Fin nC, c r := by
              obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin nC, r₀ ∉ SC := by
                by_contra hall; push Not at hall; apply hSCne_u; ext r; simp [hall r]
              exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ r₀) hr₀
                (hc r₀) (fun r _ _ => le_of_lt (hc r))
            exact ne_of_lt (by linarith)
          · by_cases hSCu : SC = Finset.univ
            · rw [hSCu, hc_sum]
              have hlt1 : ∑ l ∈ SA, a l < ∑ l : Fin k, a l := by
                obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin k, l₀ ∉ SA := by
                  by_contra hall; push Not at hall; apply hSAu; ext l; simp [hall l]
                exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ l₀) hl₀
                  (ha l₀) (fun l _ _ => le_of_lt (ha l))
              exact ne_of_gt (by linarith)
            · exact (hgen.ac_ne SA SC (Finset.ne_empty_iff_nonempty.mp hSA0) hSAu
                (Finset.ne_empty_iff_nonempty.mp hSC0) hSCu).symm
  rw [hsum_AC, hsum_BC] at hcheb
  have hcomm : ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) * fAC (permPrefixVec c σC) =
      ∑ σC : Equiv.Perm (Fin nC), fAC (permPrefixVec c σC) * fBC (permPrefixVec c σC) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hnat_cast : ((nC.factorial * ∑ σC : Equiv.Perm (Fin nC),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
        upperSubPerm σ = σC ∧
        ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + nC)) =>
        upperSubPerm σ = σC ∧
        ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j).card : ℕ) : ℝ) ≤
      (((nC + k - 1).factorial * (nB + nC - 1).factorial : ℕ) : ℝ) := by
    push_cast
    simp only [← hfBC_eq, ← hfAC_eq]
    rw [hcomm]; exact hcheb
  exact_mod_cast hnat_cast

/-! ### Section 4: General-`k` `E₁` Decoupling and Bound -/

/-- Induced `(B ∪ C)` sub-permutation of `π : Equiv.Perm (Fin (nB + nC + k))`. -/
noncomputable def subPermBCK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Equiv.Perm (Fin (nB + nC)) :=
  lowerSubPerm (p := nB + nC) (q := k) π

/-- Relabeling on `Fin (nB + (k + nC))` that fixes `B` (`0..nB-1`), maps `C` (`nB..nB+nC-1`)
to `nB+k..nB+k+nC-1`, and `A` (`nB+nC..nB+nC+k-1`) to `nB..nB+k-1`. -/
def relabelACK (k nB nC : ℕ) : Equiv.Perm (Fin (nB + (k + nC))) where
  toFun x :=
    if _h1 : x.val < nB then x
    else if _h2 : x.val < nB + nC then ⟨x.val + k, by omega⟩
    else ⟨x.val - nC, by have := x.isLt; omega⟩
  invFun x :=
    if _h1 : x.val < nB then x
    else if _h2 : x.val < nB + k then ⟨x.val + nC, by omega⟩
    else ⟨x.val - k, by have := x.isLt; omega⟩
  left_inv x := by
    have hx := x.isLt; ext; dsimp only
    by_cases h1 : x.val < nB
    · simp [h1]
    · by_cases h2 : x.val < nB + nC
      · have h3 : ¬ (x.val + k < nB) := by omega
        have h4 : ¬ (x.val + k < nB + k) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - nC < nB) := by omega
        have h4 : x.val - nC < nB + k := by omega
        simp [h1, h2, h3, h4]; omega
  right_inv x := by
    have hx := x.isLt; ext; dsimp only
    by_cases h1 : x.val < nB
    · simp [h1]
    · by_cases h2 : x.val < nB + k
      · have h3 : ¬ (x.val + nC < nB) := by omega
        have h4 : ¬ (x.val + nC < nB + nC) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - k < nB) := by omega
        have h4 : x.val - k < nB + nC := by omega
        simp [h1, h2, h3, h4]; omega

/-- Induced `(A ∪ C)` sub-permutation of `π : Equiv.Perm (Fin (nB + nC + k))`, with `A` as the
lower block `{0, ..., k-1}` and `C` as the upper block `{k, ..., k + nC - 1}`. -/
noncomputable def subPermACK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Equiv.Perm (Fin (k + nC)) :=
  let e : Fin (nB + nC + k) ≃ Fin (nB + (k + nC)) := (finCongr (by omega))
  upperSubPerm (p := nB) (q := k + nC) (relabelACK k nB nC * e.permCongr π)

/-- `subPermBCK π` and `subPermACK π` induce the exact same `C`-permutation `upperSubPerm`. -/
lemma upperSubPerm_subPermACK_eq_subPermBCK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    upperSubPerm (subPermACK π) = upperSubPerm (subPermBCK π) := by
  classical
  let SC : Finset (Fin (nB + nC + k)) :=
    Finset.univ.filter fun t => nB ≤ (π t).val ∧ (π t).val < nB + nC
  have hSC : SC.card = nC := by
    have hbij : SC.card = (Finset.univ : Finset (Fin nC)).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).val - nB, by
        have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
        have hv : (π t₁).val = (π t₂).val := by have := congrArg Fin.val heq; dsimp at this; omega
        exact π.injective (Fin.ext hv)
      · intro r _
        let j : Fin (nB + nC + k) := ⟨nB + r.val, by omega⟩
        refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [j]
        · ext; simp [j]
    simpa using hbij
  have hBC : ∀ r : Fin nC,
      (upperSubPerm (subPermBCK π) r).val = (π (SC.orderEmbOfFin hSC r)).val - nB := by
    intro r
    let TBC : Finset (Fin (nB + nC + k)) := Finset.univ.filter fun t => (π t).val < nB + nC
    have hTBC : TBC.card = nB + nC := by
      have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
        refine Finset.card_bij (fun t ht => ⟨(π t).val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ _ t₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    let eBC := TBC.orderEmbOfFin hTBC
    let S₁ : Finset (Fin (nB + nC)) :=
      Finset.univ.filter fun i => nB ≤ (subPermBCK π i).val
    have hS₁ : S₁.card = nC := by
      have hbij : S₁.card = SC.card := by
        refine Finset.card_bij (fun i _ => eBC i) ?_ ?_ ?_
        · intro i hi
          have hmem : eBC i ∈ TBC := TBC.orderEmbOfFin_mem hTBC i
          have hlt : (π (eBC i)).val < nB + nC := (Finset.mem_filter.mp hmem).2
          have hge : nB ≤ (subPermBCK π i).val := (Finset.mem_filter.mp hi).2
          have hval : (subPermBCK π i).val = (π (eBC i)).val := by
            simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval ▸ hge, hlt⟩
        · intro _ _ _ _ h; exact eBC.injective h
        · intro t ht
          have htT : t ∈ TBC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
          obtain ⟨i, hi⟩ : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
          have hval : (subPermBCK π i).val = (π (eBC i)).val := by
            simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          rw [hval, hi]; exact (Finset.mem_filter.mp ht).2.1
      omega
    have hcomp : ∀ r' : Fin nC, eBC (S₁.orderEmbOfFin hS₁ r') = SC.orderEmbOfFin hSC r' := by
      let emb' : Fin nC ↪o Fin (nB + nC + k) := (S₁.orderEmbOfFin hS₁).trans eBC
      have hrange : Set.range emb' = (SC : Set (Fin (nB + nC + k))) := by
        ext t; simp only [Set.mem_range, Finset.mem_coe, emb', RelEmbedding.trans_apply]
        constructor
        · rintro ⟨r', rfl⟩
          have h1 : S₁.orderEmbOfFin hS₁ r' ∈ S₁ := S₁.orderEmbOfFin_mem hS₁ r'
          have h2 : eBC (S₁.orderEmbOfFin hS₁ r') ∈ TBC := TBC.orderEmbOfFin_mem hTBC _
          have hval : (subPermBCK π (S₁.orderEmbOfFin hS₁ r')).val =
              (π (eBC (S₁.orderEmbOfFin hS₁ r'))).val := by
            simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC) (i : Fin (nB + nC)),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hval ▸ (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · intro ht
          have htT : t ∈ TBC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
          obtain ⟨i, hi⟩ : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
          have hiS : i ∈ S₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : (subPermBCK π i).val = (π (eBC i)).val := by
              simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
                  (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TBC rfl _ hTBC]
            rw [hval, hi]; exact (Finset.mem_filter.mp ht).2.1
          obtain ⟨r', hr'⟩ : i ∈ Set.range (S₁.orderEmbOfFin hS₁) := by
            rw [Finset.range_orderEmbOfFin]; exact hiS
          exact ⟨r', by simp [hr', hi]⟩
      have heq_emb : emb' = SC.orderEmbOfFin hSC :=
        OrderEmbedding.eq_of_range_eq (hrange.trans (Finset.range_orderEmbOfFin SC hSC).symm)
      intro r'; exact congrArg (fun f => f r') heq_emb
    simp only [upperSubPerm, Equiv.ofBijective_apply]
    have hemb1 : ∀ (A B : Finset (Fin (nB + nC))) (hAB : A = B)
        (hA : A.card = nC) (hB : B.card = nC),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _; rfl
    rw [hemb1 _ S₁ rfl _ hS₁]
    have hval : (subPermBCK π (S₁.orderEmbOfFin hS₁ r)).val =
        (π (eBC (S₁.orderEmbOfFin hS₁ r))).val := by
      simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
      have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
          (hA : A.card = nB + nC) (hB : B.card = nB + nC) (i : Fin (nB + nC)),
          A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
      rw [hemb _ TBC rfl _ hTBC]
    rw [hval, hcomp r]
  have hAC : ∀ r : Fin nC,
      (upperSubPerm (subPermACK π) r).val = (π (SC.orderEmbOfFin hSC r)).val - nB := by
    intro r
    let e : Fin (nB + nC + k) ≃ Fin (nB + (k + nC)) := (finCongr (by omega))
    let τ : Equiv.Perm (Fin (nB + (k + nC))) := relabelACK k nB nC * e.permCongr π
    have hτ_val : ∀ t : Fin (nB + nC + k),
        (τ (e t)).val =
          if (π t).val < nB then (π t).val
          else if (π t).val < nB + nC then (π t).val + k
          else (π t).val - nC := by
      intro t
      simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelACK, e, finCongr_apply]
      by_cases h1 : (π t).val < nB
      · simp [h1]
      · by_cases h2 : (π t).val < nB + nC <;> simp [h1, h2]
    let TAC : Finset (Fin (nB + (k + nC))) := Finset.univ.filter fun t => nB ≤ (τ t).val
    have hTAC : TAC.card = k + nC := by
      have hbij : TAC.card = (Finset.univ : Finset (Fin (k + nC))).card := by
        refine Finset.card_bij (fun t ht => ⟨(τ t).val - nB, by
          have := (Finset.mem_filter.mp ht).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ h => by
            have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
          (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    let eAC := TAC.orderEmbOfFin hTAC
    let S₂ : Finset (Fin (k + nC)) :=
      Finset.univ.filter fun i => k ≤ (subPermACK π i).val
    have hS₂ : S₂.card = nC := by
      have hbij : S₂.card = SC.card := by
        refine Finset.card_bij (fun i _ => e.symm (eAC i)) ?_ ?_ ?_
        · intro i hi
          have hmem : eAC i ∈ TAC := TAC.orderEmbOfFin_mem hTAC i
          have hge_nB : nB ≤ (τ (eAC i)).val := (Finset.mem_filter.mp hmem).2
          have hge_k : k ≤ (subPermACK π i).val := (Finset.mem_filter.mp hi).2
          have hval : (subPermACK π i).val = (τ (eAC i)).val - nB := by
            simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
                (hA : A.card = k + nC) (hB : B.card = k + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TAC rfl _ hTAC]
          have ht := hτ_val (e.symm (eAC i))
          rw [Equiv.apply_symm_apply] at ht
          rw [hval] at hge_k
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at ht; omega
          · by_contra hge; push Not at hge
            have hnot1 : ¬ (π (e.symm (eAC i))).val < nB := by omega
            have hnot2 : ¬ (π (e.symm (eAC i))).val < nB + nC := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at ht
            have := (π (e.symm (eAC i))).isLt; omega
        · intro _ _ _ _ h; exact eAC.injective (e.symm.injective h)
        · intro t ht
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
          have htv := hτ_val t
          have hnot1 : ¬ (π t).val < nB := by omega
          simp only [hnot1, h2, ↓reduceIte] at htv
          have het : e t ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact het
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hval : (subPermACK π i).val = (τ (eAC i)).val - nB := by
              simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
                  (hA : A.card = k + nC) (hB : B.card = k + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TAC rfl _ hTAC]
            rw [hval, hi, htv]; omega
          · rw [hi, Equiv.symm_apply_apply]
      omega
    have hcomp : ∀ r' : Fin nC,
        e.symm (eAC (S₂.orderEmbOfFin hS₂ r')) = SC.orderEmbOfFin hSC r' := by
      let eSymmOrd : Fin (nB + (k + nC)) ↪o Fin (nB + nC + k) :=
        ⟨e.symm.toEmbedding, by intro a b; simp [e]⟩
      let emb' : Fin nC ↪o Fin (nB + nC + k) := ((S₂.orderEmbOfFin hS₂).trans eAC).trans eSymmOrd
      have hrange : Set.range emb' = (SC : Set (Fin (nB + nC + k))) := by
        ext t; simp only [Set.mem_range, Finset.mem_coe, emb', RelEmbedding.trans_apply,
          eSymmOrd, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨r', rfl⟩
          have h1 : S₂.orderEmbOfFin hS₂ r' ∈ S₂ := S₂.orderEmbOfFin_mem hS₂ r'
          have h2 : eAC (S₂.orderEmbOfFin hS₂ r') ∈ TAC := TAC.orderEmbOfFin_mem hTAC _
          have hval : (subPermACK π (S₂.orderEmbOfFin hS₂ r')).val =
              (τ (eAC (S₂.orderEmbOfFin hS₂ r'))).val - nB := by
            simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
                (hA : A.card = k + nC) (hB : B.card = k + nC) (i : Fin (k + nC)),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
            rw [hemb _ TAC rfl _ hTAC]
          have hgek : k ≤ (τ (eAC (S₂.orderEmbOfFin hS₂ r'))).val - nB :=
            hval ▸ (Finset.mem_filter.mp h1).2
          have hge_nB : nB ≤ (τ (eAC (S₂.orderEmbOfFin hS₂ r'))).val := (Finset.mem_filter.mp h2).2
          have ht := hτ_val (e.symm (eAC (S₂.orderEmbOfFin hS₂ r')))
          rw [Equiv.apply_symm_apply] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at ht; omega
          · by_contra hge; push Not at hge
            have hnot1 : ¬ (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ r')))).val < nB := by omega
            have hnot2 : ¬ (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ r')))).val < nB + nC := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at ht
            have := (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ r')))).isLt; omega
        · intro ht
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
          have htv := hτ_val t
          have hnot1 : ¬ (π t).val < nB := by omega
          simp only [hnot1, h2, ↓reduceIte] at htv
          have het : e t ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact het
          have hiS : i ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : (subPermACK π i).val = (τ (eAC i)).val - nB := by
              simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
                  (hA : A.card = k + nC) (hB : B.card = k + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TAC rfl _ hTAC]
            rw [hval, hi, htv]; omega
          obtain ⟨r', hr'⟩ : i ∈ Set.range (S₂.orderEmbOfFin hS₂) := by
            rw [Finset.range_orderEmbOfFin]; exact hiS
          exact ⟨r', by simp [hr', hi]⟩
      have heq_emb : emb' = SC.orderEmbOfFin hSC :=
        OrderEmbedding.eq_of_range_eq (hrange.trans (Finset.range_orderEmbOfFin SC hSC).symm)
      intro r'; exact congrArg (fun f => f r') heq_emb
    simp only [upperSubPerm, Equiv.ofBijective_apply]
    have hemb2 : ∀ (A B : Finset (Fin (k + nC))) (hAB : A = B)
        (hA : A.card = nC) (hB : B.card = nC),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _; rfl
    rw [hemb2 _ S₂ rfl _ hS₂]
    have hval : (subPermACK π (S₂.orderEmbOfFin hS₂ r)).val =
        (τ (eAC (S₂.orderEmbOfFin hS₂ r))).val - nB := by
      simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
      have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
          (hA : A.card = k + nC) (hB : B.card = k + nC) (i : Fin (k + nC)),
          A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
      rw [hemb _ TAC rfl _ hTAC]
    rw [hval]
    have ht := hτ_val (SC.orderEmbOfFin hSC r)
    have hmem : SC.orderEmbOfFin hSC r ∈ SC := SC.orderEmbOfFin_mem hSC r
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
    have hnot1 : ¬ (π (SC.orderEmbOfFin hSC r)).val < nB := by omega
    simp only [hnot1, h2, ↓reduceIte] at ht
    have heq_pos : eAC (S₂.orderEmbOfFin hS₂ r) = e (SC.orderEmbOfFin hSC r) := by
      rw [← hcomp r, Equiv.apply_symm_apply]
    rw [heq_pos, ht]; omega
  ext r; rw [hAC r, hBC r]

/-- The `E₁` subset of CW simple permutations for general `k`: `n_AB = 1`. -/
def IsE1K {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) (π : Equiv.Perm (Fin (nB + nC + k))) : Prop :=
  IsCwSimple (by omega) s π ∧ threeRayTransCountK k nB nC π 2 0 = 1

/-- The rooted `E₁` subset for general `k`: `π ∈ E₁` whose unique `A → B` transition occurs
across `(-1, 0)`. -/
def IsE1KRooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) (π : Equiv.Perm (Fin (nB + nC + k))) : Prop :=
  IsE1K hk s π ∧
  threeRayTypeK k nB nC (π (-1)) = 2 ∧
  threeRayTypeK k nB nC (π 0) = 0

/-- Cyclic shift preserves `threeRayTransCountK`. -/
lemma threeRayTransCountK_comp_addRight {k nB nC : ℕ} [NeZero (nB + nC + k)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (r : Fin (nB + nC + k)) (r₁ r₂ : Fin 3) :
    threeRayTransCountK k nB nC (π * Equiv.addRight r) r₁ r₂ =
      threeRayTransCountK k nB nC π r₁ r₂ := by
  unfold threeRayTransCountK
  refine Finset.card_bij (fun t _ => t + r) ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight] at h1 h2
    rw [add_right_comm t 1 r] at h2
    exact ⟨h1, h2⟩
  · intro _ _ _ _ h; exact add_right_cancel h
  · intro t ht
    refine ⟨t - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel t r⟩
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]
    rw [add_right_comm (t - r) 1 r, sub_add_cancel]
    exact ⟨h1, h2⟩

/-- `|E₁| = (nB + nC + k) · |E₁Rooted|` via cyclic shifting to the unique `A → B` transition. -/
lemma card_E1K_eq_n_mul_rooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) :
    letI := Classical.decPred (IsE1K (k := k) (nB := nB) (nC := nC) hk s)
    letI := Classical.decPred (IsE1KRooted (k := k) (nB := nB) (nC := nC) hk s)
    (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card =
      (nB + nC + k) *
        (Finset.univ.filter (IsE1KRooted (k := k) (nB := nB) (nC := nC) hk s)).card := by
  classical
  have hprod : ((Finset.univ : Finset (Fin (nB + nC + k))) ×ˢ
      (Finset.univ.filter (IsE1KRooted (k := k) (nB := nB) (nC := nC) hk s))).card =
      (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card := by
    refine Finset.card_bij (fun p _ => p.2 * Equiv.addRight p.1) ?_ ?_ ?_
    · intro p hp
      have hroot := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (isCwSimple_comp_addRight (by omega) s p.2 p.1).mpr hroot.1.1
      · rw [threeRayTransCountK_comp_addRight]; exact hroot.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
      let π := p₁.2 * Equiv.addRight p₁.1
      have hcard1 : (Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0).card = 1 :=
        (threeRayTransCountK_comp_addRight p₁.2 p₁.1 2 0).trans h1.1.2
      have hmem1 : (-1 : Fin (nB + nC + k)) - p₁.1 ∈ Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]; exact h1.2.1
        · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight]
          have : (-1 : Fin (nB + nC + k)) - p₁.1 + 1 + p₁.1 = 0 := by abel
          rw [this]; exact h1.2.2
      have hmem2 : (-1 : Fin (nB + nC + k)) - p₂.1 ∈ Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [π, heq, Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]
          exact h2.2.1
        · simp only [π, heq, Equiv.Perm.mul_apply, Equiv.coe_addRight]
          have : (-1 : Fin (nB + nC + k)) - p₂.1 + 1 + p₂.1 = 0 := by abel
          rw [this]; exact h2.2.2
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard1
      have ht1 : (-1 : Fin (nB + nC + k)) - p₁.1 = t₀ := Finset.mem_singleton.mp (ht₀ ▸ hmem1)
      have ht2 : (-1 : Fin (nB + nC + k)) - p₂.1 = t₀ := Finset.mem_singleton.mp (ht₀ ▸ hmem2)
      have hp12 : p₁.1 = p₂.1 := sub_right_inj.mp (ht1.trans ht2.symm)
      have hπ12 : p₁.2 = p₂.2 := by rw [hp12] at heq; exact mul_right_cancel heq
      exact Prod.ext hp12 hπ12
    · intro π hπ
      have hE1 := (Finset.mem_filter.mp hπ).2
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hE1.2
      have ht₀_mem : t₀ ∈ Finset.univ.filter fun t : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0 := by
        rw [ht₀]; exact Finset.mem_singleton_self t₀
      have ⟨htA, htB⟩ := (Finset.mem_filter.mp ht₀_mem).2
      let r : Fin (nB + nC + k) := -(t₀ + 1)
      let π₀ : Equiv.Perm (Fin (nB + nC + k)) := π * Equiv.addRight (t₀ + 1)
      refine ⟨(r, π₀), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
      · exact (isCwSimple_comp_addRight (by omega) s π (t₀ + 1)).mpr hE1.1
      · rw [threeRayTransCountK_comp_addRight]; exact hE1.2
      · simp only [π₀, Equiv.Perm.mul_apply, Equiv.coe_addRight]
        have : (-1 : Fin (nB + nC + k)) + (t₀ + 1) = t₀ := by abel
        rw [this]; exact htA
      · simp only [π₀, Equiv.Perm.mul_apply, Equiv.coe_addRight, zero_add]; exact htB
      · ext i; simp only [π₀, r, Equiv.Perm.mul_apply, Equiv.coe_addRight]; congr 1; abel_nf
  rw [← hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- For every `π ∈ E₁KRooted`, both `v(j) ≥ 0` and `(u - v)(j) ≥ 0` at all waypoints. -/
lemma waypoint_nonneg_of_isE1KRooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hroot : IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    ∀ j : Fin (nB + nC + k),
      0 ≤ (s.waypoint π j.val).2 ∧
      0 ≤ (s.waypoint π j.val).1 - (s.waypoint π j.val).2 := by
  classical
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have huniq_AB : ∀ i : Fin (nB + nC + k),
      threeRayTypeK k nB nC (π (i - 1)) = 2 → threeRayTypeK k nB nC (π i) = 0 → i = 0 := by
    intro i hA hB
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hroot.1.2
    have h1 : (-1 : Fin (nB + nC + k)) ∈ Finset.univ.filter fun t : Fin (nB + nC + k) =>
        threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2.1, ?_⟩
      rw [neg_add_cancel]; exact hroot.2.2
    have h2 : i - 1 ∈ Finset.univ.filter fun t : Fin (nB + nC + k) =>
        threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, ?_⟩
      rw [sub_add_cancel]; exact hB
    have heq : i - 1 = (-1 : Fin (nB + nC + k)) :=
      (Finset.mem_singleton.mp (ht₀ ▸ h2)).trans (Finset.mem_singleton.mp (ht₀ ▸ h1)).symm
    calc i = (i - 1) + 1 := (sub_add_cancel i 1).symm
      _ = (-1 : Fin (nB + nC + k)) + 1 := by rw [heq]
      _ = 0 := neg_add_cancel 1
  obtain ⟨i₅, hmin_uv, h5A, h5B⟩ :=
    cw_threeRayK_c5 (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
  have hi5_zero : i₅ = 0 := huniq_AB i₅ h5A h5B
  have huv_nonneg : ∀ j : Fin (nB + nC + k),
      0 ≤ (s.waypoint π j.val).1 - (s.waypoint π j.val).2 := by
    intro j; have := hmin_uv j; rw [hi5_zero] at this
    simpa [s, StepList.waypoint_zero] using this
  obtain ⟨i_min, hmin_v, _, hminA⟩ :=
    cw_threeRayK_c1 (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
  let D : Finset (Fin (nB + nC + k)) := Finset.univ.filter fun d =>
    0 < d.val ∧ threeRayTypeK k nB nC (π (i_min + d)) ≠ 2
  have hD_ne : D.Nonempty := by
    refine ⟨-i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hne0 : i_min ≠ 0 := by
        intro h0; rw [h0] at hminA; have := hminA.symm.trans hroot.2.2; cases this
      have hne0' : -i_min ≠ 0 := neg_ne_zero.mpr hne0
      exact Nat.pos_of_ne_zero fun h => hne0' (Fin.ext h)
    · rw [add_neg_cancel, hroot.2.2]; decide
  let d := D.min' hD_ne
  have hd_mem : d ∈ D := D.min'_mem hD_ne
  have hd_pos : 0 < d.val := (Finset.mem_filter.mp hd_mem).2.1
  have hd_neA : threeRayTypeK k nB nC (π (i_min + d)) ≠ 2 := (Finset.mem_filter.mp hd_mem).2.2
  have hwp_step : ∀ t : Fin (nB + nC + k),
      (s.waypoint π (t + 1).val).2 = (s.waypoint π t.val).2 + (s.steps (π t)).2 := by
    intro t
    have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : t.val + 1 < nB + nC + k
    · have hv : (t + 1).val = t.val + 1 := by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π t]; rfl
    · have hlast : t.val + 1 = nB + nC + k := by omega
      have hv : (t + 1).val = 0 := by rw [Fin.val_add, h1v, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π t; rw [hlast, s.waypoint_self π] at hws
      rw [hv, s.waypoint_zero, hws]; rfl
  have hstep_v : ∀ x : Fin (nB + nC + k),
      (threeRayTypeK k nB nC x = 2 → (s.steps x).2 = 0) ∧
      (threeRayTypeK k nB nC x = 1 → (s.steps x).2 < 0) := by
    intro x
    by_cases h1 : x.val < nB
    · have h2 : x.val < nB + nC := by omega
      simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · by_cases h2 : x.val < nB + nC
      · simp only [s, threeRayStepListK, bcSteps, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), fun _ => by linarith [hc ⟨x.val - nB, by omega⟩]⟩
      · simp only [s, threeRayStepListK, threeRayTypeK, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨fun _ => trivial, (fun h => by cases h)⟩
  have hall_A : ∀ m : ℕ, (hm : m < d.val) →
      threeRayTypeK k nB nC (π (i_min + ⟨m, by omega⟩)) = 2 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simpa using hminA
    · by_contra hne
      have hmem : (⟨m, by omega⟩ : Fin (nB + nC + k)) ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hm0, hne⟩
      have hle : d ≤ ⟨m, by omega⟩ := D.min'_le _ hmem
      exact absurd hle (not_le.mpr hm)
  have hconst_v : ∀ m : ℕ, (hm : m ≤ d.val) →
      (s.waypoint π (i_min + ⟨m, by omega⟩).val).2 = (s.waypoint π i_min.val).2 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < d.val := by omega
      have hadd : i_min + (⟨m + 1, by omega⟩ : Fin (nB + nC + k)) =
          (i_min + ⟨m, by omega⟩) + 1 := by
        have h1 : (⟨m + 1, by omega⟩ : Fin (nB + nC + k)) = ⟨m, by omega⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < nB + nC + k)]
        rw [h1, ← add_assoc]
      rw [hadd, hwp_step, (hstep_v _).1 (hall_A m hm_lt), add_zero, ih (by omega)]
  have hd_v : (s.waypoint π (i_min + d).val).2 = (s.waypoint π i_min.val).2 := by
    simpa [Fin.eta] using hconst_v d.val le_rfl
  have hd_prev_A : threeRayTypeK k nB nC (π (i_min + d - 1)) = 2 := by
    have hsub : i_min + d - 1 = i_min + ⟨d.val - 1, by omega⟩ := by
      have hd_eq : d = ⟨d.val - 1, by omega⟩ + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : d.val - 1 + 1 < nB + nC + k)]; omega
      conv_lhs => rw [hd_eq, ← add_assoc, add_sub_cancel_right]
    rw [hsub]; exact hall_A (d.val - 1) (by omega)
  have hd_B : threeRayTypeK k nB nC (π (i_min + d)) = 0 := by
    rcases h : threeRayTypeK k nB nC (π (i_min + d)) with ⟨r, hr⟩
    interval_cases r
    · rfl
    · exfalso
      have hneg := (hstep_v _).2 h
      have hnext := hwp_step (i_min + d)
      have hmin' := hmin_v (i_min + d + 1)
      linarith
    · exact absurd h hd_neA
  have hid_zero : i_min + d = 0 := huniq_AB (i_min + d) hd_prev_A hd_B
  have hv_nonneg : ∀ j : Fin (nB + nC + k), 0 ≤ (s.waypoint π j.val).2 := by
    intro j
    have := hmin_v j
    rw [← hd_v, hid_zero] at this
    simpa [s, StepList.waypoint_zero] using this
  exact fun j => ⟨hv_nonneg j, huv_nonneg j⟩

/-- For `π ∈ E₁KRooted` of a generic `threeRayStepListK`, every nontrivial prefix sum of
`subPermBCK π` with weights `zBC b c` is strictly positive. -/
lemma subPermBCK_pos_of_isE1KRooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hroot : IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) (subPermBCK π) j := by
  classical
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have hwp_nn := waypoint_nonneg_of_isE1KRooted hk a b c ha hb hc ha_sum hb_sum hc_sum hroot
  let TBC : Finset (Fin (nB + nC + k)) := Finset.univ.filter fun t => (π t).val < nB + nC
  have hTBC : TBC.card = nB + nC := by
    have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ _ t₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  let eBC := TBC.orderEmbOfFin hTBC
  have hsub_val : ∀ i : Fin (nB + nC), (subPermBCK π i).val = (π (eBC i)).val := by
    intro i; simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
        (hA : A.card = nB + nC) (hB : B.card = nB + nC),
        A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
    rw [hemb _ TBC rfl _ hTBC]
  intro j hj0 hjn
  let tj : Fin (nB + nC + k) := eBC ⟨j, hjn⟩
  have hwp_eq : prefixSum (zBC b c) (subPermBCK π) j = (s.waypoint π tj.val).2 := by
    have hwp_sum : ∀ m : ℕ, m ≤ nB + nC + k →
        (s.waypoint π m).2 =
          ∑ t ∈ Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m, (s.steps (π t)).2 := by
      intro m; induction m with
      | zero => intro _; simp [StepList.waypoint_zero]
      | succ m ih =>
        intro hm
        rw [s.waypoint_succ π ⟨m, by omega⟩, Prod.snd_add, ih (by omega)]
        have hfilt : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m + 1) =
            insert ⟨m, by omega⟩
              (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [hwp_sum tj.val (le_of_lt tj.isLt)]
    have hzero : ∑ t ∈ (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter
        (fun t => t ∉ TBC), (s.steps (π t)).2 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ (π t).val < nB + nC := by
        have := (Finset.mem_filter.mp ht).2; simp [TBC] at this; omega
      simp [s, threeRayStepListK, hnot]
    have hsplit : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val) =
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter (· ∈ TBC)) ∪
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter (· ∉ TBC)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter (· ∈ TBC))
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter (· ∉ TBC)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    unfold prefixSum
    refine Finset.sum_bij (fun i _ => eBC i) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < j := (Finset.mem_filter.mp hi).2
      have hlt : eBC i < eBC ⟨j, hjn⟩ := eBC.lt_iff_lt.mpr hilt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        TBC.orderEmbOfFin_mem hTBC i⟩
    · intro _ _ _ _ h; exact eBC.injective h
    · intro t ht
      have htT : t ∈ TBC := (Finset.mem_filter.mp ht).2
      have htlt : t < eBC ⟨j, hjn⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨i, hi⟩ : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
      have hilt : i < ⟨j, hjn⟩ := eBC.lt_iff_lt.mp (hi.symm ▸ htlt)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, hi⟩
    · intro i _
      have hmem : eBC i ∈ TBC := TBC.orderEmbOfFin_mem hTBC i
      have hlt_bc : (π (eBC i)).val < nB + nC := (Finset.mem_filter.mp hmem).2
      have hv := hsub_val i
      simp only [zBC, s, threeRayStepListK, bcSteps, hlt_bc, ↓reduceDIte]
      by_cases h1 : (subPermBCK π i).val < nB
      · have h1' : (π (eBC i)).val < nB := by omega
        simp only [h1, h1', ↓reduceDIte]
        have hidx : (⟨(subPermBCK π i).val, h1⟩ : Fin nB) = ⟨(π (eBC i)).val, h1'⟩ := Fin.ext hv
        rw [hidx]
      · have h1' : ¬ (π (eBC i)).val < nB := by omega
        simp only [h1, h1', ↓reduceDIte]
        have hidx : (⟨(subPermBCK π i).val - nB, by omega⟩ : Fin nC) =
            ⟨(π (eBC i)).val - nB, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
  have hge0 : 0 ≤ prefixSum (zBC b c) (subPermBCK π) j := by
    rw [hwp_eq]; exact (hwp_nn tj).1
  have hne0 : prefixSum (zBC b c) (subPermBCK π) j ≠ 0 := by
    let S : Finset (Fin (nB + nC)) :=
      (Finset.univ.filter fun i : Fin (nB + nC) => i.val < j).image (subPermBCK π)
    have hps_S : prefixSum (zBC b c) (subPermBCK π) j = ∑ x ∈ S, zBC b c x := by
      unfold prefixSum
      rw [Finset.sum_image (fun x _ y _ h => (subPermBCK π).injective h)]
    have hcardS : S.card = j := by
      rw [Finset.card_image_of_injective _ (subPermBCK π).injective]
      have hbij : (Finset.univ.filter fun i : Fin (nB + nC) => i.val < j).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      simpa using hbij
    let SB : Finset (Fin nB) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
    let SC : Finset (Fin nC) := Finset.univ.filter fun r => ⟨nB + r.val, by omega⟩ ∈ S
    have hsumS : ∑ x ∈ S, zBC b c x = (∑ l ∈ SB, b l) - (∑ r ∈ SC, c r) := by
      have hsplit : S = (S.filter fun x => x.val < nB) ∪ (S.filter fun x => ¬ x.val < nB) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun x => x.val < nB) (S.filter fun x => ¬ x.val < nB) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
      · refine Finset.sum_bij (fun x hx =>
          ⟨x.val - nB, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun x hx => by
            have h1 := (Finset.mem_filter.mp hx).1; have h2 := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert h1 using 1; ext; dsimp; omega)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r hr => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hr).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
    rw [hps_S, hsumS, sub_ne_zero]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcardS, Finset.card_univ, Fintype.card_fin] at this; omega
    have hne_empty : SB ≠ ∅ ∨ SC ≠ ∅ := by
      obtain ⟨x, hx⟩ := hSne
      by_cases hlt : x.val < nB
      · left; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · right; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val - nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hx using 1; ext; dsimp; omega⟩⟩
    have hne_univ : SB ≠ Finset.univ ∨ SC ≠ Finset.univ := by
      by_contra hall; push Not at hall
      apply hSuniv; ext x; simp only [Finset.mem_univ, iff_true]
      by_cases hlt : x.val < nB
      · have : ⟨x.val, hlt⟩ ∈ SB := by rw [hall.1]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp this).2
      · have : ⟨x.val - nB, by omega⟩ ∈ SC := by rw [hall.2]; exact Finset.mem_univ _
        have hm := (Finset.mem_filter.mp this).2
        convert hm using 1; ext; dsimp; omega
    exact hgen.bc_ne SB SC hne_empty hne_univ
  exact lt_of_le_of_ne hge0 hne0.symm

/-- For `π ∈ E₁KRooted` of a generic `threeRayStepListK`, every nontrivial prefix sum of
`subPermACK π` with weights `zACK a c` is strictly positive. -/
lemma subPermACK_pos_of_isE1KRooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hroot : IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) (subPermACK π) j := by
  classical
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have hwp_nn := waypoint_nonneg_of_isE1KRooted hk a b c ha hb hc ha_sum hb_sum hc_sum hroot
  let e : Fin (nB + nC + k) ≃ Fin (nB + (k + nC)) := finCongr (by omega)
  let τ : Equiv.Perm (Fin (nB + (k + nC))) := relabelACK k nB nC * e.permCongr π
  have hτ_val : ∀ t : Fin (nB + nC + k),
      (τ (e t)).val =
        if (π t).val < nB then (π t).val
        else if (π t).val < nB + nC then (π t).val + k
        else (π t).val - nC := by
    intro t
    simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelACK, e, finCongr_apply]
    by_cases h1 : (π t).val < nB
    · simp [h1]
    · by_cases h2 : (π t).val < nB + nC <;> simp [h1, h2]
  let TAC : Finset (Fin (nB + (k + nC))) := Finset.univ.filter fun t => nB ≤ (τ t).val
  have hTAC : TAC.card = k + nC := by
    have hbij : TAC.card = (Finset.univ : Finset (Fin (k + nC))).card := by
      refine Finset.card_bij (fun t ht => ⟨(τ t).val - nB, by
        have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ h => by
          have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
        (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  let eAC := TAC.orderEmbOfFin hTAC
  have hsub_val : ∀ i : Fin (k + nC), (subPermACK π i).val = (τ (eAC i)).val - nB := by
    intro i; simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
        (hA : A.card = k + nC) (hB : B.card = k + nC),
        A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
    rw [hemb _ TAC rfl _ hTAC]
  intro j hj0 hjn
  let tj : Fin (nB + nC + k) := e.symm (eAC ⟨j, hjn⟩)
  have hwp_eq : 2 * prefixSum (zACK a c) (subPermACK π) j =
      (s.waypoint π tj.val).1 - (s.waypoint π tj.val).2 := by
    have hwp_sum : ∀ m : ℕ, m ≤ nB + nC + k →
        (s.waypoint π m).1 - (s.waypoint π m).2 =
          ∑ t ∈ Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m,
            ((s.steps (π t)).1 - (s.steps (π t)).2) := by
      intro m; induction m with
      | zero => intro _; simp [StepList.waypoint_zero]
      | succ m ih =>
        intro hm
        rw [s.waypoint_succ π ⟨m, by omega⟩, Prod.fst_add, Prod.snd_add]
        have hfilt : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m + 1) =
            insert ⟨m, by omega⟩
              (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), ← ih (by omega)]; ring
    rw [hwp_sum tj.val (le_of_lt tj.isLt)]
    let P : Fin (nB + nC + k) → Prop := fun t => e t ∈ TAC
    have hzero : ∑ t ∈ (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter
        (fun t => ¬ P t), ((s.steps (π t)).1 - (s.steps (π t)).2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ nB ≤ (τ (e t)).val := by
        have := (Finset.mem_filter.mp ht).2; simp [P, TAC] at this; omega
      have hlt_nB : (π t).val < nB := by
        have htv := hτ_val t
        by_contra hge; push Not at hge
        by_cases h2 : (π t).val < nB + nC
        · simp only [show ¬ (π t).val < nB by omega, h2, ↓reduceIte] at htv; omega
        · simp only [show ¬ (π t).val < nB by omega, h2, ↓reduceIte] at htv; omega
      have hlt_bc : (π t).val < nB + nC := by omega
      simp [s, threeRayStepListK, bcSteps, hlt_bc, hlt_nB]
    have hsplit : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val) =
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter P) ∪
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter
          (fun t => ¬ P t)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter P)
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < tj.val).filter
          (fun t => ¬ P t)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    unfold prefixSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => e.symm (eAC i)) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < j := (Finset.mem_filter.mp hi).2
      have hlt : eAC i < eAC ⟨j, hjn⟩ := eAC.lt_iff_lt.mpr hilt
      have hlt' : (e.symm (eAC i)).val < tj.val := by simpa [tj, e] using hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, ?_⟩
      simp only [P, Equiv.apply_symm_apply]; exact TAC.orderEmbOfFin_mem hTAC i
    · intro _ _ _ _ h; exact eAC.injective (e.symm.injective h)
    · intro t ht
      have htT : e t ∈ TAC := (Finset.mem_filter.mp ht).2
      have htlt : t.val < tj.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact htT
      have hlt : eAC i < eAC ⟨j, hjn⟩ := by
        rw [hi]; change (e t).val < (eAC ⟨j, hjn⟩).val
        have : (e t).val = t.val := by simp [e]
        have : (eAC ⟨j, hjn⟩).val = tj.val := by simp [tj, e]
        omega
      have hilt : i < ⟨j, hjn⟩ := eAC.lt_iff_lt.mp hlt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, by rw [hi, Equiv.symm_apply_apply]⟩
    · intro i _
      have hmem : eAC i ∈ TAC := TAC.orderEmbOfFin_mem hTAC i
      have hge_nB : nB ≤ (τ (eAC i)).val := (Finset.mem_filter.mp hmem).2
      have htv := hτ_val (e.symm (eAC i)); rw [Equiv.apply_symm_apply] at htv
      have hnot_B : ¬ (π (e.symm (eAC i))).val < nB := by
        intro h1; simp only [h1, ↓reduceIte] at htv; omega
      have hv := hsub_val i
      by_cases hC : (π (e.symm (eAC i))).val < nB + nC
      · simp only [hnot_B, hC, ↓reduceIte] at htv
        have hnotk : ¬ (subPermACK π i).val < k := by omega
        simp only [zACK, hnotk, ↓reduceDIte, s, threeRayStepListK, bcSteps, hC, hnot_B]
        have hidx : (⟨(subPermACK π i).val - k, by omega⟩ : Fin nC) =
            ⟨(π (e.symm (eAC i))).val - nB, by omega⟩ := by ext; dsimp; omega
        rw [hidx]; ring
      · simp only [hnot_B, hC, ↓reduceIte] at htv
        have hltk : (subPermACK π i).val < k := by
          have := (π (e.symm (eAC i))).isLt; omega
        simp only [zACK, hltk, ↓reduceDIte, s, threeRayStepListK, hC]
        have hidx : (⟨(subPermACK π i).val, hltk⟩ : Fin k) =
            ⟨(π (e.symm (eAC i))).val - (nB + nC), by omega⟩ := by ext; dsimp; omega
        rw [hidx]; ring
  have hge0 : 0 ≤ prefixSum (zACK a c) (subPermACK π) j := by linarith [(hwp_nn tj).2, hwp_eq]
  have hne0 : prefixSum (zACK a c) (subPermACK π) j ≠ 0 := by
    let S : Finset (Fin (k + nC)) :=
      (Finset.univ.filter fun i : Fin (k + nC) => i.val < j).image (subPermACK π)
    have hps_S : prefixSum (zACK a c) (subPermACK π) j = ∑ x ∈ S, zACK a c x := by
      unfold prefixSum
      rw [Finset.sum_image (fun x _ y _ h => (subPermACK π).injective h)]
    have hcardS : S.card = j := by
      rw [Finset.card_image_of_injective _ (subPermACK π).injective]
      have hbij : (Finset.univ.filter fun i : Fin (k + nC) => i.val < j).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      simpa using hbij
    let SA : Finset (Fin k) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
    let SC : Finset (Fin nC) := Finset.univ.filter fun r => ⟨k + r.val, by omega⟩ ∈ S
    have hsumS : ∑ x ∈ S, zACK a c x = (∑ r ∈ SC, c r) - (∑ l ∈ SA, a l) := by
      have hsplit : S = (S.filter fun x => x.val < k) ∪ (S.filter fun x => ¬ x.val < k) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun x => x.val < k) (S.filter fun x => ¬ x.val < k) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_bij (fun x hx =>
          ⟨x.val - k, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun x hx => by
            have h1 := (Finset.mem_filter.mp hx).1; have h2 := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert h1 using 1; ext; dsimp; omega)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r hr => ⟨⟨k + r.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hr).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun x hx => by simp [zACK, (Finset.mem_filter.mp hx).2])
      · refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
          (fun x hx => by simp [zACK, (Finset.mem_filter.mp hx).2])
    rw [hps_S, hsumS, sub_ne_zero]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcardS, Finset.card_univ, Fintype.card_fin] at this; omega
    by_cases hSA0 : SA = ∅
    · have hSCne : SC.Nonempty := by
        obtain ⟨x, hx⟩ := hSne
        by_cases hlt : x.val < k
        · exfalso; have : ⟨x.val, hlt⟩ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [hSA0] at this; exact absurd this (by simp)
        · exact ⟨⟨x.val - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hx using 1; ext; dsimp; omega⟩⟩
      rw [hSA0, Finset.sum_empty]
      exact ne_of_gt (Finset.sum_pos (fun r _ => hc r) hSCne)
    · by_cases hSC0 : SC = ∅
      · rw [hSC0, Finset.sum_empty]
        exact ne_of_lt (Finset.sum_pos (fun l _ => ha l) (Finset.ne_empty_iff_nonempty.mp hSA0))
      · by_cases hSAu : SA = Finset.univ
        · have hSCne_u : SC ≠ Finset.univ := by
            intro hSCu; apply hSuniv; ext x; simp only [Finset.mem_univ, iff_true]
            by_cases hlt : x.val < k
            · have : ⟨x.val, hlt⟩ ∈ SA := by rw [hSAu]; exact Finset.mem_univ _
              exact (Finset.mem_filter.mp this).2
            · have : ⟨x.val - k, by omega⟩ ∈ SC := by rw [hSCu]; exact Finset.mem_univ _
              have hm := (Finset.mem_filter.mp this).2
              convert hm using 1; ext; dsimp; omega
          rw [hSAu, ha_sum]
          have hlt1 : ∑ r ∈ SC, c r < ∑ r : Fin nC, c r := by
            obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin nC, r₀ ∉ SC := by
              by_contra hall; push Not at hall; apply hSCne_u; ext r; simp [hall r]
            exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ r₀) hr₀
              (hc r₀) (fun r _ _ => le_of_lt (hc r))
          exact ne_of_lt (by linarith)
        · by_cases hSCu : SC = Finset.univ
          · rw [hSCu, hc_sum]
            have hlt1 : ∑ l ∈ SA, a l < ∑ l : Fin k, a l := by
              obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin k, l₀ ∉ SA := by
                by_contra hall; push Not at hall; apply hSAu; ext l; simp [hall l]
              exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ l₀) hl₀
                (ha l₀) (fun l _ _ => le_of_lt (ha l))
            exact ne_of_gt (by linarith)
          · exact (hgen.ac_ne SA SC (Finset.ne_empty_iff_nonempty.mp hSA0) hSAu
              (Finset.ne_empty_iff_nonempty.mp hSC0) hSCu).symm
  exact lt_of_le_of_ne hge0 hne0.symm

/-- **General-`k` Decoupling Injectivity**:
on `E₁KRooted`, the pair `(subPermBCK π, subPermACK π)` uniquely determines `π`. -/
lemma subPermBCK_subPermACK_injOn_E1KRooted {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    {π₁ π₂ : Equiv.Perm (Fin (nB + nC + k))}
    (h1 : IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π₁)
    (h2 : IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π₂)
    (hBC : subPermBCK π₁ = subPermBCK π₂) (hAC : subPermACK π₁ = subPermACK π₂) :
    π₁ = π₂ := by
  classical
  have hno_cross : ∀ (π : Equiv.Perm (Fin (nB + nC + k))),
      IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π →
      ∀ t : Fin (nB + nC + k), t.val + 1 < nB + nC + k →
        ¬ (threeRayTypeK k nB nC (π t) = 0 ∧ threeRayTypeK k nB nC (π (t + 1)) = 2) ∧
        ¬ (threeRayTypeK k nB nC (π t) = 2 ∧ threeRayTypeK k nB nC (π (t + 1)) = 0) := by
    intro π hroot t ht
    have hdiff :=
      transCountK_AB_sub_BA_eq_one (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
    have hAB1 : threeRayTransCountK k nB nC π 2 0 = 1 := hroot.1.2
    have hBA0 : threeRayTransCountK k nB nC π 0 2 = 0 := by omega
    constructor
    · rintro ⟨hB, hA⟩
      have hmem : t ∈ Finset.univ.filter fun u : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π u) = 0 ∧ threeRayTypeK k nB nC (π (u + 1)) = 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hA⟩
      have hpos : 0 < threeRayTransCountK k nB nC π 0 2 := Finset.card_pos.mpr ⟨t, hmem⟩
      omega
    · rintro ⟨hA, hB⟩
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hAB1
      have hm1 : (-1 : Fin (nB + nC + k)) ∈ Finset.univ.filter fun u : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π u) = 2 ∧ threeRayTypeK k nB nC (π (u + 1)) = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2.1,
          by rw [neg_add_cancel]; exact hroot.2.2⟩
      have hm2 : t ∈ Finset.univ.filter fun u : Fin (nB + nC + k) =>
          threeRayTypeK k nB nC (π u) = 2 ∧ threeRayTypeK k nB nC (π (u + 1)) = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩
      have heq : t = (-1 : Fin (nB + nC + k)) :=
        (Finset.mem_singleton.mp (ht₀ ▸ hm2)).trans (Finset.mem_singleton.mp (ht₀ ▸ hm1)).symm
      have hval1 : (t + 1).val = 0 := by rw [heq, neg_add_cancel]; rfl
      have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1v, Nat.mod_eq_of_lt ht] at hval1
      omega
  have hBC_at : ∀ (π : Equiv.Perm (Fin (nB + nC + k))) (t : Fin (nB + nC + k))
      (ht : (π t).val < nB + nC),
      let r := (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π u).val < nB + nC).card
      ∃ hr : r < nB + nC, (subPermBCK π ⟨r, hr⟩).val = (π t).val := by
    intro π t ht
    let TBC : Finset (Fin (nB + nC + k)) := Finset.univ.filter fun u => (π u).val < nB + nC
    have hTBC : TBC.card = nB + nC := by
      have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
        refine Finset.card_bij (fun u hu => ⟨(π u).val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have htT : t ∈ TBC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hfilt : (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π u).val < nB + nC) =
        TBC.filter (· < t) := by ext u; simp [TBC, and_comm]
    have hlt : (TBC.filter (· < t)).card < nB + nC := by
      have hss : TBC.filter (· < t) ⊂ TBC := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨t, htT, by simp⟩
      have := Finset.card_lt_card hss; omega
    refine ⟨hfilt.symm ▸ hlt, ?_⟩
    have hord : TBC.orderEmbOfFin hTBC ⟨(TBC.filter (· < t)).card, hlt⟩ = t := by
      obtain ⟨r, hr⟩ : t ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
        rw [Finset.range_orderEmbOfFin]; exact htT
      have hcard : (TBC.filter (· < t)).card = r.val := by
        have hbij : (TBC.filter (· < t)).card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
          · have hx' : x ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            exact (Classical.choose hx').val
          · intro x hx
            have hx' : x ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            have hlt' : TBC.orderEmbOfFin hTBC (Classical.choose hx') <
                TBC.orderEmbOfFin hTBC r := by
              rw [Classical.choose_spec hx', hr]; exact (Finset.mem_filter.mp hx).2
            rw [Finset.mem_range]; exact (TBC.orderEmbOfFin hTBC).lt_iff_lt.mp hlt'
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1' : x₁ ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
            have h2' : x₂ ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
            rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
          · intro m hm
            rw [Finset.mem_range] at hm
            let r' : Fin (nB + nC) := ⟨m, by omega⟩
            refine ⟨TBC.orderEmbOfFin hTBC r', Finset.mem_filter.mpr
              ⟨TBC.orderEmbOfFin_mem hTBC r', hr ▸ (TBC.orderEmbOfFin hTBC).lt_iff_lt.mpr hm⟩, ?_⟩
            have hx' : TBC.orderEmbOfFin hTBC r' ∈ Set.range (TBC.orderEmbOfFin hTBC) := ⟨r', rfl⟩
            have hce : Classical.choose hx' = r' :=
              (TBC.orderEmbOfFin hTBC).injective (Classical.choose_spec hx')
            simp [r']
        simpa using hbij
      have hfin : (⟨(TBC.filter (· < t)).card, hlt⟩ : Fin (nB + nC)) = r := Fin.ext hcard
      rw [hfin, hr]
    simp only [subPermBCK, lowerSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + nC + k))) (hAB : A = B)
        (hA : A.card = nB + nC) (hB : B.card = nB + nC) (r : Fin (nB + nC)),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _ _; rfl
    rw [hemb _ TBC rfl _ hTBC]
    have hfin_eq : (⟨(Finset.univ.filter fun u : Fin (nB + nC + k) =>
        u < t ∧ (π u).val < nB + nC).card, hfilt.symm ▸ hlt⟩ : Fin (nB + nC)) =
        ⟨(TBC.filter (· < t)).card, hlt⟩ := Fin.ext (congrArg Finset.card hfilt)
    rw [hfin_eq, hord]
  have hAC_at : ∀ (π : Equiv.Perm (Fin (nB + nC + k))) (t : Fin (nB + nC + k))
      (ht : nB ≤ (π t).val),
      let r := (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ nB ≤ (π u).val).card
      ∃ hr : r < k + nC,
        (subPermACK π ⟨r, hr⟩).val =
          if (π t).val < nB + nC then (π t).val - nB + k else (π t).val - (nB + nC) := by
    intro π t ht
    let e : Fin (nB + nC + k) ≃ Fin (nB + (k + nC)) := finCongr (by omega)
    let τ : Equiv.Perm (Fin (nB + (k + nC))) := relabelACK k nB nC * e.permCongr π
    have hτ_val : ∀ u : Fin (nB + nC + k),
        (τ (e u)).val =
          if (π u).val < nB then (π u).val
          else if (π u).val < nB + nC then (π u).val + k
          else (π u).val - nC := by
      intro u
      simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelACK, e, finCongr_apply]
      by_cases h1 : (π u).val < nB
      · simp [h1]
      · by_cases h2 : (π u).val < nB + nC <;> simp [h1, h2]
    let TAC : Finset (Fin (nB + (k + nC))) := Finset.univ.filter fun u => nB ≤ (τ u).val
    have hTAC : TAC.card = k + nC := by
      have hbij : TAC.card = (Finset.univ : Finset (Fin (k + nC))).card := by
        refine Finset.card_bij (fun u hu => ⟨(τ u).val - nB, by
          have := (Finset.mem_filter.mp hu).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ h => by
            have h1' := (Finset.mem_filter.mp hu₁).2; have h2' := (Finset.mem_filter.mp hu₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
          (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have het : e t ∈ TAC := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have htv := hτ_val t
      have hnot : ¬ (π t).val < nB := by omega
      by_cases h2 : (π t).val < nB + nC <;> simp only [hnot, h2, ↓reduceIte] at htv <;> omega
    have hcard_eq : (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ nB ≤ (π u).val).card =
        (TAC.filter (· < e t)).card := by
      refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro u hu
        have ⟨hult, huge⟩ := (Finset.mem_filter.mp hu).2
        have htv := hτ_val u
        have hnot : ¬ (π u).val < nB := by omega
        have heu : e u ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_cases h2 : (π u).val < nB + nC <;> simp only [hnot, h2, ↓reduceIte] at htv <;> omega⟩
        exact Finset.mem_filter.mpr ⟨heu, by simpa [e] using hult⟩
      · intro v hv
        have ⟨hvT, hvlt⟩ := Finset.mem_filter.mp hv
        have htv := hτ_val (e.symm v); rw [Equiv.apply_symm_apply] at htv
        have hge : nB ≤ (τ v).val := (Finset.mem_filter.mp hvT).2
        have huge : nB ≤ (π (e.symm v)).val := by
          by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at htv; omega
        refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huge⟩,
          Equiv.apply_symm_apply e v⟩
        change (e.symm v).val < t.val
        have : (e.symm v).val = v.val := by simp [e]
        have : (e t).val = t.val := by simp [e]
        have : v.val < (e t).val := hvlt
        omega
    have hlt : (TAC.filter (· < e t)).card < k + nC := by
      have hss : TAC.filter (· < e t) ⊂ TAC := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨e t, het, by simp⟩
      have := Finset.card_lt_card hss; omega
    refine ⟨hcard_eq.symm ▸ hlt, ?_⟩
    have hord : TAC.orderEmbOfFin hTAC ⟨(TAC.filter (· < e t)).card, hlt⟩ = e t := by
      obtain ⟨r, hr⟩ : e t ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
        rw [Finset.range_orderEmbOfFin]; exact het
      have hcard : (TAC.filter (· < e t)).card = r.val := by
        have hbij : (TAC.filter (· < e t)).card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
          · have hx' : x ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            exact (Classical.choose hx').val
          · intro x hx
            have hx' : x ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            have hlt' : TAC.orderEmbOfFin hTAC (Classical.choose hx') <
                TAC.orderEmbOfFin hTAC r := by
              rw [Classical.choose_spec hx', hr]; exact (Finset.mem_filter.mp hx).2
            rw [Finset.mem_range]; exact (TAC.orderEmbOfFin hTAC).lt_iff_lt.mp hlt'
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1' : x₁ ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
            have h2' : x₂ ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
            rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
          · intro m hm
            rw [Finset.mem_range] at hm
            let r' : Fin (k + nC) := ⟨m, by omega⟩
            refine ⟨TAC.orderEmbOfFin hTAC r', Finset.mem_filter.mpr
              ⟨TAC.orderEmbOfFin_mem hTAC r', hr ▸ (TAC.orderEmbOfFin hTAC).lt_iff_lt.mpr hm⟩, ?_⟩
            have hx' : TAC.orderEmbOfFin hTAC r' ∈ Set.range (TAC.orderEmbOfFin hTAC) := ⟨r', rfl⟩
            have hce : Classical.choose hx' = r' :=
              (TAC.orderEmbOfFin hTAC).injective (Classical.choose_spec hx')
            simp [r']
        simpa using hbij
      have hfin : (⟨(TAC.filter (· < e t)).card, hlt⟩ : Fin (k + nC)) = r := Fin.ext hcard
      rw [hfin, hr]
    simp only [subPermACK, upperSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + (k + nC)))) (hAB : A = B)
        (hA : A.card = k + nC) (hB : B.card = k + nC) (r : Fin (k + nC)),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _ _; rfl
    rw [hemb _ TAC rfl _ hTAC]
    have hfin_eq : (⟨(Finset.univ.filter fun u : Fin (nB + nC + k) =>
        u < t ∧ nB ≤ (π u).val).card, hcard_eq.symm ▸ hlt⟩ : Fin (k + nC)) =
        ⟨(TAC.filter (· < e t)).card, hlt⟩ := Fin.ext hcard_eq
    rw [hfin_eq, hord]
    have htv := hτ_val t
    have hnot : ¬ (π t).val < nB := by omega
    change (τ (e t)).val - nB =
      if (π t).val < nB + nC then (π t).val - nB + k else (π t).val - (nB + nC)
    by_cases hC : (π t).val < nB + nC
    · simp only [hnot, hC, ↓reduceIte] at htv ⊢; omega
    · simp only [hnot, hC, ↓reduceIte] at htv ⊢; omega
  have hrec : ∀ m : ℕ, (hm : m < nB + nC + k) → π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let t : Fin (nB + nC + k) := ⟨m, hm⟩
      have hprev : ∀ u : Fin (nB + nC + k), u < t → π₁ u = π₂ u := fun u hu =>
        ih u.val hu u.isLt
      have hrankBC :
          (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π₁ u).val < nB + nC).card =
          (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π₂ u).val < nB + nC).card := by
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, hprev u hu ▸ h⟩, fun ⟨hu, h⟩ => ⟨hu, (hprev u hu).symm ▸ h⟩⟩
      have hrankAC :
          (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ nB ≤ (π₁ u).val).card =
          (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ nB ≤ (π₂ u).val).card := by
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, hprev u hu ▸ h⟩, fun ⟨hu, h⟩ => ⟨hu, (hprev u hu).symm ▸ h⟩⟩
      have hA_blocks_B : ∀ (π : Equiv.Perm (Fin (nB + nC + k))),
          IsE1KRooted hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) π →
          threeRayTypeK k nB nC (π t) = 2 →
          ∀ u : Fin (nB + nC + k), t ≤ u → (π u).val < nB + nC →
            (∀ w : Fin (nB + nC + k), t ≤ w → w < u → nB + nC ≤ (π w).val) →
            nB ≤ (π u).val := by
        intro π hroot htA u htu huBC hmin
        by_contra huB; push Not at huB
        have hlt_tu : t < u := by
          rcases eq_or_lt_of_le htu with rfl | hlt
          · simp only [threeRayTypeK, huB, ↓reduceIte] at htA; cases htA
          · exact hlt
        let u' : Fin (nB + nC + k) := ⟨u.val - 1, by omega⟩
        have hu'_add : u' + 1 = u := by
          ext; simp [u', Fin.val_add, Nat.mod_eq_of_lt (by omega : u.val - 1 + 1 < nB + nC + k)]
          omega
        have hu'_ge : t ≤ u' := by change t.val ≤ u.val - 1; have : t.val < u.val := hlt_tu; omega
        have hu'_lt : u' < u := by change u.val - 1 < u.val; have : t.val < u.val := hlt_tu; omega
        have hu'_A : threeRayTypeK k nB nC (π u') = 2 := by
          have hge := hmin u' hu'_ge hu'_lt
          have h1' : ¬ (π u').val < nB := by omega
          have h2' : ¬ (π u').val < nB + nC := by omega
          simp [threeRayTypeK, h1', h2']
        have hu_B : threeRayTypeK k nB nC (π (u' + 1)) = 0 := by
          rw [hu'_add]; simp [threeRayTypeK, huB]
        exact (hno_cross π hroot u' (by dsimp [u']; omega)).2 ⟨hu'_A, hu_B⟩
      by_cases h1BC : (π₁ t).val < nB + nC <;> by_cases h2BC : (π₂ t).val < nB + nC
      · obtain ⟨hk1, hv1⟩ := hBC_at π₁ t h1BC
        obtain ⟨hk2, hv2⟩ := hBC_at π₂ t h2BC
        have hfin : (⟨_, hk1⟩ : Fin (nB + nC)) = ⟨_, hk2⟩ := Fin.ext hrankBC
        have heq_sub : (subPermBCK π₁ ⟨_, hk1⟩).val = (subPermBCK π₂ ⟨_, hk2⟩).val := by
          rw [hBC, hfin]
        exact Fin.ext (hv1.symm.trans (heq_sub.trans hv2))
      · exfalso
        obtain ⟨hk1, hv1⟩ := hBC_at π₁ t h1BC
        let S2 := Finset.univ.filter fun u : Fin (nB + nC + k) => t ≤ u ∧ (π₂ u).val < nB + nC
        have hS2_ne : S2.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₂ u).val < nB + nC) =
              (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π₂ u).val < nB + nC) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hu
              by_cases hlt : u < t
              · exact ⟨hlt, hu⟩
              · exfalso; have hmem : u ∈ S2 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hlt, hu⟩
                rw [hempty] at hmem; exact absurd hmem (by simp)
            · exact fun h => h.2
          have hcardT :
              (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₂ u).val < nB + nC).card =
              nB + nC := by
            have hbij :
                (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₂ u).val < nB + nC).card =
                (Finset.univ : Finset (Fin (nB + nC))).card := by
              refine Finset.card_bij (fun u hu => ⟨(π₂ u).val, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun u₁ _ u₂ _ h => π₂.injective (Fin.ext (by simpa using congrArg Fin.val h)))
                (fun l _ => ⟨π₂.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
            simpa using hbij
          rw [hall, ← hrankBC] at hcardT; omega
        let u := S2.min' hS2_ne
        have hu_mem : u ∈ S2 := S2.min'_mem hS2_ne
        have ⟨htu, huBC⟩ := (Finset.mem_filter.mp hu_mem).2
        have hu_min : ∀ w, t ≤ w → w < u → nB + nC ≤ (π₂ w).val := by
          intro w htw hwu; by_contra hlt; push Not at hlt
          have hle := S2.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hlt⟩)
          exact absurd hle (not_le.mpr hwu)
        have ht2A : threeRayTypeK k nB nC (π₂ t) = 2 := by
          have hnot1 : ¬ (π₂ t).val < nB := by omega
          simp [threeRayTypeK, hnot1, h2BC]
        have huC : nB ≤ (π₂ u).val := hA_blocks_B π₂ h2 ht2A u htu huBC hu_min
        have hrank_u :
            (Finset.univ.filter fun w : Fin (nB + nC + k) => w < u ∧ (π₂ w).val < nB + nC).card =
            (Finset.univ.filter fun w : Fin (nB + nC + k) =>
              w < t ∧ (π₂ w).val < nB + nC).card := by
          congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwu, hwBC⟩
            refine ⟨?_, hwBC⟩
            by_contra hge; push Not at hge
            have := hu_min w hge hwu; omega
          · rintro ⟨hwt, hwBC⟩; exact ⟨lt_of_lt_of_le hwt htu, hwBC⟩
        obtain ⟨hku, hvu⟩ := hBC_at π₂ u huBC
        have hfin : (⟨_, hk1⟩ : Fin (nB + nC)) = ⟨_, hku⟩ := Fin.ext (hrankBC.trans hrank_u.symm)
        have h1_eq_u : (π₁ t).val = (π₂ u).val := by rw [← hv1, ← hvu, hBC, hfin]
        have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (k + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermACK π₁ ⟨_, hka1⟩).val = (subPermACK π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        have := (π₂ t).isLt; omega
      · exfalso
        obtain ⟨hk2, hv2⟩ := hBC_at π₂ t h2BC
        let S1 := Finset.univ.filter fun u : Fin (nB + nC + k) => t ≤ u ∧ (π₁ u).val < nB + nC
        have hS1_ne : S1.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₁ u).val < nB + nC) =
              (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t ∧ (π₁ u).val < nB + nC) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hu
              by_cases hlt : u < t
              · exact ⟨hlt, hu⟩
              · exfalso; have hmem : u ∈ S1 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hlt, hu⟩
                rw [hempty] at hmem; exact absurd hmem (by simp)
            · exact fun h => h.2
          have hcardT :
              (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₁ u).val < nB + nC).card =
              nB + nC := by
            have hbij :
                (Finset.univ.filter fun u : Fin (nB + nC + k) => (π₁ u).val < nB + nC).card =
                (Finset.univ : Finset (Fin (nB + nC))).card := by
              refine Finset.card_bij (fun u hu => ⟨(π₁ u).val, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun u₁ _ u₂ _ h => π₁.injective (Fin.ext (by simpa using congrArg Fin.val h)))
                (fun l _ => ⟨π₁.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
            simpa using hbij
          rw [hall, hrankBC] at hcardT; omega
        let u := S1.min' hS1_ne
        have hu_mem : u ∈ S1 := S1.min'_mem hS1_ne
        have ⟨htu, huBC⟩ := (Finset.mem_filter.mp hu_mem).2
        have hu_min : ∀ w, t ≤ w → w < u → nB + nC ≤ (π₁ w).val := by
          intro w htw hwu; by_contra hlt; push Not at hlt
          have hle := S1.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hlt⟩)
          exact absurd hle (not_le.mpr hwu)
        have ht1A : threeRayTypeK k nB nC (π₁ t) = 2 := by
          have hnot1 : ¬ (π₁ t).val < nB := by omega
          simp [threeRayTypeK, hnot1, h1BC]
        have huC : nB ≤ (π₁ u).val := hA_blocks_B π₁ h1 ht1A u htu huBC hu_min
        have hrank_u :
            (Finset.univ.filter fun w : Fin (nB + nC + k) => w < u ∧ (π₁ w).val < nB + nC).card =
            (Finset.univ.filter fun w : Fin (nB + nC + k) =>
              w < t ∧ (π₁ w).val < nB + nC).card := by
          congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwu, hwBC⟩
            refine ⟨?_, hwBC⟩
            by_contra hge; push Not at hge
            have := hu_min w hge hwu; omega
          · rintro ⟨hwt, hwBC⟩; exact ⟨lt_of_lt_of_le hwt htu, hwBC⟩
        obtain ⟨hku, hvu⟩ := hBC_at π₁ u huBC
        have hfin : (⟨_, hku⟩ : Fin (nB + nC)) = ⟨_, hk2⟩ := Fin.ext (hrank_u.trans hrankBC)
        have h2_eq_u : (π₂ t).val = (π₁ u).val := by rw [← hv2, ← hvu, hBC, hfin]
        have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (k + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermACK π₁ ⟨_, hka1⟩).val = (subPermACK π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        have := (π₁ t).isLt; omega
      · have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (k + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermACK π₁ ⟨_, hka1⟩).val = (subPermACK π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        exact Fin.ext (by change (π₁ t).val = (π₂ t).val; omega)
  ext t; exact congrArg Fin.val (hrec t.val t.isLt)

/-- **General-`k` `|E₁|` Bound**:
`nC! · |E₁| ≤ (nB + nC + k) · (nC + k - 1)! · (nB + nC - 1)!`. -/
theorem card_E1K_le {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    letI := Classical.decPred (IsE1K (k := k) (nB := nB) (nC := nC) hk s)
    nC.factorial * (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial) := by
  classical
  intro s
  rw [card_E1K_eq_n_mul_rooted hk s, mul_left_comm]
  refine Nat.mul_le_mul_left (nB + nC + k) ?_
  let posBC (σC : Equiv.Perm (Fin nC)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
      upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j
  let posAC (σC : Equiv.Perm (Fin nC)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (k + nC)) =>
      upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < k + nC → 0 < prefixSum (zACK a c) σ j
  let target := (Finset.univ : Finset (Equiv.Perm (Fin nC))).biUnion fun σC =>
    posBC σC ×ˢ posAC σC
  have hinj : (Finset.univ.filter (IsE1KRooted (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      target.card := by
    refine Finset.card_le_card_of_injOn (fun π => (subPermBCK π, subPermACK π)) ?_ ?_
    · intro π hπ
      have hroot := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_biUnion.mpr ⟨upperSubPerm (subPermBCK π), Finset.mem_univ _,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
          subPermBCK_pos_of_isE1KRooted hk a b c ha hb hc ha_sum hb_sum hc_sum hgen hroot⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          upperSubPerm_subPermACK_eq_subPermBCK π,
          subPermACK_pos_of_isE1KRooted hk a b c ha hb hc ha_sum hb_sum hc_sum hgen hroot⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      exact subPermBCK_subPermACK_injOn_E1KRooted hk a b c ha hb hc ha_sum hb_sum hc_sum
        (Finset.mem_filter.mp hπ₁).2 (Finset.mem_filter.mp hπ₂).2
        (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have htarget_card : target.card =
      ∑ σC : Equiv.Perm (Fin nC), (posBC σC).card * (posAC σC).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σC _ => Finset.card_product _ _
    · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      have eq1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      have eq2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      exact hne (eq1.symm.trans eq2)
  exact le_trans (Nat.mul_le_mul_left nC.factorial hinj)
    (htarget_card ▸
      sum_posBC_mul_posACK_le (by omega) hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen)

/-! ### Section 5: General-`k` `E₂` Fiber Bound and Complete General-`k` Three-Ray Theorem -/

/-- The `E₂` subset of CW simple permutations for general `k`: `2 ≤ n_AB`. -/
def IsE2K {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) (π : Equiv.Perm (Fin (nB + nC + k))) : Prop :=
  IsCwSimple (by omega) s π ∧ 2 ≤ threeRayTransCountK k nB nC π 2 0

/-- Rooted `E₂` fiber over a `(B ∪ C)` permutation `σ : Equiv.Perm (Fin (nB + nC))`. -/
noncomputable def e2FiberK {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) (σ : Equiv.Perm (Fin (nB + nC))) :
    Finset (Equiv.Perm (Fin (nB + nC + k))) := by
  classical
  exact Finset.univ.filter fun π =>
    (π 0).val < nB + nC ∧ subPermBCK π = σ ∧ IsE2K (k := k) (nB := nB) (nC := nC) hk s π

/-- Double-counting cyclic shifts: `(nB + nC) · |E₂| = (nB + nC + k) · ∑ σ, |e2FiberK σ|`. -/
lemma mul_card_E2K_eq_sum_e2FiberK {k nB nC : ℕ} [NeZero (nB + nC + k)] (hk : 3 ≤ k)
    (s : StepList (nB + nC + k)) :
    letI := Classical.decPred (IsE2K (k := k) (nB := nB) (nC := nC) hk s)
    (nB + nC) * (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card =
      (nB + nC + k) * ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card := by
  classical
  let E2 := Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)
  let R := Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + k)) =>
    (π 0).val < nB + nC ∧ IsE2K (k := k) (nB := nB) (nC := nC) hk s π
  have hR_sum : R.card = ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card := by
    have hpart : R =
        (Finset.univ : Finset (Equiv.Perm (Fin (nB + nC)))).biUnion (e2FiberK hk s) := by
      ext π
      simp only [R, e2FiberK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨h0, hE⟩ => ⟨subPermBCK π, h0, rfl, hE⟩, fun ⟨_, h0, _, hE⟩ => ⟨h0, hE⟩⟩
    rw [hpart, Finset.card_biUnion]
    intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [e2FiberK, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hdouble : (nB + nC) * E2.card = (nB + nC + k) * R.card := by
    let P := (E2 ×ˢ (Finset.univ : Finset (Fin (nB + nC + k)))).filter fun p =>
      (p.1 p.2).val < nB + nC
    have hleft : P.card = (nB + nC) * E2.card := by
      have h1 : P.card = ∑ π ∈ E2,
          (Finset.univ.filter fun r : Fin (nB + nC + k) => (π r).val < nB + nC).card := by
        have hbi : P = E2.biUnion fun π =>
            (Finset.univ.filter fun r : Fin (nB + nC + k) => (π r).val < nB + nC).image
              (fun r => (π, r)) := by
          ext ⟨π, r⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hπ, hr⟩ => ⟨π, hπ, r, hr, rfl, rfl⟩,
            fun ⟨_, hπ, _, hr, h1, h2⟩ => ⟨h1 ▸ hπ, h1 ▸ h2 ▸ hr⟩⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun π _ =>
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro π₁ _ π₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj h2).1.symm
      rw [h1]
      have hconst : ∀ π : Equiv.Perm (Fin (nB + nC + k)),
          (Finset.univ.filter fun r : Fin (nB + nC + k) => (π r).val < nB + nC).card = nB + nC := by
        intro π
        have hbij : (Finset.univ.filter fun r : Fin (nB + nC + k) => (π r).val < nB + nC).card =
            (Finset.univ : Finset (Fin (nB + nC))).card := by
          refine Finset.card_bij (fun r hr => ⟨(π r).val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        simpa using hbij
      simp_rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : P.card = (nB + nC + k) * R.card := by
      have hbij : P.card = ((Finset.univ : Finset (Fin (nB + nC + k))) ×ˢ R).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1 * Equiv.addRight p.2)) ?_ ?_ ?_
        · intro p hp
          have ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
          have hE2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
          · simpa [Equiv.Perm.mul_apply, Equiv.coe_addRight] using hlt
          · exact (isCwSimple_comp_addRight (by omega) s p.1 p.2).mpr hE2.1
          · rw [threeRayTransCountK_comp_addRight]; exact hE2.2
        · intro p₁ _ p₂ _ heq
          have hr : p₁.2 = p₂.2 := (Prod.mk.inj heq).1
          have hπ : p₁.1 = p₂.1 := by
            have h2 := (Prod.mk.inj heq).2; rw [hr] at h2; exact mul_right_cancel h2
          exact Prod.ext hπ hr
        · intro q hq
          have ⟨h0, hE2⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          let π := q.2 * Equiv.addRight (-q.1)
          refine ⟨(π, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · exact (isCwSimple_comp_addRight (by omega) s q.2 (-q.1)).mpr hE2.1
          · rw [threeRayTransCountK_comp_addRight]; exact hE2.2
          · simpa [π, Equiv.Perm.mul_apply, Equiv.coe_addRight] using h0
          · ext
            · rfl
            · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight]; congr 1; abel_nf
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact hleft.symm.trans hright
  rw [← hR_sum]; exact hdouble

/-- Positions of `(B ∪ C)` steps in `π : Equiv.Perm (Fin (nB + nC + k))`. -/
noncomputable def bcPosSetK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Finset (Fin (nB + nC + k)) :=
  Finset.univ.filter fun t => (π t).val < nB + nC

lemma card_bcPosSetK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    (bcPosSetK π).card = nB + nC := by
  have hbij : (bcPosSetK π).card = (Finset.univ : Finset (Fin (nB + nC))).card := by
    refine Finset.card_bij (fun t ht => ⟨(π t).val, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ _ t₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
      (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
  simpa using hbij

/-- Strictly increasing enumeration of `(B ∪ C)` positions in `π`. -/
noncomputable def bcPosK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Fin (nB + nC) ↪o Fin (nB + nC + k) :=
  (bcPosSetK π).orderEmbOfFin (card_bcPosSetK π)

/-- Positions of `A` steps in `π : Equiv.Perm (Fin (nB + nC + k))`. -/
noncomputable def aPosSetK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Finset (Fin (nB + nC + k)) :=
  Finset.univ.filter fun t => nB + nC ≤ (π t).val

lemma card_aPosSetK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    (aPosSetK π).card = k := by
  have hbij : (aPosSetK π).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun t ht => ⟨(π t).val - (nB + nC), by
      have := (Finset.mem_filter.mp ht).2; have := (π t).isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ h => by
        have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact π.injective (Fin.ext (by omega)))
      (fun l _ => ⟨π.symm ⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
  simpa using hbij

/-- Strictly increasing enumeration of `A` positions in `π`. -/
noncomputable def aPosK {k nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + k))) :
    Fin k ↪o Fin (nB + nC + k) :=
  (aPosSetK π).orderEmbOfFin (card_aPosSetK π)

/-- Gap index `g : Fin (nB + nC)` into which the `i`-th `A` step of `π` falls (cyclically before
`bcPosK π g`). -/
noncomputable def gapOfAK {k nB nC : ℕ} [NeZero (nB + nC)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (i : Fin k) : Fin (nB + nC) :=
  Fin.ofNat (nB + nC) ((bcPosSetK π).filter (· < aPosK π i)).card

private lemma val_neg_one {n : ℕ} [NeZero n] : (-1 : Fin n).val = n - 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases h1 : n = 1
  · have hlt := (-1 : Fin n).isLt; omega
  · rw [Fin.val_neg]
    have h1ne : (1 : Fin n) ≠ 0 := fun h => by
      have hv : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have h0 := congrArg Fin.val h; rw [hv, Fin.val_zero] at h0; omega
    rw [ite_eq_right h1ne, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- For a rooted `π` with `(π 0).val < nB + nC`, the triple
`(subPermBCK π, gapOfAK π, upperSubPerm π)` uniquely determines `π`. -/
lemma rooted_permK_eq_of_data {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    {π₁ π₂ : Equiv.Perm (Fin (nB + nC + k))}
    (h0₁ : (π₁ 0).val < nB + nC) (h0₂ : (π₂ 0).val < nB + nC)
    (hBC : subPermBCK π₁ = subPermBCK π₂)
    (hgap : gapOfAK π₁ = gapOfAK π₂)
    (hA : upperSubPerm (p := nB + nC) (q := k) π₁ = upperSubPerm (p := nB + nC) (q := k) π₂) :
    π₁ = π₂ := by
  classical
  -- Step 1: for any rooted `π`, `(aPosK π i).val = c_i + i.val`:
  have haPos_val : ∀ (π : Equiv.Perm (Fin (nB + nC + k))) (h0 : (π 0).val < nB + nC) (i : Fin k),
      (aPosK π i).val =
        (if gapOfAK π i = 0 then nB + nC else (gapOfAK π i).val) + i.val := by
    intro π h0 i
    let t := aPosK π i
    have htA : t ∈ aPosSetK π := (aPosSetK π).orderEmbOfFin_mem (card_aPosSetK π) i
    have ht_pos : 0 < t.val := by
      by_contra hle; have ht0 : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hge := (Finset.mem_filter.mp htA).2
      rw [ht0] at hge; omega
    -- Count all `u < t`: equals `|bcPosSetK ∩ (< t)| + |aPosSetK ∩ (< t)|`:
    have hsplit : (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t) =
        ((bcPosSetK π).filter (· < t)) ∪ ((aPosSetK π).filter (· < t)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        bcPosSetK, aPosSetK]
      omega
    have hdisj : Disjoint ((bcPosSetK π).filter (· < t)) ((aPosSetK π).filter (· < t)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    have htot : (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t).card = t.val := by
      have hbij : (Finset.univ.filter fun u : Fin (nB + nC + k) => u < t).card =
          (Finset.range t.val).card := by
        refine Finset.card_bij (fun u _ => u.val)
          (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      simpa using hbij
    have ha_before : ((aPosSetK π).filter (· < t)).card = i.val := by
      have hbij : ((aPosSetK π).filter (· < t)).card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun u hu => ?_) ?_ ?_ ?_
        · have hu' : u ∈ Set.range (aPosK π) := by
            rw [aPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu).1
          exact (Classical.choose hu').val
        · intro u hu
          have hu' : u ∈ Set.range (aPosK π) := by
            rw [aPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu).1
          have hlt' : aPosK π (Classical.choose hu') < aPosK π i := by
            rw [Classical.choose_spec hu']; exact (Finset.mem_filter.mp hu).2
          exact Finset.mem_range.mpr ((aPosK π).lt_iff_lt.mp hlt')
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1' : u₁ ∈ Set.range (aPosK π) := by
            rw [aPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu₁).1
          have h2' : u₂ ∈ Set.range (aPosK π) := by
            rw [aPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu₂).1
          rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
        · intro m hm
          rw [Finset.mem_range] at hm
          let j : Fin k := ⟨m, by omega⟩
          refine ⟨aPosK π j, Finset.mem_filter.mpr
            ⟨(aPosSetK π).orderEmbOfFin_mem (card_aPosSetK π) j, (aPosK π).lt_iff_lt.mpr hm⟩, ?_⟩
          have hj' : aPosK π j ∈ Set.range (aPosK π) := ⟨j, rfl⟩
          have hce : Classical.choose hj' = j := (aPosK π).injective (Classical.choose_spec hj')
          simp [j]
      simpa using hbij
    let c := ((bcPosSetK π).filter (· < t)).card
    have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, ht_pos⟩⟩
    have hc_le : c ≤ nB + nC := by
      calc c ≤ (bcPosSetK π).card := Finset.card_filter_le _ _
        _ = nB + nC := card_bcPosSetK π
    have hc_eq : c = if gapOfAK π i = 0 then nB + nC else (gapOfAK π i).val := by
      have hm_pos : 0 < nB + nC := NeZero.pos (nB + nC)
      by_cases hfull : c = nB + nC
      · have hg0 : gapOfAK π i = 0 := by
          ext; simp only [gapOfAK, Fin.val_ofNat, Fin.val_zero]
          change c % (nB + nC) = 0; rw [hfull, Nat.mod_self]
        simp [hg0, hfull]
      · have hlt : c < nB + nC := by omega
        have hg_val : (gapOfAK π i).val = c := by
          simp only [gapOfAK, Fin.val_ofNat]
          change c % (nB + nC) = c; exact Nat.mod_eq_of_lt hlt
        have hg_ne0 : gapOfAK π i ≠ 0 := fun h => by
          have := congrArg Fin.val h; rw [hg_val] at this; simp at this; omega
        simp [hg_ne0, hg_val]
    rw [← htot, hsplit, Finset.card_union_of_disjoint hdisj, ha_before]
    exact congrArg (· + i.val) hc_eq
  -- Step 2: `aPosSetK π₁ = aPosSetK π₂`:
  have hS_eq : aPosSetK π₁ = aPosSetK π₂ := by
    have hrange1 : (aPosSetK π₁ : Set (Fin (nB + nC + k))) = Set.range (aPosK π₁) :=
      (Finset.range_orderEmbOfFin (aPosSetK π₁) (card_aPosSetK π₁)).symm
    have hrange2 : (aPosSetK π₂ : Set (Fin (nB + nC + k))) = Set.range (aPosK π₂) :=
      (Finset.range_orderEmbOfFin (aPosSetK π₂) (card_aPosSetK π₂)).symm
    have haPos_eq : aPosK π₁ = aPosK π₂ := by
      ext i
      rw [haPos_val π₁ h0₁ i, haPos_val π₂ h0₂ i, hgap]
    rw [← Finset.coe_inj, hrange1, hrange2, haPos_eq]
  -- Step 3: conclude `π₁ = π₂` via `mergePerm_eq_self`!
  have hm1 := mergePerm_eq_self (p := nB + nC) (q := k) π₁
  have hm2 := mergePerm_eq_self (p := nB + nC) (q := k) π₂
  have hS_eq' : (Finset.univ.filter fun t : Fin (nB + nC + k) => nB + nC ≤ (π₁ t).val) =
      (Finset.univ.filter fun t : Fin (nB + nC + k) => nB + nC ≤ (π₂ t).val) := hS_eq
  rw [← hm1, ← hm2]
  have hsub : ∀ (S₁ S₂ : Finset (Fin (nB + nC + k))) (hS : S₁ = S₂)
      (h1 : S₁.card = k) (h2 : S₂.card = k)
      (σL₁ σL₂ : Equiv.Perm (Fin (nB + nC))) (hL : σL₁ = σL₂)
      (σU₁ σU₂ : Equiv.Perm (Fin k)) (hU : σU₁ = σU₂),
      mergePerm S₁ h1 σL₁ σU₁ = mergePerm S₂ h2 σL₂ σU₂ := by
    rintro S _ rfl _ _ σL _ rfl σU _ rfl; rfl
  exact hsub _ _ hS_eq' _ _ _ _ hBC _ _ hA

/-- `g ∈ image (gapOfAK π)` iff the cyclic predecessor of `bcPosK π g` is an `A`-step. -/
lemma mem_image_gapOfAK_iff {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (h0 : (π 0).val < nB + nC) (g : Fin (nB + nC)) :
    g ∈ Finset.univ.image (gapOfAK π) ↔ nB + nC ≤ (π (bcPosK π g - 1)).val := by
  classical
  have hm_pos : 0 < nB + nC := NeZero.pos (nB + nC)
  have hbc0 : bcPosK π 0 = 0 := by
    have h0mem : (0 : Fin (nB + nC + k)) ∈ bcPosSetK π :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    obtain ⟨j, hj⟩ : (0 : Fin (nB + nC + k)) ∈ Set.range (bcPosK π) := by
      rw [bcPosK, Finset.range_orderEmbOfFin]; exact h0mem
    have hj0 : j = 0 := by
      by_contra hne
      have hlt : (0 : Fin (nB + nC)) < j := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
      have := (bcPosK π).lt_iff_lt.mpr hlt
      rw [hj] at this; exact absurd this (Fin.not_lt_zero _)
    rwa [hj0] at hj
  -- Helper: `c(bcPosK π j) = j.val`:
  -- `c(bcPosK π j) = j.val`.
  have hcnt_bc : ∀ j : Fin (nB + nC), ((bcPosSetK π).filter (· < bcPosK π j)).card = j.val := by
    intro j
    have hbij : ((bcPosSetK π).filter (· < bcPosK π j)).card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun u hu => ?_) ?_ ?_ ?_
      · have hu' : u ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu).1
        exact (Classical.choose hu').val
      · intro u hu
        have hu' : u ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu).1
        have hlt' : bcPosK π (Classical.choose hu') < bcPosK π j := by
          rw [Classical.choose_spec hu']; exact (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr ((bcPosK π).lt_iff_lt.mp hlt')
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1' : u₁ ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu₁).1
        have h2' : u₂ ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hu₂).1
        rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
      · intro m hm
        rw [Finset.mem_range] at hm
        let j' : Fin (nB + nC) := ⟨m, by omega⟩
        refine ⟨bcPosK π j', Finset.mem_filter.mpr
          ⟨(bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) j', (bcPosK π).lt_iff_lt.mpr hm⟩, ?_⟩
        have hj' : bcPosK π j' ∈ Set.range (bcPosK π) := ⟨j', rfl⟩
        have hce : Classical.choose hj' = j' := (bcPosK π).injective (Classical.choose_spec hj')
        simp [j']
    simpa using hbij
  constructor
  · intro hg
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hg
    let t := aPosK π i
    have htA : t ∈ aPosSetK π := (aPosSetK π).orderEmbOfFin_mem (card_aPosSetK π) i
    have ht_pos : 0 < t.val := by
      by_contra hle; have ht0 : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hge := (Finset.mem_filter.mp htA).2; rw [ht0] at hge; omega
    let c := ((bcPosSetK π).filter (· < t)).card
    have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, ht_pos⟩⟩
    have hc_le : c ≤ nB + nC := by
      calc c ≤ (bcPosSetK π).card := Finset.card_filter_le _ _
        _ = nB + nC := card_bcPosSetK π
    by_cases hg0 : g = 0
    · subst hg0
      have hc_full : c = nB + nC := by
        have hv : c % (nB + nC) = 0 := by
          have := congrArg Fin.val hi; simp only [gapOfAK, Fin.val_ofNat, Fin.val_zero] at this
          exact this
        by_contra hne; have hlt : c < nB + nC := by omega
        rw [Nat.mod_eq_of_lt hlt] at hv; omega
      rw [hbc0, zero_sub]
      by_contra hlt; push Not at hlt
      have hmem : (-1 : Fin (nB + nC + k)) ∈ bcPosSetK π :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hfilt_eq : (bcPosSetK π).filter (· < t) = bcPosSetK π :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [card_bcPosSetK]; exact hc_full.ge)
      have hmem' : (-1 : Fin (nB + nC + k)) ∈ (bcPosSetK π).filter (· < t) := by
        rw [hfilt_eq]; exact hmem
      have hlt_t : (-1 : Fin (nB + nC + k)) < t := (Finset.mem_filter.mp hmem').2
      have hval_neg1 : (-1 : Fin (nB + nC + k)).val = nB + nC + k - 1 := val_neg_one
      have : (-1 : Fin (nB + nC + k)).val < t.val := hlt_t
      have := t.isLt; omega
    · have hg_pos : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
      have hc_eq : c = g.val := by
        have hne_full : c ≠ nB + nC := by
          intro hfull; apply hg0; rw [← hi]; ext
          simp only [gapOfAK, Fin.val_ofNat, Fin.val_zero]
          change c % (nB + nC) = 0; rw [hfull, Nat.mod_self]
        have hlt : c < nB + nC := by omega
        have hv : c % (nB + nC) = g.val := by
          have := congrArg Fin.val hi; simp only [gapOfAK, Fin.val_ofNat] at this; exact this
        rwa [Nat.mod_eq_of_lt hlt] at hv
      -- `bcPosK π (g - 1) < t < bcPosK π g`:
      have ht_lt_g : t < bcPosK π g := by
        by_contra hge; push Not at hge
        have hsub : (bcPosSetK π).filter (· < bcPosK π g) ⊆ (bcPosSetK π).filter (· < t) := by
          intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hge⟩
        have hne_eq : bcPosK π g ≠ t := fun h => by
          have h1 : (π (bcPosK π g)).val < nB + nC :=
            (Finset.mem_filter.mp ((bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) g)).2
          have h2 := (Finset.mem_filter.mp htA).2
          rw [h] at h1; omega
        have hss : (bcPosSetK π).filter (· < bcPosK π g) ⊂ (bcPosSetK π).filter (· < t) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          exact ⟨bcPosK π g, Finset.mem_filter.mpr
            ⟨(bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) g, lt_of_le_of_ne hge hne_eq⟩,
            by simp⟩
        have hcard_lt := Finset.card_lt_card hss
        rw [hcnt_bc g] at hcard_lt; change g.val < c at hcard_lt; omega
      have hprev_lt_t : bcPosK π (g - 1) < t := by
        have hg1_val : (g - 1).val = g.val - 1 := by
          have h1v : (1 : Fin (nB + nC)).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          rw [Fin.sub_def, h1v]; dsimp
          have : nB + nC - 1 + g.val = (nB + nC) + (g.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        by_contra hge; push Not at hge
        have hsub : (bcPosSetK π).filter (· < t) ⊆ (bcPosSetK π).filter (· < bcPosK π (g - 1)) := by
          intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hge⟩
        have hle := Finset.card_le_card hsub
        rw [hcnt_bc (g - 1), hg1_val] at hle; change c ≤ g.val - 1 at hle; omega
      -- Since `bcPosK π (g - 1) < t < bcPosK π g`, `bcPosK π g - 1` cannot be in `bcPosSetK π`!
      by_contra hlt; push Not at hlt
      have hmem : bcPosK π g - 1 ∈ bcPosSetK π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      obtain ⟨j, hj⟩ : bcPosK π g - 1 ∈ Set.range (bcPosK π) := by
        rw [bcPosK, Finset.range_orderEmbOfFin]; exact hmem
      have hpos_g : 0 < (bcPosK π g).val := by
        have : t.val < (bcPosK π g).val := ht_lt_g; omega
      have hsub_val : (bcPosK π g - 1).val = (bcPosK π g).val - 1 := by
        have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
        rw [Fin.sub_def, h1v]; dsimp
        have : nB + nC + k - 1 + (bcPosK π g).val =
            (nB + nC + k) + ((bcPosK π g).val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
      have hj_lt_g : j < g :=
        (bcPosK π).lt_iff_lt.mp (by rw [hj]; change (bcPosK π g - 1).val < _; omega)
      have hprev_lt_j : g - 1 < j := (bcPosK π).lt_iff_lt.mp (by
        rw [hj]; change (bcPosK π (g - 1)).val < (bcPosK π g - 1).val
        have : (bcPosK π (g - 1)).val < t.val := hprev_lt_t
        have : t.val < (bcPosK π g).val := ht_lt_g
        omega)
      have hg1_val : (g - 1).val = g.val - 1 := by
        have h1v : (1 : Fin (nB + nC)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.sub_def, h1v]; dsimp
        have : nB + nC - 1 + g.val = (nB + nC) + (g.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have : (g - 1).val < j.val := hprev_lt_j
      have : j.val < g.val := hj_lt_g
      omega
  · intro hA
    have hmemA : bcPosK π g - 1 ∈ aPosSetK π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
    obtain ⟨i, hi⟩ : bcPosK π g - 1 ∈ Set.range (aPosK π) := by
      rw [aPosK, Finset.range_orderEmbOfFin]; exact hmemA
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [gapOfAK, hi]
    by_cases hg0 : g = 0
    · subst hg0
      rw [hbc0, zero_sub]
      have hfilt_eq : (bcPosSetK π).filter (· < (-1 : Fin (nB + nC + k))) = bcPosSetK π := by
        ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hu
        have hne : u ≠ -1 := fun h => by
          have h1 := (Finset.mem_filter.mp hu).2
          rw [h] at h1; rw [hbc0, zero_sub] at hA; omega
        have hval_neg1 : (-1 : Fin (nB + nC + k)).val = nB + nC + k - 1 := val_neg_one
        change u.val < (-1 : Fin (nB + nC + k)).val
        have := u.isLt; have : u.val ≠ (-1 : Fin (nB + nC + k)).val := fun h => hne (Fin.ext h)
        omega
      rw [hfilt_eq, card_bcPosSetK]; ext; simp
    · have hg_pos : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
      have hpos_g : 0 < (bcPosK π g).val := by
        have hlt0 : (0 : Fin (nB + nC)) < g := hg_pos
        have := (bcPosK π).lt_iff_lt.mpr hlt0
        rw [hbc0] at this; exact this
      have hsub_val : (bcPosK π g - 1).val = (bcPosK π g).val - 1 := by
        have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
        rw [Fin.sub_def, h1v]; dsimp
        have : nB + nC + k - 1 + (bcPosK π g).val =
            (nB + nC + k) + ((bcPosK π g).val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
      have hfilt_eq : (bcPosSetK π).filter (· < bcPosK π g - 1) =
          (bcPosSetK π).filter (· < bcPosK π g) := by
        ext u; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hu
        have hne : u ≠ bcPosK π g - 1 := fun h => by
          have h1 := (Finset.mem_filter.mp hu).2; rw [h] at h1; omega
        change u.val < (bcPosK π g - 1).val ↔ u.val < (bcPosK π g).val
        have : u.val ≠ (bcPosK π g - 1).val := fun h => hne (Fin.ext h)
        omega
      rw [hfilt_eq, hcnt_bc g]
      ext; simp

/-- `threeRayTransCountK k nB nC π 2 0` (`n_AB`) equals `|{g ∈ U | (σ g).val < nB}|`. -/
lemma transCountK_AB_eq_card_usedGaps_B {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (h0 : (π 0).val < nB + nC) :
    threeRayTransCountK k nB nC π 2 0 =
      ((Finset.univ.image (gapOfAK π)).filter fun g : Fin (nB + nC) =>
        (subPermBCK π g).val < nB).card := by
  classical
  have hsub_val : ∀ g : Fin (nB + nC), (subPermBCK π g).val = (π (bcPosK π g)).val :=
    fun _ => rfl
  unfold threeRayTransCountK
  symm
  refine Finset.card_bij (fun g _ => bcPosK π g - 1) ?_ ?_ ?_
  · intro g hg
    have ⟨hgU, hgB⟩ := Finset.mem_filter.mp hg
    have hA : nB + nC ≤ (π (bcPosK π g - 1)).val := (mem_image_gapOfAK_iff π h0 g).mp hgU
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [threeRayTypeK, show ¬ (π (bcPosK π g - 1)).val < nB by omega,
        show ¬ (π (bcPosK π g - 1)).val < nB + nC by omega]
    · rw [sub_add_cancel]; simp [threeRayTypeK, (hsub_val g) ▸ hgB]
  · intro g₁ _ g₂ _ heq
    exact (bcPosK π).injective (sub_left_inj.mp heq)
  · intro t ht
    have ⟨hA, hB⟩ := (Finset.mem_filter.mp ht).2
    have hlt_nB : (π (t + 1)).val < nB := by
      by_contra hge; simp only [threeRayTypeK, hge, ↓reduceIte] at hB
      split_ifs at hB <;> cases hB
    have hge_bc : nB + nC ≤ (π t).val := by
      by_contra hlt; push Not at hlt
      by_cases h1 : (π t).val < nB
      · simp only [threeRayTypeK, h1, ↓reduceIte] at hA; cases hA
      · simp only [threeRayTypeK, h1, hlt, ↓reduceIte] at hA; cases hA
    have hmem : t + 1 ∈ bcPosSetK π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨g, hg⟩ : t + 1 ∈ Set.range (bcPosK π) := by
      rw [bcPosK, Finset.range_orderEmbOfFin]; exact hmem
    have htg : bcPosK π g - 1 = t := by rw [hg]; simp
    refine ⟨g, Finset.mem_filter.mpr ⟨(mem_image_gapOfAK_iff π h0 g).mpr (htg.symm ▸ hge_bc), ?_⟩,
      htg⟩
    rw [hsub_val g, hg]; exact hlt_nB

/-- `threeRayTransCountK k nB nC π 0 2` (`n_BA`) equals `|{g ∈ U | (σ (g - 1)).val < nB}|`. -/
lemma transCountK_BA_eq_card_usedGaps_B {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (π : Equiv.Perm (Fin (nB + nC + k))) (h0 : (π 0).val < nB + nC) :
    threeRayTransCountK k nB nC π 0 2 =
      ((Finset.univ.image (gapOfAK π)).filter fun g : Fin (nB + nC) =>
        (subPermBCK π (g - 1)).val < nB).card := by
  classical
  have hsub_val : ∀ g : Fin (nB + nC), (subPermBCK π g).val = (π (bcPosK π g)).val :=
    fun _ => rfl
  -- Helper: `g ∈ U ↔ nB + nC ≤ (π (bcPosK π (g - 1) + 1)).val`:
  have hnext_A : ∀ g : Fin (nB + nC),
      g ∈ Finset.univ.image (gapOfAK π) ↔ nB + nC ≤ (π (bcPosK π (g - 1) + 1)).val := by
    intro g
    rw [mem_image_gapOfAK_iff π h0 g]
    -- `bcPosK π (g - 1) + 1 = bcPosK π g` iff there is no `A`-step between them!
    have hiff_eq : bcPosK π (g - 1) + 1 = bcPosK π g ↔
        (π (bcPosK π (g - 1) + 1)).val < nB + nC := by
      constructor
      · intro h; rw [h]
        exact (Finset.mem_filter.mp ((bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) g)).2
      · intro hlt
        have hmem : bcPosK π (g - 1) + 1 ∈ bcPosSetK π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        obtain ⟨j, hj⟩ : bcPosK π (g - 1) + 1 ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact hmem
        have hbc0 : bcPosK π 0 = 0 := by
          have h0mem : (0 : Fin (nB + nC + k)) ∈ bcPosSetK π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          obtain ⟨j0, hj0⟩ : (0 : Fin (nB + nC + k)) ∈ Set.range (bcPosK π) := by
            rw [bcPosK, Finset.range_orderEmbOfFin]; exact h0mem
          have : j0 = 0 := by
            by_contra hne
            have hlt0 : (0 : Fin (nB + nC)) < j0 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            have := (bcPosK π).lt_iff_lt.mpr hlt0
            rw [hj0] at this; exact absurd this (Fin.not_lt_zero _)
          rwa [this] at hj0
        by_cases hwrap : (bcPosK π (g - 1)).val + 1 = nB + nC + k
        · have hadd0 : bcPosK π (g - 1) + 1 = 0 := by
            ext; rw [Fin.val_add]
            by_cases h1eq : nB + nC + k = 1
            · simp [h1eq, Nat.mod_one]
            · have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
                rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (bcPosK π (g - 1)).isLt; omega)]
              rw [h1v, hwrap, Nat.mod_self]; rfl
          have hg0 : g = 0 := by
            by_contra hne
            have hlt_g : g - 1 < g := by
              have hgp : 0 < g.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              have h1v : (1 : Fin (nB + nC)).val = 1 := by
                rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
              change (g - 1).val < g.val; rw [Fin.sub_def, h1v]; dsimp
              have : nB + nC - 1 + g.val = (nB + nC) + (g.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            have := (bcPosK π).lt_iff_lt.mpr hlt_g
            have := (bcPosK π g).isLt; omega
          rw [hadd0, hg0, hbc0]
        · have hadd_val : (bcPosK π (g - 1) + 1).val = (bcPosK π (g - 1)).val + 1 := by
            have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (bcPosK π (g - 1)).isLt; omega)]
            rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by have := (bcPosK π (g - 1)).isLt; omega)]
          have hj_gt : g - 1 < j := (bcPosK π).lt_iff_lt.mp (by
            rw [hj]; change (bcPosK π (g - 1)).val < _; omega)
          have hgj : j = g := by
            by_cases hg0 : g = 0
            · exfalso
              have hlast : (g - 1).val = nB + nC - 1 := by rw [hg0, zero_sub]; exact val_neg_one
              have : (g - 1).val < j.val := hj_gt
              have := j.isLt; omega
            · have hgp : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
              have hg1_val : (g - 1).val = g.val - 1 := by
                have h1v : (1 : Fin (nB + nC)).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                rw [Fin.sub_def, h1v]; dsimp
                have : nB + nC - 1 + g.val = (nB + nC) + (g.val - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have hle : g ≤ j := by
                change g.val ≤ j.val; have : (g - 1).val < j.val := hj_gt; omega
              rcases eq_or_lt_of_le hle with rfl | hlt_gj
              · rfl
              · exfalso
                have h1 := (bcPosK π).lt_iff_lt.mpr
                  (show g - 1 < g by change (g - 1).val < g.val; omega)
                have h2 := (bcPosK π).lt_iff_lt.mpr hlt_gj
                rw [hj] at h2
                have : (bcPosK π (g - 1)).val < (bcPosK π g).val := h1
                have : (bcPosK π g).val < (bcPosK π (g - 1) + 1).val := h2
                omega
          rw [← hj, hgj]
    have hiff_eq2 : bcPosK π (g - 1) + 1 = bcPosK π g ↔ (π (bcPosK π g - 1)).val < nB + nC := by
      constructor
      · intro h
        have : bcPosK π g - 1 = bcPosK π (g - 1) := by rw [← h, add_sub_cancel_right]
        rw [this]
        exact (Finset.mem_filter.mp ((bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) (g - 1))).2
      · intro hlt
        have hmem : bcPosK π g - 1 ∈ bcPosSetK π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        obtain ⟨j, hj⟩ : bcPosK π g - 1 ∈ Set.range (bcPosK π) := by
          rw [bcPosK, Finset.range_orderEmbOfFin]; exact hmem
        have hbc0 : bcPosK π 0 = 0 := by
          have h0mem : (0 : Fin (nB + nC + k)) ∈ bcPosSetK π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          obtain ⟨j0, hj0⟩ : (0 : Fin (nB + nC + k)) ∈ Set.range (bcPosK π) := by
            rw [bcPosK, Finset.range_orderEmbOfFin]; exact h0mem
          have : j0 = 0 := by
            by_contra hne
            have hlt0 : (0 : Fin (nB + nC)) < j0 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            have := (bcPosK π).lt_iff_lt.mpr hlt0
            rw [hj0] at this; exact absurd this (Fin.not_lt_zero _)
          rwa [this] at hj0
        by_cases hg0 : g = 0
        · subst hg0
          have hlast_j : j = -1 := by
            have hval_neg1 : (-1 : Fin (nB + nC + k)).val = nB + nC + k - 1 := val_neg_one
            by_contra hne
            have hlt_j : j < (-1 : Fin (nB + nC)) := by
              have hvn : (-1 : Fin (nB + nC)).val = nB + nC - 1 := val_neg_one
              change j.val < (-1 : Fin (nB + nC)).val
              have := j.isLt; have : j.val ≠ (-1 : Fin (nB + nC)).val := fun h => hne (Fin.ext h)
              omega
            have := (bcPosK π).lt_iff_lt.mpr hlt_j
            rw [hj, hbc0, zero_sub] at this
            have := (bcPosK π (-1)).isLt; omega
          rw [zero_sub, ← hlast_j, hj, hbc0, zero_sub, neg_add_cancel]
        · have hgp : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
          have hpos_g : 0 < (bcPosK π g).val := by
            have hlt0 : (0 : Fin (nB + nC)) < g := hgp
            have := (bcPosK π).lt_iff_lt.mpr hlt0; rwa [hbc0] at this
          have hsub_val : (bcPosK π g - 1).val = (bcPosK π g).val - 1 := by
            have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
            rw [Fin.sub_def, h1v]; dsimp
            have : nB + nC + k - 1 + (bcPosK π g).val =
                (nB + nC + k) + ((bcPosK π g).val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (bcPosK π g).isLt; omega)]
          have hj_lt : j < g := (bcPosK π).lt_iff_lt.mp
            (by rw [hj]; change (bcPosK π g - 1).val < _; omega)
          have hg1_val : (g - 1).val = g.val - 1 := by
            have h1v : (1 : Fin (nB + nC)).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            rw [Fin.sub_def, h1v]; dsimp
            have : nB + nC - 1 + g.val = (nB + nC) + (g.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hjeq : j = g - 1 := by
            have hle : j ≤ g - 1 := by
              change j.val ≤ (g - 1).val; have : j.val < g.val := hj_lt; omega
            rcases eq_or_lt_of_le hle with rfl | hlt_jg
            · rfl
            · exfalso
              have h1 := (bcPosK π).lt_iff_lt.mpr hlt_jg
              have h2 := (bcPosK π).lt_iff_lt.mpr
                (show g - 1 < g by change (g - 1).val < g.val; omega)
              rw [hj] at h1
              have : (bcPosK π g - 1).val < (bcPosK π (g - 1)).val := h1
              have : (bcPosK π (g - 1)).val < (bcPosK π g).val := h2
              omega
          rw [← hjeq, hj, sub_add_cancel]
    constructor
    · intro h1; by_contra hlt; push Not at hlt
      have := hiff_eq2.mp (hiff_eq.mpr hlt); omega
    · intro h1; by_contra hlt; push Not at hlt
      have := hiff_eq.mp (hiff_eq2.mpr hlt); omega
  unfold threeRayTransCountK
  symm
  refine Finset.card_bij (fun g _ => bcPosK π (g - 1)) ?_ ?_ ?_
  · intro g hg
    have ⟨hgU, hgB⟩ := Finset.mem_filter.mp hg
    have hA : nB + nC ≤ (π (bcPosK π (g - 1) + 1)).val := (hnext_A g).mp hgU
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [threeRayTypeK, (hsub_val (g - 1)) ▸ hgB]
    · simp [threeRayTypeK, show ¬ (π (bcPosK π (g - 1) + 1)).val < nB by omega,
        show ¬ (π (bcPosK π (g - 1) + 1)).val < nB + nC by omega]
  · intro g₁ _ g₂ _ heq
    exact sub_left_inj.mp ((bcPosK π).injective heq)
  · intro t ht
    have ⟨hB, hA⟩ := (Finset.mem_filter.mp ht).2
    have hlt_nB : (π t).val < nB := by
      by_contra hge; simp only [threeRayTypeK, hge, ↓reduceIte] at hB
      split_ifs at hB <;> cases hB
    have hge_bc : nB + nC ≤ (π (t + 1)).val := by
      by_contra hlt; push Not at hlt
      by_cases h1 : (π (t + 1)).val < nB
      · simp only [threeRayTypeK, h1, ↓reduceIte] at hA; cases hA
      · simp only [threeRayTypeK, h1, hlt, ↓reduceIte] at hA; cases hA
    have hmem : t ∈ bcPosSetK π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨g', hg'⟩ : t ∈ Set.range (bcPosK π) := by
      rw [bcPosK, Finset.range_orderEmbOfFin]; exact hmem
    refine ⟨g' + 1, Finset.mem_filter.mpr ⟨(hnext_A (g' + 1)).mpr ?_, ?_⟩, ?_⟩
    · rw [add_sub_cancel_right, hg']; exact hge_bc
    · rw [add_sub_cancel_right, hsub_val g', hg']; exact hlt_nB
    · rw [add_sub_cancel_right, hg']

/-- For any generic `(a, b, c)` and `σ : Equiv.Perm (Fin (nB + nC))`, the unique global minimum
`g_min` of `gapHeight (residualSteps b c σ)` is a `CB`-gap that belongs to `image (gapOfAK π)`
for EVERY `π ∈ e2FiberK hk s σ`. -/
lemma min_gapHeight_mem_usedGapsK {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (hk : 3 ≤ k)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c)
    (σ : Equiv.Perm (Fin (nB + nC)))
    (g_min : Fin (nB + nC))
    (hmin : ∀ g, gapHeight (residualSteps b c σ) g_min ≤ gapHeight (residualSteps b c σ) g)
    {π : Equiv.Perm (Fin (nB + nC + k))}
    (hπ : π ∈ e2FiberK hk (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum) σ) :
    g_min ∈ Finset.univ.image (gapOfAK π) := by
  classical
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have ⟨h0, hσ, hE2⟩ := (Finset.mem_filter.mp hπ).2
  -- Step 1: `(s.waypoint π (bcPosK π g).val).2 = gapHeight (residualSteps b c σ) g` for all `g`:
  have hwp_bc : ∀ g : Fin (nB + nC),
      (s.waypoint π (bcPosK π g).val).2 = gapHeight (residualSteps b c σ) g := by
    intro g
    have hwp_sum : ∀ m : ℕ, m ≤ nB + nC + k →
        (s.waypoint π m).2 =
          ∑ t ∈ Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m, (s.steps (π t)).2 := by
      intro m; induction m with
      | zero => intro _; simp [StepList.waypoint_zero]
      | succ m ih =>
        intro hm
        rw [s.waypoint_succ π ⟨m, by omega⟩, Prod.snd_add, ih (by omega)]
        have hfilt : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m + 1) =
            insert ⟨m, by omega⟩
              (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < m) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [hwp_sum (bcPosK π g).val (le_of_lt (bcPosK π g).isLt)]
    have hzero : ∑ t ∈
        (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val).filter
        (fun t => t ∉ bcPosSetK π), (s.steps (π t)).2 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ (π t).val < nB + nC := by
        have := (Finset.mem_filter.mp ht).2; simp [bcPosSetK] at this; omega
      simp [s, threeRayStepListK, hnot]
    have hsplit : (Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val) =
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val).filter
          (· ∈ bcPosSetK π)) ∪
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val).filter
          (· ∉ bcPosSetK π)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val).filter
          (· ∈ bcPosSetK π))
        ((Finset.univ.filter fun t : Fin (nB + nC + k) => t.val < (bcPosK π g).val).filter
          (· ∉ bcPosSetK π)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    unfold gapHeight
    symm
    refine Finset.sum_bij (fun i _ => bcPosK π i) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < g.val := (Finset.mem_filter.mp hi).2
      have hlt : bcPosK π i < bcPosK π g := (bcPosK π).lt_iff_lt.mpr hilt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        (bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) i⟩
    · intro _ _ _ _ h; exact (bcPosK π).injective h
    · intro t ht
      have htT : t ∈ bcPosSetK π := (Finset.mem_filter.mp ht).2
      have htlt : t < bcPosK π g := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨i, hi⟩ : t ∈ Set.range (bcPosK π) := by
        rw [bcPosK, Finset.range_orderEmbOfFin]; exact htT
      have hilt : i < g := (bcPosK π).lt_iff_lt.mp (hi.symm ▸ htlt)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, hi⟩
    · intro i _
      have hmem : bcPosK π i ∈ bcPosSetK π := (bcPosSetK π).orderEmbOfFin_mem (card_bcPosSetK π) i
      have hlt_bc : (π (bcPosK π i)).val < nB + nC := (Finset.mem_filter.mp hmem).2
      have hsub_val : (σ i).val = (π (bcPosK π i)).val := by
        rw [← hσ]; rfl
      simp only [residualSteps, s, threeRayStepListK, hlt_bc, ↓reduceDIte]
      have hfin : σ i = ⟨(π (bcPosK π i)).val, hlt_bc⟩ := Fin.ext hsub_val
      rw [hfin]
  -- Step 2: `gapHeight (residualSteps b c σ)` is injective (distinct values) by `hgen.bc_ne`:
  have huniq_min : ∀ g : Fin (nB + nC),
      gapHeight (residualSteps b c σ) g ≤ gapHeight (residualSteps b c σ) g_min → g = g_min := by
    intro g hle
    have heq : gapHeight (residualSteps b c σ) g = gapHeight (residualSteps b c σ) g_min :=
      le_antisymm hle (hmin g)
    by_contra hne
    -- Difference of `gapHeight` between `g` and `g_min` is a proper nonempty subset sum:
    have hne_val : g.val ≠ g_min.val := fun h => hne (Fin.ext h)
    obtain ⟨g₁, g₂, hlt, heq'⟩ :
        ∃ g₁ g₂ : Fin (nB + nC), g₁.val < g₂.val ∧
          gapHeight (residualSteps b c σ) g₁ = gapHeight (residualSteps b c σ) g₂ := by
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact ⟨g, g_min, h, heq⟩
      · exact ⟨g_min, g, h, heq.symm⟩
    let I : Finset (Fin (nB + nC)) :=
      Finset.univ.filter fun i => g₁.val ≤ i.val ∧ i.val < g₂.val
    let S : Finset (Fin (nB + nC)) := I.image σ
    have hdiff : gapHeight (residualSteps b c σ) g₂ - gapHeight (residualSteps b c σ) g₁ =
        ∑ x ∈ S, zBC b c x := by
      have hsplit : (Finset.univ.filter fun i : Fin (nB + nC) => i.val < g₂.val) =
          (Finset.univ.filter fun i : Fin (nB + nC) => i.val < g₁.val) ∪ I := by
        ext i; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC) => i.val < g₁.val) I := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      unfold gapHeight
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [residualSteps, bcSteps, zBC]
      split_ifs <;> rfl
    have hsum0 : ∑ x ∈ S, zBC b c x = 0 := by linarith
    have hcardS : S.card = g₂.val - g₁.val := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hbij : I.card = (Finset.Ico g₁.val g₂.val).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rw [Finset.mem_Ico] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcardS, Finset.card_univ, Fintype.card_fin] at this
      have := g₂.isLt; omega
    let SB : Finset (Fin nB) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
    let SC : Finset (Fin nC) := Finset.univ.filter fun r => ⟨nB + r.val, by omega⟩ ∈ S
    have hsumS : ∑ x ∈ S, zBC b c x = (∑ l ∈ SB, b l) - (∑ r ∈ SC, c r) := by
      have hsplit : S = (S.filter fun x => x.val < nB) ∪ (S.filter fun x => ¬ x.val < nB) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun x => x.val < nB) (S.filter fun x => ¬ x.val < nB) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
      · refine Finset.sum_bij (fun x hx =>
          ⟨x.val - nB, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun x hx => by
            have h1 := (Finset.mem_filter.mp hx).1; have h2 := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert h1 using 1; ext; dsimp; omega)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r hr => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hr).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
    have hne_empty : SB ≠ ∅ ∨ SC ≠ ∅ := by
      obtain ⟨x, hx⟩ := hSne
      by_cases h1 : x.val < nB
      · left; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · right; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val - nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hx using 1; ext; dsimp; omega⟩⟩
    have hne_univ : SB ≠ Finset.univ ∨ SC ≠ Finset.univ := by
      by_contra hall; push Not at hall
      apply hSuniv; ext x; simp only [Finset.mem_univ, iff_true]
      by_cases h1 : x.val < nB
      · have : ⟨x.val, h1⟩ ∈ SB := by rw [hall.1]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp this).2
      · have : ⟨x.val - nB, by omega⟩ ∈ SC := by rw [hall.2]; exact Finset.mem_univ _
        have hm := (Finset.mem_filter.mp this).2; convert hm using 1; ext; dsimp; omega
    exact hgen.bc_ne SB SC hne_empty hne_univ (by linarith)
  -- Step 3: apply `cw_threeRayK_c1` to get `i_min` with `type(π i_min) = 2`, follow `A`-run to
  -- first `(B ∪ C)` step `bcPosK π g₀`, deduce `g₀ = g_min` and `π (bcPosK π g₀ - 1)` is `A`!
  obtain ⟨i_min, hmin_v, _, hminA⟩ :=
    cw_threeRayK_c1 (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hE2.1
  let D : Finset (Fin (nB + nC + k)) := Finset.univ.filter fun d =>
    0 < d.val ∧ (π (i_min + d)).val < nB + nC
  have hD_ne : D.Nonempty := by
    refine ⟨-i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hne0 : i_min ≠ 0 := by
        intro h0'; rw [h0'] at hminA
        by_cases h1 : (π 0).val < nB
        · simp [threeRayTypeK, h1] at hminA
        · simp [threeRayTypeK, h1, h0] at hminA
      exact Nat.pos_of_ne_zero fun h => (neg_ne_zero.mpr hne0) (Fin.ext h)
    · rw [add_neg_cancel]; exact h0
  let d := D.min' hD_ne
  have hd_mem : d ∈ D := D.min'_mem hD_ne
  have hd_pos : 0 < d.val := (Finset.mem_filter.mp hd_mem).2.1
  have hd_BC : (π (i_min + d)).val < nB + nC := (Finset.mem_filter.mp hd_mem).2.2
  have hall_A : ∀ m : ℕ, (hm : m < d.val) → nB + nC ≤ (π (i_min + ⟨m, by omega⟩)).val := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have h0eq : (⟨0, by omega⟩ : Fin (nB + nC + k)) = 0 := rfl
      rw [h0eq, add_zero]
      by_contra hlt; push Not at hlt
      by_cases h1 : (π i_min).val < nB
      · simp [threeRayTypeK, h1] at hminA
      · simp [threeRayTypeK, h1, hlt] at hminA
    · by_contra hlt; push Not at hlt
      have hmem : (⟨m, by omega⟩ : Fin (nB + nC + k)) ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hm0, hlt⟩
      exact absurd (D.min'_le _ hmem) (not_le.mpr hm)
  have hwp_step : ∀ t : Fin (nB + nC + k),
      (s.waypoint π (t + 1).val).2 = (s.waypoint π t.val).2 + (s.steps (π t)).2 := by
    intro t
    have h1v : (1 : Fin (nB + nC + k)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : t.val + 1 < nB + nC + k
    · have hv : (t + 1).val = t.val + 1 := by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π t]; rfl
    · have hlast : t.val + 1 = nB + nC + k := by omega
      have hv : (t + 1).val = 0 := by rw [Fin.val_add, h1v, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π t; rw [hlast, s.waypoint_self π] at hws
      rw [hv, s.waypoint_zero, hws]; rfl
  have hconst_v : ∀ m : ℕ, (hm : m ≤ d.val) →
      (s.waypoint π (i_min + ⟨m, by omega⟩).val).2 = (s.waypoint π i_min.val).2 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hadd : i_min + (⟨m + 1, by omega⟩ : Fin (nB + nC + k)) =
          (i_min + ⟨m, by omega⟩) + 1 := by
        have h1 : (⟨m + 1, by omega⟩ : Fin (nB + nC + k)) = ⟨m, by omega⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < nB + nC + k)]
        rw [h1, ← add_assoc]
      have hge := hall_A m (by omega)
      have hstep0 : (s.steps (π (i_min + ⟨m, by omega⟩))).2 = 0 := by
        simp [s, threeRayStepListK, show ¬ (π (i_min + ⟨m, by omega⟩)).val < nB + nC by omega]
      rw [hadd, hwp_step, hstep0, add_zero, ih (by omega)]
  have hd_v : (s.waypoint π (i_min + d).val).2 = (s.waypoint π i_min.val).2 := by
    simpa [Fin.eta] using hconst_v d.val le_rfl
  obtain ⟨g₀, hg₀⟩ : i_min + d ∈ Set.range (bcPosK π) := by
    rw [bcPosK, Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_BC⟩
  have hg₀_eq : g₀ = g_min := by
    apply huniq_min g₀
    rw [← hwp_bc g₀, ← hwp_bc g_min, hg₀, hd_v]
    exact hmin_v (bcPosK π g_min)
  rw [← hg₀_eq, mem_image_gapOfAK_iff π h0 g₀, hg₀]
  have hsub : i_min + d - 1 = i_min + ⟨d.val - 1, by omega⟩ := by
    have hd_eq : d = ⟨d.val - 1, by omega⟩ + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : d.val - 1 + 1 < nB + nC + k)]; omega
    conv_lhs => rw [hd_eq, ← add_assoc, add_sub_cancel_right]
  rw [hsub]; exact hall_A (d.val - 1) (by omega)

/-- Helper: number of functions `f : Fin k → Fin m` hitting `g₀` at some index and `S` at some
distinct index is at most `k * (k - 1) * S.card * m ^ (k - 2)`. -/
lemma card_fun_hit_two {k m : ℕ} (hk : 2 ≤ k) (g₀ : Fin m) (S : Finset (Fin m)) :
    (Finset.univ.filter fun f : Fin k → Fin m =>
      ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ f i₁ = g₀ ∧ f i₂ ∈ S).card ≤
      k * (k - 1) * S.card * m ^ (k - 2) := by
  classical
  let pairs := (Finset.univ : Finset (Fin k)).offDiag
  have hsub : (Finset.univ.filter fun f : Fin k → Fin m =>
      ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ f i₁ = g₀ ∧ f i₂ ∈ S) ⊆
      pairs.biUnion fun p => Finset.univ.filter fun f : Fin k → Fin m =>
        f p.1 = g₀ ∧ f p.2 ∈ S := by
    intro f hf
    obtain ⟨i₁, i₂, hne, h1, h2⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hterm : ∀ p ∈ pairs,
      (Finset.univ.filter fun f : Fin k → Fin m => f p.1 = g₀ ∧ f p.2 ∈ S).card =
        S.card * m ^ (k - 2) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    let rest : Finset (Fin k) := (Finset.univ.erase p.1).erase p.2
    have hrest_card : rest.card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hbij : (Finset.univ.filter fun f : Fin k → Fin m => f p.1 = g₀ ∧ f p.2 ∈ S).card =
        (S ×ˢ (Finset.univ : Finset (rest → Fin m))).card := by
      refine Finset.card_bij (fun f _ => (f p.2, fun i : rest => f i.val)) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hf).2.2, Finset.mem_univ _⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2.1
        have h2 := (Finset.mem_filter.mp hf₂).2.1
        have hp2 : f₁ p.2 = f₂ p.2 := (Prod.mk.inj heq).1
        have hrest : (fun i : rest => f₁ i.val) = (fun i : rest => f₂ i.val) := (Prod.mk.inj heq).2
        ext i
        by_cases hi1 : i = p.1
        · rw [hi1, h1, h2]
        · by_cases hi2 : i = p.2
          · rw [hi2, hp2]
          · have hi_mem : i ∈ rest :=
              Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩
            exact congrArg Fin.val (congrFun hrest ⟨i, hi_mem⟩)
      · intro q hq
        let f : Fin k → Fin m := fun i =>
          if i = p.1 then g₀
          else if i = p.2 then q.1
          else if hi : i ∈ rest then q.2 ⟨i, hi⟩
          else g₀
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f],
          by simp [f, hne.symm, (Finset.mem_product.mp hq).1]⟩, ?_⟩
        ext
        · simp [f, hne.symm]
        · rename_i i
          have hi1 : i.val ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).1
          have hi2 : i.val ≠ p.2 := (Finset.mem_erase.mp i.property).1
          simp [f, hi1, hi2, i.property]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, hrest_card]
  calc (Finset.univ.filter fun f : Fin k → Fin m =>
        ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ f i₁ = g₀ ∧ f i₂ ∈ S).card
      ≤ (pairs.biUnion fun p => Finset.univ.filter fun f : Fin k → Fin m =>
          f p.1 = g₀ ∧ f p.2 ∈ S).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (Finset.univ.filter fun f : Fin k → Fin m => f p.1 = g₀ ∧ f p.2 ∈ S).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ pairs, (S.card * m ^ (k - 2)) := Finset.sum_congr rfl hterm
    _ = pairs.card * (S.card * m ^ (k - 2)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = k * (k - 1) * S.card * m ^ (k - 2) := by
        have hp_card : pairs.card = k * (k - 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hp_card]; ring

/-- Helper: number of functions `f : Fin k → Fin m` hitting `g₀`, `S₁`, and `S₂` at three pairwise
distinct indices is at most `k * (k - 1) * (k - 2) * S₁.card * S₂.card * m ^ (k - 3)`. -/
lemma card_fun_hit_three {k m : ℕ} (hk : 3 ≤ k) (g₀ : Fin m) (S₁ S₂ : Finset (Fin m)) :
    (Finset.univ.filter fun f : Fin k → Fin m =>
      ∃ i₁ i₂ i₃ : Fin k, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        f i₁ = g₀ ∧ f i₂ ∈ S₁ ∧ f i₃ ∈ S₂).card ≤
      k * (k - 1) * (k - 2) * S₁.card * S₂.card * m ^ (k - 3) := by
  classical
  let triples := ((Finset.univ : Finset (Fin k)) ×ˢ
    ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).filter
    fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hsub : (Finset.univ.filter fun f : Fin k → Fin m =>
      ∃ i₁ i₂ i₃ : Fin k, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        f i₁ = g₀ ∧ f i₂ ∈ S₁ ∧ f i₃ ∈ S₂) ⊆
      triples.biUnion fun t => Finset.univ.filter fun f : Fin k → Fin m =>
        f t.1 = g₀ ∧ f t.2.1 ∈ S₁ ∧ f t.2.2 ∈ S₂ := by
    intro f hf
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, h1, h2, h3⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂, i₃),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, h12, h13, h23⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  have hterm : ∀ t ∈ triples,
      (Finset.univ.filter fun f : Fin k → Fin m =>
        f t.1 = g₀ ∧ f t.2.1 ∈ S₁ ∧ f t.2.2 ∈ S₂).card =
        S₁.card * S₂.card * m ^ (k - 3) := by
    intro t ht
    have ⟨h12, h13, h23⟩ := (Finset.mem_filter.mp ht).2
    let rest : Finset (Fin k) := ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2
    have hrest_card : rest.card = k - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm,
          Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hbij : (Finset.univ.filter fun f : Fin k → Fin m =>
        f t.1 = g₀ ∧ f t.2.1 ∈ S₁ ∧ f t.2.2 ∈ S₂).card =
        ((S₁ ×ˢ S₂) ×ˢ (Finset.univ : Finset (rest → Fin m))).card := by
      refine Finset.card_bij (fun f _ => ((f t.2.1, f t.2.2), fun i : rest => f i.val)) ?_ ?_ ?_
      · intro f hf
        have ⟨_, h2, h3⟩ := (Finset.mem_filter.mp hf).2
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h2, h3⟩, Finset.mem_univ _⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2.1
        have h2 := (Finset.mem_filter.mp hf₂).2.1
        have hp2 : f₁ t.2.1 = f₂ t.2.1 := (Prod.mk.inj (Prod.mk.inj heq).1).1
        have hp3 : f₁ t.2.2 = f₂ t.2.2 := (Prod.mk.inj (Prod.mk.inj heq).1).2
        have hrest : (fun i : rest => f₁ i.val) = (fun i : rest => f₂ i.val) := (Prod.mk.inj heq).2
        ext i
        by_cases hi1 : i = t.1
        · rw [hi1, h1, h2]
        · by_cases hi2 : i = t.2.1
          · rw [hi2, hp2]
          · by_cases hi3 : i = t.2.2
            · rw [hi3, hp3]
            · have hi_mem : i ∈ rest := Finset.mem_erase.mpr ⟨hi3,
                Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩
              exact congrArg Fin.val (congrFun hrest ⟨i, hi_mem⟩)
      · intro q hq
        let f : Fin k → Fin m := fun i =>
          if i = t.1 then g₀
          else if i = t.2.1 then q.1.1
          else if i = t.2.2 then q.1.2
          else if hi : i ∈ rest then q.2 ⟨i, hi⟩
          else g₀
        have ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_product.mp hq).1
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f],
          by simp [f, h12.symm, hq1], by simp [f, h13.symm, h23.symm, hq2]⟩, ?_⟩
        ext
        · simp [f, h12.symm]
        · simp [f, h13.symm, h23.symm]
        · rename_i i
          have hi3 : i.val ≠ t.2.2 := (Finset.mem_erase.mp i.property).1
          have hi2 : i.val ≠ t.2.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).1
          have hi1 : i.val ≠ t.1 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).2).1
          simp [f, hi1, hi2, hi3, i.property]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, hrest_card]
  have htriples_card : triples.card = k * (k - 1) * (k - 2) := by
    have hbi : triples = (Finset.univ : Finset (Fin k)).biUnion fun i₁ =>
        (Finset.univ.erase i₁).biUnion fun i₂ =>
          ((Finset.univ.erase i₁).erase i₂).image fun i₃ => (i₁, i₂, i₃) := by
      ext ⟨i₁, i₂, i₃⟩
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h12, h13, h23⟩
        exact ⟨i₁, i₂, ⟨h12.symm, trivial⟩, i₃, ⟨h23.symm, h13.symm, trivial⟩, rfl, rfl, rfl⟩
      · rintro ⟨_, _, ⟨h21, _⟩, _, ⟨h32, h31, _⟩, rfl, rfl, rfl⟩
        exact ⟨h21.symm, h31.symm, h32.symm⟩
    rw [hbi, Finset.card_biUnion]
    · trans ∑ i₁ : Fin k, (k - 1) * (k - 2)
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.card_biUnion]
        · trans ∑ _i₂ ∈ Finset.univ.erase i₁, (k - 2)
          · refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
            rw [Finset.card_erase_of_mem hi₂, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          · rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
        · intro i₂ _ i₂' _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro t h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj (Prod.mk.inj h2').2).1.symm
      · rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]
    · intro i₁ _ i₁' _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').1.symm
  calc (Finset.univ.filter fun f : Fin k → Fin m =>
        ∃ i₁ i₂ i₃ : Fin k, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          f i₁ = g₀ ∧ f i₂ ∈ S₁ ∧ f i₃ ∈ S₂).card
      ≤ (triples.biUnion fun t => Finset.univ.filter fun f : Fin k → Fin m =>
          f t.1 = g₀ ∧ f t.2.1 ∈ S₁ ∧ f t.2.2 ∈ S₂).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ triples, (Finset.univ.filter fun f : Fin k → Fin m =>
          f t.1 = g₀ ∧ f t.2.1 ∈ S₁ ∧ f t.2.2 ∈ S₂).card := Finset.card_biUnion_le
    _ = ∑ _t ∈ triples, (S₁.card * S₂.card * m ^ (k - 3)) := Finset.sum_congr rfl hterm
    _ = triples.card * (S₁.card * S₂.card * m ^ (k - 3)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = k * (k - 1) * (k - 2) * S₁.card * S₂.card * m ^ (k - 3) := by rw [htriples_card]; ring

/-- **General-`k` Per-Fiber `E₂` Bound**:
for any generic `(a, b, c)` (`3 ≤ k`, `1 ≤ nB`, `1 ≤ nC`) and `σ : Equiv.Perm (Fin (nB + nC))`,
with `r = runCount nB nC σ` and `m = nB + nC`:
`|e2FiberK hk s σ| ≤ k! · k · (k - 1) · (nB - r) · m^(k - 2)
                   + k! · k · (k - 1) · (k - 2) · r · (r - 1) · m^(k - 3)`. -/
theorem card_e2FiberK_le {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (hk : 3 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c)
    (σ : Equiv.Perm (Fin (nB + nC))) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    let r := runCount nB nC σ
    (e2FiberK hk s σ).card ≤
      k.factorial * k * (k - 1) * (nB - r) * (nB + nC) ^ (k - 2) +
      k.factorial * k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC) ^ (k - 3) := by
  classical
  intro s r
  -- Gap-type sets on `Fin (nB + nC)`:
  let BB : Finset (Fin (nB + nC)) :=
    Finset.univ.filter fun g => (σ (g - 1)).val < nB ∧ (σ g).val < nB
  let BC : Finset (Fin (nB + nC)) := Finset.univ.filter (isBCGap σ)
  let CB : Finset (Fin (nB + nC)) := Finset.univ.filter (isCBGap σ)
  have hBC_card : BC.card = r := by
    unfold BC r runCount isBCGap
    refine Finset.card_bij (fun g _ => g - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by rw [sub_add_cancel]; exact h2⟩
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact ⟨g + 1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact h1, h2⟩,
        add_sub_cancel_right g 1⟩
  have hBB_add_BC : BB.card + r = nB := by
    let Bset : Finset (Fin (nB + nC)) := Finset.univ.filter fun g => (σ (g - 1)).val < nB
    have hBset : Bset.card = nB := by
      have hbij : Bset.card = (Finset.univ : Finset (Fin nB)).card := by
        refine Finset.card_bij (fun g hg => ⟨(σ (g - 1)).val, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun g₁ _ g₂ _ h =>
            sub_left_inj.mp (σ.injective (Fin.ext (by simpa using congrArg Fin.val h))))
          (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩ + 1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have hpart : Bset = BB ∪ BC := by
      ext g; simp only [Bset, BB, BC, isBCGap, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      omega
    have hdisj : Disjoint BB BC := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← hBC_card, ← Finset.card_union_of_disjoint hdisj, ← hpart, hBset]
  have hBB_card : BB.card = nB - r := by omega
  have hCB_card : CB.card = r := by
    let Bset2 : Finset (Fin (nB + nC)) := Finset.univ.filter fun g => (σ g).val < nB
    have hBset2 : Bset2.card = nB := by
      have hbij : Bset2.card = (Finset.univ : Finset (Fin nB)).card := by
        refine Finset.card_bij (fun g hg => ⟨(σ g).val, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun g₁ _ g₂ _ h => σ.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have hpart : Bset2 = BB ∪ CB := by
      ext g; simp only [Bset2, BB, CB, isCBGap, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      omega
    have hdisj : Disjoint BB CB := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hsum : BB.card + CB.card = nB := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hBset2]
    omega
  -- Pick the global minimum `g_min` of `gapHeight (residualSteps b c σ)`:
  obtain ⟨g_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (gapHeight (residualSteps b c σ))
    ⟨0, Finset.mem_univ 0⟩
  have hgmin_CB : g_min ∈ CB :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isCBGap_of_min_gapHeight hb hc hb_sum hc_sum σ g_min (fun g => hmin g (Finset.mem_univ g))⟩
  -- Define the two target sets of gap-tuples `f : Fin k → Fin (nB + nC)`:
  let T1 : Finset (Fin k → Fin (nB + nC)) := Finset.univ.filter fun f =>
    ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ f i₁ = g_min ∧ f i₂ ∈ BB
  let T2 : Finset (Fin k → Fin (nB + nC)) := Finset.univ.filter fun f =>
    ∃ i₁ i₂ i₃ : Fin k, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      f i₁ = g_min ∧ f i₂ ∈ CB.erase g_min ∧ f i₃ ∈ BC
  -- Inject `e2FiberK hk s σ` into `(T1 ∪ T2) × Equiv.Perm (Fin k)`:
  have hinj : (e2FiberK hk s σ).card ≤
      ((T1 ∪ T2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := by
    refine Finset.card_le_card_of_injOn
      (fun π => (gapOfAK π, upperSubPerm (p := nB + nC) (q := k) π)) ?_ ?_
    · intro π hπ
      have ⟨h0, hσ, hE2⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr ?_, Finset.mem_univ _⟩
      let U := Finset.univ.image (gapOfAK π)
      have hgmin_U : g_min ∈ U :=
        min_gapHeight_mem_usedGapsK hk a b c ha hb hc ha_sum hb_sum hc_sum hgen σ g_min
          (fun g => hmin g (Finset.mem_univ g)) hπ
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hgmin_U
      -- Express `n_AB` and `n_BA` in terms of `U ∩ BB`, `U ∩ CB`, `U ∩ BC`:
      have hnAB : threeRayTransCountK k nB nC π 2 0 = (U ∩ BB).card + (U ∩ CB).card := by
        rw [transCountK_AB_eq_card_usedGaps_B π h0, hσ]
        have hpart : U.filter (fun g => (σ g).val < nB) = (U ∩ BB) ∪ (U ∩ CB) := by
          ext g; simp only [BB, CB, isCBGap, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hgU, hgB⟩
            by_cases hprev : (σ (g - 1)).val < nB
            · exact Or.inl ⟨hgU, hprev, hgB⟩
            · exact Or.inr ⟨hgU, Nat.le_of_not_lt hprev, hgB⟩
          · rintro (⟨hgU, _, hgB⟩ | ⟨hgU, _, hgB⟩) <;> exact ⟨hgU, hgB⟩
        have hdisj : Disjoint (U ∩ BB) (U ∩ CB) := by
          rw [Finset.disjoint_left]; intro g h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hnBA : threeRayTransCountK k nB nC π 0 2 = (U ∩ BB).card + (U ∩ BC).card := by
        rw [transCountK_BA_eq_card_usedGaps_B π h0, hσ]
        have hpart : U.filter (fun g => (σ (g - 1)).val < nB) = (U ∩ BB) ∪ (U ∩ BC) := by
          ext g; simp only [BB, BC, isBCGap, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hgU, hgB⟩
            by_cases hcur : (σ g).val < nB
            · exact Or.inl ⟨hgU, hgB, hcur⟩
            · exact Or.inr ⟨hgU, hgB, Nat.le_of_not_lt hcur⟩
          · rintro (⟨hgU, hgB, _⟩ | ⟨hgU, hgB, _⟩) <;> exact ⟨hgU, hgB⟩
        have hdisj : Disjoint (U ∩ BB) (U ∩ BC) := by
          rw [Finset.disjoint_left]; intro g h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.2
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hdiff :=
        transCountK_AB_sub_BA_eq_one (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hE2.1
      have hCB_BC : (U ∩ CB).card = (U ∩ BC).card + 1 := by omega
      have hAB_ge2 : 2 ≤ (U ∩ BB).card + (U ∩ CB).card := hnAB ▸ hE2.2
      by_cases hBB_ne : (U ∩ BB).Nonempty
      · left
        obtain ⟨g₂, hg₂⟩ := hBB_ne
        have ⟨hg₂U, hg₂BB⟩ := Finset.mem_inter.mp hg₂
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hg₂U
        have hne12 : i₁ ≠ i₂ := by
          intro heq; rw [heq, hi₂] at hi₁
          have h1 := (Finset.mem_filter.mp (hi₁ ▸ hgmin_CB)).2.1
          have h2 := (Finset.mem_filter.mp hg₂BB).2.1
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, hne12, hi₁,
          by dsimp only; rw [hi₂]; exact hg₂BB⟩
      · right
        have hBB0 : (U ∩ BB).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBB_ne)
        have hCB_ge2 : 2 ≤ (U ∩ CB).card := by omega
        have hBC_ge1 : 1 ≤ (U ∩ BC).card := by omega
        have hgmin_UCB : g_min ∈ U ∩ CB := Finset.mem_inter.mpr ⟨hgmin_U, hgmin_CB⟩
        have herase_pos : 0 < ((U ∩ CB).erase g_min).card := by
          rw [Finset.card_erase_of_mem hgmin_UCB]; omega
        obtain ⟨g₂, hg₂⟩ := Finset.card_pos.mp herase_pos
        have ⟨hg₂_ne, hg₂_in⟩ := Finset.mem_erase.mp hg₂
        have ⟨hg₂U, hg₂CB⟩ := Finset.mem_inter.mp hg₂_in
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hg₂U
        obtain ⟨g₃, hg₃⟩ := Finset.card_pos.mp hBC_ge1
        have ⟨hg₃U, hg₃BC⟩ := Finset.mem_inter.mp hg₃
        obtain ⟨i₃, _, hi₃⟩ := Finset.mem_image.mp hg₃U
        have hne12 : i₁ ≠ i₂ := fun heq => hg₂_ne (hi₂.symm.trans (heq ▸ hi₁))
        have hne13 : i₁ ≠ i₃ := by
          intro heq; rw [heq, hi₃] at hi₁
          have h1 := (Finset.mem_filter.mp (hi₁ ▸ hgmin_CB)).2.1
          have h3 := (Finset.mem_filter.mp hg₃BC).2.1
          omega
        have hne23 : i₂ ≠ i₃ := by
          intro heq; rw [heq, hi₃] at hi₂
          have h2 := (Finset.mem_filter.mp (hi₂ ▸ hg₂CB)).2.1
          have h3 := (Finset.mem_filter.mp hg₃BC).2.1
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, i₃, hne12, hne13, hne23,
          hi₁, by dsimp only; rw [hi₂]; exact Finset.mem_erase.mpr ⟨hg₂_ne, hg₂CB⟩,
          by dsimp only; rw [hi₃]; exact hg₃BC⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have ⟨h0₁, hσ₁, _⟩ := (Finset.mem_filter.mp hπ₁).2
      have ⟨h0₂, hσ₂, _⟩ := (Finset.mem_filter.mp hπ₂).2
      exact rooted_permK_eq_of_data h0₁ h0₂ (hσ₁.trans hσ₂.symm)
        (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have hT1 : T1.card ≤ k * (k - 1) * (nB - r) * (nB + nC) ^ (k - 2) := by
    have := card_fun_hit_two (k := k) (by omega) g_min BB
    rwa [hBB_card] at this
  have hT2 : T2.card ≤ k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC) ^ (k - 3) := by
    have := card_fun_hit_three hk g_min (CB.erase g_min) BC
    rw [Finset.card_erase_of_mem hgmin_CB, hCB_card, hBC_card] at this
    calc T2.card ≤ k * (k - 1) * (k - 2) * (r - 1) * r * (nB + nC) ^ (k - 3) := this
      _ = k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC) ^ (k - 3) := by ring
  calc (e2FiberK hk s σ).card
      ≤ ((T1 ∪ T2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := hinj
    _ = (T1 ∪ T2).card * k.factorial := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (T1.card + T2.card) * k.factorial := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
    _ ≤ (k * (k - 1) * (nB - r) * (nB + nC) ^ (k - 2) +
          k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC) ^ (k - 3)) * k.factorial :=
        Nat.mul_le_mul_right _ (Nat.add_le_add hT1 hT2)
    _ = k.factorial * k * (k - 1) * (nB - r) * (nB + nC) ^ (k - 2) +
        k.factorial * k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC) ^ (k - 3) := by ring

/-- Rising factorial lower bound: `(b + t)! ≥ b! * b ^ t`. -/
lemma factorial_add_ge_mul_pow (b t : ℕ) : b.factorial * b ^ t ≤ (b + t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc b.factorial * (b ^ t * b) = b * (b.factorial * b ^ t) := by ring
      _ ≤ (b + t + 1) * (b + t).factorial := Nat.mul_le_mul (by omega) ih

/-- Pure natural-number product gap for general `k ≥ 3`, `a ≥ 2`, `b ≥ 1`:
`(b + k - 1)! · (a + b - 1)! + b! · (k - 1) · (a - 1) · b^(k - 2) · (a + b - 1)!
  ≤ b! · (a + b + k - 2)!`. -/
lemma prod_diff_generalK {k a b : ℕ} (hk : 3 ≤ k) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (b + k - 1).factorial * (a + b - 1).factorial +
      b.factorial * (k - 1) * (a - 1) * b ^ (k - 2) * (a + b - 1).factorial ≤
      b.factorial * (a + b + k - 2).factorial := by
  have haux : ∀ t : ℕ, 1 ≤ t →
      (b + t).factorial * (a + b - 1).factorial +
        b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial ≤
        b.factorial * (a + b + t - 1).factorial := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        have heq1 : a + b + 1 - 1 = a + b := by omega
        have hfac_ab : (a + b).factorial = (a + b) * (a + b - 1).factorial :=
          (Nat.mul_factorial_pred (by omega : a + b ≠ 0)).symm
        have hfac_b1 : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
        rw [heq1, hfac_ab, hfac_b1]
        simp only [Nat.sub_self, pow_zero, mul_one]
        have hsum : (b + 1) + (a - 1) = a + b := by omega
        refine le_of_eq ?_
        calc (b + 1) * b.factorial * (a + b - 1).factorial +
              b.factorial * (0 + 1) * (a - 1) * (a + b - 1).factorial
            = b.factorial * ((b + 1) + (a - 1)) * (a + b - 1).factorial := by ring
          _ = b.factorial * (a + b) * (a + b - 1).factorial := by rw [hsum]
          _ = b.factorial * ((a + b) * (a + b - 1).factorial) := by ring
      · have ht1 : 1 ≤ t := by omega
        have hih := ih ht1
        have hstep1 : (a + b + (t + 1) - 1).factorial =
            (a + b + t) * (a + b + t - 1).factorial := by
          have : a + b + (t + 1) - 1 = (a + b + t - 1) + 1 := by omega
          rw [this, Nat.factorial_succ]
          have : a + b + t - 1 + 1 = a + b + t := by omega
          rw [this]
        have hsplit : a + b + t = (b + t + 1) + (a - 1) := by omega
        have hpow_fac := factorial_add_ge_mul_pow b t
        have hpow_step : b ^ t = b * b ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        have h1 : (b + (t + 1)).factorial * (a + b - 1).factorial +
            b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial ≤
            (a + b + t) * ((b + t).factorial * (a + b - 1).factorial) := by
          have hfac_bt : (b + (t + 1)).factorial = (b + t + 1) * (b + t).factorial := by
            rw [← Nat.add_assoc, Nat.factorial_succ]
          rw [hfac_bt, hsplit]
          have hle1 : b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial ≤
              (a - 1) * (b + t).factorial * (a + b - 1).factorial := by
            calc b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial
                = (a - 1) * (b.factorial * b ^ t) * (a + b - 1).factorial := by ring
              _ ≤ (a - 1) * (b + t).factorial * (a + b - 1).factorial :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_fac)
          calc (b + t + 1) * (b + t).factorial * (a + b - 1).factorial +
                b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial
              ≤ (b + t + 1) * (b + t).factorial * (a + b - 1).factorial +
                (a - 1) * (b + t).factorial * (a + b - 1).factorial :=
                Nat.add_le_add_left hle1 _
            _ = ((b + t + 1) + (a - 1)) * ((b + t).factorial * (a + b - 1).factorial) := by ring
        have h2 : b.factorial * t * (a - 1) * b ^ t * (a + b - 1).factorial ≤
            (a + b + t) * (b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial) := by
          rw [hpow_step]
          calc b.factorial * t * (a - 1) * (b * b ^ (t - 1)) * (a + b - 1).factorial
              = b * (b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial) := by ring
            _ ≤ (a + b + t) *
                (b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial) :=
                Nat.mul_le_mul_right _ (by omega)
        have hcomb : (b + (t + 1)).factorial * (a + b - 1).factorial +
            b.factorial * (t + 1) * (a - 1) * b ^ (t + 1 - 1) * (a + b - 1).factorial =
            ((b + (t + 1)).factorial * (a + b - 1).factorial +
              b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial) +
            b.factorial * t * (a - 1) * b ^ t * (a + b - 1).factorial := by
          simp only [Nat.add_sub_cancel]; ring
        rw [hcomb, hstep1]
        calc ((b + (t + 1)).factorial * (a + b - 1).factorial +
                b.factorial * (a - 1) * b ^ t * (a + b - 1).factorial) +
              b.factorial * t * (a - 1) * b ^ t * (a + b - 1).factorial
            ≤ (a + b + t) * ((b + t).factorial * (a + b - 1).factorial) +
              (a + b + t) * (b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial) :=
              Nat.add_le_add h1 h2
          _ = (a + b + t) * ((b + t).factorial * (a + b - 1).factorial +
                b.factorial * t * (a - 1) * b ^ (t - 1) * (a + b - 1).factorial) := by ring
          _ ≤ (a + b + t) * (b.factorial * (a + b + t - 1).factorial) :=
              Nat.mul_le_mul_left _ hih
          _ = b.factorial * ((a + b + t) * (a + b + t - 1).factorial) := by ring
  have h := haux (k - 1) (by omega)
  have heq1 : b + (k - 1) = b + k - 1 := by omega
  have heq2 : k - 1 - 1 = k - 2 := by omega
  have heq3 : a + b + (k - 1) - 1 = a + b + k - 2 := by omega
  rwa [heq1, heq2, heq3] at h

/-- **General-`k` `|E₂|` Bound**:
for generic `(a, b, c)` (`3 ≤ k`, `2 ≤ nB`, `2 ≤ nC`),
`|E₂| ≤ (nB + nC + k) · k! · k² · (k - 1) · nB · (nB - 1) · (nB + nC - 1)! · (nB + nC)^(k - 3)`. -/
theorem card_E2K_le {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : 2 ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    letI := Classical.decPred (IsE2K (k := k) (nB := nB) (nC := nC) hk s)
    (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      (nB + nC + k) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by
  classical
  intro s
  have hm_pos : 0 < nB + nC := by omega
  -- Sum `nB - runCount nB nC σ` over all `σ : Equiv.Perm (Fin (nB + nC))`:
  have hsum_BB : ∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ) =
      (nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial := by
    have hle : ∀ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ ≤ nB := by
      intro σ
      unfold runCount
      have hsub : (Finset.univ.filter fun i : Fin (nB + nC) =>
          (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ⊆
          (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
      have hcardB : (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB).card = nB := by
        have hbij : (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB).card =
            (Finset.univ : Finset (Fin nB)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => σ.injective (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        simpa using hbij
      exact (Finset.card_le_card hsub).trans_eq hcardB
    have hadd : (∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ)) +
        (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ) =
        ∑ _σ : Equiv.Perm (Fin (nB + nC)), nB := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => Nat.sub_add_cancel (hle σ)
    rw [sum_runCount_eq (by omega) (by omega), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hadd
    have hfac2 : (nB + nC).factorial =
        (nB + nC) * (nB + nC - 1) * (nB + nC - 2).factorial := by
      have h1 := (Nat.mul_factorial_pred (by omega : nB + nC ≠ 0)).symm
      have h2 := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
      have h3 : nB + nC - 1 - 1 = nB + nC - 2 := by omega
      rw [h3] at h2; rw [h1, h2, mul_assoc]
    rw [hfac2] at hadd
    have hdiff : (nB + nC - 1) = (nB - 1) + nC := by omega
    have hrhs : (nB + nC) * (nB + nC - 1) * (nB + nC - 2).factorial * nB =
        (nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial +
        (nB + nC) * nB * nC * (nB + nC - 2).factorial := by
      rw [hdiff]; ring
    omega
  -- Upper bound on `∑ σ, runCount * (runCount - 1)`:
  have hsum_rr : ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1) ≤
      (nB + nC) * nB * (nB - 1) * (nB + nC - 1).factorial := by
    rw [sum_runCount_mul_sub_one_eq hB hC]
    have hfac3 : (nB + nC - 1).factorial =
        (nB + nC - 1) * (nB + nC - 2) * (nB + nC - 3) * (nB + nC - 4).factorial := by
      have h1 := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
      have h2 := (Nat.mul_factorial_pred (by omega : nB + nC - 2 ≠ 0)).symm
      have h3 := (Nat.mul_factorial_pred (by omega : nB + nC - 3 ≠ 0)).symm
      have e1 : nB + nC - 1 - 1 = nB + nC - 2 := by omega
      have e2 : nB + nC - 2 - 1 = nB + nC - 3 := by omega
      have e3 : nB + nC - 3 - 1 = nB + nC - 4 := by omega
      rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
      rw [h1, h2, h3]; ring
    rw [hfac3]
    have hleC : nC * (nC - 1) ≤ (nB + nC - 1) * (nB + nC - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (nB + nC) * (nB + nC - 3) * nB * (nB - 1) * nC * (nC - 1) * (nB + nC - 4).factorial
        = (nB + nC) * nB * (nB - 1) * (nC * (nC - 1)) *
            (nB + nC - 3) * (nB + nC - 4).factorial := by
            ring
      _ ≤ (nB + nC) * nB * (nB - 1) * ((nB + nC - 1) * (nB + nC - 2)) *
            (nB + nC - 3) * (nB + nC - 4).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hleC))
      _ = (nB + nC) * nB * (nB - 1) *
            ((nB + nC - 1) * (nB + nC - 2) * (nB + nC - 3) * (nB + nC - 4).factorial) := by ring
  -- Combine per-fiber bounds and cancel `(nB + nC)`:
  have hsum_fib : ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card ≤
      (nB + nC) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by
    have h1 : ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card ≤
        ∑ σ : Equiv.Perm (Fin (nB + nC)),
          (k.factorial * k * (k - 1) * (nB - runCount nB nC σ) * (nB + nC) ^ (k - 2) +
           k.factorial * k * (k - 1) * (k - 2) *
             runCount nB nC σ * (runCount nB nC σ - 1) * (nB + nC) ^ (k - 3)) :=
      Finset.sum_le_sum fun σ _ =>
        card_e2FiberK_le hk (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
    rw [Finset.sum_add_distrib] at h1
    have hs1 : ∑ σ : Equiv.Perm (Fin (nB + nC)),
        k.factorial * k * (k - 1) * (nB - runCount nB nC σ) * (nB + nC) ^ (k - 2) =
        k.factorial * k * (k - 1) * (nB + nC) ^ (k - 2) *
          ∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hs2 : ∑ σ : Equiv.Perm (Fin (nB + nC)),
        k.factorial * k * (k - 1) * (k - 2) *
          runCount nB nC σ * (runCount nB nC σ - 1) * (nB + nC) ^ (k - 3) =
        k.factorial * k * (k - 1) * (k - 2) * (nB + nC) ^ (k - 3) *
          ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hs1, hs2, hsum_BB] at h1
    -- `(nB + nC) * (nB + nC - 2)! ≤ 2 * (nB + nC - 1)!`:
    have hfac_le : (nB + nC) * (nB + nC - 2).factorial ≤ 2 * (nB + nC - 1).factorial := by
      have hfac1 : (nB + nC - 1).factorial = (nB + nC - 1) * (nB + nC - 2).factorial := by
        have := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
        have e : nB + nC - 1 - 1 = nB + nC - 2 := by omega
        rwa [e] at this
      rw [hfac1, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpow_eq : (nB + nC) ^ (k - 2) = (nB + nC) * (nB + nC) ^ (k - 3) := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
    have hterm1 : k.factorial * k * (k - 1) * (nB + nC) ^ (k - 2) *
        ((nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial) ≤
        2 * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
          (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by
      rw [hpow_eq]
      calc k.factorial * k * (k - 1) * ((nB + nC) * (nB + nC) ^ (k - 3)) *
            ((nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial)
          = (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) * (nB + nC) ^ (k - 3)) *
              ((nB + nC) * (nB + nC - 2).factorial) := by ring
        _ ≤ (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) * (nB + nC) ^ (k - 3)) *
              (2 * (nB + nC - 1).factorial) := Nat.mul_le_mul_left _ hfac_le
        _ = 2 * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
              (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by ring
    have hterm2 : k.factorial * k * (k - 1) * (k - 2) * (nB + nC) ^ (k - 3) *
        (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1)) ≤
        (k - 2) * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
          (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by
      calc k.factorial * k * (k - 1) * (k - 2) * (nB + nC) ^ (k - 3) *
            (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1))
          ≤ k.factorial * k * (k - 1) * (k - 2) * (nB + nC) ^ (k - 3) *
              ((nB + nC) * nB * (nB - 1) * (nB + nC - 1).factorial) :=
              Nat.mul_le_mul_left _ hsum_rr
        _ = (k - 2) * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
              (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by ring
    have h2k : 2 + (k - 2) = k := by omega
    calc ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card
        ≤ 2 * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) +
          (k - 2) * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) :=
          le_trans h1 (Nat.add_le_add hterm1 hterm2)
      _ = (2 + (k - 2)) * (nB + nC) * (k.factorial * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by ring
      _ = (nB + nC) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3)) := by rw [h2k]; ring
  have hmul := mul_card_E2K_eq_sum_e2FiberK hk s
  have hle_mul : (nB + nC) * (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      (nB + nC) * ((nB + nC + k) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC) ^ (k - 3))) := by
    rw [hmul]
    calc (nB + nC + k) * ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card
        ≤ (nB + nC + k) * ((nB + nC) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3))) := Nat.mul_le_mul_left _ hsum_fib
      _ = (nB + nC) * ((nB + nC + k) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3))) := by ring
  exact Nat.le_of_mul_le_mul_left hle_mul hm_pos

/-- **General-`k` Three-Ray Bound (Generic Normalized Lengths)**:
for any `3 ≤ k`, `2 ≤ nB`, `k ^ 2 * k.factorial * 2 ^ k * nB ≤ nC`, and generic positive
normalized `(a, b, c)`, `(threeRayStepListK a b c ...).treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_generalK_generic {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : k ^ 2 * k.factorial * 2 ^ k * nB ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + k : ℝ) - 1) := by
  classical
  have : NeZero (nB + nC) := ⟨by omega⟩
  have : NeZero (nB + nC + k) := ⟨by omega⟩
  have hfac_ge1 : 1 ≤ k.factorial := Nat.factorial_pos k
  have h2pow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hC_ge_B : nB ≤ nC := by
    have h1 : 1 ≤ k ^ 2 * k.factorial * 2 ^ k := by
      have : 1 ≤ k ^ 2 := by nlinarith
      exact Nat.mul_pos (Nat.mul_pos this hfac_ge1) h2pow_ge1
    calc nB = 1 * nB := (one_mul nB).symm
      _ ≤ (k ^ 2 * k.factorial * 2 ^ k) * nB := Nat.mul_le_mul_right nB h1
      _ ≤ nC := hC
  have hC2 : 2 ≤ nC := by omega
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  -- Partition `IsCwSimple` into `E₁` (`n_AB = 1`) and `E₂` (`2 ≤ n_AB`):
  have hcw_le : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
      (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card := by
    have hsub : Finset.univ.filter (IsCwSimple (by omega) s) ⊆
        Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s) ∪
        Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s) := by
      intro π hπ
      have hcw := (Finset.mem_filter.mp hπ).2
      have hdiff := transCountK_AB_sub_BA_eq_one (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hcw
      have hge1 : 1 ≤ threeRayTransCountK k nB nC π 2 0 := by omega
      rw [Finset.mem_union]
      by_cases h1 : threeRayTransCountK k nB nC π 2 0 = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hE1 := card_E1K_le hk (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen
  have hE2 := card_E2K_le hk hB hC2 a b c ha hb hc ha_sum hb_sum hc_sum hgen
  -- Compare `E₂` error term with the product gap `(k - 1) * (nB - 1) * nC ^ (k - 2)`:
  have hE2_vs_gap : k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) * (nB + nC) ^ (k - 3) ≤
      (k - 1) * (nB - 1) * nC ^ (k - 2) := by
    have hpow_le : (nB + nC) ^ (k - 3) ≤ 2 ^ k * nC ^ (k - 3) := by
      calc (nB + nC) ^ (k - 3) ≤ (2 * nC) ^ (k - 3) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (k - 3) * nC ^ (k - 3) := mul_pow 2 nC (k - 3)
        _ ≤ 2 ^ k * nC ^ (k - 3) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpow_split : nC ^ (k - 2) = nC * nC ^ (k - 3) := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
    rw [hpow_split]
    calc k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) * (nB + nC) ^ (k - 3)
        ≤ k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) * (2 ^ k * nC ^ (k - 3)) :=
          Nat.mul_le_mul_left _ hpow_le
      _ = (k - 1) * (nB - 1) * (k ^ 2 * k.factorial * 2 ^ k * nB) * nC ^ (k - 3) := by ring
      _ ≤ (k - 1) * (nB - 1) * nC * nC ^ (k - 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
      _ = (k - 1) * (nB - 1) * (nC * nC ^ (k - 3)) := by ring
  have hgap := prod_diff_generalK hk hB (by omega : 1 ≤ nC)
  have hcw_mul : nC.factorial * (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      nC.factorial * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by
    calc nC.factorial * (Finset.univ.filter (IsCwSimple (by omega) s)).card
        ≤ nC.factorial * ((Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
            (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card) :=
          Nat.mul_le_mul_left _ hcw_le
      _ = nC.factorial * (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
          nC.factorial * (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card :=
          mul_add _ _ _
      _ ≤ (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial) +
          nC.factorial * ((nB + nC + k) * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC) ^ (k - 3))) :=
          Nat.add_le_add hE1 (Nat.mul_le_mul_left _ hE2)
      _ = (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * (k.factorial * k ^ 2 * (k - 1) * nB * (nB - 1) * (nB + nC) ^ (k - 3)) *
              (nB + nC - 1).factorial) := by ring
      _ ≤ (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * ((k - 1) * (nB - 1) * nC ^ (k - 2)) * (nB + nC - 1).factorial) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE2_vs_gap)) _)
      _ = (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * (k - 1) * (nB - 1) * nC ^ (k - 2) * (nB + nC - 1).factorial) := by ring
      _ ≤ (nB + nC + k) * (nC.factorial * (nB + nC + k - 2).factorial) :=
          Nat.mul_le_mul_left _ hgap
      _ = nC.factorial * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by ring
  have hcw_final : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      (nB + nC + k) * (nB + nC + k - 2).factorial :=
    Nat.le_of_mul_le_mul_left hcw_mul (Nat.factorial_pos nC)
  have hsimp_le : (Finset.univ.filter s.IsSimpleWalk).card ≤
      2 * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by
    rw [card_isSimpleWalk_eq_two_mul_isCwSimple (by omega) s]
    exact Nat.mul_le_mul_left 2 hcw_final
  -- Convert to `s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`:
  unfold StepList.treatProb
  have hfac_n : ((nB + nC + k).factorial : ℝ) =
      ((nB + nC + k : ℕ) : ℝ) * ((nB + nC + k - 1 : ℕ) : ℝ) *
        ((nB + nC + k - 2).factorial : ℝ) := by
    have h1 := (Nat.mul_factorial_pred (by omega : nB + nC + k ≠ 0)).symm
    have h2 := (Nat.mul_factorial_pred (by omega : nB + nC + k - 1 ≠ 0)).symm
    have e : nB + nC + k - 1 - 1 = nB + nC + k - 2 := by omega
    rw [e] at h2
    have hnat : (nB + nC + k).factorial =
        (nB + nC + k) * (nB + nC + k - 1) * (nB + nC + k - 2).factorial := by
      rw [h1, h2, mul_assoc]
    exact_mod_cast hnat
  have hpos_den : (0 : ℝ) < ((nB + nC + k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_nm1 : (0 : ℝ) < ((nB + nC + k : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (nB + nC + k : ℝ) := by exact_mod_cast (by omega : 3 ≤ nB + nC + k)
    linarith
  rw [div_le_div_iff₀ hpos_den hpos_nm1]
  have hcast_le : ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      2 * (((nB + nC + k : ℕ) : ℝ) * ((nB + nC + k - 2).factorial : ℝ)) := by
    exact_mod_cast hsimp_le
  have hnm1_eq : ((nB + nC + k - 1 : ℕ) : ℝ) = (nB + nC + k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ nB + nC + k)]; push_cast; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfac_n, hnm1_eq]
  nlinarith

/-- **General-`k` Three-Ray Bound (Arbitrary Positive Normalized Lengths)**:
for any `3 ≤ k`, `2 ≤ nB`, `k ^ 2 * k.factorial * 2 ^ k * nB ≤ nC`, and arbitrary positive
normalized `(a, b, c)`, `(threeRayStepListK a b c ...).treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_generalK {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : k ^ 2 * k.factorial * 2 ^ k * nB ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1) :
    (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + k : ℝ) - 1) := by
  have hC2 : 2 ≤ nC := by
    have hfac_ge1 : 1 ≤ k.factorial := Nat.factorial_pos k
    have h2pow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h1 : 1 ≤ k ^ 2 * k.factorial * 2 ^ k :=
      Nat.mul_pos (Nat.mul_pos (by nlinarith) hfac_ge1) h2pow_ge1
    have : nB ≤ nC := le_trans (by simpa using Nat.mul_le_mul_right nB h1) hC
    omega
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  obtain ⟨a', b', ha', hb', ha'_sum, hb'_sum, hca, hcb, hgen⟩ :=
    exists_generic_threeRayK_close (by omega) hB a b c ha hb hc ha_sum hb_sum hc_sum
      (by linarith : 0 < δ / 3)
  let s' := threeRayStepListK a' b' c ha' hb' hc ha'_sum hb'_sum hc_sum
  have hle : s.treatProb ≤ s'.treatProb := by
    refine hclose s' fun i => ?_
    by_cases h1 : i.val < nB
    · have h2 : i.val < nB + nC := by omega
      simp only [s, s', threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
      have hb' := hcb ⟨i.val, h1⟩; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : i.val < nB + nC
      · simp only [s, s', threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
        exact ⟨by simp [hδ], by simp [hδ]⟩
      · simp only [s, s', threeRayStepListK, h2, ↓reduceDIte]
        have ha' := hca ⟨i.val - (nB + nC), by have := i.isLt; omega⟩
        refine ⟨?_, by simp [hδ]⟩
        rw [show -2 * a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            -2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ =
          -(2 * (a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩)) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  exact hle.trans (threeRay_treatProb_le_generalK_generic hk hB hC a' b' c ha' hb' hc
    ha'_sum hb'_sum hc_sum hgen)

/-- **General-`k` Three-Ray Theorem (`Rwd.threeRay_generalK_stepList_treatProb_le`)**:
for **any** Tukey depth `k ≥ 3`, `nB ≥ 2`, `nC ≥ k² · k! · 2^k · nB`, and **any** zero-sum
step list `s : StepList (nB + nC + k)` supported on three rays `uA, uB, uC` (`det2 uB uC ≠ 0`)
with `k` positive steps on `uA`, `nB` on `uB`, and `nC` on `uC` (in any index order `e`),
`s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_generalK_stepList_treatProb_le {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : k ^ 2 * k.factorial * 2 ^ k * nB ≤ nC)
    (s : StepList (nB + nC + k))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + k)))
    (α : Fin k → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ r, 0 < γ r)
    (hsteps : ∀ i : Fin (nB + nC + k),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1) := by
  have hC1 : 1 ≤ nC := by
    have hfac_ge1 : 1 ≤ k.factorial := Nat.factorial_pos k
    have h2pow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h1 : 1 ≤ k ^ 2 * k.factorial * 2 ^ k :=
      Nat.mul_pos (Nat.mul_pos (by nlinarith) hfac_ge1) h2pow_ge1
    have : nB ≤ nC := le_trans (by simpa using Nat.mul_le_mul_right nB h1) hC
    omega
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  set SA : ℝ := ∑ i : Fin k, α i
  set SB : ℝ := ∑ j : Fin nB, β j
  set SC : ℝ := ∑ r : Fin nC, γ r
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hβ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun r _ => hγ r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_rays : SB • uB + SC • uC + SA • uA = 0 := by
    have h0 := s1.sum_eq_zero
    have hpart : (∑ i : Fin (nB + nC + k), s1.steps i) =
        (∑ j : Fin nB, β j • uB) + (∑ r : Fin nC, γ r • uC) + (∑ i : Fin k, α i • uA) := by
      have hU : (Finset.univ : Finset (Fin (nB + nC + k))) =
          (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB) ∪
          ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB)
          ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC)
          (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _; rw [hsteps i, dite_eq_left h1])
        · refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun r _ => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _
              rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB), dite_eq_left h2])
      · refine Finset.sum_bij (fun i hi => ⟨i.val - (nB + nC), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun l _ => ⟨⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have h2 := (Finset.mem_filter.mp hi).2
            change s.steps (e i) = _
            rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB),
              dite_eq_right (by omega : ¬ i.val < nB + nC)])
    rw [hpart, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul] at h0
    exact h0
  -- Linear equivalence sending `SB • uB ↦ (1, 1)`, `SC • uC ↦ (1, -1)`, `SA • uA ↦ (-2, 0)`:
  set vB : Plane := SB • uB
  set vC : Plane := SC • uC
  have hdet_v : det2 vB vC ≠ 0 := by
    have : det2 vB vC = SB * SC * det2 uB uC := by simp [vB, vC, det2]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet
  let fL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p =>
        (((vC.2 - vB.2) * p.1 + (vB.1 - vC.1) * p.2) / det2 vB vC,
         ((vC.2 + vB.2) * p.1 - (vB.1 + vC.1) * p.2) / det2 vB vC)
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let gL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => ((q.1 + q.2) / 2) • vB + ((q.1 - q.2) / 2) • vC
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let L : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap fL gL
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
  have hLvB : L vB = (1, 1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvC : L vC = (1, -1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvA : L (SA • uA) = (-2, 0) := by
    have hA_eq : SA • uA = -(vB + vC) :=
      eq_neg_of_add_eq_zero_right (by simpa [vB, vC] using hsum_rays)
    rw [hA_eq, map_neg, map_add, hLvB, hLvC]
    ext <;> norm_num
  let a : Fin k → ℝ := fun i => α i / SA
  let b : Fin nB → ℝ := fun j => β j / SB
  let c : Fin nC → ℝ := fun r => γ r / SC
  have ha : ∀ i, 0 < a i := fun i => div_pos (hα i) hSA
  have hb : ∀ j, 0 < b j := fun j => div_pos (hβ j) hSB
  have hc : ∀ r, 0 < c r := fun r => div_pos (hγ r) hSC
  have ha_sum : ∑ i, a i = 1 := by simp only [a, ← Finset.sum_div]; exact div_self (ne_of_gt hSA)
  have hb_sum : ∑ j, b j = 1 := by simp only [b, ← Finset.sum_div]; exact div_self (ne_of_gt hSB)
  have hc_sum : ∑ r, c r = 1 := by simp only [c, ← Finset.sum_div]; exact div_self (ne_of_gt hSC)
  let sN := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have hsN_steps : ∀ i : Fin (nB + nC + k), (s1.mapLinear L).steps i = sN.steps i := by
    intro i
    change L (s.steps (e i)) = sN.steps i
    rw [hsteps i]
    by_cases h1 : i.val < nB
    · have h2 : i.val < nB + nC := by omega
      simp only [sN, threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
      have hscal : β ⟨i.val, h1⟩ • uB = b ⟨i.val, h1⟩ • vB := by
        simp [b, vB, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSB)]
      rw [hscal, map_smul, hLvB]; ext <;> simp
    · by_cases h2 : i.val < nB + nC
      · simp only [sN, threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
        have hscal : γ ⟨i.val - nB, by omega⟩ • uC = c ⟨i.val - nB, by omega⟩ • vC := by
          simp [c, vC, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [hscal, map_smul, hLvC]; ext <;> simp
      · simp only [sN, threeRayStepListK, h1, h2, ↓reduceDIte]
        have hscal : α ⟨i.val - (nB + nC), by omega⟩ • uA =
            a ⟨i.val - (nB + nC), by omega⟩ • (SA • uA) := by
          simp [a, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSA)]
        rw [hscal, map_smul, hLvA]; ext
        · simp; ring
        · simp
  have hmap_eq : s1.mapLinear L = sN := by
    cases h1 : s1.mapLinear L; cases h2 : sN; congr
    funext i; simpa [h1, h2] using hsN_steps i
  rw [hprob1, ← s1.treatProb_mapLinear L, hmap_eq]
  exact threeRay_treatProb_le_generalK hk hB hC a b c ha hb hc ha_sum hb_sum hc_sum

/-- **Symmetric General-`k` Three-Ray Theorem**:
for **any** Tukey depth `k ≥ 3`, **any** `1 ≤ nB`, `1 ≤ nC` satisfying EITHER `min nB nC ≤ 2`
OR `k² · k! · 2^k · min nB nC ≤ max nB nC`, and **any** zero-sum step list
`s : StepList (nB + nC + k)` supported on three rays `uA, uB, uC` (`det2 uB uC ≠ 0`) with
`k` positive steps on `uA`, `nB` on `uB`, and `nC` on `uC` (in any index order `e`),
`s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_generalK_stepList_treatProb_le_symm {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (hreg : min nB nC ≤ 2 ∨ k ^ 2 * k.factorial * 2 ^ k * min nB nC ≤ max nB nC)
    (s : StepList (nB + nC + k))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + k)))
    (α : Fin k → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ r, 0 < γ r)
    (hsteps : ∀ i : Fin (nB + nC + k),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1) := by
  -- Helper for the `nB ≤ 2` closed-depth-2 case:
  have hdepth2 : ∀ (mB mC : ℕ) (hmB : 1 ≤ mB) (hmC : 1 ≤ mC) (hmB2 : mB ≤ 2)
      (s' : StepList (mB + mC + k)) (vB vC : Plane) (hdet' : det2 vB vC ≠ 0)
      (e' : Equiv.Perm (Fin (mB + mC + k)))
      (α' : Fin k → ℝ) (β' : Fin mB → ℝ) (γ' : Fin mC → ℝ)
      (_hα' : ∀ i, 0 < α' i) (hβ' : ∀ j, 0 < β' j) (hγ' : ∀ r, 0 < γ' r)
      (hsteps' : ∀ i : Fin (mB + mC + k),
        s'.steps (e' i) =
          if h1 : i.val < mB then β' ⟨i.val, h1⟩ • vB
          else if h2 : i.val < mB + mC then γ' ⟨i.val - mB, by omega⟩ • vC
          else α' ⟨i.val - (mB + mC), by omega⟩ • uA),
      s'.treatProb ≤ 2 / ((mB + mC + k : ℝ) - 1) := by
    intro mB mC hmB hmC hmB2 s' vB vC hdet' e' α' β' γ' hα' hβ' hγ' hsteps'
    -- Linear functional `ℓ` vanishing on `uA`, positive on `vB`, negative on `vC`:
    let s1 := s'.relabel e'
    set SA : ℝ := ∑ i : Fin k, α' i
    set SB : ℝ := ∑ j : Fin mB, β' j
    set SC : ℝ := ∑ r : Fin mC, γ' r
    have hSA : 0 < SA := Finset.sum_pos (fun i _ => hα' i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hSB : 0 < SB := Finset.sum_pos (fun j _ => hβ' j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hSC : 0 < SC := Finset.sum_pos (fun r _ => hγ' r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_rays : SB • vB + SC • vC + SA • uA = 0 := by
      have h0 := s1.sum_eq_zero
      have hU : (Finset.univ : Finset (Fin (mB + mC + k))) =
          (Finset.univ.filter fun i : Fin (mB + mC + k) => i.val < mB) ∪
          ((Finset.univ.filter fun i : Fin (mB + mC + k) => mB ≤ i.val ∧ i.val < mB + mC) ∪
           (Finset.univ.filter fun i : Fin (mB + mC + k) => mB + mC ≤ i.val)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin (mB + mC + k) => i.val < mB)
          ((Finset.univ.filter fun i : Fin (mB + mC + k) => mB ≤ i.val ∧ i.val < mB + mC) ∪
           (Finset.univ.filter fun i : Fin (mB + mC + k) => mB + mC ≤ i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint
          (Finset.univ.filter fun i : Fin (mB + mC + k) => mB ≤ i.val ∧ i.val < mB + mC)
          (Finset.univ.filter fun i : Fin (mB + mC + k) => mB + mC ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hpart : (∑ i : Fin (mB + mC + k), s1.steps i) =
          (∑ j : Fin mB, β' j • vB) + (∑ r : Fin mC, γ' r • vC) + (∑ i : Fin k, α' i • uA) := by
        rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
        congr 1
        · congr 1
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by
                have h1 := (Finset.mem_filter.mp hi).2
                change s'.steps (e' i) = _; rw [hsteps' i, dite_eq_left h1])
          · refine Finset.sum_bij (fun i hi => ⟨i.val - mB, by
                have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ h1 i₂ h2 h => by
                have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
                have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun r _ => ⟨⟨mB + r.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
              (fun i hi => by
                have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
                change s'.steps (e' i) = _
                rw [hsteps' i, dite_eq_right (by omega : ¬ i.val < mB), dite_eq_left h2])
        · refine Finset.sum_bij (fun i hi => ⟨i.val - (mB + mC), by
              have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun l _ => ⟨⟨mB + mC + l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have h2 := (Finset.mem_filter.mp hi).2
              change s'.steps (e' i) = _
              rw [hsteps' i, dite_eq_right (by omega : ¬ i.val < mB),
                dite_eq_right (by omega : ¬ i.val < mB + mC)])
      rw [hpart, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul] at h0
      exact h0
    set wB : Plane := SB • vB
    set wC : Plane := SC • vC
    have hdet_w : det2 wB wC ≠ 0 := by
      have : det2 wB wC = SB * SC * det2 vB vC := by simp [wB, wC, det2]; ring
      rw [this]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet'
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun p => ((wC.2 + wB.2) * p.1 - (wB.1 + wC.1) * p.2) / det2 wB wC
        map_add' := fun p q => by simp; ring
        map_smul' := fun r p => by simp; ring }
    have hℓB : ℓ wB = 1 := by
      change ((wC.2 + wB.2) * wB.1 - (wB.1 + wC.1) * wB.2) / det2 wB wC = 1
      field_simp [hdet_w]; simp only [det2]; ring
    have hℓC : ℓ wC = -1 := by
      change ((wC.2 + wB.2) * wC.1 - (wB.1 + wC.1) * wC.2) / det2 wB wC = -1
      field_simp [hdet_w]; simp only [det2]; ring
    have hℓA : ℓ (SA • uA) = 0 := by
      have hA_eq : SA • uA = -(wB + wC) :=
        eq_neg_of_add_eq_zero_right (by simpa [wB, wC] using hsum_rays)
      rw [hA_eq, map_neg, map_add, hℓB, hℓC]; ring
    have hprob1 : s'.treatProb = s1.treatProb := (s'.treatProb_relabel e').symm
    rw [hprob1]
    have hcast : ((mB + mC + k : ℕ) : ℝ) = (mB : ℝ) + (mC : ℝ) + (k : ℝ) := by push_cast; ring
    rw [← hcast]
    refine s1.treatProb_le_of_closedDepthTwo (by omega) ?_
    refine ⟨⟨0, by omega⟩, ⟨mB - 1, by omega⟩, ℓ, ?_, ?_⟩
    · change 0 < ℓ (s'.steps (e' ⟨0, by omega⟩))
      rw [hsteps' ⟨0, by omega⟩, dite_eq_left (by omega : 0 < mB)]
      have hsc : β' ⟨0, by omega⟩ • vB = (β' ⟨0, by omega⟩ / SB) • wB := by
        simp [wB, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSB)]
      rw [hsc, map_smul, hℓB, smul_eq_mul, mul_one]
      exact div_pos (hβ' _) hSB
    · intro j hj0 hj1
      have hnotB : ¬ j.val < mB := by
        intro hlt
        have : j.val = 0 ∨ j.val = mB - 1 := by omega
        rcases this with h | h
        · exact hj0 (Fin.ext h)
        · exact hj1 (Fin.ext h)
      change ℓ (s'.steps (e' j)) ≤ 0
      rw [hsteps' j, dite_eq_right hnotB]
      by_cases hj2 : j.val < mB + mC
      · rw [dite_eq_left hj2]
        have hsc : γ' ⟨j.val - mB, by omega⟩ • vC = (γ' ⟨j.val - mB, by omega⟩ / SC) • wC := by
          simp [wC, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [hsc, map_smul, hℓC, smul_eq_mul, mul_neg_one]
        linarith [div_pos (hγ' ⟨j.val - mB, by omega⟩) hSC]
      · rw [dite_eq_right hj2]
        have hsc : α' ⟨j.val - (mB + mC), by omega⟩ • uA =
            (α' ⟨j.val - (mB + mC), by omega⟩ / SA) • (SA • uA) := by
          simp [smul_smul, div_mul_cancel₀ _ (ne_of_gt hSA)]
        rw [hsc, map_smul, hℓA, smul_eq_mul, mul_zero]
  by_cases hBC : nB ≤ nC
  · have hmin : min nB nC = nB := min_eq_left hBC
    have hmax : max nB nC = nC := max_eq_right hBC
    rw [hmin, hmax] at hreg
    rcases hreg with hB2 | hCbig
    · exact hdepth2 nB nC hB hC hB2 s uB uC hdet e α β γ hα hβ hγ hsteps
    · by_cases hB2 : nB ≤ 2
      · exact hdepth2 nB nC hB hC hB2 s uB uC hdet e α β γ hα hβ hγ hsteps
      · exact threeRay_generalK_stepList_treatProb_le hk (by omega) hCbig s uA uB uC hdet e
          α β γ hα hβ hγ hsteps
  · -- Swap `B` and `C` via relabeling!
    have hCB : nC ≤ nB := by omega
    have hmin : min nB nC = nC := min_eq_right hCB
    have hmax : max nB nC = nB := max_eq_left hCB
    rw [hmin, hmax] at hreg
    have hdet' : det2 uC uB ≠ 0 := by
      have : det2 uC uB = -det2 uB uC := by simp [det2]; ring
      rw [this]; exact neg_ne_zero.mpr hdet
    -- Relabel `Fin (nC + nB + k)` to `Fin (nB + nC + k)` swapping the `B` and `C` blocks:
    let swapBC : Fin (nC + nB + k) ≃ Fin (nB + nC + k) :=
      { toFun := fun i =>
          if h1 : i.val < nC then ⟨nB + i.val, by omega⟩
          else if h2 : i.val < nC + nB then ⟨i.val - nC, by omega⟩
          else ⟨i.val, by have := i.isLt; omega⟩
        invFun := fun i =>
          if h1 : i.val < nB then ⟨nC + i.val, by omega⟩
          else if h2 : i.val < nB + nC then ⟨i.val - nB, by omega⟩
          else ⟨i.val, by have := i.isLt; omega⟩
        left_inv := fun i => by
          have hi := i.isLt; ext; dsimp only
          by_cases h1 : i.val < nC
          · have ha : ¬ nB + i.val < nB := by omega
            have hb : nB + i.val < nB + nC := by omega
            simp [h1, ha, hb]
          · by_cases h2 : i.val < nC + nB
            · have ha : i.val - nC < nB := by omega
              simp [h1, h2, ha]; omega
            · have ha : ¬ i.val < nB := by omega
              have hb : ¬ i.val < nB + nC := by omega
              simp [h1, h2, ha, hb]
        right_inv := fun i => by
          have hi := i.isLt; ext; dsimp only
          by_cases h1 : i.val < nB
          · have ha : ¬ nC + i.val < nC := by omega
            have hb : nC + i.val < nC + nB := by omega
            simp [h1, ha, hb]
          · by_cases h2 : i.val < nB + nC
            · have ha : i.val - nB < nC := by omega
              simp [h1, h2, ha]; omega
            · have ha : ¬ i.val < nC := by omega
              have hb : ¬ i.val < nC + nB := by omega
              simp [h1, h2, ha, hb] }
    let eCast : Fin (nC + nB + k) ≃ Fin (nB + nC + k) := finCongr (by omega)
    let s' : StepList (nC + nB + k) :=
      { steps := fun i => s.steps (eCast i)
        nonzero := fun i => s.nonzero (eCast i)
        sum_eq_zero := by
          have := Equiv.sum_comp eCast s.steps
          rw [this, s.sum_eq_zero] }
    have hprob_eq : s.treatProb = s'.treatProb := by
      have haux : ∀ {n m : ℕ} (h : n = m) (t : StepList n),
          t.treatProb = (StepList.mk (fun i : Fin m => t.steps (finCongr h.symm i))
            (fun i => t.nonzero _)
            (by rw [Equiv.sum_comp (finCongr h.symm) t.steps, t.sum_eq_zero])).treatProb := by
        rintro n _ rfl t; rfl
      exact haux (by omega : nB + nC + k = nC + nB + k) s
    let e' : Equiv.Perm (Fin (nC + nB + k)) := swapBC.trans (e.trans eCast.symm)
    have hsteps' : ∀ i : Fin (nC + nB + k),
        s'.steps (e' i) =
          if h1 : i.val < nC then γ ⟨i.val, h1⟩ • uC
          else if h2 : i.val < nC + nB then β ⟨i.val - nC, by omega⟩ • uB
          else α ⟨i.val - (nC + nB), by omega⟩ • uA := by
      intro i
      change s.steps (e (swapBC i)) = _
      rw [hsteps (swapBC i)]
      by_cases h1 : i.val < nC
      · have hv : (swapBC i).val = nB + i.val := by simp [swapBC, h1]
        have ha : ¬ (swapBC i).val < nB := by omega
        have hb : (swapBC i).val < nB + nC := by omega
        rw [dite_eq_left h1, dite_eq_right ha, dite_eq_left hb]
        congr 2; ext; dsimp; omega
      · by_cases h2 : i.val < nC + nB
        · have hv : (swapBC i).val = i.val - nC := by simp [swapBC, h1, h2]
          have ha : (swapBC i).val < nB := by omega
          rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left ha]
          congr 2; ext; dsimp; omega
        · have hv : (swapBC i).val = i.val := by simp [swapBC, h1, h2]
          have ha : ¬ (swapBC i).val < nB := by omega
          have hb : ¬ (swapBC i).val < nB + nC := by omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right ha, dite_eq_right hb]
          congr 2; ext; dsimp; omega
    have hden : ((nC + nB + k : ℝ) - 1) = ((nB + nC + k : ℝ) - 1) := by ring
    rw [hprob_eq, ← hden]
    rcases hreg with hC2 | hBbig
    · exact hdepth2 nC nB hC hB hC2 s' uC uB hdet' e' α γ β hα hγ hβ hsteps'
    · by_cases hC2 : nC ≤ 2
      · exact hdepth2 nC nB hC hB hC2 s' uC uB hdet' e' α γ β hα hγ hβ hsteps'
      · exact threeRay_generalK_stepList_treatProb_le hk (by omega) hBbig s' uA uC uB hdet' e'
          α γ β hα hγ hβ hsteps'

end Rwd
