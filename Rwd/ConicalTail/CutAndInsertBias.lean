/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.HighDepth

/-!
# Cut-and-Insert Size-Bias Coupling for Cyclic Bad 3-Blocks

This module develops an elementary, measure-theory-free **cut-and-insert size-bias coupling**
with deterministic sensitivity `c = 11` for the count `badCycCount B σ` of bad consecutive cyclic
3-blocks in a uniformly random permutation `σ : Equiv.Perm (Fin m)` (`m ≥ 4`):

1. **`cutAndInsert`**: Deletes a fixed distinct triple `(a, b, c)` from `σ : Equiv.Perm (Fin m)`
   (preserving the relative linear order of the remaining `m - 3` elements) and inserts `(a, b, c)`
   consecutively starting at cyclic position `k : Fin m`.
2. **`sum_cutAndInsert_eq`**: Exact fiber-counting identity:
   `∑ σ, ∑ k, g (cutAndInsert t ht σ k)` equals `m(m-1)(m-2)` times the sum over `IsCycBlockAt`.
3. **`badCycCount_cutAndInsert_le`**: Deterministic sensitivity bound
   `badCycCount B (cutAndInsert t ht σ k) ≤ badCycCount B σ + 11`.
4. **`mgf_badCycCount_le`**: For `μ = B.card / ((m - 1) * (m - 2))` and `θ ≥ 0`,
   `(1 / m!) ∑ σ, exp (-θ * badCycCount B σ) ≤ exp (-(μ / 11) * (1 - exp (-11 * θ)))`.
5. **`prob_badCycCount_le_exp`**, **`prob_badCycCount_eq_zero_le`**, and
   **`prob_badCycCount_le_two_le`**:
   * `ℙ(badCycCount B σ = 0) ≤ exp (-μ / 11)`,
   * `ℙ(badCycCount B σ ≤ 2) ≤ 2 ^ (2 / 11 : ℝ) * exp (-μ / 22)`.
-/

@[expose] public section

namespace Rwd

namespace CutAndInsertBias

open scoped BigOperators

/-- Predicate that a triple `(a, b, c)` of elements of `Fin m` has pairwise distinct entries. -/
def IsDistinctTriple {m : ℕ} (t : Fin m × Fin m × Fin m) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

instance {m : ℕ} (t : Fin m × Fin m × Fin m) : Decidable (IsDistinctTriple t) := by
  unfold IsDistinctTriple; infer_instance

/-- Predicate that `(a, b, c)` appears cyclically consecutively in `σ : Equiv.Perm (Fin m)`
starting at position `k : Fin m`. -/
def IsCycBlockAt {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (t : Fin m × Fin m × Fin m) (k : Fin m) : Prop :=
  σ k = t.1 ∧ σ (k + 1) = t.2.1 ∧ σ (k + 2) = t.2.2

instance {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) (t : Fin m × Fin m × Fin m) (k : Fin m) :
    Decidable (IsCycBlockAt σ t k) := by
  unfold IsCycBlockAt; infer_instance

/-- Number of cyclic positions `k : Fin m` where `(σ k, σ (k + 1), σ (k + 2)) ∈ B`. -/
noncomputable def badCycCount {m : ℕ} [NeZero m]
    (B : Finset (Fin m × Fin m × Fin m)) (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun k : Fin m => (σ k, σ (k + 1), σ (k + 2)) ∈ B).card

/-! ### Section 1: Exact MGF ODE Inequality (Zero Measure Theory) -/

/-- Elementary Grönwall-style MGF bound for a finite average `M(θ) = (1 / N) ∑ x, exp (-θ * X x)`:
if `M'(θ) ≤ -μ * exp (-c * θ) * M(θ)` for all `θ ≥ 0` (with `c > 0`, `M(0) = 1`), then
`M(θ) ≤ exp (-(μ / c) * (1 - exp (-c * θ)))` for all `θ ≥ 0`. -/
theorem mgf_le_of_deriv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℕ) (μ c : ℝ) (hc : 0 < c)
    (hderiv : ∀ θ : ℝ, 0 ≤ θ →
      μ * Real.exp (-c * θ) * (∑ x : ι, Real.exp (-θ * (X x : ℝ))) ≤
        ∑ x : ι, (X x : ℝ) * Real.exp (-θ * (X x : ℝ)))
    (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ x : ι, Real.exp (-θ * (X x : ℝ))) / (Fintype.card ι : ℝ) ≤
      Real.exp (-(μ / c) * (1 - Real.exp (-c * θ))) := by
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  let M : ℝ → ℝ := fun t => (∑ x : ι, Real.exp (-t * (X x : ℝ))) / N
  let g : ℝ → ℝ := fun t => M t * Real.exp ((μ / c) * (1 - Real.exp (-c * t)))
  have hM_deriv : ∀ t : ℝ, HasDerivAt M
      (-(∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) / N) t := by
    intro t
    have hsum : HasDerivAt (fun s => ∑ x : ι, Real.exp (-s * (X x : ℝ)))
        (∑ x : ι, -(X x : ℝ) * Real.exp (-t * (X x : ℝ))) t := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have h1 : HasDerivAt (fun s => -s * (X x : ℝ)) (-(X x : ℝ)) t := by
        simpa using (hasDerivAt_id t).neg.mul_const (X x : ℝ)
      simpa [mul_comm] using h1.exp
    have hneg : (∑ x : ι, -(X x : ℝ) * Real.exp (-t * (X x : ℝ))) =
        -(∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg] at hsum
    exact hsum.div_const N
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.exp ((μ / c) * (1 - Real.exp (-c * s))))
      (μ * Real.exp (-c * t) * Real.exp ((μ / c) * (1 - Real.exp (-c * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun s => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun s => 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
      have := h1.exp.const_sub (1 : ℝ)
      simpa [mul_comm] using this
    have h3 : HasDerivAt (fun s => (μ / c) * (1 - Real.exp (-c * s)))
        (μ * Real.exp (-c * t)) t := by
      have := h2.const_mul (μ / c)
      convert this using 1
      field_simp [ne_of_gt hc]
    simpa [mul_comm] using h3.exp
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ((-(∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) / N +
        M t * (μ * Real.exp (-c * t))) * Real.exp ((μ / c) * (1 - Real.exp (-c * t)))) t := by
    intro t
    have hmul := (hM_deriv t).mul (hexp_deriv t)
    convert hmul using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hg_deriv t).deriv]
      have hhd := hderiv t (le_of_lt ht)
      have hle : -(∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) / N +
          M t * (μ * Real.exp (-c * t)) ≤ 0 := by
        dsimp only [M]
        rw [show -(∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) / N +
            (∑ x : ι, Real.exp (-t * (X x : ℝ))) / N * (μ * Real.exp (-c * t)) =
            (μ * Real.exp (-c * t) * (∑ x : ι, Real.exp (-t * (X x : ℝ))) -
              ∑ x : ι, (X x : ℝ) * Real.exp (-t * (X x : ℝ))) / N by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hN)
      exact mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt (Real.exp_pos _))
  have hg_le : g θ ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) hθ hθ
  have hg0 : g 0 = 1 := by
    simp only [g, M, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sub_self, mul_zero]
    exact div_self (ne_of_gt hN)
  rw [hg0] at hg_le
  have hpos : 0 < Real.exp ((μ / c) * (1 - Real.exp (-c * θ))) := Real.exp_pos _
  have h1 : M θ ≤ (Real.exp ((μ / c) * (1 - Real.exp (-c * θ))))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hg_le (inv_nonneg.mpr (le_of_lt hpos))
    simpa [g, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos)] using hmul
  rwa [← Real.exp_neg, ← neg_mul] at h1

/-- Markov lower-tail bound from `mgf_le_of_deriv_le`:
for any threshold `r : ℕ` and `θ ≥ 0`,
`#{x | X x ≤ r} / |ι| ≤ exp (r * θ - (μ / c) * (1 - exp (-c * θ)))`. -/
theorem prob_le_of_mgf_deriv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℕ) (μ c : ℝ) (hc : 0 < c)
    (hderiv : ∀ θ : ℝ, 0 ≤ θ →
      μ * Real.exp (-c * θ) * (∑ x : ι, Real.exp (-θ * (X x : ℝ))) ≤
        ∑ x : ι, (X x : ℝ) * Real.exp (-θ * (X x : ℝ)))
    (r : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) / (Fintype.card ι : ℝ) ≤
      Real.exp ((r : ℝ) * θ - (μ / c) * (1 - Real.exp (-c * θ))) := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hmgf := mgf_le_of_deriv_le X μ c hc hderiv θ hθ
  have hmarkov : ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) *
      Real.exp (-θ * (r : ℝ)) ≤ ∑ x : ι, Real.exp (-θ * (X x : ℝ)) := by
    calc ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) * Real.exp (-θ * (r : ℝ))
        = ∑ _x ∈ Finset.univ.filter (fun x : ι => X x ≤ r), Real.exp (-θ * (r : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ι => X x ≤ r), Real.exp (-θ * (X x : ℝ)) := by
            refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
            have hle : (X x : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
            nlinarith
      _ ≤ ∑ x : ι, Real.exp (-θ * (X x : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => le_of_lt (Real.exp_pos _))
  have hdiv : ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) / (Fintype.card ι : ℝ) ≤
      Real.exp ((r : ℝ) * θ) * ((∑ x : ι, Real.exp (-θ * (X x : ℝ))) / (Fintype.card ι : ℝ)) := by
    have hmul : ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) ≤
        Real.exp ((r : ℝ) * θ) * ∑ x : ι, Real.exp (-θ * (X x : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hmarkov (le_of_lt (Real.exp_pos ((r : ℝ) * θ)))
      have hcancel : Real.exp ((r : ℝ) * θ) *
          (((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) * Real.exp (-θ * (r : ℝ))) =
          ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) := by
        rw [show Real.exp ((r : ℝ) * θ) *
            (((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) * Real.exp (-θ * (r : ℝ))) =
            ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) *
              (Real.exp ((r : ℝ) * θ) * Real.exp (-θ * (r : ℝ))) by ring,
          ← Real.exp_add, show (r : ℝ) * θ + -θ * (r : ℝ) = 0 by ring, Real.exp_zero, mul_one]
      rwa [hcancel] at h1
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (le_of_lt hN)
  calc ((Finset.univ.filter fun x : ι => X x ≤ r).card : ℝ) / (Fintype.card ι : ℝ)
      ≤ Real.exp ((r : ℝ) * θ) *
          ((∑ x : ι, Real.exp (-θ * (X x : ℝ))) / (Fintype.card ι : ℝ)) := hdiv
    _ ≤ Real.exp ((r : ℝ) * θ) * Real.exp (-(μ / c) * (1 - Real.exp (-c * θ))) :=
        mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((r : ℝ) * θ - (μ / c) * (1 - Real.exp (-c * θ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Special case `r = 0` (`θ → ∞`): `#{x | X x = 0} / |ι| ≤ exp (-μ / c)`. -/
theorem prob_eq_zero_of_mgf_deriv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℕ) (μ c : ℝ) (hc : 0 < c) (hμ : 0 ≤ μ)
    (hderiv : ∀ θ : ℝ, 0 ≤ θ →
      μ * Real.exp (-c * θ) * (∑ x : ι, Real.exp (-θ * (X x : ℝ))) ≤
        ∑ x : ι, (X x : ℝ) * Real.exp (-θ * (X x : ℝ))) :
    ((Finset.univ.filter fun x : ι => X x = 0).card : ℝ) / (Fintype.card ι : ℝ) ≤
      Real.exp (-(μ / c)) := by
  have hle : ∀ θ : ℝ, 0 ≤ θ →
      ((Finset.univ.filter fun x : ι => X x = 0).card : ℝ) / (Fintype.card ι : ℝ) ≤
        Real.exp (-(μ / c) * (1 - Real.exp (-c * θ))) := by
    intro θ hθ
    have h := prob_le_of_mgf_deriv_le X μ c hc hderiv 0 θ hθ
    simpa [Nat.le_zero] using h
  by_contra hgt; push Not at hgt
  set p := ((Finset.univ.filter fun x : ι => X x = 0).card : ℝ) / (Fintype.card ι : ℝ)
  have hp_pos : 0 < p := lt_trans (Real.exp_pos _) hgt
  by_cases hμ0 : μ = 0
  · have := hle 0 le_rfl; simp [hμ0] at this hgt; linarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    have hlog : -(μ / c) < Real.log p := by
      have := Real.log_lt_log (Real.exp_pos _) hgt; rwa [Real.log_exp] at this
    set δ := Real.log p + μ / c
    have hδ : 0 < δ := by linarith
    let θ := max 0 ((Real.log ((μ / c) / δ) + 1) / c)
    have hθ : 0 ≤ θ := le_max_left _ _
    have h1 := hle θ hθ
    have h2 : Real.log p ≤ -(μ / c) * (1 - Real.exp (-c * θ)) := by
      have := Real.log_le_log hp_pos h1; rwa [Real.log_exp] at this
    have h3 : δ ≤ (μ / c) * Real.exp (-c * θ) := by dsimp only [δ]; linarith
    have h4 : (Real.log ((μ / c) / δ) + 1) / c ≤ θ := le_max_right _ _
    have h5 : Real.log ((μ / c) / δ) + 1 ≤ c * θ := by
      have := mul_le_mul_of_nonneg_left h4 (le_of_lt hc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    have h6 : Real.exp (-c * θ) < δ / (μ / c) := by
      have hexp1 : Real.exp (Real.log ((μ / c) / δ)) < Real.exp (c * θ) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_log (div_pos (div_pos hμ_pos hc) hδ)] at hexp1
      have hinv := inv_strictAnti₀ (div_pos (div_pos hμ_pos hc) hδ) hexp1
      rwa [inv_div, ← Real.exp_neg, ← neg_mul] at hinv
    have h7 : (μ / c) * Real.exp (-c * θ) < δ := by
      have := mul_lt_mul_of_pos_left h6 (div_pos hμ_pos hc)
      rwa [mul_div_cancel₀ _ (ne_of_gt (div_pos hμ_pos hc))] at this
    linarith

/-! ### Section 2: Cut-and-Insert Map, Exact Fiber Counting & Sensitivity `c = 11` -/

/-- Set of positions in `σ : Equiv.Perm (Fin m)` not mapped to `{t.1, t.2.1, t.2.2}`. -/
def remPosSet {m : ℕ} (t : Fin m × Fin m × Fin m) (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun p => σ p ≠ t.1 ∧ σ p ≠ t.2.1 ∧ σ p ≠ t.2.2

lemma card_remPosSet {m : ℕ} (_hm : 4 ≤ m) {t : Fin m × Fin m × Fin m} (ht : IsDistinctTriple t)
    (σ : Equiv.Perm (Fin m)) : (remPosSet t σ).card = m - 3 := by
  have hcompl : remPosSet t σ = Finset.univ \ {σ.symm t.1, σ.symm t.2.1, σ.symm t.2.2} := by
    ext p
    simp only [remPosSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (by rw [h, σ.apply_symm_apply]),
      fun h => h2 (by rw [h, σ.apply_symm_apply]),
      fun h => h3 (by rw [h, σ.apply_symm_apply])⟩,
      fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (by rw [← h, σ.symm_apply_apply]),
        fun h => h2 (by rw [← h, σ.symm_apply_apply]),
        fun h => h3 (by rw [← h, σ.symm_apply_apply])⟩⟩
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have h3 : ({σ.symm t.1, σ.symm t.2.1, σ.symm t.2.2} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact fun h => ht.2.2 (σ.symm.injective h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => ht.1 (σ.symm.injective h), fun h => ht.2.1 (σ.symm.injective h)⟩
  rw [h3]

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {k : ℕ}
    {s t : Finset α} (h : s = t) (hs : s.card = k) (ht : t.card = k) (i : Fin k) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst h; rfl

/-- Cut `(t.1, t.2.1, t.2.2)` out of `σ : Equiv.Perm (Fin m)` and insert them consecutively
starting at cyclic position `k : Fin m`. -/
noncomputable def cutAndInsert {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) : Equiv.Perm (Fin m) :=
  let rem := (remPosSet t σ).orderEmbOfFin (card_remPosSet hm ht σ)
  let fn (pos : Fin m) : Fin m :=
    let d := (pos - k).val
    if d = 0 then t.1
    else if d = 1 then t.2.1
    else if d = 2 then t.2.2
    else σ (rem ⟨d - 3, by have := (pos - k).isLt; omega⟩)
  have hinj : Function.Injective fn := by
    intro p₁ p₂ h
    dsimp only [fn] at h
    have hmem : ∀ i : Fin (m - 3), σ (rem i) ≠ t.1 ∧ σ (rem i) ≠ t.2.1 ∧ σ (rem i) ≠ t.2.2 :=
      fun i => (Finset.mem_filter.mp ((remPosSet t σ).orderEmbOfFin_mem _ i)).2
    split_ifs at h with h1 h2 h3 h4 h5 h6 h4 h5 h6 h4 h5 h6 h4 h5 h6
    · have : p₁ - k = p₂ - k := Fin.ext (by omega); exact sub_left_inj.mp this
    · exact False.elim (ht.1 h)
    · exact False.elim (ht.2.1 h)
    · exact False.elim ((hmem _).1 h.symm)
    · exact False.elim (ht.1 h.symm)
    · have : p₁ - k = p₂ - k := Fin.ext (by omega); exact sub_left_inj.mp this
    · exact False.elim (ht.2.2 h)
    · exact False.elim ((hmem _).2.1 h.symm)
    · exact False.elim (ht.2.1 h.symm)
    · exact False.elim (ht.2.2 h.symm)
    · have : p₁ - k = p₂ - k := Fin.ext (by omega); exact sub_left_inj.mp this
    · exact False.elim ((hmem _).2.2 h.symm)
    · exact False.elim ((hmem _).1 h)
    · exact False.elim ((hmem _).2.1 h)
    · exact False.elim ((hmem _).2.2 h)
    · have h' := congrArg Fin.val (rem.injective (σ.injective h))
      dsimp only at h'
      have : p₁ - k = p₂ - k := Fin.ext (by omega)
      exact sub_left_inj.mp this
  Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)

lemma cutAndInsert_apply {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (σ : Equiv.Perm (Fin m)) (k pos : Fin m) :
    cutAndInsert hm t ht σ k pos =
      let d := (pos - k).val
      if d = 0 then t.1
      else if d = 1 then t.2.1
      else if d = 2 then t.2.2
      else σ ((remPosSet t σ).orderEmbOfFin (card_remPosSet hm ht σ)
        ⟨d - 3, by have := (pos - k).isLt; omega⟩) := rfl

lemma cutAndInsert_isCycBlockAt {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    IsCycBlockAt (cutAndInsert hm t ht σ k) t k := by
  have h1 : ((k + 1) - k : Fin m).val = 1 := by
    rw [add_sub_cancel_left]; change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((k + 2) - k : Fin m).val = 2 := by
    rw [add_sub_cancel_left]; change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [cutAndInsert_apply]; simp
  · rw [cutAndInsert_apply]; simp only [h1, one_ne_zero, ↓reduceIte]
  · rw [cutAndInsert_apply]; simp only [h2, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]

/-- Exact fiber-size lemma: for fixed distinct `t`, `k`, and `σ'` with `IsCycBlockAt σ' t k`,
exactly `m * (m - 1) * (m - 2)` permutations `σ : Equiv.Perm (Fin m)` satisfy
`cutAndInsert hm t ht σ k = σ'`. -/
lemma card_cutAndInsert_fiber {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (k : Fin m) (σ' : Equiv.Perm (Fin m)) (hblk : IsCycBlockAt σ' t k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => cutAndInsert hm t ht σ k = σ').card =
      m * (m - 1) * (m - 2) := by
  let D := Finset.univ.filter fun q : Fin m × Fin m × Fin m => IsDistinctTriple q
  have hD_card : D.card = m * (m - 1) * (m - 2) := by
    -- Biject `D` via `∑ p1, ∑ p2 ≠ p1, ∑ p3 ∉ {p1, p2}, 1`.
    have h1 : D = (Finset.univ : Finset (Fin m)).biUnion fun p1 =>
        ((Finset.univ.erase p1).biUnion fun p2 =>
          (((Finset.univ.erase p1).erase p2).image fun p3 => (p1, p2, p3))) := by
      ext ⟨p1, p2, p3⟩
      dsimp only [D]; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, and_true, IsDistinctTriple,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h12, h13, h23⟩
        exact ⟨p1, ⟨p2, h12.symm, ⟨p3, ⟨h23.symm, h13.symm⟩, rfl, rfl, rfl⟩⟩⟩
      · rintro ⟨_, ⟨_, h12, ⟨_, ⟨h23, h13⟩, rfl, rfl, rfl⟩⟩⟩
        exact ⟨h12.symm, h13.symm, h23.symm⟩
    rw [h1, Finset.card_biUnion]
    · trans ∑ _p1 : Fin m, (m - 1) * (m - 2)
      · refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.card_biUnion]
        · trans ∑ _p2 ∈ Finset.univ.erase p1, (m - 2)
          · refine Finset.sum_congr rfl fun p2 hp2 => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hp2).1, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · intro x _ y _ hxy
          change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, heq⟩
          exact hxy (congrArg (fun u => u.2.1) heq).symm
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    · intro x _ y _ hxy
      change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      exact hxy (congrArg Prod.fst heq).symm
  rw [← hD_card]
  refine Finset.card_bij (fun σ _ => (σ.symm t.1, σ.symm t.2.1, σ.symm t.2.2)) ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => ht.1 (σ.symm.injective h),
      fun h => ht.2.1 (σ.symm.injective h),
      fun h => ht.2.2 (σ.symm.injective h)⟩
  · intro σ₁ h₁ σ₂ h₂ heq
    have hc1 := (Finset.mem_filter.mp h₁).2
    have hc2 := (Finset.mem_filter.mp h₂).2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨he1, he2, he3⟩
    have hrem_eq : remPosSet t σ₁ = remPosSet t σ₂ := by
      ext p; simp only [remPosSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m), σ p ≠ x ↔ p ≠ σ.symm x :=
        fun σ x => ⟨fun h hp => h (by rw [hp, σ.apply_symm_apply]),
          fun h hp => h (by rw [← hp, σ.symm_apply_apply])⟩
      rw [hiff, hiff, hiff, hiff, hiff, hiff, he1, he2, he3]
    ext p
    by_cases hp1 : p = σ₁.symm t.1
    · rw [hp1, σ₁.apply_symm_apply, he1, σ₂.apply_symm_apply]
    · by_cases hp2 : p = σ₁.symm t.2.1
      · rw [hp2, σ₁.apply_symm_apply, he2, σ₂.apply_symm_apply]
      · by_cases hp3 : p = σ₁.symm t.2.2
        · rw [hp3, σ₁.apply_symm_apply, he3, σ₂.apply_symm_apply]
        · have hp_mem : p ∈ remPosSet t σ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hp1 (by rw [← h, σ₁.symm_apply_apply]),
            fun h => hp2 (by rw [← h, σ₁.symm_apply_apply]),
            fun h => hp3 (by rw [← h, σ₁.symm_apply_apply])⟩
          let j := ((remPosSet t σ₁).orderIsoOfFin (card_remPosSet hm ht σ₁)).symm ⟨p, hp_mem⟩
          have hj1 : (remPosSet t σ₁).orderEmbOfFin (card_remPosSet hm ht σ₁) j = p := by
            change (((remPosSet t σ₁).orderIsoOfFin (card_remPosSet hm ht σ₁)) j).val = p; simp [j]
          have hj2 : (remPosSet t σ₂).orderEmbOfFin (card_remPosSet hm ht σ₂) j = p := by
            have hcongr : (remPosSet t σ₁).orderEmbOfFin (card_remPosSet hm ht σ₁) j =
                (remPosSet t σ₂).orderEmbOfFin (card_remPosSet hm ht σ₂) j :=
              orderEmbOfFin_congr hrem_eq _ _ j
            rw [← hcongr, hj1]
          let pos : Fin m := k + ⟨3 + j.val, by omega⟩
          have hd : (pos - k).val = 3 + j.val := by
            simp only [pos, add_sub_cancel_left]
          have h1' := congrFun (congrArg DFunLike.coe hc1) pos
          have h2' := congrFun (congrArg DFunLike.coe hc2) pos
          rw [cutAndInsert_apply] at h1' h2'
          simp only [hd, show 3 + j.val ≠ 0 by omega, show 3 + j.val ≠ 1 by omega,
            show 3 + j.val ≠ 2 by omega, ↓reduceIte] at h1' h2'
          have hfin : (⟨3 + j.val - 3, by have := (pos - k).isLt; omega⟩ : Fin (m - 3)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hfin, hj1] at h1'
          rw [hfin, hj2] at h2'
          rw [h1', h2']
  · rintro ⟨p1, p2, p3⟩ hq
    have hdist : IsDistinctTriple (p1, p2, p3) := (Finset.mem_filter.mp hq).2
    let R : Finset (Fin m) := Finset.univ \ {p1, p2, p3}
    have hR_card : R.card = m - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have h3 : ({p1, p2, p3} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hdist.2.2
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hdist.1, hdist.2.1⟩
      rw [h3]
    let fn (p : Fin m) : Fin m :=
      if h1 : p = p1 then t.1
      else if h2 : p = p2 then t.2.1
      else if h3 : p = p3 then t.2.2
      else
        have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2, h3⟩⟩
        let j := (R.orderIsoOfFin hR_card).symm ⟨p, hpR⟩
        σ' (k + ⟨3 + j.val, by omega⟩)
    have hσ'_ne : ∀ j : Fin (m - 3),
        σ' (k + ⟨3 + j.val, by omega⟩) ≠ t.1 ∧
        σ' (k + ⟨3 + j.val, by omega⟩) ≠ t.2.1 ∧
        σ' (k + ⟨3 + j.val, by omega⟩) ≠ t.2.2 := by
      intro j
      have h1v : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
      have h2v : (2 : Fin m).val = 2 := by change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [← hblk.1] at h
        have h0 : (⟨3 + j.val, by omega⟩ : Fin m) = 0 :=
          add_left_cancel (a := k) (by simpa using σ'.injective h)
        have := congrArg Fin.val h0; dsimp at this; omega
      · rw [← hblk.2.1] at h
        have hv := congrArg Fin.val (add_left_cancel (σ'.injective h))
        rw [h1v] at hv; dsimp at hv; omega
      · rw [← hblk.2.2] at h
        have hv := congrArg Fin.val (add_left_cancel (σ'.injective h))
        rw [h2v] at hv; dsimp at hv; omega
    have hinj : Function.Injective fn := by
      intro x y h; dsimp only [fn] at h
      have h12 : p2 ≠ p1 := hdist.1.symm
      have h13 : p3 ≠ p1 := hdist.2.1.symm
      have h23 : p3 ≠ p2 := hdist.2.2.symm
      by_cases hx1 : x = p1
      · simp only [hx1, ↓reduceDIte] at h
        by_cases hy1 : y = p1
        · rw [hx1, hy1]
        · by_cases hy2 : y = p2
          · simp only [hy2, h12, ↓reduceDIte] at h; exact False.elim (ht.1 h)
          · by_cases hy3 : y = p3
            · simp only [hy3, h13, h23, ↓reduceDIte] at h; exact False.elim (ht.2.1 h)
            · simp only [hy1, hy2, hy3, ↓reduceDIte] at h; exact False.elim ((hσ'_ne _).1 h.symm)
      · by_cases hx2 : x = p2
        · simp only [hx2, h12, ↓reduceDIte] at h
          by_cases hy1 : y = p1
          · simp only [hy1, ↓reduceDIte] at h; exact False.elim (ht.1 h.symm)
          · by_cases hy2 : y = p2
            · rw [hx2, hy2]
            · by_cases hy3 : y = p3
              · simp only [hy3, h13, h23, ↓reduceDIte] at h; exact False.elim (ht.2.2 h)
              · simp only [hy1, hy2, hy3, ↓reduceDIte] at h
                exact False.elim ((hσ'_ne _).2.1 h.symm)
        · by_cases hx3 : x = p3
          · simp only [hx3, h13, h23, ↓reduceDIte] at h
            by_cases hy1 : y = p1
            · simp only [hy1, ↓reduceDIte] at h; exact False.elim (ht.2.1 h.symm)
            · by_cases hy2 : y = p2
              · simp only [hy2, h12, ↓reduceDIte] at h; exact False.elim (ht.2.2 h.symm)
              · by_cases hy3 : y = p3
                · rw [hx3, hy3]
                · simp only [hy1, hy2, hy3, ↓reduceDIte] at h
                  exact False.elim ((hσ'_ne _).2.2 h.symm)
          · simp only [hx1, hx2, hx3, ↓reduceDIte] at h
            by_cases hy1 : y = p1
            · simp only [hy1, ↓reduceDIte] at h; exact False.elim ((hσ'_ne _).1 h)
            · by_cases hy2 : y = p2
              · simp only [hy2, h12, ↓reduceDIte] at h; exact False.elim ((hσ'_ne _).2.1 h)
              · by_cases hy3 : y = p3
                · simp only [hy3, h13, h23, ↓reduceDIte] at h
                  exact False.elim ((hσ'_ne _).2.2 h)
                · simp only [hy1, hy2, hy3, ↓reduceDIte] at h
                  have hv := congrArg Fin.val (add_left_cancel (σ'.injective h))
                  dsimp only at hv
                  have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hx1, hx2, hx3⟩⟩
                  have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hy1, hy2, hy3⟩⟩
                  have hj : (R.orderIsoOfFin hR_card).symm ⟨x, hxR⟩ =
                      (R.orderIsoOfFin hR_card).symm ⟨y, hyR⟩ := Fin.ext (by omega)
                  exact congrArg Subtype.val ((R.orderIsoOfFin hR_card).symm.injective hj)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
    have hσ1 : σ p1 = t.1 := by change fn p1 = t.1; simp [fn]
    have hσ2 : σ p2 = t.2.1 := by change fn p2 = t.2.1; simp [fn, hdist.1.symm]
    have hσ3 : σ p3 = t.2.2 := by
      change fn p3 = t.2.2; simp [fn, hdist.2.1.symm, hdist.2.2.symm]
    have hrem : remPosSet t σ = R := by
      ext p; simp only [remPosSet, R, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun hp => h1 (by rw [hp, hσ1]), fun hp => h2 (by rw [hp, hσ2]),
          fun hp => h3 (by rw [hp, hσ3])⟩
      · rintro ⟨h1, h2, h3⟩
        have hfn : σ p = σ' (k + ⟨3 + ((R.orderIsoOfFin hR_card).symm
            ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp_all⟩⟩).val, by omega⟩) := by
          change fn p = _; simp [fn, h1, h2, h3]
        rw [hfn]; exact hσ'_ne _
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply Equiv.ext; intro pos
      rw [cutAndInsert_apply]
      dsimp only
      by_cases hd0 : (pos - k).val = 0
      · simp only [hd0, ↓reduceIte]
        have : pos = k := sub_eq_zero.mp (Fin.ext hd0)
        rw [this, hblk.1]
      · by_cases hd1 : (pos - k).val = 1
        · simp only [hd1, one_ne_zero, ↓reduceIte]
          have h1v : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
          have : pos = k + 1 := eq_add_of_sub_eq' (Fin.ext (by rw [h1v]; exact hd1))
          rw [this, hblk.2.1]
        · by_cases hd2 : (pos - k).val = 2
          · simp only [hd2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
            have h2v : (2 : Fin m).val = 2 := by change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
            have : pos = k + 2 := eq_add_of_sub_eq' (Fin.ext (by rw [h2v]; exact hd2))
            rw [this, hblk.2.2]
          · simp only [hd0, hd1, hd2, ↓reduceIte]
            let j : Fin (m - 3) := ⟨(pos - k).val - 3, by have := (pos - k).isLt; omega⟩
            have hcongr : (remPosSet t σ).orderEmbOfFin (card_remPosSet hm ht σ) j =
                R.orderEmbOfFin hR_card j := orderEmbOfFin_congr hrem _ _ j
            rw [hcongr]
            set p := R.orderEmbOfFin hR_card j
            have hpR : p ∈ R := R.orderEmbOfFin_mem hR_card j
            have hp_ne : p ≠ p1 ∧ p ≠ p2 ∧ p ≠ p3 := by
              have := (Finset.mem_sdiff.mp hpR).2
              simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using this
            have hfn : σ p = σ' (k + ⟨3 + ((R.orderIsoOfFin hR_card).symm ⟨p, hpR⟩).val,
                by omega⟩) := by change fn p = _; simp [fn, hp_ne.1, hp_ne.2.1, hp_ne.2.2]
            rw [hfn]
            have hj_eq : ((R.orderIsoOfFin hR_card).symm ⟨p, hpR⟩).val = j.val := by
              have : (R.orderIsoOfFin hR_card).symm ⟨p, hpR⟩ = j := by
                have h1 : (⟨p, hpR⟩ : R) = R.orderIsoOfFin hR_card j := rfl
                rw [h1, OrderIso.symm_apply_apply]
              exact congrArg Fin.val this
            congr 1; symm; apply eq_add_of_sub_eq'; apply Fin.ext; dsimp [j] at hj_eq ⊢; omega
    · refine Prod.ext (by rw [← hσ1, σ.symm_apply_apply])
        (Prod.ext (by rw [← hσ2, σ.symm_apply_apply]) (by rw [← hσ3, σ.symm_apply_apply]))

/-- Exact cut-and-insert double-counting identity:
for any `g : Equiv.Perm (Fin m) → ℝ` and distinct triple `t`,
`∑ σ, ∑ k, g (cutAndInsert hm t ht σ k)` equals `m(m-1)(m-2)` times the sum over `IsCycBlockAt`. -/
lemma sum_cutAndInsert_eq {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (g : Equiv.Perm (Fin m) → ℝ) :
    ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m, g (cutAndInsert hm t ht σ k) =
      ((m * (m - 1) * (m - 2) : ℕ) : ℝ) *
        ∑ σ' : Equiv.Perm (Fin m),
          ∑ _k ∈ Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k), g σ' := by
  rw [Finset.sum_comm]
  have hcomm : ∑ σ' : Equiv.Perm (Fin m),
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k), g σ' =
      ∑ k : Fin m,
        ∑ σ' ∈ Finset.univ.filter (fun σ' : Equiv.Perm (Fin m) => IsCycBlockAt σ' t k), g σ' := by
    simp only [Finset.sum_filter]; exact Finset.sum_comm
  rw [hcomm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    (t := Finset.univ.filter fun σ' : Equiv.Perm (Fin m) => IsCycBlockAt σ' t k)
    (g := fun σ => cutAndInsert hm t ht σ k)
    (f := fun σ => g (cutAndInsert hm t ht σ k))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, cutAndInsert_isCycBlockAt hm t ht σ k⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun σ' hσ' => ?_
  have hblk := (Finset.mem_filter.mp hσ').2
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ => cutAndInsert hm t ht σ k = σ'),
      g (cutAndInsert hm t ht σ k) =
      ((Finset.univ.filter (fun σ => cutAndInsert hm t ht σ k = σ')).card : ℝ) * g σ' := by
    have heq : ∀ σ ∈ Finset.univ.filter (fun σ => cutAndInsert hm t ht σ k = σ'),
        g (cutAndInsert hm t ht σ k) = g σ' := fun σ h => by rw [(Finset.mem_filter.mp h).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, card_cutAndInsert_fiber hm t ht k σ' hblk]

/-- **Deterministic Sensitivity Bound (`c = 11`)**:
`badCycCount B (cutAndInsert hm t ht σ k) ≤ badCycCount B σ + 11`. -/
lemma badCycCount_cutAndInsert_le {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (B : Finset (Fin m × Fin m × Fin m))
    (t : Fin m × Fin m × Fin m) (ht : IsDistinctTriple t)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    badCycCount B (cutAndInsert hm t ht σ k) ≤ badCycCount B σ + 11 := by
  classical
  let σ' := cutAndInsert hm t ht σ k
  let rem := (remPosSet t σ).orderEmbOfFin (card_remPosSet hm ht σ)
  let S' := Finset.univ.filter fun j : Fin m => (σ' j, σ' (j + 1), σ' (j + 2)) ∈ B
  let S := Finset.univ.filter fun u : Fin m => (σ u, σ (u + 1), σ (u + 2)) ∈ B
  -- Partition `S'` into:
  -- (1) `S_touch`: `(j - k).val ∈ {0, 1, 2, m - 2, m - 1}` (at most 5 elements),
  -- (2) `S_pres`: `3 ≤ (j - k).val ≤ m - 3` and `rem (d-3), rem (d-2), rem (d-1)` are consecutive,
  -- (3) `S_gap`: `3 ≤ (j - k).val ≤ m - 3` and either `rem (d-2) ≠ rem (d-3) + 1` or
  --     `rem (d-1) ≠ rem (d-2) + 1` (at most 6 elements, 2 per deleted position).
  let S_touch := S'.filter fun j =>
    (j - k).val < 3 ∨ m - 2 ≤ (j - k).val
  let S_mid := S'.filter fun j =>
    3 ≤ (j - k).val ∧ (j - k).val < m - 2
  let isConsec (j : Fin m) : Prop :=
    ∃ (h1 : 3 ≤ (j - k).val) (h2 : (j - k).val < m - 2),
      (rem ⟨(j - k).val - 2, by omega⟩).val = (rem ⟨(j - k).val - 3, by omega⟩).val + 1 ∧
      (rem ⟨(j - k).val - 1, by omega⟩).val = (rem ⟨(j - k).val - 2, by omega⟩).val + 1
  let S_pres := S_mid.filter isConsec
  let S_gap := S_mid.filter fun j => ¬ isConsec j
  have hS'_sub : S' ⊆ S_touch ∪ (S_pres ∪ S_gap) := by
    intro j hj
    by_cases h1 : (j - k).val < 3 ∨ m - 2 ≤ (j - k).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · have hmid : j ∈ S_mid := Finset.mem_filter.mpr ⟨hj, by omega⟩
      by_cases hc : isConsec j
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmid, hc⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmid, hc⟩))
  -- (1) `S_touch.card ≤ 5`:
  have htouch : S_touch.card ≤ 5 := by
    have hsub : S_touch.image (fun j => (j - k).val) ⊆ {0, 1, 2, m - 2, m - 1} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have h1 := (Finset.mem_filter.mp hj).2
      have hlt := (j - k).isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hinj : Set.InjOn (fun j : Fin m => (j - k).val) S_touch := fun x _ y _ h =>
      sub_left_inj.mp (Fin.ext h)
    calc S_touch.card = (S_touch.image (fun j => (j - k).val)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({0, 1, 2, m - 2, m - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 5 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))))))
  -- Helper: for `3 ≤ (j - k).val < m - 2`, `(σ' j, σ' (j + 1), σ' (j + 2))` equals
  -- `(σ (rem (d - 3)), σ (rem (d - 2)), σ (rem (d - 1)))`.
  have hσ'_mid : ∀ j : Fin m, ∀ (h1 : 3 ≤ (j - k).val) (h2 : (j - k).val < m - 2),
      σ' j = σ (rem ⟨(j - k).val - 3, by omega⟩) ∧
      σ' (j + 1) = σ (rem ⟨(j - k).val - 2, by omega⟩) ∧
      σ' (j + 2) = σ (rem ⟨(j - k).val - 1, by omega⟩) := by
    intro j h1 h2
    have h1v : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin m).val = 2 := by change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
    have hd1 : ((j + 1) - k).val = (j - k).val + 1 := by
      rw [show (j + 1) - k = (j - k) + 1 by abel, Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
    have hd2 : ((j + 2) - k).val = (j - k).val + 2 := by
      rw [show (j + 2) - k = (j - k) + 2 by abel, Fin.val_add, h2v, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [σ']; rw [cutAndInsert_apply]
      simp only [show (j - k).val ≠ 0 by omega, show (j - k).val ≠ 1 by omega,
        show (j - k).val ≠ 2 by omega, ↓reduceIte]; rfl
    · dsimp only [σ']; rw [cutAndInsert_apply]
      simp only [hd1, show (j - k).val + 1 ≠ 0 by omega, show (j - k).val + 1 ≠ 1 by omega,
        show (j - k).val + 1 ≠ 2 by omega, ↓reduceIte]
      congr 2
    · dsimp only [σ']; rw [cutAndInsert_apply]
      simp only [hd2, show (j - k).val + 2 ≠ 0 by omega, show (j - k).val + 2 ≠ 1 by omega,
        show (j - k).val + 2 ≠ 2 by omega, ↓reduceIte]
      congr 2
  -- (2) `S_pres.card ≤ S.card`:
  have hpres : S_pres.card ≤ S.card := by
    let f : Fin m → Fin m := fun j =>
      if h : 3 ≤ (j - k).val ∧ (j - k).val < m - 2 then
        rem ⟨(j - k).val - 3, by omega⟩
      else 0
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      rw [Finset.mem_coe] at hj ⊢
      obtain ⟨hj_mid, h1, h2, hc1, hc2⟩ := Finset.mem_filter.mp hj
      have hjB := (Finset.mem_filter.mp (Finset.mem_filter.mp hj_mid).1).2
      have hmid := hσ'_mid j h1 h2
      have hfj : f j = rem ⟨(j - k).val - 3, by omega⟩ := by
        simp only [f, h1, h2, and_self, ↓reduceDIte]
      rw [hfj]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1v : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
      have h2v : (2 : Fin m).val = 2 := by change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
      have hu1 : rem ⟨(j - k).val - 3, by omega⟩ + 1 = rem ⟨(j - k).val - 2, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add, h1v, ← hc1, Nat.mod_eq_of_lt (rem _).isLt]
      have hu2 : rem ⟨(j - k).val - 3, by omega⟩ + 2 = rem ⟨(j - k).val - 1, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add, h2v,
          show (rem ⟨(j - k).val - 3, by omega⟩).val + 2 =
            (rem ⟨(j - k).val - 1, by omega⟩).val by omega,
          Nat.mod_eq_of_lt (rem _).isLt]
      rw [hu1, hu2, ← hmid.1, ← hmid.2.1, ← hmid.2.2]; exact hjB
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe] at hj₁ hj₂
      have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
      simp only [f, hm1.1, hm1.2, hm2.1, hm2.2, and_self, ↓reduceDIte] at heq
      have hv := congrArg Fin.val (rem.injective heq); dsimp at hv
      exact (sub_left_inj (a := k)).mp (Fin.ext (by omega))
  -- (3) `S_gap.card ≤ 6`:
  -- Every `j ∈ S_gap` has a gap index `i ∈ {0, ..., m - 5}` with `rem (i + 1) > rem i + 1`
  -- where either `i = (j - k).val - 3` or `i = (j - k).val - 2`.
  have hgap : S_gap.card ≤ 6 := by
    let GapIdx := Finset.univ.filter fun i : Fin (m - 3) =>
      ∃ hi : i.val + 1 < m - 3, (rem i).val + 1 < (rem ⟨i.val + 1, hi⟩).val
    have hGap_le : GapIdx.card ≤ 3 := by
      let Del : Finset (Fin m) := {σ.symm t.1, σ.symm t.2.1, σ.symm t.2.2}
      have hex : ∀ i ∈ GapIdx, ∃ p ∈ Del,
          (rem i).val < p.val ∧
          ∀ hi : i.val + 1 < m - 3, p.val < (rem ⟨i.val + 1, hi⟩).val := by
        intro i hi
        obtain ⟨hi1, hlt⟩ := (Finset.mem_filter.mp hi).2
        let p : Fin m := ⟨(rem i).val + 1, by
          have := (rem ⟨i.val + 1, hi1⟩).isLt; omega⟩
        have hp_not : p ∉ remPosSet t σ := by
          intro hmem
          let r := ((remPosSet t σ).orderIsoOfFin (card_remPosSet hm ht σ)).symm ⟨p, hmem⟩
          have hr_eq : rem r = p := by
            change (((remPosSet t σ).orderIsoOfFin (card_remPosSet hm ht σ)) r).val = p; simp [r]
          have h1 : i.val < r.val := by
            by_contra hle; push Not at hle
            have hmono := Fin.le_def.mp (rem.monotone (Fin.le_def.mpr hle))
            rw [hr_eq] at hmono; dsimp [p] at hmono; omega
          have h2 : r.val < i.val + 1 := by
            by_contra hge; push Not at hge
            have hmono := Fin.le_def.mp
              (rem.monotone (show (⟨i.val + 1, hi1⟩ : Fin (m - 3)) ≤ r from Fin.le_def.mpr hge))
            rw [hr_eq] at hmono; dsimp [p] at hmono; omega
          omega
        have hp_del : p ∈ Del := by
          simp only [remPosSet, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and_or, not_ne_iff] at hp_not
          simp only [Del, Finset.mem_insert, Finset.mem_singleton]
          rcases hp_not with h | h | h
          · left; rw [← h, σ.symm_apply_apply]
          · right; left; rw [← h, σ.symm_apply_apply]
          · right; right; rw [← h, σ.symm_apply_apply]
        exact ⟨p, hp_del, by dsimp [p]; omega, fun _ => by dsimp [p]; omega⟩
      choose witness hw_mem hw_lo hw_hi using hex
      have hinj : Set.InjOn (fun i => if h : i ∈ GapIdx then witness i h else 0) GapIdx := by
        intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_coe] at hi₁ hi₂
        simp only [hi₁, hi₂, ↓reduceDIte] at heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hi1' : i₁.val + 1 < m - 3 := by have := i₂.isLt; omega
          have hle : (rem ⟨i₁.val + 1, hi1'⟩).val ≤ (rem i₂).val :=
            Fin.le_def.mp (rem.monotone (Fin.le_def.mpr (by dsimp; omega)))
          have := hw_hi i₁ hi₁ hi1'; have := hw_lo i₂ hi₂; rw [heq] at *; omega
        · have hi2' : i₂.val + 1 < m - 3 := by have := i₁.isLt; omega
          have hle : (rem ⟨i₂.val + 1, hi2'⟩).val ≤ (rem i₁).val :=
            Fin.le_def.mp (rem.monotone (Fin.le_def.mpr (by dsimp; omega)))
          have := hw_hi i₂ hi₂ hi2'; have := hw_lo i₁ hi₁; rw [← heq] at *; omega
      calc GapIdx.card ≤ Del.card :=
            Finset.card_le_card_of_injOn _ (fun i hi => by
              rw [Finset.mem_coe] at hi ⊢; simp only [hi, ↓reduceDIte]; exact hw_mem i hi) hinj
        _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))
    let Gmap (j : Fin m) : Fin (m - 3) × Bool :=
      if h : 3 ≤ (j - k).val ∧ (j - k).val < m - 2 then
        if (rem ⟨(j - k).val - 3, by omega⟩).val + 1 < (rem ⟨(j - k).val - 2, by omega⟩).val then
          (⟨(j - k).val - 3, by omega⟩, false)
        else
          (⟨(j - k).val - 2, by omega⟩, true)
      else (⟨0, by omega⟩, false)
    have hmaps : Set.MapsTo Gmap (S_gap : Set _)
        ((GapIdx ×ˢ ({false, true} : Finset Bool) : Finset _) : Set _) := by
      intro j hj
      rw [Finset.mem_coe] at hj ⊢
      obtain ⟨hj_mid, hnc⟩ := Finset.mem_filter.mp hj
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj_mid).2
      have hlt1 : (rem ⟨(j - k).val - 3, by omega⟩).val < (rem ⟨(j - k).val - 2, by omega⟩).val :=
        rem.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt2 : (rem ⟨(j - k).val - 2, by omega⟩).val < (rem ⟨(j - k).val - 1, by omega⟩).val :=
        rem.strictMono (Fin.mk_lt_mk.mpr (by omega))
      simp only [Gmap, h1, h2, and_self, ↓reduceDIte]
      split_ifs with hgap1
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by dsimp; omega, ?_⟩⟩, by simp⟩
        have hfin : (⟨(j - k).val - 3 + 1, by omega⟩ : Fin (m - 3)) =
            ⟨(j - k).val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [hfin] using hgap1
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by dsimp; omega, ?_⟩⟩, by simp⟩
        have hfin : (⟨(j - k).val - 2 + 1, by omega⟩ : Fin (m - 3)) =
            ⟨(j - k).val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt' : (rem ⟨(j - k).val - 2, by omega⟩).val + 1 <
            (rem ⟨(j - k).val - 1, by omega⟩).val := by
          by_contra hle; push Not at hle
          exact hnc ⟨h1, h2, by omega, by omega⟩
        simpa [hfin] using hlt'
    have hinj : Set.InjOn Gmap (S_gap : Set _) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe] at hj₁ hj₂
      have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
      simp only [Gmap, hm1.1, hm1.2, hm2.1, hm2.2, and_self, ↓reduceDIte] at heq
      split_ifs at heq with g1 g2 g2
      · have hv := congrArg (fun x => x.1.val) heq; dsimp at hv
        exact (sub_left_inj (a := k)).mp (Fin.ext (by omega))
      · exact absurd (congrArg Prod.snd heq) Bool.false_ne_true
      · exact absurd (congrArg Prod.snd heq) Bool.false_ne_true.symm
      · have hv := congrArg (fun x => x.1.val) heq; dsimp at hv
        exact (sub_left_inj (a := k)).mp (Fin.ext (by omega))
    calc S_gap.card ≤ (GapIdx ×ˢ ({false, true} : Finset Bool)).card :=
            Finset.card_le_card_of_injOn Gmap hmaps hinj
      _ = GapIdx.card * 2 := by rw [Finset.card_product]; simp
      _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hGap_le
      _ = 6 := rfl
  -- Combine (1), (2), (3):
  calc badCycCount B σ'
      ≤ (S_touch ∪ (S_pres ∪ S_gap)).card := Finset.card_le_card hS'_sub
    _ ≤ S_touch.card + (S_pres ∪ S_gap).card := Finset.card_union_le _ _
    _ ≤ S_touch.card + (S_pres.card + S_gap.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 5 + (S.card + 6) := by omega
    _ = badCycCount B σ + 11 := by dsimp only [S, badCycCount]; omega

/-! ### Section 3: Main Cut-and-Insert Exponential Tail Theorems -/

/-- Size-bias MGF derivative inequality for `badCycCount B`:
for every `B` of distinct triples in `Fin m` (`m ≥ 4`) and every `θ ≥ 0`,
`μ * exp (-11 * θ) * ∑ σ, exp (-θ * X σ) ≤ ∑ σ, X σ * exp (-θ * X σ)`,
where `μ = B.card / ((m - 1) * (m - 2))`. -/
lemma mgf_deriv_le_badCycCount {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (B : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B, IsDistinctTriple t)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) * Real.exp (-11 * θ) *
      (∑ σ : Equiv.Perm (Fin m), Real.exp (-θ * (badCycCount B σ : ℝ))) ≤
      ∑ σ : Equiv.Perm (Fin m),
        (badCycCount B σ : ℝ) * Real.exp (-θ * (badCycCount B σ : ℝ)) := by
  let denom : ℝ := ((m * (m - 1) * (m - 2) : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by
    have : 0 < m * (m - 1) * (m - 2) := by
      have h1 : 0 < m := by omega
      have h2 : 0 < m - 1 := by omega
      have h3 : 0 < m - 2 := by omega
      positivity
    exact Nat.cast_pos.mpr this
  -- Rewrite RHS as double sum over `t ∈ B` and `(σ', k)` with `IsCycBlockAt σ' t k`:
  have hrhs : ∑ σ' : Equiv.Perm (Fin m),
      (badCycCount B σ' : ℝ) * Real.exp (-θ * (badCycCount B σ' : ℝ)) =
      ∑ t ∈ B, ∑ σ' : Equiv.Perm (Fin m),
        ∑ _k ∈ Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k),
          Real.exp (-θ * (badCycCount B σ' : ℝ)) := by
    have hinner : ∀ σ' : Equiv.Perm (Fin m),
        (badCycCount B σ' : ℝ) * Real.exp (-θ * (badCycCount B σ' : ℝ)) =
        ∑ t ∈ B, ∑ _k ∈ Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k),
          Real.exp (-θ * (badCycCount B σ' : ℝ)) := by
      intro σ'
      have hcnt : (badCycCount B σ' : ℝ) =
          ∑ t ∈ B, ((Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k)).card : ℝ) := by
        norm_cast
        unfold badCycCount
        have hbi : Finset.univ.filter (fun k : Fin m => (σ' k, σ' (k + 1), σ' (k + 2)) ∈ B) =
            B.biUnion (fun t => Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun h => ⟨_, h, rfl, rfl, rfl⟩, fun ⟨t, ht, h1, h2, h3⟩ => by
            rwa [h1, h2, h3]⟩
        rw [hbi, Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro k h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact hne (Prod.ext (h1'.1.symm.trans h2'.1)
          (Prod.ext (h1'.2.1.symm.trans h2'.2.1) (h1'.2.2.symm.trans h2'.2.2)))
      rw [hcnt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun σ' _ => hinner σ', Finset.sum_comm]
  rw [hrhs]
  -- Multiply by `denom > 0` and apply `sum_cutAndInsert_eq` and `badCycCount_cutAndInsert_le`:
  have hmul : denom * (((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) *
      Real.exp (-11 * θ) *
      (∑ σ : Equiv.Perm (Fin m), Real.exp (-θ * (badCycCount B σ : ℝ)))) ≤
      denom * ∑ t ∈ B, ∑ σ' : Equiv.Perm (Fin m),
        ∑ _k ∈ Finset.univ.filter (fun k : Fin m => IsCycBlockAt σ' t k),
          Real.exp (-θ * (badCycCount B σ' : ℝ)) := by
    have hmul_lhs : denom * (((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) *
        Real.exp (-11 * θ) *
        (∑ σ : Equiv.Perm (Fin m), Real.exp (-θ * (badCycCount B σ : ℝ)))) =
        ∑ _t ∈ B, ∑ σ : Equiv.Perm (Fin m), ∑ _k : Fin m,
          Real.exp (-11 * θ) * Real.exp (-θ * (badCycCount B σ : ℝ)) := by
      have hden_eq : denom = (m : ℝ) * (((m - 1) * (m - 2) : ℕ) : ℝ) := by
        dsimp only [denom]; push_cast; ring
      have hne : (((m - 1) * (m - 2) : ℕ) : ℝ) ≠ 0 := by
        have : 0 < (m - 1) * (m - 2) := Nat.mul_pos (by omega) (by omega)
        exact ne_of_gt (by exact_mod_cast this)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [hden_eq]; field_simp [hne]
    rw [hmul_lhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← sum_cutAndInsert_eq hm t (hB t ht) (fun σ' => Real.exp (-θ * (badCycCount B σ' : ℝ)))]
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h11 : (badCycCount B (cutAndInsert hm t (hB t ht) σ k) : ℝ) ≤
        (badCycCount B σ : ℝ) + 11 := by
      exact_mod_cast badCycCount_cutAndInsert_le hm B t (hB t ht) σ k
    nlinarith
  exact le_of_mul_le_mul_left hmul hdenom_pos

/-- **Cut-and-Insert Exponential Lower-Tail Bound** for any threshold `r : ℕ` and `θ ≥ 0`:
`#{σ | badCycCount B σ ≤ r} / m! ≤ exp (r * θ - (μ / 11) * (1 - exp (-11 * θ)))`. -/
theorem prob_badCycCount_le_exp {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (B : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B, IsDistinctTriple t)
    (r : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badCycCount B σ ≤ r).card : ℝ) /
      (m.factorial : ℝ) ≤
      Real.exp ((r : ℝ) * θ -
        ((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - Real.exp (-11 * θ))) := by
  have h := prob_le_of_mgf_deriv_le (badCycCount B)
    ((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) 11 (by norm_num)
    (fun t ht => mgf_deriv_le_badCycCount hm B hB t ht) r θ hθ
  simpa [Fintype.card_perm, Fintype.card_fin] using h

/-- **Cut-and-Insert Zero-Bad-Blocks Bound (`r = 0`)**:
`#{σ | badCycCount B σ = 0} / m! ≤ exp (-μ / 11)`. -/
theorem prob_badCycCount_eq_zero_le {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (B : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B, IsDistinctTriple t) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badCycCount B σ = 0).card : ℝ) /
      (m.factorial : ℝ) ≤
      Real.exp (-((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11)) := by
  have hμ : 0 ≤ (B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) := by positivity
  have h := prob_eq_zero_of_mgf_deriv_le (badCycCount B)
    ((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) 11 (by norm_num) hμ
    (fun t ht => mgf_deriv_le_badCycCount hm B hB t ht)
  simpa [Fintype.card_perm, Fintype.card_fin] using h

/-- **Cut-and-Insert Supporting-Chord Cut-Loss Bound (`r = 2`, `θ = log 2 / 11`)**:
`#{σ | badCycCount B σ ≤ 2} / m! ≤ exp (2 * log 2 / 11) * exp (-μ / 22)`. -/
theorem prob_badCycCount_le_two_le {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (B : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B, IsDistinctTriple t) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badCycCount B σ ≤ 2).card : ℝ) /
      (m.factorial : ℝ) ≤
      Real.exp (2 * Real.log 2 / 11) *
        Real.exp (-((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22)) := by
  have hθ : 0 ≤ Real.log 2 / 11 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have h := prob_badCycCount_le_exp hm B hB 2 (Real.log 2 / 11) hθ
  have hexp : Real.exp (-11 * (Real.log 2 / 11)) = 1 / 2 := by
    rw [show -11 * (Real.log 2 / 11) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hexp] at h
  calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => badCycCount B σ ≤ 2).card : ℝ) /
        (m.factorial : ℝ)
      ≤ Real.exp (((2 : ℕ) : ℝ) * (Real.log 2 / 11) -
          ((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - 1 / 2)) := h
    _ = Real.exp (2 * Real.log 2 / 11) *
          Real.exp (-((B.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

end CutAndInsertBias

end Rwd
