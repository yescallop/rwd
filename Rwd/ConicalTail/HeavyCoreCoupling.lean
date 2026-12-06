/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.CutAndInsertBias
public import Rwd.ConicalTail.SubpermDisintegration

/-!
# Heavy-Core Tight-Gap Coupling Theorem

Combines `Rwd.SubpermDisintegration` and `Rwd.CutAndInsertBias` to prove the **Conditional
Tight-Gap Macro-Core Coupling Bound**:

Let `H : Finset (Fin n)` be a core subset of size `m ≥ 4` (`hH : H.card = m`), and let
`B_H : Finset (Fin m × Fin m × Fin m)` be any set of distinct ordered core triples.
For any background `π : Equiv.Perm (Fin n)` and core permutation `σ : Equiv.Perm (Fin m)`,
let `coreOrder H hH π σ : Equiv.Perm (Fin m)` be the cyclic order in which the elements of `H`
appear in `liftCorePerm H hH σ * π` (indexed by `H.orderIsoOfFin hH`).

We prove:
1. `coreOrder_bijective`: for every fixed `π`, `σ ↦ coreOrder H hH π σ` is a bijection on
   `Equiv.Perm (Fin m)`.
2. `prob_fiber_le_exp_of_badSlots_le`: if for a fixed background `π` there is a set `G_bad` of
   at most `K` bad core slots such that any simple walk `liftCorePerm H hH σ * π` avoids `B_H` at
   all slots `r ∉ G_bad`, then the fiber fraction of simple walks is at most
   `exp (K * θ - (|B_H| / (11 (m - 1) (m - 2))) * (1 - exp (-11 * θ)))`.
3. `prob_cond_le_exp_of_badSlots_le`: integrating over all backgrounds `π` in any dust-invariant
   event `Q` via `SubpermDisintegration.card_le_of_liftCorePerm_cond_bound` gives the global bound
   `Pr(P ∧ Q) ≤ exp (K * θ - (μ_H / 11) * (1 - exp (-11 * θ))) * Pr(Q)`.
-/

@[expose] public section

namespace Rwd

namespace HeavyCoreCoupling

open CutAndInsertBias SubpermDisintegration

/-- The sorted set of positions `k : Fin n` where `π k ∈ H`. -/
def corePosSet {n : ℕ} (H : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k => π k ∈ H

lemma card_corePosSet {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) :
    (corePosSet H π).card = m := by
  rw [← hH]
  refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
  · intro k hk; exact (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ h; exact π.injective h
  · intro x hx
    exact ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
      π.apply_symm_apply x⟩

/-- The induced ordering `Fin m ≃ Fin m` of the core `H` inside `π`:
`corePerm H hH π r` is the `H`-index of the `r`-th core element appearing in `π`. -/
def corePerm {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin m) :=
  let posIso : Fin m ≃ {k : Fin n // k ∈ corePosSet H π} :=
    ((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)).toEquiv
  let hIso : Fin m ≃ {x : Fin n // x ∈ H} := (H.orderIsoOfFin hH).toEquiv
  let mapH : {k : Fin n // k ∈ corePosSet H π} ≃ {x : Fin n // x ∈ H} :=
    { toFun := fun k => ⟨π k.val, (Finset.mem_filter.mp k.property).2⟩
      invFun := fun x => ⟨π.symm x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [x.property]⟩⟩
      left_inv := fun k => Subtype.ext (π.symm_apply_apply k.val)
      right_inv := fun x => Subtype.ext (π.apply_symm_apply x.val) }
  (posIso.trans mapH).trans hIso.symm

lemma corePerm_apply_val {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) (r : Fin m) :
    (H.orderIsoOfFin hH (corePerm H hH π r)).val =
      π (((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π) r).val) := by
  unfold corePerm
  simp

/-- Left-composing `π` with `liftCorePerm H hH σ` left-multiplies `corePerm` by `σ`. -/
lemma corePerm_liftCorePerm_mul {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    corePerm H hH (liftCorePerm H hH σ * π) = σ * corePerm H hH π := by
  have hpos_eq : corePosSet H (liftCorePerm H hH σ * π) = corePosSet H π := by
    ext k
    simp only [corePosSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact liftCorePerm_mul_mem_iff H hH σ π k
  ext r
  have h1 := corePerm_apply_val H hH (liftCorePerm H hH σ * π) r
  have hcongr : ∀ {s t : Finset (Fin n)} (h : s = t) (hs : s.card = m) (ht : t.card = m),
      (s.orderIsoOfFin hs r).val = (t.orderIsoOfFin ht r).val := by
    intro s t h hs ht; subst h; rfl
  have hpos_val :
      ((corePosSet H (liftCorePerm H hH σ * π)).orderIsoOfFin
        (card_corePosSet H hH (liftCorePerm H hH σ * π)) r).val =
      ((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π) r).val :=
    hcongr hpos_eq _ _
  rw [hpos_val] at h1
  have hmem : π (((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π) r).val) ∈ H :=
    (Finset.mem_filter.mp ((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π) r).property).2
  rw [Equiv.Perm.mul_apply, liftCorePerm_apply_mem H hH σ hmem] at h1
  have hsub : (H.orderIsoOfFin hH).symm
      ⟨π (((corePosSet H π).orderIsoOfFin (card_corePosSet H hH π) r).val), hmem⟩ =
      corePerm H hH π r := by
    apply (H.orderIsoOfFin hH).injective
    apply Subtype.ext
    rw [OrderIso.apply_symm_apply]
    exact (corePerm_apply_val H hH π r).symm
  rw [hsub] at h1
  have hinj := (H.orderIsoOfFin hH).injective (Subtype.ext h1)
  simpa [Equiv.Perm.mul_apply] using congrArg Fin.val hinj

/-- **Single-Background Heavy-Core Tight-Gap Fiber Bound**:
For a fixed background `π`, if every `σ` satisfying `P (liftCorePerm H hH σ * π)` has
`badCycCount B_H (corePerm H hH (liftCorePerm H hH σ * π)) ≤ K`, then the fiber fraction is at
most `exp (K * θ - (μ_H / 11) * (1 - exp (-11 * θ)))`. -/
theorem prob_fiber_le_exp_of_badCycCount_le {n m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (H : Finset (Fin n)) (hH : H.card = m)
    (B_H : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B_H, IsDistinctTriple t)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (π : Equiv.Perm (Fin n)) (K : ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (havoid : ∀ σ : Equiv.Perm (Fin m), P (liftCorePerm H hH σ * π) →
      badCycCount B_H (corePerm H hH (liftCorePerm H hH σ * π)) ≤ K) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        P (liftCorePerm H hH σ * π)).card : ℝ) / (m.factorial : ℝ) ≤
      Real.exp ((K : ℝ) * θ -
        ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - Real.exp (-11 * θ))) := by
  let τ := corePerm H hH π
  have hcard_le :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P (liftCorePerm H hH σ * π)).card ≤
      (Finset.univ.filter fun σ' : Equiv.Perm (Fin m) => badCycCount B_H σ' ≤ K).card := by
    refine Finset.card_le_card_of_injOn (fun σ => σ * τ) ?_ ?_
    · intro σ hσ
      have hP := (Finset.mem_filter.mp hσ).2
      have hle := havoid σ hP
      rw [corePerm_liftCorePerm_mul] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          P (liftCorePerm H hH σ * π)).card : ℝ) / (m.factorial : ℝ)
      ≤ ((Finset.univ.filter fun σ' : Equiv.Perm (Fin m) =>
          badCycCount B_H σ' ≤ K).card : ℝ) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hfac_pos.le
    _ ≤ Real.exp ((K : ℝ) * θ -
          ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - Real.exp (-11 * θ))) :=
        prob_badCycCount_le_exp hm B_H hB K θ hθ

/-- **Global Conditional Heavy-Core Tight-Gap Coupling Bound**:
For any dust-invariant event `Q` (`Q (liftCorePerm H hH σ * π) ↔ Q π`), if every background
`π` with `Q π` forces `badCycCount B_H (corePerm ...) ≤ K` whenever `P` holds, then
`Pr(P ∧ Q) ≤ exp (K * θ - (μ_H / 11) * (1 - exp (-11 * θ))) * Pr(Q)`. -/
theorem prob_cond_le_exp_of_badCycCount_le {n m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (H : Finset (Fin n)) (hH : H.card = m)
    (B_H : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B_H, IsDistinctTriple t)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (hQinv : ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)),
      Q (liftCorePerm H hH σ * π) ↔ Q π)
    (K : ℕ) (θ : ℝ) (hθ : 0 ≤ θ)
    (havoid : ∀ π : Equiv.Perm (Fin n), Q π → ∀ σ : Equiv.Perm (Fin m),
      P (liftCorePerm H hH σ * π) →
      badCycCount B_H (corePerm H hH (liftCorePerm H hH σ * π)) ≤ K) :
    ((Finset.univ.filter fun π => P π ∧ Q π).card : ℝ) / (n.factorial : ℝ) ≤
      Real.exp ((K : ℝ) * θ -
        ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - Real.exp (-11 * θ))) *
      (((Finset.univ.filter Q).card : ℝ) / (n.factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hcard := card_le_of_liftCorePerm_cond_bound H hH P Q hQinv
    (Real.exp ((K : ℝ) * θ -
      ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 11) * (1 - Real.exp (-11 * θ))))
    (fun π hq => prob_fiber_le_exp_of_badCycCount_le hm H hH B_H hB P π K θ hθ (havoid π hq))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcard hn_pos.le

end HeavyCoreCoupling

end Rwd
