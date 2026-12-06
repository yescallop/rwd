/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-!
# Core-Dust Subpermutation Disintegration

For any subset `H : Finset (Fin n)` of cardinality `m`, we construct the injective group
homomorphism `liftCorePerm H hH : Equiv.Perm (Fin m) → Equiv.Perm (Fin n)` that permutes `H`
according to `σ` (via `H.orderIsoOfFin hH`) and fixes every element of `Hᶜ` pointwise.

Left-composing any permutation `π : Equiv.Perm (Fin n)` with `liftCorePerm H hH σ`:
1. preserves the exact set of positions `{k | π k ∈ H}`,
2. preserves every dust step `π k` for `π k ∉ H` (hence all dust run counts, dust run lengths,
   and dust gap vectors),
3. varies the induced ordering of `H` uniformly over all `m!` permutations `σ : Equiv.Perm (Fin m)`.

This yields the exact disintegration identity (`sum_liftCorePerm_eq`) and uniform fiber bound
(`prob_le_of_liftCorePerm_bound`), ready for both:
* **Heavy-Core / Tight-Gap Coupling** in the `d ≥ C₁ √n` regime, and
* **Three-Ray `(A ∪ B)`-Core / `C`-Dust Disintegration** in the Run-Count Spitzer Reduction.
-/

@[expose] public section

namespace Rwd

namespace SubpermDisintegration

/-- Lift `σ : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin n)` acting as `σ` on `H` (via
`H.orderIsoOfFin hH`) and fixing every `x ∉ H` pointwise. -/
def liftCorePerm {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  let iso : Fin m ≃ {x : Fin n // x ∈ H} := (H.orderIsoOfFin hH).toEquiv
  let onH : Equiv.Perm {x : Fin n // x ∈ H} := iso.symm.trans (σ.trans iso)
  Equiv.Perm.ofSubtype onH

lemma liftCorePerm_apply_mem {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) {x : Fin n} (hx : x ∈ H) :
    liftCorePerm H hH σ x =
      (H.orderIsoOfFin hH (σ ((H.orderIsoOfFin hH).symm ⟨x, hx⟩))).val := by
  unfold liftCorePerm
  simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]

lemma liftCorePerm_apply_notMem {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) {x : Fin n} (hx : x ∉ H) :
    liftCorePerm H hH σ x = x := by
  unfold liftCorePerm
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

lemma liftCorePerm_mem_iff {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (x : Fin n) :
    liftCorePerm H hH σ x ∈ H ↔ x ∈ H := by
  by_cases hx : x ∈ H
  · rw [liftCorePerm_apply_mem H hH σ hx]
    exact ⟨fun _ => hx, fun _ => (H.orderIsoOfFin hH _).property⟩
  · rw [liftCorePerm_apply_notMem H hH σ hx]

/-- Exact invariance of `π k` on all dust positions (`π k ∉ H`) under `liftCorePerm H hH σ * π`. -/
lemma liftCorePerm_mul_apply_of_notMem {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) {k : Fin n} (hk : π k ∉ H) :
    (liftCorePerm H hH σ * π) k = π k := by
  rw [Equiv.Perm.mul_apply, liftCorePerm_apply_notMem H hH σ hk]

/-- Exact invariance of the core position set `{k | π k ∈ H}` under `liftCorePerm H hH σ * π`. -/
lemma liftCorePerm_mul_mem_iff {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (liftCorePerm H hH σ * π) k ∈ H ↔ π k ∈ H := by
  rw [Equiv.Perm.mul_apply, liftCorePerm_mem_iff]

/-- **Exact Core-Dust Disintegration Identity**:
For any `H : Finset (Fin n)` (`H.card = m`) and any function `f : Equiv.Perm (Fin n) → ℝ`,
`∑ π, ∑ σ, f (liftCorePerm H hH σ * π) = m! * ∑ π, f π`. -/
theorem sum_liftCorePerm_eq {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin m), f (liftCorePerm H hH σ * π) =
      (m.factorial : ℝ) * ∑ π : Equiv.Perm (Fin n), f π := by
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      ∑ π : Equiv.Perm (Fin n), f (liftCorePerm H hH σ * π) =
        ∑ π : Equiv.Perm (Fin n), f π := fun σ =>
    Equiv.sum_comp (Equiv.mulLeft (liftCorePerm H hH σ)) f
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Uniform Core-Fiber Probability Bound**:
If for every background permutation `π : Equiv.Perm (Fin n)`, the fraction of core permutations
`σ : Equiv.Perm (Fin m)` for which `P (liftCorePerm H hH σ * π)` holds is at most `B`, then
`Pr_{π ~ Unif(S_n)}(P π) ≤ B`. -/
theorem prob_le_of_liftCorePerm_bound {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (B : ℝ)
    (hfiber : ∀ π : Equiv.Perm (Fin n),
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          P (liftCorePerm H hH σ * π)).card : ℝ) / (m.factorial : ℝ) ≤ B) :
    ((Finset.univ.filter P).card : ℝ) / (n.factorial : ℝ) ≤ B := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hid := sum_liftCorePerm_eq H hH (fun π => if P π then (1 : ℝ) else 0)
  have hsumP : ∑ π : Equiv.Perm (Fin n), (if P π then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsumP] at hid
  have hle : ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin m),
        (if P (liftCorePerm H hH σ * π) then (1 : ℝ) else 0) ≤
      (n.factorial : ℝ) * ((m.factorial : ℝ) * B) := by
    calc ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin m),
            (if P (liftCorePerm H hH σ * π) then (1 : ℝ) else 0)
        = ∑ π : Equiv.Perm (Fin n),
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              P (liftCorePerm H hH σ * π)).card : ℝ) := by
            refine Finset.sum_congr rfl fun π _ => by rw [Finset.sum_boole]
      _ ≤ ∑ _π : Equiv.Perm (Fin n), (m.factorial : ℝ) * B := by
            refine Finset.sum_le_sum fun π _ => ?_
            exact (div_le_iff₀ hm_pos).mp (hfiber π) |>.trans_eq (mul_comm B _)
      _ = (n.factorial : ℝ) * ((m.factorial : ℝ) * B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
  rw [hid] at hle
  rw [div_le_iff₀ hn_pos]
  nlinarith

/-- **Conditional Core-Fiber Probability Bound**:
Same as `prob_le_of_liftCorePerm_bound`, restricted to a dust-invariant event `Q`
(i.e. `Q (liftCorePerm H hH σ * π) ↔ Q π`):
if for every `π` satisfying `Q π`, the fraction of `σ` with `P (liftCorePerm H hH σ * π)` is
at most `B`, then `#{P ∧ Q} ≤ B * #{Q}`. -/
theorem card_le_of_liftCorePerm_cond_bound {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (hQinv : ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)),
      Q (liftCorePerm H hH σ * π) ↔ Q π)
    (B : ℝ)
    (hfiber : ∀ π : Equiv.Perm (Fin n), Q π →
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          P (liftCorePerm H hH σ * π)).card : ℝ) / (m.factorial : ℝ) ≤ B) :
    ((Finset.univ.filter fun π => P π ∧ Q π).card : ℝ) ≤
      B * ((Finset.univ.filter Q).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hid := sum_liftCorePerm_eq H hH (fun π => if P π ∧ Q π then (1 : ℝ) else 0)
  have hsumPQ : ∑ π : Equiv.Perm (Fin n), (if P π ∧ Q π then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun π => P π ∧ Q π).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsumPQ] at hid
  have hle : ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin m),
        (if P (liftCorePerm H hH σ * π) ∧ Q (liftCorePerm H hH σ * π) then (1 : ℝ) else 0) ≤
      (m.factorial : ℝ) * (B * ((Finset.univ.filter Q).card : ℝ)) := by
    have hterm : ∀ π : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin m),
          (if P (liftCorePerm H hH σ * π) ∧ Q (liftCorePerm H hH σ * π) then (1 : ℝ) else 0) ≤
        if Q π then (m.factorial : ℝ) * B else 0 := by
      intro π
      by_cases hq : Q π
      · simp only [hq, ↓reduceIte]
        have hrew : ∑ σ : Equiv.Perm (Fin m),
              (if P (liftCorePerm H hH σ * π) ∧ Q (liftCorePerm H hH σ * π)
                then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              P (liftCorePerm H hH σ * π)).card : ℝ) := by
          rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [hQinv σ π, hq]
        rw [hrew]
        exact ((div_le_iff₀ hm_pos).mp (hfiber π hq)).trans_eq (mul_comm B _)
      · simp only [hq, ↓reduceIte]
        have hzero : ∀ σ : Equiv.Perm (Fin m),
            (if P (liftCorePerm H hH σ * π) ∧ Q (liftCorePerm H hH σ * π)
              then (1 : ℝ) else 0) = 0 := fun σ => by
          simp [hQinv σ π, hq]
        simp_rw [hzero, Finset.sum_const_zero, le_rfl]
    calc ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin m),
            (if P (liftCorePerm H hH σ * π) ∧ Q (liftCorePerm H hH σ * π)
              then (1 : ℝ) else 0)
        ≤ ∑ π : Equiv.Perm (Fin n), (if Q π then (m.factorial : ℝ) * B else 0) :=
          Finset.sum_le_sum fun π _ => hterm π
      _ = ((Finset.univ.filter Q).card : ℝ) * ((m.factorial : ℝ) * B) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (m.factorial : ℝ) * (B * ((Finset.univ.filter Q).card : ℝ)) := by ring
  rw [hid] at hle
  exact le_of_mul_le_mul_left hle hm_pos

end SubpermDisintegration

end Rwd
