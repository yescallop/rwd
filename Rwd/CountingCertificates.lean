/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Certificates

/-!
# Soundness of weighted forbidden-pattern certificates

Each order can pay at most one unit in total. Any lower bound on the
selected pattern charges therefore gives a lower bound on eliminated orders.
The theorem treats finite sets, so overlapping forbidden patterns are covered.
-/

@[expose] public section

namespace Rwd

open Classical in
/-- A weighted certificate bounds losses without assuming disjoint forbidden sets. -/
theorem weighted_forbidden_loss_le {α β γ : Type*} (Q : Finset α) (T : Finset β)
    (F : β → γ → Finset α) (choice : β → γ) (w : β → α → ℝ) (c : β → ℝ)
    (hw : ∀ t ∈ T, ∀ q ∈ Q, 0 ≤ w t q)
    (hmass : ∀ q ∈ Q, ∑ t ∈ T, w t q ≤ 1)
    (hc : ∀ t ∈ T, c t ≤ ∑ q ∈ Q, if q ∈ F t (choice t) then w t q else 0) :
    ∑ t ∈ T, c t ≤ ((Q.filter fun q ↦ ∃ t ∈ T, q ∈ F t (choice t)).card : ℝ) := by
  classical
  calc
    ∑ t ∈ T, c t ≤ ∑ t ∈ T, ∑ q ∈ Q,
        if q ∈ F t (choice t) then w t q else 0 := Finset.sum_le_sum hc
    _ = ∑ q ∈ Q, ∑ t ∈ T, if q ∈ F t (choice t) then w t q else 0 :=
      Finset.sum_comm
    _ ≤ ∑ q ∈ Q, if ∃ t ∈ T, q ∈ F t (choice t) then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : ∃ t ∈ T, q ∈ F t (choice t)
      · rw [ite_eq_left h]
        apply le_trans _ (hmass q hq)
        apply Finset.sum_le_sum
        intro t ht
        split_ifs
        · exact le_rfl
        · exact hw t ht q hq
      · rw [ite_eq_right h]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro t ht
        exact ite_eq_right (fun hqt ↦ h ⟨t, ht, hqt⟩)
    _ = _ := by simp

open Classical in
/-- The same certificate is an upper bound on the number of surviving orders. -/
theorem weighted_forbidden_survivors_le {α β γ : Type*} (Q : Finset α) (T : Finset β)
    (F : β → γ → Finset α) (choice : β → γ) (w : β → α → ℝ) (c : β → ℝ)
    (hw : ∀ t ∈ T, ∀ q ∈ Q, 0 ≤ w t q)
    (hmass : ∀ q ∈ Q, ∑ t ∈ T, w t q ≤ 1)
    (hc : ∀ t ∈ T, c t ≤ ∑ q ∈ Q, if q ∈ F t (choice t) then w t q else 0) :
    ((Q.filter fun q ↦ ∀ t ∈ T, q ∉ F t (choice t)).card : ℝ) ≤
      Q.card - ∑ t ∈ T, c t := by
  classical
  have h := weighted_forbidden_loss_le Q T F choice w c hw hmass hc
  have hcard := Q.card_filter_add_card_filter_not
    (fun q ↦ ∃ t ∈ T, q ∈ F t (choice t))
  have heq : Q.filter (fun q ↦ ¬∃ t ∈ T, q ∈ F t (choice t)) =
      Q.filter (fun q ↦ ∀ t ∈ T, q ∉ F t (choice t)) := by
    ext q
    simp
  rw [heq] at hcard
  have hcR : ((Q.filter fun q ↦ ∃ t ∈ T, q ∈ F t (choice t)).card : ℝ) +
      ((Q.filter fun q ↦ ∀ t ∈ T, q ∉ F t (choice t)).card : ℝ) = Q.card := by
    exact_mod_cast hcard
  linarith

/-- Reciprocal multiplicity weights give at most one unit of charge per order. -/
lemma sum_touch_weights_le_one {β : Type*} (T : Finset β) (H : β → Prop)
    [DecidablePred H] :
    (∑ t ∈ T, if H t then (1 : ℝ) / ((T.filter H).card : ℝ) else 0) ≤ 1 := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  by_cases h : (T.filter H).card = 0
  · simp [h]
  · have hr : ((T.filter H).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [one_div, mul_inv_cancel₀ hr]

open Classical in
/-- The actual inverse-multiplicity certificate used in the angular search is sound.

For each remaining pattern, `c t` can be any lower bound valid for every
allowed choice. Thus choices shared by all orders are accounted for globally.
-/
theorem forbidden_survivors_le_of_multiplicity {α β γ : Type*}
    (Q : Finset α) (T : Finset β) (B : Finset γ) (F : β → γ → Finset α)
    (choice : β → γ) (hchoice : ∀ t ∈ T, choice t ∈ B) (c : β → ℝ)
    (hc : ∀ t ∈ T, ∀ b ∈ B, c t ≤ ∑ q ∈ Q,
      if q ∈ F t b then (1 : ℝ) /
        ((T.filter fun u ↦ ∃ b ∈ B, q ∈ F u b).card : ℝ) else 0) :
    ((Q.filter fun q ↦ ∀ t ∈ T, q ∉ F t (choice t)).card : ℝ) ≤
      Q.card - ∑ t ∈ T, c t := by
  classical
  let H : β → α → Prop := fun t q ↦ ∃ b ∈ B, q ∈ F t b
  let w : β → α → ℝ := fun t q ↦
    if H t q then 1 / ((T.filter fun u ↦ H u q).card : ℝ) else 0
  apply weighted_forbidden_survivors_le Q T F choice w c
  · intro t ht q hq
    dsimp only [w]
    split_ifs <;> positivity
  · intro q hq
    simpa only [w] using sum_touch_weights_le_one T (fun t ↦ H t q)
  · intro t ht
    have h := hc t ht (choice t) (hchoice t ht)
    apply le_trans h
    apply Finset.sum_le_sum
    intro q hq
    by_cases hqt : q ∈ F t (choice t)
    · have hH : H t q := ⟨choice t, hchoice t ht, hqt⟩
      simp only [hqt, hH, w, H, ↓reduceIte]
      exact le_rfl
    · simp only [hqt, ↓reduceIte]
      exact le_rfl

/-- A strict charge greater than `|Q|-target-1` is enough because survivor counts are integers. -/
lemma card_le_of_real_charge {a total target : ℕ} (c : ℝ)
    (ht : target < total) (ha : (a : ℝ) ≤ total - c)
    (hc : ((total - target - 1 : ℕ) : ℝ) < c) : a ≤ target := by
  have hcast : ((total - target - 1 : ℕ) : ℝ) = (total : ℝ) - target - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  rw [hcast] at hc
  have hreal : (a : ℝ) < (target : ℝ) + 1 := by linarith
  have hnat : a < target + 1 := by exact_mod_cast hreal
  omega

end Rwd
