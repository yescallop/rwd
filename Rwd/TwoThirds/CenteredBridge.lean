/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Rwd.TwoThirds.MinimaxSpitzer

/-!
# Persistence for an Exchangeable Centered Planar Bridge

This module formalizes the centered-bridge persistence estimate for two-dimensional exchangeable
bridges formed from `K` labeled core vectors `c : Fin K → Plane` and `K` arbitrary labeled word
vectors `w : Fin K → Plane` assigned independently in uniform order to `K` slots and centered by
their empirical mean.

## Main Components

1. **Spitzer transfer & zero-sum band constraint**: Using `minimax_spitzer_card_le`, we equate the
   prefix persistence probability with the independent `(σ, πc, πw)` cycle model and show that
   zero total displacement forces the two-sided absolute band `|proj2D θ (V_C)| ≤ B₀` on every
   cycle `C` of `σ`.
2. **Adaptive-direction bound**: For `N` independent finite random planar vectors satisfying a
   uniform fixed-direction bound `q`, the probability that some `θ ∈ [0, 1]` places all `N`
   vectors in `[-B₀, B₀]` is at most `q ^ N + 2 * N * q ^ (N - 1)` for `N ≥ 1` (and `≤ 1` for
   `N = 0`), covering empty constraints, constant constraints, and endpoints `0` and `1`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Centered bridge model, Spitzer transfer, and zero-sum band constraint -/

/-- The empirical mean `(1 / K) • ∑ i, (c i + w i)` of the `K` core and word vectors. -/
noncomputable def empiricalMean {K : ℕ} (c w : Fin K → Plane) : Plane :=
  ((K : ℝ)⁻¹) • ∑ i : Fin K, (c i + w i)

/-- The centered block vector at slot `i` when core labels are assigned by `πc` and word labels
by `πw`. -/
noncomputable def centeredBlockVec {K : ℕ} (c w : Fin K → Plane)
    (πc πw : Equiv.Perm (Fin K)) (i : Fin K) : Plane :=
  c (πc i) + w (πw i) - empiricalMean c w

lemma sum_centeredBlockVec_eq_zero {K : ℕ} (hK : 1 ≤ K) (c w : Fin K → Plane)
    (πc πw : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, centeredBlockVec c w πc πw i = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold centeredBlockVec empiricalMean
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Equiv.sum_comp πc c, Equiv.sum_comp πw w, ← Finset.sum_add_distrib,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hK0, one_smul, sub_self]

/-- The centered-bridge persistence event: there exists `θ ∈ [0, 1]` putting every projected
prefix sum `S_j` (`0 ≤ j ≤ K`) of the centered bridge at most `B₀`. -/
def bridgePersistEvent {K : ℕ} (c w : Fin K → Plane) (B₀ : ℝ)
    (πc πw : Equiv.Perm (Fin K)) : Prop :=
  ∃ θ ∈ Set.Icc (0 : ℝ) 1,
    ∀ j : Fin (K + 1), proj2D θ (permPrefixSum (centeredBlockVec c w πc πw) 1 j.val) ≤ B₀

private lemma sInf_image_Icc_attained_cb {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, f θ = sInf (f '' Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  refine ⟨θ, hθ, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image f) fun y hy => by
      rcases hy with ⟨t, ht, rfl⟩
      exact hmin ht
  · exact csInf_le ⟨f θ, fun y hy => by rcases hy with ⟨t, ht, rfl⟩; exact hmin ht⟩
      ⟨θ, hθ, rfl⟩

private lemma sInf_image_Icc_le_cb {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    sInf (f '' Set.Icc (0 : ℝ) 1) ≤ f θ := by
  obtain ⟨θ₀, hθ₀, hval⟩ := sInf_image_Icc_attained_cb hf
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨θ₁, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  exact csInf_le ⟨f θ₁, fun y hy => by rcases hy with ⟨t, ht, rfl⟩; exact hmin ht⟩
    ⟨θ, hθ, rfl⟩

lemma bridgePersistEvent_iff_minimaxWordMax_le {K : ℕ} (c w : Fin K → Plane) (B₀ : ℝ)
    (πc πw : Equiv.Perm (Fin K)) :
    bridgePersistEvent c w B₀ πc πw ↔
      minimaxWordMax (centeredBlockVec c w πc πw) 1 ≤ B₀ := by
  unfold bridgePersistEvent minimaxWordMax
  constructor
  · rintro ⟨θ, hθ, hle⟩
    have hw : wordMaxAt (centeredBlockVec c w πc πw) 1 θ ≤ B₀ :=
      (wordMaxAt_le_iff _ _ _ _).mpr hle
    exact le_trans (sInf_image_Icc_le_cb (continuous_wordMaxAt _ _) hθ) hw
  · intro hle
    obtain ⟨θ, hθ, hval⟩ := sInf_image_Icc_attained_cb
      (continuous_wordMaxAt (centeredBlockVec c w πc πw) 1)
    refine ⟨θ, hθ, (wordMaxAt_le_iff _ _ _ _).mp ?_⟩
    linarith

/-- Uniform probability of `bridgePersistEvent c w B₀` over independent uniform `(πc, πw)`. -/
noncomputable def bridgePersistProb {K : ℕ} (c w : Fin K → Plane) (B₀ : ℝ) : ℝ :=
  ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
      (fun p => bridgePersistEvent c w B₀ p.1 p.2) (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2)

/-- Uniform probability in the independent `(σ, πc, πw)` cycle model that
`minimaxCycleSum (centeredBlockVec c w πc πw) σ ≤ B₀`. -/
noncomputable def cycleModelPersistProb {K : ℕ} (c w : Fin K → Plane) (B₀ : ℝ) : ℝ :=
  ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
      (fun p => minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 3)

lemma centeredBlockVec_mul_right {K : ℕ} (c w : Fin K → Plane)
    (πc πw τ : Equiv.Perm (Fin K)) (i : Fin K) :
    centeredBlockVec c w (πc * τ) (πw * τ) i = centeredBlockVec c w πc πw (τ i) := by
  simp [centeredBlockVec, Equiv.Perm.mul_apply]

lemma minimaxWordMax_centeredBlockVec_mul_right {K : ℕ} (c w : Fin K → Plane)
    (πc πw τ : Equiv.Perm (Fin K)) :
    minimaxWordMax (centeredBlockVec c w (πc * τ) (πw * τ)) 1 =
      minimaxWordMax (centeredBlockVec c w πc πw) τ := by
  have hpre : ∀ j : ℕ,
      permPrefixSum (centeredBlockVec c w (πc * τ) (πw * τ)) 1 j =
        permPrefixSum (centeredBlockVec c w πc πw) τ j := fun j => by
    unfold permPrefixSum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [centeredBlockVec_mul_right]
  have hw : wordMaxAt (centeredBlockVec c w (πc * τ) (πw * τ)) 1 =
      wordMaxAt (centeredBlockVec c w πc πw) τ := by
    funext θ
    unfold wordMaxAt
    simp only [hpre]
  unfold minimaxWordMax
  rw [hw]

/-- **Change of sampling model via `minimax_spitzer_card_le`**:
the persistence probability of the centered bridge under independent uniform `(πc, πw)` equals
the probability in the independent `(σ, πc, πw)` cycle model that `minimaxCycleSum ≤ B₀`. -/
theorem bridgePersistProb_eq_cycleModelPersistProb {K : ℕ} (c w : Fin K → Plane) (B₀ : ℝ) :
    bridgePersistProb c w B₀ = cycleModelPersistProb c w B₀ := by
  classical
  set N : ℕ := Fintype.card (Equiv.Perm (Fin K))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast this
  -- Fix `τ`: shifting `(πc, πw) ↦ (πc * τ, πw * τ)` preserves the count.
  have hshift : ∀ τ : Equiv.Perm (Fin K),
      (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
        minimaxWordMax (centeredBlockVec c w p.1 p.2) 1 ≤ B₀).card =
      (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
        minimaxWordMax (centeredBlockVec c w p.1 p.2) τ ≤ B₀).card := fun τ => by
    refine Finset.card_bij (fun p _ => (p.1 * τ⁻¹, p.2 * τ⁻¹)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h := minimaxWordMax_centeredBlockVec_mul_right c w (p.1 * τ⁻¹) (p.2 * τ⁻¹) τ
      simp only [inv_mul_cancel_right] at h
      rwa [← h]
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (mul_right_cancel h1) (mul_right_cancel h2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.1 * τ, p.2 * τ), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [minimaxWordMax_centeredBlockVec_mul_right]
  -- Count the triple set by summing over `(πc, πw)` and applying `minimax_spitzer_card_le`.
  have hcard_eq :
      N * (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          bridgePersistEvent c w B₀ p.1 p.2).card =
        (Finset.univ.filter fun p :
            Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀).card := by
    have hfilt_eq :
        (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          bridgePersistEvent c w B₀ p.1 p.2) =
        (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          minimaxWordMax (centeredBlockVec c w p.1 p.2) 1 ≤ B₀) := by
      ext p
      simp [bridgePersistEvent_iff_minimaxWordMax_le]
    rw [hfilt_eq]
    have hsum1 :
        N * (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
            minimaxWordMax (centeredBlockVec c w p.1 p.2) 1 ≤ B₀).card =
          ∑ τ : Equiv.Perm (Fin K),
            (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
              minimaxWordMax (centeredBlockVec c w p.1 p.2) τ ≤ B₀).card := by
      rw [Finset.sum_congr rfl fun τ _ => (hshift τ).symm, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [hsum1]
    have hswap :
        ∑ τ : Equiv.Perm (Fin K),
            (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
              minimaxWordMax (centeredBlockVec c w p.1 p.2) τ ≤ B₀).card =
          ∑ p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K),
            (Finset.univ.filter fun τ : Equiv.Perm (Fin K) =>
              minimaxWordMax (centeredBlockVec c w p.1 p.2) τ ≤ B₀).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hspitz :
        ∑ p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K),
            (Finset.univ.filter fun τ : Equiv.Perm (Fin K) =>
              minimaxWordMax (centeredBlockVec c w p.1 p.2) τ ≤ B₀).card =
          ∑ p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K),
            (Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
              minimaxCycleSum (centeredBlockVec c w p.1 p.2) σ ≤ B₀).card := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have h := minimax_spitzer_card_le (centeredBlockVec c w p.1 p.2) B₀
      have hcard_eq_inst : ∀ (I₁ I₂ : Fintype (Equiv.Perm (Fin K)))
          (P : Equiv.Perm (Fin K) → Prop) (d₁ d₂ : DecidablePred P),
          (@Finset.filter _ P d₁ (@Finset.univ _ I₁)).card =
            (@Finset.filter _ P d₂ (@Finset.univ _ I₂)).card := fun I₁ I₂ P d₁ d₂ =>
        congrArg Finset.card (Finset.ext fun x => by simp)
      rw [hcard_eq_inst _ _ _ _ _, h, hcard_eq_inst _ _ _ _ _]
    rw [hspitz]
    simp only [Finset.card_filter]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1)
      (fun y _ => ⟨(y.2, y.1), Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  unfold bridgePersistProb cycleModelPersistProb
  have hcard1 :
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => bridgePersistEvent c w B₀ p.1 p.2) (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          bridgePersistEvent c w B₀ p.1 p.2).card :=
    congrArg Finset.card (Finset.ext fun x => by simp)
  have hcard2 :
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀)
          (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun p :
          Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀).card :=
    congrArg Finset.card (Finset.ext fun x => by simp)
  rw [hcard1, hcard2]
  have hcast : (N : ℝ) * ((Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
      bridgePersistEvent c w B₀ p.1 p.2).card : ℝ) =
    ((Finset.univ.filter fun p :
        Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
      minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀).card : ℝ) := by
    exact_mod_cast hcard_eq
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_eq : (Fintype.card (Equiv.Perm (Fin K)) : ℝ) = (N : ℝ) := by
    exact_mod_cast Fintype.card_congr (Equiv.refl (Equiv.Perm (Fin K)))
  rw [hN_eq, ← hcast]
  field_simp [hN_ne]

/-- **Zero-sum absolute band constraint**: if `∑ i, v i = 0`, then for every permutation `σ`,
every `θ : ℝ`, and every cycle `C ∈ permCycles σ`, `|proj2D θ (∑ i ∈ C, v i)| ≤ cycleSumAt v σ θ`.
-/
theorem abs_proj2D_cycle_le_cycleSumAt {K : ℕ} {v : Fin K → Plane}
    (hsum : ∑ i : Fin K, v i = 0) (σ : Equiv.Perm (Fin K)) (θ : ℝ)
    {C : Finset (Fin K)} (hC : C ∈ permCycles σ) :
    |proj2D θ (∑ i ∈ C, v i)| ≤ cycleSumAt v σ θ := by
  have htot : ∑ D ∈ permCycles σ, proj2D θ (∑ i ∈ D, v i) = 0 := by
    rw [← proj2D_sum]
    change proj2D θ (∑ D ∈ permCycles σ, ∑ i ∈ id D, v i) = 0
    rw [← Finset.sum_biUnion (permCycles_pairwiseDisjoint σ),
      permCycles_biUnion, hsum, proj2D_zero_vec]
  have hbal : ∑ D ∈ permCycles σ, max 0 (-proj2D θ (∑ i ∈ D, v i)) = cycleSumAt v σ θ := by
    unfold cycleSumAt
    have hsplit : ∀ x : ℝ, max 0 x - max 0 (-x) = x := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    have hdiff :
        (∑ D ∈ permCycles σ, max 0 (proj2D θ (∑ i ∈ D, v i))) -
          (∑ D ∈ permCycles σ, max 0 (-proj2D θ (∑ i ∈ D, v i))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hsplit] using htot
    linarith
  rw [abs_le]
  constructor
  · have hneg : -proj2D θ (∑ i ∈ C, v i) ≤ cycleSumAt v σ θ := by
      rw [← hbal]
      exact le_trans (le_max_right 0 _)
        (Finset.single_le_sum (f := fun D => max 0 (-proj2D θ (∑ i ∈ D, v i)))
          (fun _ _ => le_max_left 0 _) hC)
    linarith
  · exact le_trans (le_max_right 0 _)
      (Finset.single_le_sum (f := fun D => max 0 (proj2D θ (∑ i ∈ D, v i)))
        (fun _ _ => le_max_left 0 _) hC)

/-- If `∑ i, v i = 0` and `minimaxCycleSum v σ ≤ B₀`, then there exists `θ ∈ [0, 1]` such that
every cycle `C ∈ permCycles σ` satisfies `|proj2D θ (∑ i ∈ C, v i)| ≤ B₀`. -/
theorem exists_theta_abs_cycle_le_of_minimaxCycleSum_le {K : ℕ} {v : Fin K → Plane}
    (hsum : ∑ i : Fin K, v i = 0) (σ : Equiv.Perm (Fin K)) {B₀ : ℝ}
    (hle : minimaxCycleSum v σ ≤ B₀) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ C ∈ permCycles σ, |proj2D θ (∑ i ∈ C, v i)| ≤ B₀ := by
  obtain ⟨θ, hθ, hval⟩ := sInf_image_Icc_attained_cb (continuous_cycleSumAt v σ)
  refine ⟨θ, hθ, fun C hC => ?_⟩
  have h1 : |proj2D θ (∑ i ∈ C, v i)| ≤ cycleSumAt v σ θ :=
    abs_proj2D_cycle_le_cycleSumAt hsum σ θ hC
  have h2 : cycleSumAt v σ θ ≤ B₀ := by
    unfold minimaxCycleSum at hle
    linarith
  exact le_trans h1 h2

/-- Transferring `bridgePersistProb` to an upper bound over any deterministic subcollection
`tested σ ⊆ permCycles σ` of cycles in the independent `(σ, πc, πw)` model. -/
theorem bridgePersistProb_le_testedCycleBandProb {K : ℕ} (hK : 1 ≤ K)
    (c w : Fin K → Plane) (B₀ : ℝ)
    (tested : Equiv.Perm (Fin K) → Finset (Finset (Fin K)))
    (htested : ∀ σ, tested σ ⊆ permCycles σ) :
    bridgePersistProb c w B₀ ≤
      ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ tested p.1,
            |proj2D θ (∑ i ∈ C, centeredBlockVec c w p.2.1 p.2.2 i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 3) := by
  rw [bridgePersistProb_eq_cycleModelPersistProb]
  unfold cycleModelPersistProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub :
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => minimaxCycleSum (centeredBlockVec c w p.2.1 p.2.2) p.1 ≤ B₀)
          (Classical.decPred _) Finset.univ) ⊆
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ tested p.1,
            |proj2D θ (∑ i ∈ C, centeredBlockVec c w p.2.1 p.2.2 i)| ≤ B₀)
          (Classical.decPred _) Finset.univ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨θ, hθ, hband⟩ := exists_theta_abs_cycle_le_of_minimaxCycleSum_le
      (sum_centeredBlockVec_eq_zero hK c w p.2.1 p.2.2) p.1 hp
    exact ⟨θ, hθ, fun C hC => hband C (htested p.1 hC)⟩
  exact_mod_cast Finset.card_le_card hsub

/-! ### Section 2: Adaptive-direction bound for independent tested cycles -/

/-- Candidate endpoint root `((if s then B₀ else -B₀) - p.2) / (p.1 - p.2)` where `proj2D θ p`
hits `±B₀`. -/
noncomputable def bandCandRoot (B₀ : ℝ) (p : Plane) (s : Bool) : ℝ :=
  ((if s then B₀ else -B₀) - p.2) / (p.1 - p.2)

/-- **Leftmost feasible point dichotomy**: if some `θ ∈ [0, 1]` satisfies `|proj2D θ (V r)| ≤ B₀`
for all `r : Fin N`, then either `θ = 0` is feasible, or some cycle `r₀` with non-constant
projection (`(V r₀).1 ≠ (V r₀).2`) supplies the leftmost feasible point as one of its two roots
`bandCandRoot B₀ (V r₀) s ∈ [0, 1]` (covering empty constraints, constant constraints, and
endpoints `0` and `1`). -/
theorem leftmostFeasible_eq_zero_or_root {N : ℕ} (V : Fin N → Plane) (B₀ : ℝ)
    (hfeas : ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r)| ≤ B₀) :
    (∀ r : Fin N, |proj2D 0 (V r)| ≤ B₀) ∨
      ∃ (r₀ : Fin N) (s : Bool),
        (V r₀).1 ≠ (V r₀).2 ∧
        bandCandRoot B₀ (V r₀) s ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ r : Fin N, r ≠ r₀ → |proj2D (bandCandRoot B₀ (V r₀) s) (V r)| ≤ B₀ := by
  let F : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | ∀ r : Fin N, |proj2D θ (V r)| ≤ B₀}
  have hF_ne : F.Nonempty := hfeas
  have hF_closed : IsClosed F := by
    have h1 : F = Set.Icc (0 : ℝ) 1 ∩ ⋂ r : Fin N, {θ : ℝ | |proj2D θ (V r)| ≤ B₀} := by
      ext θ; simp [F]
    rw [h1]
    refine isClosed_Icc.inter (isClosed_iInter fun r => ?_)
    exact isClosed_le ((continuous_proj2D (V r)).abs) continuous_const
  have hF_bdd : BddBelow F := ⟨0, fun θ hθ => hθ.1.1⟩
  set θ₀ : ℝ := sInf F
  have hθ₀_mem : θ₀ ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
  rcases eq_or_lt_of_le hθ₀_mem.1.1 with h0 | hpos
  · left
    rw [h0]
    exact hθ₀_mem.2
  · right
    by_contra hno
    push Not at hno
    -- Show every `r` stays in `[-B₀, B₀]` on some neighborhood of `θ₀` (or globally if constant).
    have hstay : ∀ r : Fin N, ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ → |proj2D θ (V r)| ≤ B₀ := by
      intro r
      by_cases hconst : (V r).1 = (V r).2
      · refine ⟨1, zero_lt_one, fun θ _ => ?_⟩
        have heq : proj2D θ (V r) = proj2D θ₀ (V r) := by
          simp only [proj2D, hconst]; ring
        rw [heq]
        exact hθ₀_mem.2 r
      · have hstrict : |proj2D θ₀ (V r)| < B₀ := by
          refine lt_of_le_of_ne (hθ₀_mem.2 r) fun habs => ?_
          have hpm : proj2D θ₀ (V r) = B₀ ∨ proj2D θ₀ (V r) = -B₀ := eq_or_eq_neg_of_abs_eq habs
          have hroot_eq : ∀ s : Bool,
              proj2D θ₀ (V r) = (if s then B₀ else -B₀) → θ₀ = bandCandRoot B₀ (V r) s := by
            intro s hs
            unfold bandCandRoot
            have hne : (V r).1 - (V r).2 ≠ 0 := sub_ne_zero.mpr hconst
            rw [eq_div_iff hne]
            have hlin : proj2D θ₀ (V r) - (V r).2 = θ₀ * ((V r).1 - (V r).2) := by
              simp only [proj2D]; ring
            linarith
          rcases hpm with hposB | hnegB
          · have hr := hroot_eq true (by simpa using hposB)
            obtain ⟨r', hr'ne, hr'gt⟩ := hno r true hconst (hr ▸ hθ₀_mem.1)
            exact not_lt_of_ge (hr ▸ hθ₀_mem.2 r') hr'gt
          · have hr := hroot_eq false (by simpa using hnegB)
            obtain ⟨r', hr'ne, hr'gt⟩ := hno r false hconst (hr ▸ hθ₀_mem.1)
            exact not_lt_of_ge (hr ▸ hθ₀_mem.2 r') hr'gt
        let gap : ℝ := B₀ - |proj2D θ₀ (V r)|
        have hgap : 0 < gap := by dsimp only [gap]; linarith
        let M : ℝ := |(V r).1 - (V r).2| + 1
        have hM : 0 < M := by positivity
        refine ⟨gap / M, div_pos hgap hM, fun θ hθ => ?_⟩
        have hdiff : proj2D θ (V r) - proj2D θ₀ (V r) = (θ - θ₀) * ((V r).1 - (V r).2) := by
          simp only [proj2D]; ring
        have habs_diff : |proj2D θ (V r) - proj2D θ₀ (V r)| ≤ gap := by
          rw [hdiff, abs_mul]
          have h1 : |θ - θ₀| * |(V r).1 - (V r).2| ≤ (gap / M) * |(V r).1 - (V r).2| :=
            mul_le_mul_of_nonneg_right hθ.le (abs_nonneg _)
          have h2 : (gap / M) * |(V r).1 - (V r).2| ≤ gap := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]
            dsimp only [M]; nlinarith [abs_nonneg ((V r).1 - (V r).2)]
          linarith
        have htri : |proj2D θ (V r)| ≤ |proj2D θ₀ (V r)| + |proj2D θ (V r) - proj2D θ₀ (V r)| := by
          calc |proj2D θ (V r)|
              = |proj2D θ₀ (V r) + (proj2D θ (V r) - proj2D θ₀ (V r))| := by ring_nf
            _ ≤ |proj2D θ₀ (V r)| + |proj2D θ (V r) - proj2D θ₀ (V r)| := abs_add_le _ _
        dsimp only [gap] at habs_diff
        linarith
    -- Take a common `δ > 0` across all `r : Fin N`.
    have hall : ∀ S : Finset (Fin N),
        ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ → ∀ r ∈ S, |proj2D θ (V r)| ≤ B₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
      | insert a s _ ih =>
        obtain ⟨δ₁, hδ₁, h1⟩ := ih
        obtain ⟨δ₂, hδ₂, h2⟩ := hstay a
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ r hr => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrs
        · exact h2 θ (lt_of_lt_of_le hθ (min_le_right _ _))
        · exact h1 θ (lt_of_lt_of_le hθ (min_le_left _ _)) r hrs
    obtain ⟨δ, hδ, hdom⟩ := hall Finset.univ
    let θ' : ℝ := θ₀ - min (δ / 2) (θ₀ / 2)
    have hθ'_mem : θ' ∈ F := by
      refine ⟨⟨?_, ?_⟩, fun r => hdom θ' ?_ r (Finset.mem_univ _)⟩
      · dsimp only [θ']; linarith [min_le_right (δ / 2) (θ₀ / 2)]
      · have hmin_pos : 0 < min (δ / 2) (θ₀ / 2) := lt_min (by linarith) (by linarith)
        have hle1 : θ₀ ≤ 1 := hθ₀_mem.1.2
        dsimp only [θ']; linarith
      · rw [abs_lt]; constructor <;> dsimp only [θ'] <;>
          linarith [min_le_left (δ / 2) (θ₀ / 2), lt_min (show 0 < δ / 2 by linarith)
            (show 0 < θ₀ / 2 by linarith)]
    have hθ'_lt : θ' < θ₀ := by
      dsimp only [θ']
      linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < θ₀ / 2 by linarith)]
    exact not_lt_of_ge (csInf_le hF_bdd hθ'_mem) hθ'_lt

/-- Product-probability identity: for independent finite weights `p r` on `Ω r`, the product
weight of a Cartesian predicate `∀ r, P r (ω r)` equals `∏ r, ∑ ω_r with P r ω_r, p r ω_r`. -/
lemma sum_prod_weight_indicator {N : ℕ} {Ω : Fin N → Type*} [∀ r, Fintype (Ω r)]
    (p : ∀ r, Ω r → ℝ) (P : ∀ r, Ω r → Prop) [∀ r, DecidablePred (P r)] :
    (∑ ω : ∀ r, Ω r, if ∀ r, P r (ω r) then ∏ r, p r (ω r) else 0) =
      ∏ r : Fin N, ∑ x : Ω r, if P r x then p r x else 0 := by
  classical
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∀ r, P r (ω r)
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨r₀, hr₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- **Adaptive-direction bound for independent tested cycles (`N ≥ 1`)**:
given `N ≥ 1` independent finite probability spaces `(Ω r, p r)` with planar vectors `V r` and a
uniform fixed-direction bound `q ≥ 0` on `|proj2D θ (V r)| ≤ B₀` for all `θ ∈ [0, 1]`, the
probability that *some* `θ ∈ [0, 1]` puts all `N` vectors in `[-B₀, B₀]` is at most
`q ^ N + 2 * N * q ^ (N - 1)`. -/
theorem adaptive_direction_bound {N : ℕ} (hN : 1 ≤ N)
    {Ω : Fin N → Type*} [∀ r, Fintype (Ω r)]
    (p : ∀ r, Ω r → ℝ) (hp_nonneg : ∀ r x, 0 ≤ p r x) (hp_sum : ∀ r, ∑ x : Ω r, p r x = 1)
    (V : ∀ r, Ω r → Plane) (B₀ q : ℝ) (hq : 0 ≤ q)
    (hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      (∑ x : Ω r, if |proj2D θ (V r x)| ≤ B₀ then p r x else 0) ≤ q) :
    haveI := Classical.propDecidable
    (∑ ω : ∀ r, Ω r,
      if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
      then ∏ r, p r (ω r) else 0) ≤
    q ^ N + 2 * (N : ℝ) * q ^ (N - 1) := by
  classical
  -- Pointwise indicator union bound using `leftmostFeasible_eq_zero_or_root`.
  have hpt : ∀ ω : ∀ r, Ω r,
      (if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤
      (if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀ then ∏ r, p r (ω r) else 0) +
      ∑ r₀ : Fin N, ∑ s : Bool,
        if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0 := by
    intro ω
    have hprod_nonneg : 0 ≤ ∏ r, p r (ω r) := Finset.prod_nonneg fun r _ => hp_nonneg r (ω r)
    have hterm_nonneg : ∀ r₀ s, 0 ≤
        (if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) := fun r₀ s => by split_ifs <;> linarith
    by_cases hfeas : ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
    · simp only [hfeas, ↓reduceIte]
      rcases leftmostFeasible_eq_zero_or_root (fun r => V r (ω r)) B₀ hfeas with h0 | hroot
      · rw [show (if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀ then ∏ r, p r (ω r) else 0) =
            ∏ r, p r (ω r) by split_ifs; rfl]
        have hsum_nn : 0 ≤ ∑ r₀ : Fin N, ∑ s : Bool,
            if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
            then ∏ r, p r (ω r) else 0 :=
          Finset.sum_nonneg fun r₀ _ => Finset.sum_nonneg fun s _ => hterm_nonneg r₀ s
        linarith
      · obtain ⟨r₀, s, _, hmem, hall⟩ := hroot
        have h0_nn : 0 ≤ (if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀
            then ∏ r, p r (ω r) else 0) := by split_ifs <;> linarith
        have hsingle : ∏ r, p r (ω r) ≤ ∑ r₁ : Fin N, ∑ s₁ : Bool,
            if bandCandRoot B₀ (V r₁ (ω r₁)) s₁ ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₁ →
                  |proj2D (bandCandRoot B₀ (V r₁ (ω r₁)) s₁) (V r (ω r))| ≤ B₀
            then ∏ r, p r (ω r) else 0 := by
          have hinner : ∏ r, p r (ω r) ≤ ∑ s₁ : Bool,
              if bandCandRoot B₀ (V r₀ (ω r₀)) s₁ ∈ Set.Icc (0 : ℝ) 1 ∧
                  ∀ r : Fin N, r ≠ r₀ →
                    |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s₁) (V r (ω r))| ≤ B₀
              then ∏ r, p r (ω r) else 0 := by
            have hle := Finset.single_le_sum (f := fun s₁ : Bool =>
                if bandCandRoot B₀ (V r₀ (ω r₀)) s₁ ∈ Set.Icc (0 : ℝ) 1 ∧
                    ∀ r : Fin N, r ≠ r₀ →
                      |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s₁) (V r (ω r))| ≤ B₀
                then ∏ r, p r (ω r) else 0)
              (fun s₁ _ => hterm_nonneg r₀ s₁) (Finset.mem_univ s)
            have hcond : bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀ := ⟨hmem, hall⟩
            have hite : (if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
                then ∏ r, p r (ω r) else 0) = ∏ r, p r (ω r) := by split_ifs; rfl
            rwa [hite] at hle
          exact le_trans hinner (Finset.single_le_sum
            (fun r₁ _ => Finset.sum_nonneg fun s₁ _ => hterm_nonneg r₁ s₁) (Finset.mem_univ r₀))
        linarith
    · simp only [hfeas, ↓reduceIte]
      have h0_nn : 0 ≤ (if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀
          then ∏ r, p r (ω r) else 0) := by split_ifs <;> linarith
      have hsum_nn : 0 ≤ ∑ r₀ : Fin N, ∑ s : Bool,
          if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
              ∀ r : Fin N, r ≠ r₀ →
                |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
          then ∏ r, p r (ω r) else 0 :=
        Finset.sum_nonneg fun r₀ _ => Finset.sum_nonneg fun s _ => hterm_nonneg r₀ s
      linarith
  -- Sum the pointwise bound over `ω`.
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_le
  -- Bound the `θ = 0` term by `q ^ N`.
  have hzero_le :
      (∑ ω : ∀ r, Ω r, if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ q ^ N := by
    rw [sum_prod_weight_indicator p (fun r x => |proj2D 0 (V r x)| ≤ B₀)]
    calc ∏ r : Fin N, (∑ x : Ω r, if |proj2D 0 (V r x)| ≤ B₀ then p r x else 0)
        ≤ ∏ _r : Fin N, q := by
          refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun x _ => ?_)
            (fun r _ => hfixed 0 ⟨le_rfl, zero_le_one⟩ r)
          · split_ifs
            · exact hp_nonneg r x
            · exact le_rfl
      _ = q ^ N := by simp
  -- Bound each `(r₀, s)` term by `q ^ (N - 1)` by conditioning on `ω r₀` alone.
  have hcand_le : ∀ (r₀ : Fin N) (s : Bool),
      (∑ ω : ∀ r, Ω r,
        if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ q ^ (N - 1) := by
    intro r₀ s
    -- Factor `(∀ r, Ω r)` into `Ω r₀ × (∀ r : {r // r ≠ r₀}, Ω r.val)`.
    let e : (∀ r : Fin N, Ω r) ≃ Ω r₀ × (∀ r : {r : Fin N // r ≠ r₀}, Ω r.val) :=
      { toFun := fun ω => (ω r₀, fun r => ω r.val)
        invFun := fun y r => if h : r = r₀ then h ▸ y.1 else y.2 ⟨r, h⟩
        left_inv := fun ω => by
          funext r
          by_cases h : r = r₀
          · subst h; simp
          · simp [h]
        right_inv := fun y => by
          ext
          · simp
          · rename_i r
            simp [r.property] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    calc ∑ x : Ω r₀, ∑ y : (∀ r : {r : Fin N // r ≠ r₀}, Ω r.val),
            (if bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s) (V r (e.symm (x, y) r))|
                    ≤ B₀
              then ∏ r, p r (e.symm (x, y) r) else 0)
        ≤ ∑ x : Ω r₀, p r₀ x * q ^ (N - 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hx0 : ∀ y, e.symm (x, y) r₀ = x := fun y => by simp [e]
          have hxr : ∀ y (r : Fin N) (hr : r ≠ r₀), e.symm (x, y) r = y ⟨r, hr⟩ :=
            fun y r hr => by simp [e, hr]
          set θ₀ : ℝ := bandCandRoot B₀ (V r₀ x) s
          have hrew : ∀ y : (∀ r : {r : Fin N // r ≠ r₀}, Ω r.val),
              (if bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                  ∀ r : Fin N, r ≠ r₀ →
                    |proj2D (bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s)
                      (V r (e.symm (x, y) r))| ≤ B₀
                then ∏ r, p r (e.symm (x, y) r) else 0) =
              if θ₀ ∈ Set.Icc (0 : ℝ) 1 then
                p r₀ x * (if ∀ r : {r : Fin N // r ≠ r₀}, |proj2D θ₀ (V r.val (y r))| ≤ B₀
                  then ∏ r : {r : Fin N // r ≠ r₀}, p r.val (y r) else 0)
              else 0 := fun y => by
            have hprod_split : (∏ r : Fin N, p r (e.symm (x, y) r)) =
                p r₀ x * ∏ r : {r : Fin N // r ≠ r₀}, p r.val (y r) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun r => p r (e.symm (x, y) r))
                (Finset.mem_univ r₀), hx0 y]
              congr 1
              refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun r _ => ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩)
                (fun r hr => by rw [hxr y r (Finset.mem_erase.mp hr).1])
            simp only [hx0 y]
            change (if θ₀ ∈ Set.Icc (0 : ℝ) 1 ∧
                  ∀ r : Fin N, r ≠ r₀ → |proj2D θ₀ (V r (e.symm (x, y) r))| ≤ B₀
                then ∏ r, p r (e.symm (x, y) r) else 0) = _
            by_cases hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1
            · simp only [hθ₀, true_and, ↓reduceIte]
              have hiff : (∀ r : Fin N, r ≠ r₀ → |proj2D θ₀ (V r (e.symm (x, y) r))| ≤ B₀) ↔
                  (∀ r : {r : Fin N // r ≠ r₀}, |proj2D θ₀ (V r.val (y r))| ≤ B₀) := by
                constructor
                · intro h r; simpa [hxr y r.val r.property] using h r.val r.property
                · intro h r hr; rw [hxr y r hr]; exact h ⟨r, hr⟩
              by_cases hall : ∀ r : {r : Fin N // r ≠ r₀}, |proj2D θ₀ (V r.val (y r))| ≤ B₀
              · have hall' := hiff.mpr hall
                split_ifs
                exact hprod_split
              · have hall' : ¬∀ r : Fin N, r ≠ r₀ → |proj2D θ₀ (V r (e.symm (x, y) r))| ≤ B₀ :=
                  fun h => hall (hiff.mp h)
                split_ifs
                simp
            · simp only [hθ₀, false_and, ↓reduceIte]
          simp only [hrew]
          by_cases hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1
          · simp only [hθ₀, ↓reduceIte, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg r₀ x)
            have hprod_ind :
                (∑ y : (∀ r : {r : Fin N // r ≠ r₀}, Ω r.val),
                  if ∀ r : {r : Fin N // r ≠ r₀}, |proj2D θ₀ (V r.val (y r))| ≤ B₀
                  then ∏ r : {r : Fin N // r ≠ r₀}, p r.val (y r) else 0) =
                ∏ r : {r : Fin N // r ≠ r₀},
                  ∑ z : Ω r.val, if |proj2D θ₀ (V r.val z)| ≤ B₀ then p r.val z else 0 := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hall : ∀ r : {r : Fin N // r ≠ r₀}, |proj2D θ₀ (V r.val (y r))| ≤ B₀
              · simp [hall]
              · simp only [hall, ↓reduceIte]
                push Not at hall
                obtain ⟨r₁, hr₁⟩ := hall
                symm
                exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [hr₁])
            rw [hprod_ind]
            have hcard_sub : Fintype.card {r : Fin N // r ≠ r₀} = N - 1 := by
              simp [Fintype.card_subtype_compl]
            calc ∏ r : {r : Fin N // r ≠ r₀},
                    (∑ z : Ω r.val, if |proj2D θ₀ (V r.val z)| ≤ B₀ then p r.val z else 0)
                ≤ ∏ _r : {r : Fin N // r ≠ r₀}, q := by
                  refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun z _ => ?_)
                    (fun r _ => hfixed θ₀ hθ₀ r.val)
                  · split_ifs
                    · exact hp_nonneg r.val z
                    · exact le_rfl
              _ = q ^ (N - 1) := by rw [Finset.prod_const, Finset.card_univ, hcard_sub]
          · simp only [hθ₀, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (hp_nonneg r₀ x) (pow_nonneg hq _)
      _ = (∑ x : Ω r₀, p r₀ x) * q ^ (N - 1) := by rw [Finset.sum_mul]
      _ = q ^ (N - 1) := by rw [hp_sum r₀, one_mul]
  -- Combine the `θ = 0` bound and the `2 * N` candidate-root bounds.
  have hsum_cand :
      (∑ r₀ : Fin N, ∑ ω : ∀ r, Ω r, ∑ s : Bool,
        if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ 2 * (N : ℝ) * q ^ (N - 1) := by
    calc (∑ r₀ : Fin N, ∑ ω : ∀ r, Ω r, ∑ s : Bool,
            if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
            then ∏ r, p r (ω r) else 0)
        = ∑ r₀ : Fin N, ∑ s : Bool, ∑ ω : ∀ r, Ω r,
            if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
            then ∏ r, p r (ω r) else 0 :=
          Finset.sum_congr rfl fun r₀ _ => Finset.sum_comm
      _ ≤ ∑ _r₀ : Fin N, ∑ _s : Bool, q ^ (N - 1) :=
          Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun s _ => hcand_le r₀ s
      _ = 2 * (N : ℝ) * q ^ (N - 1) := by simp; ring
  have _ := hN
  have hgoal : (∑ ω : ∀ r, Ω r,
      if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
      then ∏ r, p r (ω r) else 0) ≤ q ^ N + 2 * (N : ℝ) * q ^ (N - 1) := by linarith
  refine le_trans (le_of_eq ?_) hgoal
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ω _ => by split_ifs <;> rfl

/-- The `N = 0` case of the adaptive-direction bound: total probability is at most `1`. -/
theorem adaptive_direction_bound_zero
    {Ω : Fin 0 → Type*} [∀ r, Fintype (Ω r)]
    (p : ∀ r, Ω r → ℝ) (V : ∀ r, Ω r → Plane) (B₀ : ℝ) :
    haveI := Classical.propDecidable
    (∑ ω : ∀ r, Ω r,
      if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin 0, |proj2D θ (V r (ω r))| ≤ B₀
      then ∏ r, p r (ω r) else 0) ≤ 1 := by
  classical
  have h1 : (Finset.univ : Finset (∀ r : Fin 0, Ω r)).card = 1 := by simp
  have hle : ∀ ω : ∀ r : Fin 0, Ω r,
      (if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin 0, |proj2D θ (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ 1 := fun ω => by
    split_ifs <;> simp
  calc (∑ ω : ∀ r : Fin 0, Ω r,
          if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin 0, |proj2D θ (V r (ω r))| ≤ B₀
          then ∏ r, p r (ω r) else 0)
      ≤ ∑ _ω : ∀ r : Fin 0, Ω r, (1 : ℝ) := Finset.sum_le_sum fun ω _ => hle ω
    _ = 1 := by simp

private lemma two_mul_le_two_pow (N : ℕ) (hN : 1 ≤ N) : 2 * N ≤ 2 ^ N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · norm_num
    · have h1 := ih (by omega)
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']
      omega

/-- Unified envelope for all `N : ℕ` (including `N = 0`): for `0 < q ≤ 1`,
the adaptive-direction probability is at most `2 * q⁻¹ * (2 * q) ^ N`. -/
theorem adaptive_direction_bound_envelope {N : ℕ}
    {Ω : Fin N → Type*} [∀ r, Fintype (Ω r)]
    (p : ∀ r, Ω r → ℝ) (hp_nonneg : ∀ r x, 0 ≤ p r x) (hp_sum : ∀ r, ∑ x : Ω r, p r x = 1)
    (V : ∀ r, Ω r → Plane) (B₀ q : ℝ) (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      (∑ x : Ω r, if |proj2D θ (V r x)| ≤ B₀ then p r x else 0) ≤ q) :
    haveI := Classical.propDecidable
    (∑ ω : ∀ r, Ω r,
      if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
      then ∏ r, p r (ω r) else 0) ≤
    2 * q⁻¹ * (2 * q) ^ N := by
  classical
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · have h0 := adaptive_direction_bound_zero p V B₀
    have hqinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_le
    calc _ ≤ 1 := h0
      _ ≤ 2 * q⁻¹ * (2 * q) ^ 0 := by simp; linarith
  · have hbound := adaptive_direction_bound hN_pos p hp_nonneg hp_sum V B₀ q hq_pos.le hfixed
    have h2N : (2 * N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast two_mul_le_two_pow N hN_pos
    have hq_pow : q ^ N = q * q ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ']
    have h2q_pow : (2 * q) ^ N = (2 : ℝ) ^ N * (q * q ^ (N - 1)) := by
      rw [mul_pow, hq_pow]
    have h1 : q ^ N + 2 * (N : ℝ) * q ^ (N - 1) ≤ 2 * q⁻¹ * (2 * q) ^ N := by
      rw [hq_pow, h2q_pow]
      have hinv : q⁻¹ * q = 1 := inv_mul_cancel₀ hq_pos.ne'
      have hsimp : 2 * q⁻¹ * ((2 : ℝ) ^ N * (q * q ^ (N - 1))) =
          2 * (2 : ℝ) ^ N * q ^ (N - 1) := by
        calc 2 * q⁻¹ * ((2 : ℝ) ^ N * (q * q ^ (N - 1)))
            = 2 * (2 : ℝ) ^ N * ((q⁻¹ * q) * q ^ (N - 1)) := by ring
          _ = 2 * (2 : ℝ) ^ N * q ^ (N - 1) := by rw [hinv, one_mul]
      rw [hsimp]
      have hcoeff : q + 2 * (N : ℝ) ≤ 2 * (2 : ℝ) ^ N := by
        have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
        linarith
      have hpow_nn : 0 ≤ q ^ (N - 1) := pow_nonneg hq_pos.le _
      nlinarith
    exact le_trans hbound h1

/-! ### Section 3: Deterministic slot pairing, orientation coins, and Sperner anticoncentration -/

/-- A deterministic pairing of every tested slot `u ∈ tested` with a distinct untested slot
`partner u ∉ tested`. -/
structure SlotPairing {K : ℕ} (tested : Finset (Fin K)) where
  partner : Fin K → Fin K
  partner_mem_untested : ∀ u ∈ tested, partner u ∉ tested
  partner_injOn : Set.InjOn partner (tested : Set (Fin K))

/-- Whenever `2 * tested.card ≤ K`, there exists a deterministic pairing of every tested slot
with a distinct untested slot. -/
theorem exists_slotPairing {K : ℕ} (tested : Finset (Fin K)) (hT : 2 * tested.card ≤ K) :
    Nonempty (SlotPairing tested) := by
  classical
  have hun : tested.card ≤ (Finset.univ \ tested).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ tested), Finset.card_univ, Fintype.card_fin]
    omega
  let e1 : Fin tested.card ≃o {x : Fin K // x ∈ tested} := tested.orderIsoOfFin rfl
  let e2 : Fin (Finset.univ \ tested).card ≃o {x : Fin K // x ∈ Finset.univ \ tested} :=
    (Finset.univ \ tested).orderIsoOfFin rfl
  let f : Fin K → Fin K := fun u =>
    if hu : u ∈ tested then
      (e2 (Fin.castLE hun (e1.symm ⟨u, hu⟩))).val
    else u
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro u hu
    have hmem := (e2 (Fin.castLE hun (e1.symm ⟨u, hu⟩))).property
    have hnot : (e2 (Fin.castLE hun (e1.symm ⟨u, hu⟩))).val ∉ tested :=
      (Finset.mem_sdiff.mp hmem).2
    simpa [f, hu] using hnot
  · intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ tested := hu₁
    have hu₂' : u₂ ∈ tested := hu₂
    simp only [f, hu₁', hu₂', ↓reduceDIte] at heq
    have hsub : e2 (Fin.castLE hun (e1.symm ⟨u₁, hu₁'⟩)) =
        e2 (Fin.castLE hun (e1.symm ⟨u₂, hu₂'⟩)) := Subtype.ext heq
    have hfin := e2.injective hsub
    have hval : (e1.symm ⟨u₁, hu₁'⟩).val = (e1.symm ⟨u₂, hu₂'⟩).val :=
      by simpa using congrArg Fin.val hfin
    have he1 := e1.symm.injective (Fin.ext hval)
    exact congrArg Subtype.val he1

/-- The involution on `Fin K` that swaps `u` with `P.partner u` for each `u ∈ tested` with
`ε ⟨u, hu⟩ = true`, and fixes all other slots. -/
noncomputable def slotSwapInv {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (ε : {u : Fin K // u ∈ tested} → Bool) : Equiv.Perm (Fin K) := by
  classical
  let fwd : Fin K → Fin K := fun x =>
    if hx : x ∈ tested then
      if ε ⟨x, hx⟩ then P.partner x else x
    else if h : ∃ u ∈ tested, P.partner u = x then
      let u := Classical.choose h
      have hu : u ∈ tested := (Classical.choose_spec h).1
      if ε ⟨u, hu⟩ then u else x
    else x
  have hinv : Function.Involutive fwd := by
    intro x
    by_cases hx : x ∈ tested
    · dsimp only [fwd]
      simp only [hx, ↓reduceDIte]
      rcases Bool.eq_false_or_eq_true (ε ⟨x, hx⟩) with hε | hε
      · simp only [hε, ↓reduceIte]
        have hnot : P.partner x ∉ tested := P.partner_mem_untested x hx
        have hex : ∃ u ∈ tested, P.partner u = P.partner x := ⟨x, hx, rfl⟩
        simp only [hnot, ↓reduceDIte, hex]
        have hu_spec := Classical.choose_spec hex
        have hu_eq : Classical.choose hex = x := P.partner_injOn hu_spec.1 hx hu_spec.2
        simp [hu_eq, hε]
      · simp [hx, hε]
    · dsimp only [fwd]
      simp only [hx, ↓reduceDIte]
      by_cases hex : ∃ u ∈ tested, P.partner u = x
      · simp only [hex, ↓reduceDIte]
        set u := Classical.choose hex
        have hu : u ∈ tested := (Classical.choose_spec hex).1
        have hpu : P.partner u = x := (Classical.choose_spec hex).2
        rcases Bool.eq_false_or_eq_true (ε ⟨u, hu⟩) with hε | hε
        · simp [u, hu, hpu, hε]
        · simp [u, hx, hex, hε]
      · simp [hx, hex]
  exact hinv.toPerm fwd

lemma slotSwapInv_apply_mem {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (ε : {u : Fin K // u ∈ tested} → Bool) {u : Fin K} (hu : u ∈ tested) :
    slotSwapInv P ε u = if ε ⟨u, hu⟩ then P.partner u else u := by
  unfold slotSwapInv
  simp [hu]

lemma slotSwapInv_apply_partner {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (ε : {u : Fin K // u ∈ tested} → Bool) {u : Fin K} (hu : u ∈ tested) :
    slotSwapInv P ε (P.partner u) = if ε ⟨u, hu⟩ then u else P.partner u := by
  unfold slotSwapInv
  have hnot : P.partner u ∉ tested := P.partner_mem_untested u hu
  have hex : ∃ v ∈ tested, P.partner v = P.partner u := ⟨u, hu, rfl⟩
  simp only [Function.Involutive.coe_toPerm, hnot, ↓reduceDIte, hex]
  have hv_spec := Classical.choose_spec hex
  have hv_eq : Classical.choose hex = u := P.partner_injOn hv_spec.1 hu hv_spec.2
  cases hε : ε ⟨u, hu⟩ <;> simp [hv_eq, hε]

/-- A tested slot `u` is a *good pair* under `(πc, P)` with respect to `(G, D)` if the unordered
pair `{πc u, πc (P.partner u)}` contains one element of `G` and one element of `D`. -/
def isGoodPair {K : ℕ} {tested : Finset (Fin K)} (G D : Finset (Fin K))
    (πc : Equiv.Perm (Fin K)) (P : SlotPairing tested) (u : Fin K) : Prop :=
  (πc u ∈ G ∧ πc (P.partner u) ∈ D) ∨ (πc u ∈ D ∧ πc (P.partner u) ∈ G)

/-- Number of good pairs whose tested slot belongs to a subset `C ⊆ tested`. -/
noncomputable def goodPairCount {K : ℕ} {tested : Finset (Fin K)} (G D : Finset (Fin K))
    (πc : Equiv.Perm (Fin K)) (P : SlotPairing tested) (C : Finset (Fin K)) : ℕ :=
  (@Finset.filter (Fin K) (fun u => isGoodPair G D πc P u) (Classical.decPred _) C).card

/-- Orientation coins leave `isGoodPair` invariant for every tested slot `u ∈ tested`. -/
lemma isGoodPair_mul_slotSwapInv {K : ℕ} {tested : Finset (Fin K)} (G D : Finset (Fin K))
    (πc : Equiv.Perm (Fin K)) (P : SlotPairing tested)
    (ε : {u : Fin K // u ∈ tested} → Bool) {u : Fin K} (hu : u ∈ tested) :
    isGoodPair G D (πc * slotSwapInv P ε) P u ↔ isGoodPair G D πc P u := by
  unfold isGoodPair
  simp only [Equiv.Perm.mul_apply, slotSwapInv_apply_mem P ε hu, slotSwapInv_apply_partner P ε hu]
  cases hε : ε ⟨u, hu⟩ <;> simp; tauto

/-- Orientation coins leave `goodPairCount` invariant on every subset `C ⊆ tested`. -/
lemma goodPairCount_mul_slotSwapInv {K : ℕ} {tested : Finset (Fin K)} (G D : Finset (Fin K))
    (πc : Equiv.Perm (Fin K)) (P : SlotPairing tested)
    (ε : {u : Fin K // u ∈ tested} → Bool) {C : Finset (Fin K)} (hC : C ⊆ tested) :
    goodPairCount G D (πc * slotSwapInv P ε) P C = goodPairCount G D πc P C := by
  unfold goodPairCount
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, hgood⟩
    exact ⟨hu, (isGoodPair_mul_slotSwapInv G D πc P ε (hC hu)).mp hgood⟩
  · rintro ⟨hu, hgood⟩
    exact ⟨hu, (isGoodPair_mul_slotSwapInv G D πc P ε (hC hu)).mpr hgood⟩

/-- Averaging any function `f : Equiv.Perm (Fin K) → ℝ` over uniform `πc` equals averaging over
`πc` and then over independent uniform orientation coins `ε : {u // u ∈ tested} → Bool`. -/
lemma sum_perm_eq_avg_slotSwapInv {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (f : Equiv.Perm (Fin K) → ℝ) :
    (∑ πc : Equiv.Perm (Fin K), f πc) =
      ((2 : ℝ) ^ tested.card)⁻¹ *
        ∑ πc : Equiv.Perm (Fin K), ∑ ε : {u : Fin K // u ∈ tested} → Bool,
          f (πc * slotSwapInv P ε) := by
  have hcard : Fintype.card ({u : Fin K // u ∈ tested} → Bool) = 2 ^ tested.card := by
    simp
  have hshift : ∀ ε : {u : Fin K // u ∈ tested} → Bool,
      ∑ πc : Equiv.Perm (Fin K), f (πc * slotSwapInv P ε) = ∑ πc : Equiv.Perm (Fin K), f πc :=
    fun ε => Equiv.sum_comp (Equiv.mulRight (slotSwapInv P ε)) f
  rw [Finset.sum_comm]
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 : ℝ) ^ tested.card) ≠ 0 := by positivity
  field_simp [h2]

/-- **Sperner / maximal-chain anticoncentration**: if every coordinate `Δ j ≥ γ > 0`, then at
most `(1 + ⌊2 B₀ / γ⌋) * C(Z, ⌊Z / 2⌋)` subsets `S ⊆ Fin Z` satisfy
`|const + ∑ j ∈ S, Δ j| ≤ B₀`. -/
theorem card_subset_band_le {Z : ℕ} (const B₀ γ : ℝ) (hγ : 0 < γ)
    (Δ : Fin Z → ℝ) (hΔ : ∀ j : Fin Z, γ ≤ Δ j) :
    ((@Finset.filter (Finset (Fin Z)) (fun S => |const + ∑ j ∈ S, Δ j| ≤ B₀)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) * (Nat.choose Z (Z / 2) : ℝ) := by
  classical
  let A : Finset (Finset (Fin Z)) :=
    Finset.univ.filter fun S => |const + ∑ j ∈ S, Δ j| ≤ B₀
  have hA_eq : (@Finset.filter (Finset (Fin Z)) (fun S => |const + ∑ j ∈ S, Δ j| ≤ B₀)
      (Classical.decPred _) Finset.univ).card = A.card :=
    congrArg Finset.card (Finset.ext fun _ => by simp [A])
  rw [hA_eq]
  let M : ℕ := 1 + Nat.floor (2 * B₀ / γ)
  -- For any permutation `ρ : Equiv.Perm (Fin Z)`, the prefix sets `pref ρ m` (`0 ≤ m ≤ Z`)
  -- contain at most `M` elements of `A`.
  let pref (ρ : Equiv.Perm (Fin Z)) (m : ℕ) : Finset (Fin Z) :=
    (Finset.univ.filter fun i : Fin Z => i.val < m).image ρ
  have hpref_card : ∀ (ρ : Equiv.Perm (Fin Z)) (m : ℕ), m ≤ Z → (pref ρ m).card = m := by
    intro ρ m hm
    rw [Finset.card_image_of_injective _ ρ.injective]
    have hbij : (Finset.univ.filter fun i : Fin Z => i.val < m).card = (Finset.range m).card :=
      Finset.card_bij (fun i _ => i.val) (fun i hi => by simpa [Finset.mem_range] using hi)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
          have hnm : n < m := Finset.mem_range.mp hn
          exact ⟨⟨n, lt_of_lt_of_le hnm hm⟩, by simp [hnm], rfl⟩)
    rw [hbij, Finset.card_range]
  have hpref_mono : ∀ (ρ : Equiv.Perm (Fin Z)) {m₁ m₂ : ℕ}, m₁ ≤ m₂ → pref ρ m₁ ⊆ pref ρ m₂ := by
    intro ρ m₁ m₂ hle x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi' : i.val < m₁ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image_of_mem ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hchain_bound : ∀ ρ : Equiv.Perm (Fin Z),
      (Finset.univ.filter fun m : Fin (Z + 1) => pref ρ m.val ∈ A).card ≤ M := by
    intro ρ
    set T := Finset.univ.filter fun m : Fin (Z + 1) => pref ρ m.val ∈ A
    by_cases hT : T.Nonempty
    · let mMin := T.min' hT
      let mMax := T.max' hT
      have hmMin_mem : pref ρ mMin.val ∈ A := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
      have hmMax_mem : pref ρ mMax.val ∈ A := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
      have hle_mm : mMin.val ≤ mMax.val := Finset.min'_le T mMax (Finset.max'_mem T hT)
      have hsub : pref ρ mMin.val ⊆ pref ρ mMax.val := hpref_mono ρ hle_mm
      have hdiff_sum :
          (∑ j ∈ pref ρ mMax.val, Δ j) - (∑ j ∈ pref ρ mMin.val, Δ j) =
            ∑ j ∈ pref ρ mMax.val \ pref ρ mMin.val, Δ j :=
        (Finset.sum_sdiff_eq_sub hsub).symm
      have hcard_diff : (pref ρ mMax.val \ pref ρ mMin.val).card = mMax.val - mMin.val := by
        rw [Finset.card_sdiff_of_subset hsub,
          hpref_card ρ mMax.val (Nat.lt_succ_iff.mp mMax.isLt),
          hpref_card ρ mMin.val (Nat.lt_succ_iff.mp mMin.isLt)]
      have hlow : ((mMax.val - mMin.val : ℕ) : ℝ) * γ ≤
          (∑ j ∈ pref ρ mMax.val, Δ j) - (∑ j ∈ pref ρ mMin.val, Δ j) := by
        rw [hdiff_sum]
        calc ((mMax.val - mMin.val : ℕ) : ℝ) * γ
            = ∑ _j ∈ pref ρ mMax.val \ pref ρ mMin.val, γ := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_diff]
          _ ≤ ∑ j ∈ pref ρ mMax.val \ pref ρ mMin.val, Δ j :=
              Finset.sum_le_sum fun j _ => hΔ j
      have hup : (∑ j ∈ pref ρ mMax.val, Δ j) - (∑ j ∈ pref ρ mMin.val, Δ j) ≤ 2 * B₀ := by
        have h1 := abs_le.mp (Finset.mem_filter.mp hmMax_mem).2
        have h2 := abs_le.mp (Finset.mem_filter.mp hmMin_mem).2
        linarith
      have hdiff_le : mMax.val - mMin.val ≤ Nat.floor (2 * B₀ / γ) := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hγ]
        linarith
      have hT_sub : T.card ≤ (Finset.Icc mMin.val mMax.val).card := by
        have hbij : T.card ≤ (T.image Fin.val).card :=
          (Finset.card_image_of_injective T Fin.val_injective).ge
        refine le_trans hbij (Finset.card_le_card fun n hn => ?_)
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le T m hm, Finset.le_max' T m hm⟩
      rw [Nat.card_Icc] at hT_sub
      dsimp only [M]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
      exact Nat.zero_le M
  -- For each `S ∈ A`, count `ρ` with `pref ρ S.card = S`: `S.card! * (Z - S.card)!`.
  have hcount_S : ∀ S : Finset (Fin Z),
      (Finset.univ.filter fun ρ : Equiv.Perm (Fin Z) => pref ρ S.card = S).card =
        Nat.factorial S.card * Nat.factorial (Z - S.card) := by
    intro S
    let L : Finset (Fin Z) := Finset.univ.filter fun i : Fin Z => i.val < S.card
    have hL_card : L.card = S.card := by
      have hS_le : S.card ≤ Z := by simpa using Finset.card_le_univ S
      have hbij : L.card = (Finset.range S.card).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by simpa [L, Finset.mem_range] using hi)
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
            have hnm : n < S.card := Finset.mem_range.mp hn
            exact ⟨⟨n, lt_of_lt_of_le hnm hS_le⟩, by simp [L, hnm], rfl⟩)
      rw [hbij, Finset.card_range]
    have hLc_card : (Finset.univ \ L).card = Z - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_fin,
        hL_card]
    have hSc_card : (Finset.univ \ S).card = Z - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    -- Bijection with `(L ≃ S) × (Lᶜ ≃ Sᶜ)`.
    let eL : {i : Fin Z // i ∈ L} ≃ {j : Fin Z // j ∈ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hL_card])
    let eR : {i : Fin Z // i ∉ L} ≃ {j : Fin Z // j ∉ S} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {i : Fin Z // i ∉ L} = (Finset.univ \ L).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
        have h2 : Fintype.card {j : Fin Z // j ∉ S} = (Finset.univ \ S).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
        rw [h1, h2, hLc_card, hSc_card])
    have hbij_perm :
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin Z) => pref ρ S.card = S).card =
          Fintype.card (({i : Fin Z // i ∈ L} ≃ {j : Fin Z // j ∈ S}) ×
            ({i : Fin Z // i ∉ L} ≃ {j : Fin Z // j ∉ S})) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun ρ hρ =>
          let hEq : L.image ρ = S := (Finset.mem_filter.mp hρ).2
          ( { toFun := fun i => ⟨ρ i.val, by rw [← hEq]; exact Finset.mem_image_of_mem ρ i.property⟩
              invFun := fun j => ⟨ρ.symm j.val, by
                have hj : j.val ∈ L.image ρ := hEq.symm ▸ j.property
                rcases Finset.mem_image.mp hj with ⟨i, hi, hij⟩
                have : ρ.symm j.val = i := by rw [← hij, Equiv.symm_apply_apply]
                rwa [this]⟩
              left_inv := fun i => Subtype.ext (Equiv.symm_apply_apply ρ i.val)
              right_inv := fun j => Subtype.ext (Equiv.apply_symm_apply ρ j.val) },
            { toFun := fun i => ⟨ρ i.val, fun hmem => by
                have hj : ρ i.val ∈ L.image ρ := hEq.symm ▸ hmem
                rcases Finset.mem_image.mp hj with ⟨i', hi', hii'⟩
                exact i.property (ρ.injective hii' ▸ hi')⟩
              invFun := fun j => ⟨ρ.symm j.val, fun hmem => by
                have hjL : j.val ∈ L.image ρ := by
                  have : j.val = ρ (ρ.symm j.val) := (Equiv.apply_symm_apply ρ j.val).symm
                  rw [this]; exact Finset.mem_image_of_mem ρ hmem
                rw [hEq] at hjL; exact j.property hjL⟩
              left_inv := fun i => Subtype.ext (Equiv.symm_apply_apply ρ i.val)
              right_inv := fun j => Subtype.ext (Equiv.apply_symm_apply ρ j.val) } ))
        (fun _ _ => Finset.mem_univ _)
        (fun ρ₁ _ ρ₂ _ heq => by
          ext i
          by_cases hi : i ∈ L
          · have h1 := congrArg (fun p => (p.1 ⟨i, hi⟩).val) heq
            exact congrArg Fin.val h1
          · have h2 := congrArg (fun p => (p.2 ⟨i, hi⟩).val) heq
            exact congrArg Fin.val h2)
        (fun p _ => by
          let ρ : Equiv.Perm (Fin Z) :=
            { toFun := fun i => if hi : i ∈ L then (p.1 ⟨i, hi⟩).val else (p.2 ⟨i, hi⟩).val
              invFun := fun j =>
                if hj : j ∈ S then (p.1.symm ⟨j, hj⟩).val else (p.2.symm ⟨j, hj⟩).val
              left_inv := fun i => by
                by_cases hi : i ∈ L
                · simp only [hi, ↓reduceDIte, (p.1 ⟨i, hi⟩).property, Subtype.coe_eta,
                    Equiv.symm_apply_apply]
                · simp only [hi, ↓reduceDIte, (p.2 ⟨i, hi⟩).property, Subtype.coe_eta,
                    Equiv.symm_apply_apply]
              right_inv := fun j => by
                by_cases hj : j ∈ S
                · simp only [hj, ↓reduceDIte, (p.1.symm ⟨j, hj⟩).property, Subtype.coe_eta,
                    Equiv.apply_symm_apply]
                · simp only [hj, ↓reduceDIte, (p.2.symm ⟨j, hj⟩).property, Subtype.coe_eta,
                    Equiv.apply_symm_apply] }
          refine ⟨ρ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext j
            simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
              simp [ρ, hiL]
            · intro hj
              refine ⟨(p.1.symm ⟨j, hj⟩).val,
                (Finset.mem_filter.mp (p.1.symm ⟨j, hj⟩).property).2, ?_⟩
              simp [ρ, (p.1.symm ⟨j, hj⟩).property]
          · ext i
            · simp [ρ]
            · simp [ρ, i.property])
    rw [hbij_perm, Fintype.card_prod]
    have hc1 : Fintype.card ({i : Fin Z // i ∈ L} ≃ {j : Fin Z // j ∈ S}) =
        Nat.factorial S.card := by
      have := Fintype.card_congr (Equiv.equivCongr (Equiv.refl {i : Fin Z // i ∈ L}) eL.symm)
      rw [this, Fintype.card_perm, Fintype.card_coe, hL_card]
    have hc2 : Fintype.card ({i : Fin Z // i ∉ L} ≃ {j : Fin Z // j ∉ S}) =
        Nat.factorial (Z - S.card) := by
      have := Fintype.card_congr (Equiv.equivCongr (Equiv.refl {i : Fin Z // i ∉ L}) eR.symm)
      rw [this, Fintype.card_perm]
      have hcardL : Fintype.card {i : Fin Z // i ∉ L} = Z - S.card := by
        rw [← hLc_card, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [hcardL]
    rw [hc1, hc2]
  -- Double count pairs `(ρ, S)` with `S ∈ A` and `pref ρ S.card = S`.
  have hdouble :
      ∑ S ∈ A, (Nat.factorial S.card * Nat.factorial (Z - S.card)) ≤
        M * Nat.factorial Z := by
    have h1 :
        ∑ S ∈ A, (Nat.factorial S.card * Nat.factorial (Z - S.card)) =
          ∑ ρ : Equiv.Perm (Fin Z),
            (Finset.univ.filter fun m : Fin (Z + 1) => pref ρ m.val ∈ A).card := by
      calc ∑ S ∈ A, (Nat.factorial S.card * Nat.factorial (Z - S.card))
          = ∑ S ∈ A, (Finset.univ.filter fun ρ : Equiv.Perm (Fin Z) => pref ρ S.card = S).card :=
            Finset.sum_congr rfl fun S _ => (hcount_S S).symm
        _ = ∑ S ∈ A, ∑ ρ : Equiv.Perm (Fin Z), if pref ρ S.card = S then 1 else 0 := by
            simp only [Finset.card_filter]
        _ = ∑ ρ : Equiv.Perm (Fin Z), ∑ S ∈ A, if pref ρ S.card = S then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ ρ : Equiv.Perm (Fin Z),
              (Finset.univ.filter fun m : Fin (Z + 1) => pref ρ m.val ∈ A).card := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [← Finset.card_filter]
            refine Finset.card_bij
              (fun S _ => ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩)
              (fun S hS => by
                rcases Finset.mem_filter.mp hS with ⟨hSA, hpre⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpre, hSA])
              (fun S₁ hS₁ S₂ hS₂ hcard => by
                have h1 := (Finset.mem_filter.mp hS₁).2
                have h2 := (Finset.mem_filter.mp hS₂).2
                have hc : S₁.card = S₂.card := congrArg Fin.val hcard
                rw [← h1, ← h2, hc])
              (fun m hm => by
                have hmA : pref ρ m.val ∈ A := (Finset.mem_filter.mp hm).2
                have hmc : (pref ρ m.val).card = m.val :=
                  hpref_card ρ m.val (Nat.lt_succ_iff.mp m.isLt)
                exact ⟨pref ρ m.val, Finset.mem_filter.mpr ⟨hmA, by rw [hmc]⟩, Fin.ext hmc⟩)
    rw [h1]
    calc ∑ ρ : Equiv.Perm (Fin Z),
            (Finset.univ.filter fun m : Fin (Z + 1) => pref ρ m.val ∈ A).card
        ≤ ∑ _ρ : Equiv.Perm (Fin Z), M := Finset.sum_le_sum fun ρ _ => hchain_bound ρ
      _ = M * Nat.factorial Z := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, mul_comm]
  -- Convert `Nat.factorial S.card * Nat.factorial (Z - S.card) ≥ Z! / C(Z, Z/2)`.
  have hchoose_pos : (0 : ℝ) < (Nat.choose Z (Z / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self Z 2))
  have hfact_pos : (0 : ℝ) < (Nat.factorial Z : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos Z)
  have hlow_sum :
      (A.card : ℝ) * (Nat.factorial Z : ℝ) ≤
        (M : ℝ) * (Nat.choose Z (Z / 2) : ℝ) * (Nat.factorial Z : ℝ) := by
    have hmul : ∀ S ∈ A,
        (Nat.factorial Z : ℝ) ≤
          (Nat.choose Z (Z / 2) : ℝ) *
            ((Nat.factorial S.card * Nat.factorial (Z - S.card) : ℕ) : ℝ) := by
      intro S _
      have hS_le : S.card ≤ Z := by simpa using Finset.card_le_univ S
      have hch_eq : Nat.choose Z S.card * (Nat.factorial S.card * Nat.factorial (Z - S.card)) =
          Nat.factorial Z := by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hS_le
      have hch_le : Nat.choose Z S.card ≤ Nat.choose Z (Z / 2) := Nat.choose_le_middle S.card Z
      have hnat : Nat.factorial Z ≤
          Nat.choose Z (Z / 2) * (Nat.factorial S.card * Nat.factorial (Z - S.card)) := by
        rw [← hch_eq]
        exact Nat.mul_le_mul_right _ hch_le
      exact_mod_cast hnat
    calc (A.card : ℝ) * (Nat.factorial Z : ℝ)
        = ∑ _S ∈ A, (Nat.factorial Z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ A, (Nat.choose Z (Z / 2) : ℝ) *
            ((Nat.factorial S.card * Nat.factorial (Z - S.card) : ℕ) : ℝ) :=
          Finset.sum_le_sum hmul
      _ = (Nat.choose Z (Z / 2) : ℝ) *
            ((∑ S ∈ A, Nat.factorial S.card * Nat.factorial (Z - S.card) : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ (Nat.choose Z (Z / 2) : ℝ) * ((M * Nat.factorial Z : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdouble) hchoose_pos.le
      _ = (M : ℝ) * (Nat.choose Z (Z / 2) : ℝ) * (Nat.factorial Z : ℝ) := by
          push_cast; ring
  nlinarith

/-- Elementary central binomial bound: `((C(Z, ⌊Z / 2⌋) : ℝ) / 2 ^ Z) ^ 2 ≤ 1 / (Z + 1)` for
every `Z : ℕ`. -/
lemma centralBinom_div_pow_sq_le (Z : ℕ) :
    ((Nat.choose Z (Z / 2) : ℝ) / (2 : ℝ) ^ Z) ^ 2 ≤ 1 / ((Z : ℝ) + 1) := by
  have heven : ∀ m : ℕ,
      ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / ((2 * m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hrel : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * m) m : ℝ) * (2 * (2 * m + 1 : ℝ)) := by
        have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
            Nat.choose (2 * m + 1) m * (2 * m + 2) := by
          have := Nat.add_one_mul_choose_eq (2 * m + 1) m
          linarith
        have h2 : Nat.choose (2 * m + 1) m * (m + 1) =
            Nat.choose (2 * m) m * (2 * m + 1) := by
          have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
            rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
            congr 1; omega
          rw [hsym]
          have := Nat.add_one_mul_choose_eq (2 * m) m
          linarith
        have h3 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
            Nat.choose (2 * m) m * (2 * (2 * m + 1)) := by
          have h1' : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
              2 * (Nat.choose (2 * m + 1) m * (m + 1)) := by linarith
          rw [h1', h2]; ring
        have hcast : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            (Nat.choose (2 * m) m : ℝ) * (2 * (2 * m + 1 : ℝ)) := by
          have : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [this]
          exact_mod_cast h3
        exact hcast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
        have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
        rw [hpow]
        have hdiv : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
            (Nat.choose (2 * m) m : ℝ) * (2 * (2 * (m : ℝ) + 1)) / ((m : ℝ) + 1) := by
          rw [eq_div_iff hm1.ne']; push_cast at hrel; linarith
        rw [hdiv]
        have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
        have h2p : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
        field_simp [h2m2, h2p, hm1.ne']; ring
      rw [hstep, mul_pow]
      have halg : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / ((2 * (m : ℝ)) + 1)) ≤
          1 / ((2 * ((m + 1 : ℕ) : ℝ)) + 1) := by
        have hp1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        have hp2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
        have hp3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hp3]
        push_cast; nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) halg
  rcases Nat.even_or_odd' Z with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using heven m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hrel : (Nat.choose (2 * m + 1) m : ℝ) * ((m : ℝ) + 1) =
        (Nat.choose (2 * m) m : ℝ) * (2 * (m : ℝ) + 1) := by
      have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
        rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
        congr 1; omega
      have h2 : Nat.choose (2 * m + 1) m * (m + 1) = Nat.choose (2 * m) m * (2 * m + 1) := by
        rw [hsym]; have := Nat.add_one_mul_choose_eq (2 * m) m; linarith
      exact_mod_cast h2
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      rw [pow_succ']
      have hdiv' : (Nat.choose (2 * m + 1) m : ℝ) =
          (Nat.choose (2 * m) m : ℝ) * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) := by
        rw [eq_div_iff hm1.ne']; exact hrel
      rw [hdiv']
      have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have h2p : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      field_simp [h2m2, h2p, hm1.ne']
    rw [hstep, mul_pow]
    have halg : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / ((2 * (m : ℝ)) + 1)) ≤
        1 / (((2 * m + 1 : ℕ) : ℝ) + 1) := by
      have hp1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      have hp3 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hp3]
      push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (heven m) (sq_nonneg _)) halg

/-- Central binomial anticoncentration bound:
`(Nat.choose Z (Z / 2) : ℝ) / 2 ^ Z ≤ 1 / √(Z + 1)` for every `Z : ℕ`. -/
theorem centralBinom_div_pow_le (Z : ℕ) :
    (Nat.choose Z (Z / 2) : ℝ) / (2 : ℝ) ^ Z ≤ 1 / Real.sqrt ((Z : ℝ) + 1) := by
  have h1 := centralBinom_div_pow_sq_le Z
  have hnn : 0 ≤ (Nat.choose Z (Z / 2) : ℝ) / (2 : ℝ) ^ Z := by positivity
  have hsq : Real.sqrt (((Nat.choose Z (Z / 2) : ℝ) / (2 : ℝ) ^ Z) ^ 2) ≤
      Real.sqrt (1 / ((Z : ℝ) + 1)) := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq
  exact hsq

/-! ### Section 3b: Connecting orientation coins to the adaptive-direction bound -/

/-- The core separation hypothesis: in one common orientation, both coordinates of `c i - c j`
are at least `γ` for all `i ∈ G` and `j ∈ D`. -/
def IsSeparatedCore {K : ℕ} (c : Fin K → Plane) (G D : Finset (Fin K)) (γ : ℝ) : Prop :=
  (∀ i ∈ G, ∀ j ∈ D, γ ≤ (c i).1 - (c j).1 ∧ γ ≤ (c i).2 - (c j).2) ∨
  (∀ i ∈ G, ∀ j ∈ D, γ ≤ (c j).1 - (c i).1 ∧ γ ≤ (c j).2 - (c i).2)

lemma abs_proj2D_sub_ge_of_isSeparatedCore {K : ℕ} {c : Fin K → Plane} {G D : Finset (Fin K)}
    {γ : ℝ} (hsep : IsSeparatedCore c G D γ) {i j : Fin K}
    (hij : (i ∈ G ∧ j ∈ D) ∨ (i ∈ D ∧ j ∈ G)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    γ ≤ |proj2D θ (c i) - proj2D θ (c j)| := by
  have h1 : ∀ a b : Fin K, (γ ≤ (c a).1 - (c b).1 ∧ γ ≤ (c a).2 - (c b).2) →
      γ ≤ proj2D θ (c a) - proj2D θ (c b) := by
    intro a b ⟨h1, h2⟩
    have hrew : proj2D θ (c a) - proj2D θ (c b) =
        θ * ((c a).1 - (c b).1) + (1 - θ) * ((c a).2 - (c b).2) := by
      simp only [proj2D]; ring
    rw [hrew]
    have ht1 : 0 ≤ θ := hθ.1
    have ht2 : 0 ≤ 1 - θ := by linarith [hθ.2]
    nlinarith
  rcases hsep with hpos | hneg
  · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact le_trans (h1 i j (hpos i hi j hj)) (le_abs_self _)
    · have h := h1 j i (hpos j hj i hi)
      rw [abs_sub_comm]
      exact le_trans h (le_abs_self _)
  · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have h := h1 j i (hneg i hi j hj)
      rw [abs_sub_comm]
      exact le_trans h (le_abs_self _)
    · exact le_trans (h1 i j (hneg j hj i hi)) (le_abs_self _)

/-- Fixed-direction anticoncentration for a single tested cycle `C` under its independent fair
orientation coins `ε_C : {u // u ∈ C} → Bool`. -/
theorem single_cycle_coin_band_le {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (c w : Fin K → Plane) (G D : Finset (Fin K)) {γ B₀ : ℝ} (hγ : 0 < γ)
    (hsep : IsSeparatedCore c G D γ) (πc πw : Equiv.Perm (Fin K))
    (C : Finset (Fin K)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∑ ε : {u : Fin K // u ∈ C} → Bool,
      if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
          (c (if ε u then πc (P.partner u.val) else πc u.val) +
            w (πw u.val) - empiricalMean c w))| ≤ B₀
      then ((2 : ℝ) ^ C.card)⁻¹ else 0) ≤
    ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) /
      Real.sqrt ((goodPairCount G D πc P C : ℝ) + 1) := by
  classical
  let Cgood : Finset (Fin K) := C.filter fun u => isGoodPair G D πc P u
  let Cbad : Finset (Fin K) := C.filter fun u => ¬ isGoodPair G D πc P u
  have hZ : Cgood.card = goodPairCount G D πc P C :=
    congrArg Finset.card (Finset.ext fun _ => by simp [Cgood])
  have hdisj : Disjoint Cgood Cbad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Cgood ∪ Cbad = C := Finset.filter_union_filter_not_eq _ C
  have hcard_add : Cgood.card + Cbad.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Factor coins on `C` into `(coins on Cgood) × (coins on Cbad)`.
  let eSplit : ({u : Fin K // u ∈ C} → Bool) ≃
      ({u : Fin K // u ∈ Cgood} → Bool) × ({u : Fin K // u ∈ Cbad} → Bool) :=
    { toFun := fun ε =>
        (fun u => ε ⟨u.val, (Finset.mem_filter.mp u.property).1⟩,
         fun u => ε ⟨u.val, (Finset.mem_filter.mp u.property).1⟩)
      invFun := fun p u =>
        if hg : isGoodPair G D πc P u.val then
          p.1 ⟨u.val, Finset.mem_filter.mpr ⟨u.property, hg⟩⟩
        else
          p.2 ⟨u.val, Finset.mem_filter.mpr ⟨u.property, hg⟩⟩
      left_inv := fun ε => by
        funext u
        by_cases hg : isGoodPair G D πc P u.val <;> simp [hg]
      right_inv := fun p => by
        ext u
        · simp [(Finset.mem_filter.mp u.property).2]
        · simp [(Finset.mem_filter.mp u.property).2] }
  -- Bound the inner sum over `εg` for every fixed `εb`.
  have hinner : ∀ εb : {u : Fin K // u ∈ Cbad} → Bool,
      (∑ εg : {u : Fin K // u ∈ Cgood} → Bool,
        if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
            (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
              w (πw u.val) - empiricalMean c w))| ≤ B₀
        then ((2 : ℝ) ^ Cgood.card)⁻¹ else 0) ≤
      ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((Cgood.card : ℝ) + 1) := by
    intro εb
    -- Identify `{u // u ∈ Cgood}` with `Fin Cgood.card`.
    let eFin : Fin Cgood.card ≃ {u : Fin K // u ∈ Cgood} := (Cgood.orderIsoOfFin rfl).toEquiv
    -- Orient each good coin so `true` picks the larger of the two projected values.
    let a : Fin Cgood.card → ℝ := fun j => proj2D θ (c (πc (eFin j).val))
    let b : Fin Cgood.card → ℝ := fun j => proj2D θ (c (πc (P.partner (eFin j).val)))
    let Δ : Fin Cgood.card → ℝ := fun j => |b j - a j|
    have hΔ : ∀ j : Fin Cgood.card, γ ≤ Δ j := fun j => by
      have hg : isGoodPair G D πc P (eFin j).val := (Finset.mem_filter.mp (eFin j).property).2
      dsimp only [Δ, a, b]
      rw [abs_sub_comm]
      exact abs_proj2D_sub_ge_of_isSeparatedCore hsep hg hθ
    -- Bijection between `εg : {u // u ∈ Cgood} → Bool` and `S : Finset (Fin Cgood.card)` such that
    -- `proj2D θ (∑ good) = ∑ j, min (a j) (b j) + ∑ j ∈ S, Δ j`.
    let orient (j : Fin Cgood.card) (bit : Bool) : Bool :=
      if a j ≤ b j then bit else !bit
    have horient_inv : ∀ j, Function.Involutive (orient j) := fun j bit => by
      dsimp only [orient]; split_ifs <;> cases bit <;> rfl
    let eSub : ({u : Fin K // u ∈ Cgood} → Bool) ≃ Finset (Fin Cgood.card) :=
      { toFun := fun εg => Finset.univ.filter fun j => orient j (εg (eFin j)) = true
        invFun := fun S u => orient (eFin.symm u) (decide (eFin.symm u ∈ S))
        left_inv := fun εg => by
          funext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply]
          have := horient_inv (eFin.symm u) (εg u)
          cases h : orient (eFin.symm u) (εg u)
          · simpa [h] using this
          · simpa [h] using this
        right_inv := fun S => by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          rw [horient_inv j]
          simp }
    -- Decompose the projected cycle sum into `const + ∑ j ∈ eSub εg, Δ j`.
    let constBad : ℝ :=
      (∑ u : {u : Fin K // u ∈ C}, proj2D θ (w (πw u.val) - empiricalMean c w)) +
      (∑ u : {u : Fin K // u ∈ Cbad},
        proj2D θ (c (if εb u then πc (P.partner u.val) else πc u.val))) +
      (∑ j : Fin Cgood.card, min (a j) (b j))
    have hval_eq : ∀ εg : {u : Fin K // u ∈ Cgood} → Bool,
        proj2D θ (∑ u : {u : Fin K // u ∈ C},
          (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
            w (πw u.val) - empiricalMean c w)) =
        constBad + ∑ j ∈ eSub εg, Δ j := by
      intro εg
      rw [proj2D_sum]
      have hsplit_add :
          (∑ u : {u : Fin K // u ∈ C},
            proj2D θ (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
              w (πw u.val) - empiricalMean c w)) =
          (∑ u : {u : Fin K // u ∈ C},
            proj2D θ (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val))) +
          (∑ u : {u : Fin K // u ∈ C}, proj2D θ (w (πw u.val) - empiricalMean c w)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← proj2D_add]; congr 1; abel
      rw [hsplit_add]
      -- Split the `c` sum across `Cgood` and `Cbad`.
      have hC_split :
          (∑ u : {u : Fin K // u ∈ C},
            proj2D θ (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val))) =
          (∑ u : {u : Fin K // u ∈ Cgood},
            proj2D θ (c (if εg u then πc (P.partner u.val) else πc u.val))) +
          (∑ u : {u : Fin K // u ∈ Cbad},
            proj2D θ (c (if εb u then πc (P.partner u.val) else πc u.val))) := by
        have h1 : ∀ (S : Finset (Fin K)) (f : Fin K → ℝ),
            (∑ u : {u : Fin K // u ∈ S}, f u.val) = ∑ u ∈ S, f u := fun S f =>
          Finset.sum_coe_sort S f
        let g : Fin K → ℝ := fun u =>
          if hu : u ∈ C then
            proj2D θ (c (if eSplit.symm (εg, εb) ⟨u, hu⟩ then πc (P.partner u) else πc u))
          else 0
        have hL : (∑ u : {u : Fin K // u ∈ C},
            proj2D θ (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val))) =
            ∑ u ∈ C, g u := by
          rw [← h1 C g]
          refine Finset.sum_congr rfl fun u _ => by simp [g, u.property]
        rw [hL, ← hunion, Finset.sum_union hdisj, ← h1 Cgood g, ← h1 Cbad g]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          have huC : u.val ∈ C := (Finset.mem_filter.mp u.property).1
          have hug : isGoodPair G D πc P u.val := (Finset.mem_filter.mp u.property).2
          simp [g, huC, eSplit, hug]
        · refine Finset.sum_congr rfl fun u _ => ?_
          have huC : u.val ∈ C := (Finset.mem_filter.mp u.property).1
          have hub : ¬ isGoodPair G D πc P u.val := (Finset.mem_filter.mp u.property).2
          simp [g, huC, eSplit, hub]
      rw [hC_split]
      -- Rewrite the `Cgood` sum using `eFin` and `eSub`.
      have hgood_sum :
          (∑ u : {u : Fin K // u ∈ Cgood},
            proj2D θ (c (if εg u then πc (P.partner u.val) else πc u.val))) =
          (∑ j : Fin Cgood.card, min (a j) (b j)) + ∑ j ∈ eSub εg, Δ j := by
        rw [← Equiv.sum_comp eFin]
        have hterm : ∀ j : Fin Cgood.card,
            proj2D θ (c (if εg (eFin j) then πc (P.partner (eFin j).val) else πc (eFin j).val)) =
              min (a j) (b j) + if j ∈ eSub εg then Δ j else 0 := fun j => by
          have hmem_eSub : j ∈ eSub εg ↔ orient j (εg (eFin j)) = true := by
            simp [eSub]
          simp only [hmem_eSub]
          dsimp only [a, b, Δ, orient]
          by_cases hab : proj2D θ (c (πc (eFin j).val)) ≤
              proj2D θ (c (πc (P.partner (eFin j).val)))
          · simp only [hab, ↓reduceIte, min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
            cases εg (eFin j)
            · simp
            · simp
          · push Not at hab
            simp only [hab.not_ge, ↓reduceIte, min_eq_right hab.le,
              abs_of_neg (sub_neg.mpr hab)]
            cases εg (eFin j)
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; ring
            · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hgood_sum]
      dsimp only [constBad]
      ring
    simp_rw [hval_eq]
    rw [← Equiv.sum_comp eSub.symm]
    simp only [Equiv.apply_symm_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← div_eq_inv_mul]
    have hband := card_subset_band_le constBad B₀ γ hγ Δ hΔ
    have hbin := centralBinom_div_pow_le Cgood.card
    have hcard_eq' :
        (Finset.univ.filter fun S : Finset (Fin Cgood.card) =>
          |constBad + ∑ j ∈ S, Δ j| ≤ B₀).card =
        (@Finset.filter (Finset (Fin Cgood.card))
          (fun S => |constBad + ∑ j ∈ S, Δ j| ≤ B₀) (Classical.decPred _) Finset.univ).card :=
      congrArg Finset.card (Finset.ext fun _ => by simp)
    rw [hcard_eq']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Cgood.card := by positivity
    calc ((@Finset.filter (Finset (Fin Cgood.card))
            (fun S => |constBad + ∑ j ∈ S, Δ j| ≤ B₀) (Classical.decPred _) Finset.univ).card : ℝ) /
            (2 : ℝ) ^ Cgood.card
        ≤ (((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) *
            (Nat.choose Cgood.card (Cgood.card / 2) : ℝ)) / (2 : ℝ) ^ Cgood.card :=
          div_le_div_of_nonneg_right hband h2pos.le
      _ = ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) *
            ((Nat.choose Cgood.card (Cgood.card / 2) : ℝ) / (2 : ℝ) ^ Cgood.card) := by ring
      _ ≤ ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) *
            (1 / Real.sqrt ((Cgood.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg _)
      _ = ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((Cgood.card : ℝ) + 1) := by ring
  -- Average `hinner` over `εb : {u // u ∈ Cbad} → Bool`.
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
  have hpow : ((2 : ℝ) ^ C.card)⁻¹ = ((2 : ℝ) ^ Cbad.card)⁻¹ * ((2 : ℝ) ^ Cgood.card)⁻¹ := by
    rw [← hcard_add, pow_add, mul_inv, mul_comm]
  have hrew_ite : ∀ (εb : {u : Fin K // u ∈ Cbad} → Bool) (εg : {u : Fin K // u ∈ Cgood} → Bool),
      (if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
          (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
            w (πw u.val) - empiricalMean c w))| ≤ B₀
        then ((2 : ℝ) ^ C.card)⁻¹ else 0) =
      ((2 : ℝ) ^ Cbad.card)⁻¹ *
        (if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
          (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
            w (πw u.val) - empiricalMean c w))| ≤ B₀
          then ((2 : ℝ) ^ Cgood.card)⁻¹ else 0) := fun εb εg => by
    split_ifs <;> [exact hpow; simp]
  simp_rw [hrew_ite]
  have hpull : ∀ εb : {u : Fin K // u ∈ Cbad} → Bool,
      (∑ εg : {u : Fin K // u ∈ Cgood} → Bool, ((2 : ℝ) ^ Cbad.card)⁻¹ *
        (if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
            (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
              w (πw u.val) - empiricalMean c w))| ≤ B₀
          then ((2 : ℝ) ^ Cgood.card)⁻¹ else 0)) =
      ((2 : ℝ) ^ Cbad.card)⁻¹ * (∑ εg : {u : Fin K // u ∈ Cgood} → Bool,
        if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
            (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
              w (πw u.val) - empiricalMean c w))| ≤ B₀
          then ((2 : ℝ) ^ Cgood.card)⁻¹ else 0) := fun _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hpull]
  have hcard_bad : Fintype.card ({u : Fin K // u ∈ Cbad} → Bool) = 2 ^ Cbad.card := by simp
  calc ∑ εb : {u : Fin K // u ∈ Cbad} → Bool,
          ((2 : ℝ) ^ Cbad.card)⁻¹ *
            (∑ εg : {u : Fin K // u ∈ Cgood} → Bool,
              if |proj2D θ (∑ u : {u : Fin K // u ∈ C},
                  (c (if eSplit.symm (εg, εb) u then πc (P.partner u.val) else πc u.val) +
                    w (πw u.val) - empiricalMean c w))| ≤ B₀
              then ((2 : ℝ) ^ Cgood.card)⁻¹ else 0)
      ≤ ∑ _εb : {u : Fin K // u ∈ Cbad} → Bool,
          ((2 : ℝ) ^ Cbad.card)⁻¹ *
            (((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((Cgood.card : ℝ) + 1)) :=
        Finset.sum_le_sum fun εb _ => mul_le_mul_of_nonneg_left (hinner εb) (by positivity)
    _ = ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) /
          Real.sqrt ((goodPairCount G D πc P C : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_bad, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hZ]

/-- **Connecting independence to distinct-slot swaps**:
for any family `C : Fin N → Finset (Fin K)` of pairwise disjoint tested cycles with union `tested`
and pairing `P : SlotPairing tested`, and any fixed `(πc, πw)` whose good-pair counts satisfy
`zMin ≤ goodPairCount G D πc P (C r)` for every `r : Fin N`, averaging over the independent
orientation coins `ε : {u // u ∈ tested} → Bool` gives probability at most `2 * q⁻¹ * (2 * q) ^ N`,
where `q = (1 + ⌊2 B₀ / γ⌋) / √(zMin + 1)` (assuming `0 < q ≤ 1`). -/
theorem tested_cycles_coin_persist_le {K N : ℕ} (C : Fin N → Finset (Fin K))
    (hdisj : Pairwise fun r₁ r₂ => Disjoint (C r₁) (C r₂))
    (P : SlotPairing (Finset.univ.biUnion C))
    (c w : Fin K → Plane) (G D : Finset (Fin K)) {γ B₀ : ℝ} (hγ : 0 < γ)
    (hsep : IsSeparatedCore c G D γ) (πc πw : Equiv.Perm (Fin K))
    (zMin : ℕ) (hgood : ∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r))
    (q : ℝ) (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (hq_ge : ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin : ℝ) + 1) ≤ q) :
    ((2 : ℝ) ^ (Finset.univ.biUnion C).card)⁻¹ *
      (∑ ε : {u : Fin K // u ∈ Finset.univ.biUnion C} → Bool,
        @ite ℝ (∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
            |proj2D θ (∑ i ∈ C r, centeredBlockVec c w (πc * slotSwapInv P ε) πw i)| ≤ B₀)
          (Classical.propDecidable _) (1 : ℝ) 0) ≤
    2 * q⁻¹ * (2 * q) ^ N := by
  let tested : Finset (Fin K) := Finset.univ.biUnion C
  -- Each `u ∈ tested` belongs to a unique `r : Fin N`.
  have huniq : ∀ u : {u : Fin K // u ∈ tested}, ∃! r : Fin N, u.val ∈ C r := fun u => by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp u.property
    refine ⟨r, hr, fun r' hr' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hr' hr
  -- Equivalence between global coins on `tested` and the product of per-cycle coins.
  let eProd : ({u : Fin K // u ∈ tested} → Bool) ≃
      (∀ r : Fin N, {u : Fin K // u ∈ C r} → Bool) :=
    { toFun := fun ε r u => ε ⟨u.val, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, u.property⟩⟩
      invFun := fun ω u =>
        let r := Classical.choose (huniq u)
        ω r ⟨u.val, (Classical.choose_spec (huniq u)).1⟩
      left_inv := fun ε => by
        funext u
        rfl
      right_inv := fun ω => by
        funext r u
        set u' : {u : Fin K // u ∈ tested} :=
          ⟨u.val, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, u.property⟩⟩
        have hr_eq : Classical.choose (huniq u') = r :=
          ((Classical.choose_spec (huniq u')).2 r u.property).symm
        have hdep : ∀ (r₁ r₂ : Fin N) (h : r₁ = r₂) (pf₁ : u.val ∈ C r₁) (pf₂ : u.val ∈ C r₂),
            ω r₁ ⟨u.val, pf₁⟩ = ω r₂ ⟨u.val, pf₂⟩ := by rintro r₁ _ rfl _ _; rfl
        exact hdep _ _ hr_eq (Classical.choose_spec (huniq u')).1 u.property }
  -- Product probability weights `p r _ = (2 ^ (C r).card)⁻¹`.
  let Ω : Fin N → Type := fun r => {u : Fin K // u ∈ C r} → Bool
  let p : ∀ r, Ω r → ℝ := fun r _ => ((2 : ℝ) ^ (C r).card)⁻¹
  let V : ∀ r, Ω r → Plane := fun r ε_r =>
    ∑ u : {u : Fin K // u ∈ C r},
      (c (if ε_r u then πc (P.partner u.val) else πc u.val) +
        w (πw u.val) - empiricalMean c w)
  have hcard_tested : tested.card = ∑ r : Fin N, (C r).card :=
    Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj hne
  have hprod_weight : ∀ ω : ∀ r, Ω r,
      (∏ r : Fin N, p r (ω r)) = ((2 : ℝ) ^ tested.card)⁻¹ := fun ω => by
    dsimp only [p]
    rw [hcard_tested, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hV_eq : ∀ (ω : ∀ r, Ω r) (r : Fin N),
      (∑ i ∈ C r, centeredBlockVec c w (πc * slotSwapInv P (eProd.symm ω)) πw i) =
        V r (ω r) := fun ω r => by
    dsimp only [V, centeredBlockVec]
    rw [← Finset.sum_coe_sort (C r)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu_t : u.val ∈ tested := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, u.property⟩
    rw [Equiv.Perm.mul_apply, slotSwapInv_apply_mem P (eProd.symm ω) hu_t]
    have hbit : eProd.symm ω ⟨u.val, hu_t⟩ = ω r u := by
      have := congrFun (congrFun (eProd.apply_symm_apply ω) r) u
      exact this
    rw [hbit]
    cases ω r u <;> rfl
  -- Verify hypotheses of `adaptive_direction_bound_envelope`.
  have hp_nonneg : ∀ r x, 0 ≤ p r x := fun r _ => by dsimp only [p]; positivity
  have hp_sum : ∀ r, ∑ x : Ω r, p r x = 1 := fun r => by
    dsimp only [p, Ω]
    have hcard : Fintype.card ({u : Fin K // u ∈ C r} → Bool) = 2 ^ (C r).card := by simp
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity)]
  have hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      (∑ x : Ω r, if |proj2D θ (V r x)| ≤ B₀ then p r x else 0) ≤ q := fun θ hθ r => by
    have hsub : C r ⊆ tested := Finset.subset_biUnion_of_mem C (Finset.mem_univ r)
    have h1 := single_cycle_coin_band_le (B₀ := B₀) P c w G D hγ hsep πc πw (C r) hθ
    have hsqrt : Real.sqrt ((zMin : ℝ) + 1) ≤ Real.sqrt ((goodPairCount G D πc P (C r) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right (hgood r) 1)
    have h2 : ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) /
          Real.sqrt ((goodPairCount G D πc P (C r) : ℝ) + 1) ≤
        ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsqrt
    exact le_trans h1 (le_trans h2 hq_ge)
  have hbound := adaptive_direction_bound_envelope p hp_nonneg hp_sum V B₀ q hq_pos hq_le hfixed
  -- Match LHS with `hbound`.
  rw [Finset.mul_sum, ← Equiv.sum_comp eProd.symm]
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ω _ => ?_
  rw [hprod_weight ω]
  have hiff : (∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      |proj2D θ (∑ i ∈ C r, centeredBlockVec c w (πc * slotSwapInv P (eProd.symm ω)) πw i)| ≤ B₀) ↔
      (∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀) := by
    simp_rw [hV_eq ω]
  by_cases h2 : ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
  · have h1 := hiff.mpr h2
    simp only [h1, h2, ↓reduceIte, mul_one]; rfl
  · have h1 : ¬∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
        |proj2D θ (∑ i ∈ C r,
          centeredBlockVec c w (πc * slotSwapInv P (eProd.symm ω)) πw i)| ≤ B₀ :=
      fun h => h2 (hiff.mp h)
    simp only [h1, h2, ↓reduceIte, mul_zero]

/-- Averaging `tested_cycles_coin_persist_le` over uniform `πc` using invariance of
`goodPairCount` under `slotSwapInv`: the probability over `πc` that all tested cycles have at
least `zMin` good pairs AND some `θ ∈ [0, 1]` puts all tested cycle sums in `[-B₀, B₀]` is at
most `2 * q⁻¹ * (2 * q) ^ N`. -/
theorem tested_cycles_good_persist_le {K N : ℕ} (C : Fin N → Finset (Fin K))
    (hdisj : Pairwise fun r₁ r₂ => Disjoint (C r₁) (C r₂))
    (P : SlotPairing (Finset.univ.biUnion C))
    (c w : Fin K → Plane) (G D : Finset (Fin K)) {γ B₀ : ℝ} (hγ : 0 < γ)
    (hsep : IsSeparatedCore c G D γ) (πw : Equiv.Perm (Fin K))
    (zMin : ℕ) (q : ℝ) (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (hq_ge : ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin : ℝ) + 1) ≤ q) :
    ((@Finset.filter (Equiv.Perm (Fin K))
        (fun πc => (∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)) ∧
          ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
            |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
        (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    2 * q⁻¹ * (2 * q) ^ N := by
  let tested := Finset.univ.biUnion C
  let ind : Equiv.Perm (Fin K) → ℝ := fun πc =>
    @ite ℝ ((∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)) ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
      (Classical.propDecidable _) 1 0
  have hcard_sum :
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => (∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)) ∧
            ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
              |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ πc : Equiv.Perm (Fin K), ind πc := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun πc _ => ?_
    dsimp only [ind]; split_ifs <;> simp
  rw [hcard_sum, sum_perm_eq_avg_slotSwapInv P ind]
  have hinner : ∀ πc : Equiv.Perm (Fin K),
      ((2 : ℝ) ^ tested.card)⁻¹ *
        ∑ ε : {u : Fin K // u ∈ tested} → Bool, ind (πc * slotSwapInv P ε) ≤
      2 * q⁻¹ * (2 * q) ^ N := by
    intro πc
    by_cases hgood : ∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)
    · have hcoin := tested_cycles_coin_persist_le C hdisj P c w G D hγ hsep πc πw zMin hgood
        q hq_pos hq_le hq_ge
      refine le_trans (le_of_eq ?_) hcoin
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hgood_ε : ∀ r : Fin N, zMin ≤ goodPairCount G D (πc * slotSwapInv P ε) P (C r) :=
        fun r => by
          rw [goodPairCount_mul_slotSwapInv G D πc P ε
            (Finset.subset_biUnion_of_mem C (Finset.mem_univ r))]
          exact hgood r
      dsimp only [ind]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨hgood_ε, h3⟩ h1
      · rfl
    · have hzero : ∀ ε : {u : Fin K // u ∈ tested} → Bool, ind (πc * slotSwapInv P ε) = 0 := by
        intro ε
        have hng : ¬∀ r : Fin N, zMin ≤ goodPairCount G D (πc * slotSwapInv P ε) P (C r) := by
          intro h; apply hgood; intro r
          have := h r
          rwa [goodPairCount_mul_slotSwapInv G D πc P ε
            (Finset.subset_biUnion_of_mem C (Finset.mem_univ r))] at this
        dsimp only [ind]
        have hnboth : ¬((∀ r : Fin N, zMin ≤ goodPairCount G D (πc * slotSwapInv P ε) P (C r)) ∧
            ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
              |proj2D θ (∑ i ∈ C r, centeredBlockVec c w (πc * slotSwapInv P ε) πw i)| ≤ B₀) :=
          fun h => hng h.1
        simp only [hnboth, ↓reduceIte]
      simp_rw [hzero]
      simp only [Finset.sum_const_zero, mul_zero]
      positivity
  have hM_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  rw [Finset.mul_sum, div_le_iff₀ hM_pos]
  calc ∑ πc : Equiv.Perm (Fin K),
          ((2 : ℝ) ^ tested.card)⁻¹ *
            ∑ ε : {u : Fin K // u ∈ tested} → Bool, ind (πc * slotSwapInv P ε)
      ≤ ∑ _πc : Equiv.Perm (Fin K), (2 * q⁻¹ * (2 * q) ^ N) :=
        Finset.sum_le_sum fun πc _ => hinner πc
    _ = 2 * q⁻¹ * (2 * q) ^ N * (Fintype.card (Equiv.Perm (Fin K)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-! ### Section 4: Good-pair lower tail via size-bias swap coupling -/

/-- Two-swap operation forcing slot `u` to receive label `x` and `P.partner u` to receive `y`. -/
def forceGoodPair {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (u x y : Fin K) (πc : Equiv.Perm (Fin K)) : Equiv.Perm (Fin K) :=
  let π₁ := Equiv.swap (πc u) x * πc
  Equiv.swap (π₁ (P.partner u)) y * π₁

lemma forceGoodPair_apply_u {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    {u : Fin K} (hu : u ∈ tested) {x y : Fin K} (hxy : x ≠ y) (πc : Equiv.Perm (Fin K)) :
    forceGoodPair P u x y πc u = x := by
  unfold forceGoodPair
  have hup : u ≠ P.partner u := fun h => P.partner_mem_untested u hu (h ▸ hu)
  have h1u : (Equiv.swap (πc u) x * πc) u = x := by simp
  have h1p : (Equiv.swap (πc u) x * πc) (P.partner u) ≠ x := fun h =>
    hup ((Equiv.swap (πc u) x * πc).injective (h1u.trans h.symm))
  simp only [Equiv.Perm.mul_apply, h1u]
  exact Equiv.swap_apply_of_ne_of_ne h1p.symm hxy

lemma forceGoodPair_apply_partner {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (u x y : Fin K) (πc : Equiv.Perm (Fin K)) :
    forceGoodPair P u x y πc (P.partner u) = y := by
  unfold forceGoodPair
  simp

/-- Bounded-change property of `forceGoodPair`: forcing pair `u` changes at most `3` pairs in
`C ⊆ tested` (pair `u`, the pair containing `πc⁻¹ x`, and the pair containing `πc⁻¹ y`), so
`goodPairCount G D (forceGoodPair P u x y πc) P C ≤ goodPairCount G D πc P C + 3`. -/
lemma goodPairCount_forceGoodPair_le {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    (G D : Finset (Fin K)) {C : Finset (Fin K)} (hC : C ⊆ tested)
    {u : Fin K} (hu : u ∈ C) (x y : Fin K) (πc : Equiv.Perm (Fin K)) :
    goodPairCount G D (forceGoodPair P u x y πc) P C ≤ goodPairCount G D πc P C + 3 := by
  classical
  let S_new := C.filter fun v => isGoodPair G D (forceGoodPair P u x y πc) P v
  let S_old := C.filter fun v => isGoodPair G D πc P v
  have hnew : goodPairCount G D (forceGoodPair P u x y πc) P C = S_new.card :=
    congrArg Finset.card (Finset.ext fun _ => by simp [S_new])
  have hold : goodPairCount G D πc P C = S_old.card :=
    congrArg Finset.card (Finset.ext fun _ => by simp [S_old])
  rw [hnew, hold]
  -- Every `v ∈ S_new \ S_old` must be `u`, or have `x ∈ {πc v, πc (P.partner v)}`,
  -- or have `y ∈ {πc v, πc (P.partner v)}`.
  let Ex := C.filter fun v => πc v = x ∨ πc (P.partner v) = x
  let Ey := C.filter fun v => πc v = y ∨ πc (P.partner v) = y
  have hEx_card : Ex.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_filter.mp hv₁ with ⟨hv₁C, h1 | h1⟩ <;>
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂C, h2 | h2⟩
    · exact πc.injective (h1.trans h2.symm)
    · exfalso
      have heq : v₁ = P.partner v₂ := πc.injective (h1.trans h2.symm)
      exact P.partner_mem_untested v₂ (hC hv₂C) (heq ▸ hC hv₁C)
    · exfalso
      have heq : P.partner v₁ = v₂ := πc.injective (h1.trans h2.symm)
      exact P.partner_mem_untested v₁ (hC hv₁C) (heq.symm ▸ hC hv₂C)
    · exact P.partner_injOn (hC hv₁C) (hC hv₂C) (πc.injective (h1.trans h2.symm))
  have hEy_card : Ey.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_filter.mp hv₁ with ⟨hv₁C, h1 | h1⟩ <;>
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂C, h2 | h2⟩
    · exact πc.injective (h1.trans h2.symm)
    · exfalso
      have heq : v₁ = P.partner v₂ := πc.injective (h1.trans h2.symm)
      exact P.partner_mem_untested v₂ (hC hv₂C) (heq ▸ hC hv₁C)
    · exfalso
      have heq : P.partner v₁ = v₂ := πc.injective (h1.trans h2.symm)
      exact P.partner_mem_untested v₁ (hC hv₁C) (heq.symm ▸ hC hv₂C)
    · exact P.partner_injOn (hC hv₁C) (hC hv₂C) (πc.injective (h1.trans h2.symm))
  have hsub : S_new ⊆ S_old ∪ ({u} ∪ Ex ∪ Ey) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvC, hgood_new⟩
    by_cases hvu : v = u
    · subst hvu; simp
    by_cases hvx : πc v = x ∨ πc (P.partner v) = x
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hvC, hvx⟩)))
    by_cases hvy : πc v = y ∨ πc (P.partner v) = y
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvC, hvy⟩))
    push Not at hvx hvy
    -- Show `forceGoodPair P u x y πc` agrees with `πc` at both `v` and `P.partner v`.
    have hfix : ∀ s : Fin K, s ≠ u → s ≠ P.partner u → πc s ≠ x → πc s ≠ y →
        forceGoodPair P u x y πc s = πc s := by
      intro s hsu hsp hsx hsy
      unfold forceGoodPair
      have h1 : (Equiv.swap (πc u) x * πc) s = πc s := by
        simp only [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (πc.injective.ne hsu) hsx
      have h2 : (Equiv.swap (πc u) x * πc) (P.partner u) ≠ πc s := by
        rw [← h1]
        exact (Equiv.swap (πc u) x * πc).injective.ne hsp.symm
      simp only [Equiv.Perm.mul_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne h2.symm hsy
    have hv_p : v ≠ P.partner u := fun h => P.partner_mem_untested u (hC hu) (h ▸ hC hvC)
    have hvp_u : P.partner v ≠ u := fun h => P.partner_mem_untested v (hC hvC) (h.symm ▸ hC hu)
    have hvp_p : P.partner v ≠ P.partner u := fun h =>
      hvu (P.partner_injOn (hC hvC) (hC hu) h)
    have heqv := hfix v hvu hv_p hvx.1 hvy.1
    have heqvp := hfix (P.partner v) hvp_u hvp_p hvx.2 hvy.2
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvC, ?_⟩)
    unfold isGoodPair at hgood_new ⊢
    rwa [heqv, heqvp] at hgood_new
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S_old ({u} ∪ Ex ∪ Ey)
  have h3 := Finset.card_union_le ({u} ∪ Ex) Ey
  have h4 := Finset.card_union_le ({u} : Finset (Fin K)) Ex
  simp only [Finset.card_singleton] at h4
  omega

/-- Exact size-bias identity for `forceGoodPair`: summing `f (forceGoodPair P u x y πc)` over
all `πc`, `u ∈ C`, and ordered good pairs `(x, y)` equals `K * (K - 1)` times
`∑ σ, goodPairCount G D σ P C * f σ`. -/
lemma sum_forceGoodPair_eq {K : ℕ} {tested : Finset (Fin K)} (P : SlotPairing tested)
    {G D : Finset (Fin K)} (hGD : Disjoint G D) {C : Finset (Fin K)} (hC : C ⊆ tested)
    (f : Equiv.Perm (Fin K) → ℝ) :
    (∑ u ∈ C, ∑ p ∈ (G ×ˢ D) ∪ (D ×ˢ G), ∑ πc : Equiv.Perm (Fin K),
        f (forceGoodPair P u p.1 p.2 πc)) =
      ((K * (K - 1) : ℕ) : ℝ) *
        ∑ σ : Equiv.Perm (Fin K), (goodPairCount G D σ P C : ℝ) * f σ := by
  classical
  let GoodLab : Finset (Fin K × Fin K) := (G ×ˢ D) ∪ (D ×ˢ G)
  have hne_good : ∀ p ∈ GoodLab, p.1 ≠ p.2 := by
    intro p hp heq
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      exact Finset.disjoint_left.mp hGD h1 (heq ▸ h2)
    · rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      exact Finset.disjoint_left.mp hGD h2 (heq ▸ h1)
  -- For fixed `u ∈ C` and `(x, y) ∈ GoodLab`, count preimages of `σ`.
  let DistPairs : Finset (Fin K × Fin K) := Finset.univ.filter fun q : Fin K × Fin K => q.1 ≠ q.2
  have hDist_card : DistPairs.card = K * (K - 1) := by
    have h1 : DistPairs.card + (Finset.univ.filter fun q : Fin K × Fin K => q.1 = q.2).card =
        K * K := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K × Fin K)))
        (p := fun q => q.1 = q.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      have hne : (Finset.univ.filter fun q : Fin K × Fin K => ¬ q.1 = q.2) = DistPairs := rfl
      rw [hne] at this
      omega
    have hdiag : (Finset.univ.filter fun q : Fin K × Fin K => q.1 = q.2).card = K := by
      have hbij : (Finset.univ.filter fun q : Fin K × Fin K => q.1 = q.2).card =
          (Finset.univ : Finset (Fin K)).card :=
        Finset.card_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _)
          (fun q₁ h₁ q₂ h₂ heq => Prod.ext heq
            ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2)))
          (fun a _ => ⟨(a, a), by simp, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    cases K with
    | zero => simp [DistPairs]
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [Nat.mul_succ]; omega
      rw [Nat.add_sub_cancel]
      omega
  have hfiber : ∀ u ∈ C, ∀ p ∈ GoodLab,
      (∑ πc : Equiv.Perm (Fin K), f (forceGoodPair P u p.1 p.2 πc)) =
        ((K * (K - 1) : ℕ) : ℝ) *
          ∑ σ : Equiv.Perm (Fin K),
            if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0 := by
    intro u hu p hp
    have hxy : p.1 ≠ p.2 := hne_good p hp
    have hu_t : u ∈ tested := hC hu
    have hup : u ≠ P.partner u := fun h => P.partner_mem_untested u hu_t (h ▸ hu_t)
    -- Bijection with `{(σ, (a, b)) | σ u = p.1 ∧ σ (P.partner u) = p.2 ∧ a ≠ b}`.
    let Target : Finset (Equiv.Perm (Fin K) × (Fin K × Fin K)) :=
      (Finset.univ.filter fun σ : Equiv.Perm (Fin K) => σ u = p.1 ∧ σ (P.partner u) = p.2) ×ˢ
        DistPairs
    have hsum_target :
        (∑ πc : Equiv.Perm (Fin K), f (forceGoodPair P u p.1 p.2 πc)) =
          ∑ z ∈ Target, f z.1 := by
      refine Finset.sum_bij
        (fun πc _ => (forceGoodPair P u p.1 p.2 πc, (πc u, πc (P.partner u)))) ?_ ?_ ?_ ?_
      · intro πc _
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          forceGoodPair_apply_u P hu_t hxy πc, forceGoodPair_apply_partner P u p.1 p.2 πc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, πc.injective.ne hup⟩⟩
      · intro π₁ _ π₂ _ heq
        have hσ := congrArg Prod.fst heq
        have ha : π₁ u = π₂ u := congrArg (fun z => z.2.1) heq
        have hb : π₁ (P.partner u) = π₂ (P.partner u) := congrArg (fun z => z.2.2) heq
        dsimp only [forceGoodPair] at hσ
        have hb' : (Equiv.swap (π₁ u) p.1 * π₁) (P.partner u) =
            (Equiv.swap (π₂ u) p.1 * π₂) (P.partner u) := by
          simp only [Equiv.Perm.mul_apply, ha, hb]
        rw [hb', ha] at hσ
        exact mul_left_cancel (mul_left_cancel hσ)
      · intro z hz
        rcases Finset.mem_product.mp hz with ⟨hσ_mem, hab_mem⟩
        rcases Finset.mem_filter.mp hσ_mem with ⟨_, hσu, hσp⟩
        have hab : z.2.1 ≠ z.2.2 := (Finset.mem_filter.mp hab_mem).2
        let a := z.2.1
        let b := z.2.2
        let b' := Equiv.swap a p.1 b
        let π₁ := Equiv.swap b' p.2 * z.1
        let πc := Equiv.swap a p.1 * π₁
        have hb'_ne_x : b' ≠ p.1 := by
          intro h
          have : Equiv.swap a p.1 b = Equiv.swap a p.1 a := by simpa [b'] using h
          exact hab ((Equiv.swap a p.1).injective this).symm
        have hπ₁_u : π₁ u = p.1 := by
          simp only [π₁, Equiv.Perm.mul_apply, hσu]
          exact Equiv.swap_apply_of_ne_of_ne hb'_ne_x.symm hxy
        have hπ₁_p : π₁ (P.partner u) = b' := by
          simp only [π₁, Equiv.Perm.mul_apply, hσp, Equiv.swap_apply_right]
        have hπc_u : πc u = a := by
          simp only [πc, Equiv.Perm.mul_apply, hπ₁_u, Equiv.swap_apply_right]
        have hπc_p : πc (P.partner u) = b := by
          simp only [πc, Equiv.Perm.mul_apply, hπ₁_p, b', Equiv.swap_apply_self]
        refine ⟨πc, Finset.mem_univ _, Prod.ext ?_ (Prod.ext hπc_u hπc_p)⟩
        dsimp only [forceGoodPair]
        have hstep1 : Equiv.swap (πc u) p.1 * πc = π₁ := by
          rw [hπc_u]; simp [πc, ← mul_assoc]
        rw [hstep1, hπ₁_p]
        simp [π₁, ← mul_assoc]
      · intro _ _; rfl
    rw [hsum_target, Finset.sum_product, Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, hDist_card, Finset.mul_sum, mul_ite, mul_zero]
  -- Assemble the full sum over `u ∈ C`, `p ∈ GoodLab`, and `σ`.
  calc (∑ u ∈ C, ∑ p ∈ GoodLab, ∑ πc : Equiv.Perm (Fin K), f (forceGoodPair P u p.1 p.2 πc))
      = ∑ u ∈ C, ∑ p ∈ GoodLab,
          ((K * (K - 1) : ℕ) : ℝ) *
            ∑ σ : Equiv.Perm (Fin K), if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0 :=
        Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun p hp => hfiber u hu p hp
    _ = ((K * (K - 1) : ℕ) : ℝ) *
          ∑ σ : Equiv.Perm (Fin K), ∑ u ∈ C, ∑ p ∈ GoodLab,
            if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        have h1 : ∀ u ∈ C,
            (∑ p ∈ GoodLab, ∑ σ : Equiv.Perm (Fin K),
              if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0) =
            ∑ σ : Equiv.Perm (Fin K), ∑ p ∈ GoodLab,
              if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0 := fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    _ = ((K * (K - 1) : ℕ) : ℝ) *
          ∑ σ : Equiv.Perm (Fin K), (goodPairCount G D σ P C : ℝ) * f σ := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hinner_u : ∀ u ∈ C,
            (∑ p ∈ GoodLab, if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0) =
              if isGoodPair G D σ P u then f σ else 0 := fun u _ => by
          have hmem_iff : (σ u, σ (P.partner u)) ∈ GoodLab ↔ isGoodPair G D σ P u := by
            simp [GoodLab, isGoodPair]
          have hrew : ∀ p ∈ GoodLab,
              (if σ u = p.1 ∧ σ (P.partner u) = p.2 then f σ else 0) =
                if p = (σ u, σ (P.partner u)) then f σ else 0 := fun p _ => by
            by_cases h : p = (σ u, σ (P.partner u))
            · subst h; simp
            · have hn : ¬(σ u = p.1 ∧ σ (P.partner u) = p.2) := fun ⟨h1, h2⟩ =>
                h (Prod.ext h1.symm h2.symm)
              simp [h, hn]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
          by_cases h2 : isGoodPair G D σ P u
          · have h1 := hmem_iff.mpr h2
            simp only [h1, h2, ↓reduceIte]
          · have h1 : (σ u, σ (P.partner u)) ∉ GoodLab := fun h => h2 (hmem_iff.mp h)
            simp only [h1, h2, ↓reduceIte]
        rw [Finset.sum_congr rfl hinner_u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2

/-- **Good-pair MGF bound via size-bias swap coupling**:
for `2 ≤ K`, `C ⊆ tested`, disjoint `G, D`, and `μ = 2 |C| |G| |D| / (K (K - 1))`, for every
`t ≥ 0` we have `𝔼[exp(-t * Z)] ≤ exp(-μ * (1 - exp(-3 t)) / 3)`. -/
theorem goodPair_mgf_le {K : ℕ} (hK : 2 ≤ K) {tested : Finset (Fin K)} (P : SlotPairing tested)
    {G D : Finset (Fin K)} (hGD : Disjoint G D) {C : Finset (Fin K)} (hC : C ⊆ tested)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ πc : Equiv.Perm (Fin K), Real.exp (-t * (goodPairCount G D πc P C : ℝ))) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    Real.exp (-((2 * C.card * G.card * D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)) *
      (1 - Real.exp (-3 * t)) / 3) := by
  let μ : ℝ := (2 * C.card * G.card * D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hK1_pos : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) := by
    have : 0 < K * (K - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  let F : ℝ → ℝ := fun s =>
    (∑ πc : Equiv.Perm (Fin K), Real.exp (-s * (goodPairCount G D πc P C : ℝ))) / N
  have hF_pos : ∀ s : ℝ, 0 < F s := fun s => by
    refine div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_) hN_pos
    exact ⟨1, Finset.mem_univ _⟩
  have hF_zero : F 0 = 1 := by
    simp only [F, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, N, div_self hN_pos.ne']
  have hF_deriv : ∀ s : ℝ, HasDerivAt F
      (-(∑ πc : Equiv.Perm (Fin K),
          (goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) / N) s := fun s => by
    have hsum : HasDerivAt
        (fun s => ∑ πc : Equiv.Perm (Fin K), Real.exp (-s * (goodPairCount G D πc P C : ℝ)))
        (∑ πc : Equiv.Perm (Fin K),
          -(goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) s := by
      have hterm : ∀ πc : Equiv.Perm (Fin K), HasDerivAt
          (fun s => Real.exp (-s * (goodPairCount G D πc P C : ℝ)))
          (-(goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) s := fun πc => by
        have hlin : HasDerivAt (fun s : ℝ => -s * (goodPairCount G D πc P C : ℝ))
            (-(goodPairCount G D πc P C : ℝ)) s := by
          have := (hasDerivAt_id s).neg.mul_const (goodPairCount G D πc P C : ℝ)
          simpa using this
        have hexp := Real.hasDerivAt_exp (-s * (goodPairCount G D πc P C : ℝ))
        simpa [Function.comp_def, mul_comm] using hexp.comp s hlin
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun πc _ => hterm πc
    have hdiv := hsum.div_const N
    convert hdiv using 1
    simp only [neg_mul, Finset.sum_neg_distrib]
  -- Size-bias differential inequality: for `s ≥ 0`, `μ * exp(-3 s) * F s ≤ -F' s`.
  have hdiff_ineq : ∀ s : ℝ, 0 ≤ s →
      μ * Real.exp (-3 * s) * F s ≤
        (∑ πc : Equiv.Perm (Fin K),
          (goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) / N := by
    intro s hs
    have hsb := sum_forceGoodPair_eq P hGD hC
      (fun σ => Real.exp (-s * (goodPairCount G D σ P C : ℝ)))
    have hGoodLab_card : ((G ×ˢ D) ∪ (D ×ˢ G)).card = 2 * G.card * D.card := by
      have hdisj_prod : Disjoint (G ×ˢ D) (D ×ˢ G) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact Finset.disjoint_left.mp hGD (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
      rw [Finset.card_union_of_disjoint hdisj_prod, Finset.card_product, Finset.card_product]
      ring
    have hterm_ge : ∀ u ∈ C, ∀ p ∈ (G ×ˢ D) ∪ (D ×ˢ G), ∀ πc : Equiv.Perm (Fin K),
        Real.exp (-3 * s) * Real.exp (-s * (goodPairCount G D πc P C : ℝ)) ≤
          Real.exp (-s * (goodPairCount G D (forceGoodPair P u p.1 p.2 πc) P C : ℝ)) := by
      intro u hu p _ πc
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hle : (goodPairCount G D (forceGoodPair P u p.1 p.2 πc) P C : ℝ) ≤
          (goodPairCount G D πc P C : ℝ) + 3 := by
        exact_mod_cast goodPairCount_forceGoodPair_le P G D hC hu p.1 p.2 πc
      nlinarith
    have hsum_ge :
        (2 * C.card * G.card * D.card : ℝ) * Real.exp (-3 * s) *
          (∑ πc : Equiv.Perm (Fin K), Real.exp (-s * (goodPairCount G D πc P C : ℝ))) ≤
        ((K * (K - 1) : ℕ) : ℝ) *
          ∑ σ : Equiv.Perm (Fin K),
            (goodPairCount G D σ P C : ℝ) * Real.exp (-s * (goodPairCount G D σ P C : ℝ)) := by
      rw [← hsb]
      calc (2 * C.card * G.card * D.card : ℝ) * Real.exp (-3 * s) *
              (∑ πc : Equiv.Perm (Fin K), Real.exp (-s * (goodPairCount G D πc P C : ℝ)))
          = ∑ _u ∈ C, ∑ _p ∈ (G ×ˢ D) ∪ (D ×ˢ G), ∑ πc : Equiv.Perm (Fin K),
              Real.exp (-3 * s) * Real.exp (-s * (goodPairCount G D πc P C : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hGoodLab_card, ← Finset.mul_sum]
            push_cast; ring
        _ ≤ ∑ u ∈ C, ∑ p ∈ (G ×ˢ D) ∪ (D ×ˢ G), ∑ πc : Equiv.Perm (Fin K),
              Real.exp (-s * (goodPairCount G D (forceGoodPair P u p.1 p.2 πc) P C : ℝ)) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun p hp =>
              Finset.sum_le_sum fun πc _ => hterm_ge u hu p hp πc
    dsimp only [μ, F]
    rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ (mul_pos hK1_pos hN_pos) hN_pos]
    nlinarith
  -- Integrate via MVT: `g s := log (F s) + μ * (1 - exp (-3 * s)) / 3` is antitone on `[0, ∞)`.
  let g : ℝ → ℝ := fun s => Real.log (F s) + μ * (1 - Real.exp (-3 * s)) / 3
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      ((-(∑ πc : Equiv.Perm (Fin K),
          (goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) / N) / F s +
        μ * Real.exp (-3 * s)) s := fun s => by
    have h1 : HasDerivAt (fun s => Real.log (F s))
        ((-(∑ πc : Equiv.Perm (Fin K),
          (goodPairCount G D πc P C : ℝ) *
            Real.exp (-s * (goodPairCount G D πc P C : ℝ))) / N) / F s) s :=
      (hF_deriv s).log (hF_pos s).ne'
    have h2 : HasDerivAt (fun s => μ * (1 - Real.exp (-3 * s)) / 3) (μ * Real.exp (-3 * s)) s := by
      have ha : HasDerivAt (fun s : ℝ => -3 * s) (-3) s := by
        simpa using (hasDerivAt_id s).const_mul (-3 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.exp (-3 * s)) (Real.exp (-3 * s) * (-3)) s :=
        (Real.hasDerivAt_exp _).comp s ha
      have hc : HasDerivAt (fun s : ℝ => 1 - Real.exp (-3 * s)) (-(Real.exp (-3 * s) * (-3))) s :=
        hb.const_sub 1
      have hd := (hc.const_mul μ).div_const 3
      convert hd using 1; ring
    exact h1.add h2
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    rw [(hg_deriv s).deriv]
    have h1 := hdiff_ineq s hs0
    have hFp := hF_pos s
    rw [neg_div, neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ hFp]
    linarith
  have hg_le : g t ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have hg0 : g 0 = 0 := by simp [g, hF_zero]
  rw [hg0] at hg_le
  have hlog_le : Real.log (F t) ≤ -μ * (1 - Real.exp (-3 * t)) / 3 := by
    dsimp only [g] at hg_le; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hF_pos t)] at hexp_le

/-- **Good-pair lower tail**: for `2 ≤ K`, `C ⊆ tested`, disjoint `G, D`, and
`μ = 2 |C| |G| |D| / (K (K - 1))`, the probability that `goodPairCount G D πc P C < μ / 4` is at
most `Real.exp (-μ / 13)`. -/
theorem goodPair_lower_tail_le {K : ℕ} (hK : 2 ≤ K) {tested : Finset (Fin K)}
    (P : SlotPairing tested) {G D : Finset (Fin K)} (hGD : Disjoint G D)
    {C : Finset (Fin K)} (hC : C ⊆ tested) :
    let μ : ℝ := (2 * C.card * G.card * D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)
    ((@Finset.filter (Equiv.Perm (Fin K))
        (fun πc => (goodPairCount G D πc P C : ℝ) < μ / 4)
        (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    Real.exp (-μ / 13) := by
  intro μ
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hmgf := goodPair_mgf_le hK P hGD hC (t := (1 : ℝ) / 4) (by norm_num)
  -- Markov's inequality at `t = 1 / 4`.
  have hmarkov :
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => (goodPairCount G D πc P C : ℝ) < μ / 4)
          (Classical.decPred _) Finset.univ).card : ℝ) * Real.exp (-μ / 16) ≤
      ∑ πc : Equiv.Perm (Fin K), Real.exp (-((1 : ℝ) / 4) * (goodPairCount G D πc P C : ℝ)) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun πc _ => ?_
    split_ifs with hlt
    · rw [Nat.cast_one, one_mul]
      refine Real.exp_le_exp.mpr ?_
      linarith
    · rw [Nat.cast_zero, zero_mul]
      exact (Real.exp_pos _).le
  have hprob_le :
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => (goodPairCount G D πc P C : ℝ) < μ / 4)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
      Real.exp (μ / 16 - μ * (1 - Real.exp (-3 * ((1 : ℝ) / 4))) / 3) := by
    have h1 : ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => (goodPairCount G D πc P C : ℝ) < μ / 4)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) * Real.exp (-μ / 16) ≤
        Real.exp (-μ * (1 - Real.exp (-3 * ((1 : ℝ) / 4))) / 3) := by
      rw [div_mul_eq_mul_div]
      exact le_trans (div_le_div_of_nonneg_right hmarkov hN_pos.le) hmgf
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (μ / 16)).le
    rw [mul_assoc, ← Real.exp_add, show -μ / 16 + μ / 16 = 0 by ring, Real.exp_zero, mul_one,
      ← Real.exp_add] at h2
    refine le_trans h2 (le_of_eq ?_)
    congr 1; ring
  refine le_trans hprob_le (Real.exp_le_exp.mpr ?_)
  -- Elementary rational bound: `exp(-3/4) = 1 / exp(3/4) ≤ 1 / (1 + 3/4) = 4/7`.
  have hexp_le : Real.exp (-3 * ((1 : ℝ) / 4)) ≤ 4 / 7 := by
    have hpos : (7 : ℝ) / 4 ≤ Real.exp (3 / 4) := by
      linarith [Real.add_one_le_exp ((3 : ℝ) / 4)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 4) hpos
    rw [← Real.exp_neg] at hinv
    have : (-3 : ℝ) * (1 / 4) = -(3 / 4) := by ring
    rw [this]
    linarith [show ((7 : ℝ) / 4)⁻¹ = 4 / 7 by norm_num]
  nlinarith

/-! ### Section 5: Finite cycle MGF, exact factorial moments, and Bonferroni truncation -/

/-- The cycle (orbit) of `x` under `σ : Equiv.Perm α` for an arbitrary finite type `α`. -/
def permCycleOf {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => σ.SameCycle x y

/-- The set of all cycles (orbits) of `σ : Equiv.Perm α`. -/
def permCyclesOf {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (permCycleOf σ)

/-- The tested cycles of `σ : Equiv.Perm (Fin K)` with lengths in `[a, b]`. -/
noncomputable def testedCycles {K : ℕ} (σ : Equiv.Perm (Fin K)) (a b : ℕ) :
    Finset (Finset (Fin K)) :=
  (permCycles σ).filter fun C => a ≤ C.card ∧ C.card ≤ b

/-- Total number of slots in tested cycles of `σ` with lengths in `[a, b]`. -/
noncomputable def testedTotalLen {K : ℕ} (σ : Equiv.Perm (Fin K)) (a b : ℕ) : ℕ :=
  ((testedCycles σ a b).biUnion id).card

lemma testedTotalLen_eq_sum {K : ℕ} (σ : Equiv.Perm (Fin K)) (a b : ℕ) :
    testedTotalLen σ a b = ∑ C ∈ testedCycles σ a b, C.card := by
  unfold testedTotalLen
  refine Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne => ?_
  exact permCycles_pairwiseDisjoint σ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne

/-- Predicate that `x : Fin i → α` chooses roots from `i` pairwise distinct cycles of `σ` of
prescribed lengths `len r`. -/
def IsDisjointCycleRoots {α : Type*} [Fintype α] [DecidableEq α] {i : ℕ}
    (len : Fin i → ℕ) (σ : Equiv.Perm α) (x : Fin i → α) : Prop :=
  (∀ r : Fin i, (permCycleOf σ (x r)).card = len r) ∧
  (∀ r₁ r₂ : Fin i, r₁ ≠ r₂ → ¬ σ.SameCycle (x r₁) (x r₂))

/-- The cycle permutation on `α` induced by an embedding `t : Fin j ↪ α` (`1 ≤ j`), mapping
`t k ↦ t ((k + 1) % j)` and fixing all elements outside `Set.range t`. -/
private noncomputable def cycleOfEmb {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (hj : 1 ≤ j)
    (t : Fin j ↪ α) : Equiv.Perm α := by
  let S : Finset α := Finset.univ.image t
  let fwd : α → α := fun y =>
    if hy : y ∈ S then
      let k := Classical.choose (Finset.mem_image.mp hy)
      t ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩
    else y
  let bwd : α → α := fun y =>
    if hy : y ∈ S then
      let k := Classical.choose (Finset.mem_image.mp hy)
      t ⟨(k.val + j - 1) % j, Nat.mod_lt _ (by omega)⟩
    else y
  have hchoose : ∀ k : Fin j,
      let hy : t k ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ k)
      Classical.choose (Finset.mem_image.mp hy) = k := fun k => by
    have hy : t k ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ k)
    exact t.injective (Classical.choose_spec (Finset.mem_image.mp hy)).2
  refine ⟨fwd, bwd, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ S
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      have h1 : fwd (t k) = t ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [fwd]
        have hm : t k ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ k)
        simp only [hm, ↓reduceDIte, hchoose k]
      rw [h1]
      dsimp only [bwd]
      have hm2 : t ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩ ∈ S :=
        Finset.mem_image_of_mem t (Finset.mem_univ _)
      simp only [hm2, ↓reduceDIte, hchoose]
      congr 1; ext; dsimp only
      have hk := k.isLt
      by_cases hlast : k.val + 1 = j
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod : (k.val + 1) % j = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k.val + 1 + j - 1 = k.val + j by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk]
    · simp [fwd, bwd, hy]
  · intro y
    by_cases hy : y ∈ S
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      have h1 : bwd (t k) = t ⟨(k.val + j - 1) % j, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [bwd]
        have hm : t k ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ k)
        simp only [hm, ↓reduceDIte, hchoose k]
      rw [h1]
      dsimp only [fwd]
      have hm2 : t ⟨(k.val + j - 1) % j, Nat.mod_lt _ (by omega)⟩ ∈ S :=
        Finset.mem_image_of_mem t (Finset.mem_univ _)
      simp only [hm2, ↓reduceDIte, hchoose]
      congr 1; ext; dsimp only
      have hk := k.isLt
      by_cases hk0 : k.val = 0
      · have hmod : (0 + j - 1) % j = j - 1 := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hk0, hmod, show j - 1 + 1 = j by omega, Nat.mod_self]
      · have : (k.val + j - 1) % j = k.val - 1 := by
          rw [show k.val + j - 1 = (k.val - 1) + j by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk]
    · simp [fwd, bwd, hy]

private lemma cycleOfEmb_apply_mem {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (hj : 1 ≤ j)
    (t : Fin j ↪ α) (k : Fin j) :
    cycleOfEmb hj t (t k) = t ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩ := by
  unfold cycleOfEmb
  have hm : t k ∈ Finset.univ.image t := Finset.mem_image_of_mem t (Finset.mem_univ k)
  simp only [Equiv.coe_fn_mk, hm, ↓reduceDIte]
  have hch : Classical.choose (Finset.mem_image.mp hm) = k :=
    t.injective (Classical.choose_spec (Finset.mem_image.mp hm)).2
  congr 1; ext; dsimp only; rw [hch]

private lemma cycleOfEmb_apply_notMem {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (hj : 1 ≤ j)
    (t : Fin j ↪ α) {y : α} (hy : y ∉ Finset.univ.image t) :
    cycleOfEmb hj t y = y := by
  unfold cycleOfEmb
  simp only [Equiv.coe_fn_mk, hy, ↓reduceDIte]

private lemma cycleOfEmb_pow_apply {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (hj : 1 ≤ j)
    (t : Fin j ↪ α) (m : ℕ) :
    (cycleOfEmb hj t ^ m) (t ⟨0, hj⟩) = t ⟨m % j, Nat.mod_lt _ (by omega)⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cycleOfEmb_apply_mem]
    congr 1; ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Lift a permutation on `{y : α // y ∉ S}` to `Equiv.Perm α` fixing `S`. -/
private def liftSubtypePerm {α : Type*} [DecidableEq α] (S : Finset α)
    (σ' : Equiv.Perm {y : α // y ∉ S}) : Equiv.Perm α :=
  { toFun := fun y => if hy : y ∈ S then y else (σ' ⟨y, hy⟩).val
    invFun := fun y => if hy : y ∈ S then y else (σ'.symm ⟨y, hy⟩).val
    left_inv := fun y => by
      by_cases hy : y ∈ S
      · simp [hy]
      · simp only [hy, ↓reduceDIte, (σ' ⟨y, hy⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun y => by
      by_cases hy : y ∈ S
      · simp [hy]
      · simp only [hy, ↓reduceDIte, (σ'.symm ⟨y, hy⟩).property, Subtype.coe_eta,
          Equiv.apply_symm_apply] }

private lemma liftSubtypePerm_apply_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (σ' : Equiv.Perm {y : α // y ∉ S}) {y : α} (hy : y ∈ S) :
    liftSubtypePerm S σ' y = y := by
  simp [liftSubtypePerm, hy]

private lemma liftSubtypePerm_apply_notMem {α : Type*} [DecidableEq α] (S : Finset α)
    (σ' : Equiv.Perm {y : α // y ∉ S}) {y : α} (hy : y ∉ S) :
    liftSubtypePerm S σ' y = (σ' ⟨y, hy⟩).val := by
  simp [liftSubtypePerm, hy]

/-- Elementary orbit characterization: for `σ : Equiv.Perm α` and `x : α` with
`(permCycleOf σ x).card = j`, the map `k ↦ (σ ^ k.val) x` is an embedding `Fin j ↪ α` whose image
is `permCycleOf σ x`, and `(σ ^ j) x = x`. -/
private lemma orbit_embedding_of_cycle_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Function.Injective (fun k : Fin (permCycleOf σ x).card => (σ ^ k.val) x) ∧
    Finset.univ.image (fun k : Fin (permCycleOf σ x).card => (σ ^ k.val) x) = permCycleOf σ x ∧
    (σ ^ (permCycleOf σ x).card) x = x := by
  let j := (permCycleOf σ x).card
  have hpos : 0 < j := Finset.card_pos.mpr ⟨x, by simp [permCycleOf, Equiv.Perm.SameCycle.refl]⟩
  -- Define minimal positive return time `m₀` of `x` under `σ`.
  have hex_ret : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
    have hnotinj : ¬ Function.Injective (fun n : Fin (Fintype.card α + 1) => (σ ^ n.val) x) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, ?_⟩
      have h1 : (σ ^ a.val) ((σ ^ (b.val - a.val)) x) = (σ ^ a.val) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega, ← hab]
      exact (σ ^ a.val).injective h1
    · refine ⟨a.val - b.val, by omega, ?_⟩
      have h1 : (σ ^ b.val) ((σ ^ (a.val - b.val)) x) = (σ ^ b.val) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega, hab]
      exact (σ ^ b.val).injective h1
  let m₀ : ℕ := Nat.find hex_ret
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hex_ret).1
  have hm₀_ret : (σ ^ m₀) x = x := (Nat.find_spec hex_ret).2
  have hm₀_min : ∀ m : ℕ, 0 < m → m < m₀ → (σ ^ m) x ≠ x := fun m hm hlt =>
    fun h => Nat.find_min hex_ret hlt ⟨hm, h⟩
  have hinj_m₀ : Function.Injective (fun k : Fin m₀ => (σ ^ k.val) x) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (σ ^ (b.val - a.val)) x = x := by
        apply (σ ^ a.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega, hab]
      exact hm₀_min (b.val - a.val) (by omega) (by omega) h1
    · have h1 : (σ ^ (a.val - b.val)) x = x := by
        apply (σ ^ b.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega, ← hab]
      exact hm₀_min (a.val - b.val) (by omega) (by omega) h1
  have hpow_mod : ∀ n : ℕ, (σ ^ n) x = (σ ^ (n % m₀)) x := fun n => by
    have hq : ∀ q : ℕ, (σ ^ (q * m₀)) x = x := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hm₀_ret, ih]
    conv_lhs => rw [← Nat.div_add_mod n m₀, mul_comm, pow_add, Equiv.Perm.mul_apply,
      show (σ ^ (n / m₀ * m₀)) ((σ ^ (n % m₀)) x) = (σ ^ (n % m₀)) ((σ ^ (n / m₀ * m₀)) x) by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm],
      hq (n / m₀)]
  have him_m₀ : Finset.univ.image (fun k : Fin m₀ => (σ ^ k.val) x) = permCycleOf σ x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, permCycleOf, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by simp⟩
    · rintro ⟨z, rfl⟩
      -- Write `z` mod `m₀`.
      have hm₀_z : (0 : ℤ) < (m₀ : ℤ) := by exact_mod_cast hm₀_pos
      let r : ℕ := (z % (m₀ : ℤ)).toNat
      have hr_lt : r < m₀ := by
        have h1 : 0 ≤ z % (m₀ : ℤ) := Int.emod_nonneg z hm₀_z.ne'
        have h2 : z % (m₀ : ℤ) < (m₀ : ℤ) := Int.emod_lt_of_pos z hm₀_z
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hz_eq : z = (m₀ : ℤ) * (z / (m₀ : ℤ)) + (r : ℤ) := by
        have h1 : 0 ≤ z % (m₀ : ℤ) := Int.emod_nonneg z hm₀_z.ne'
        have h2 : (r : ℤ) = z % (m₀ : ℤ) := Int.toNat_of_nonneg h1
        rw [h2, Int.mul_ediv_add_emod]
      have hzpow : ∀ q : ℤ, (σ ^ ((m₀ : ℤ) * q)) x = x := fun q => by
        rw [zpow_mul, zpow_natCast]
        induction q using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hm₀_ret, ih]
        | pred n ih =>
          rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
          have hinv : (σ ^ m₀)⁻¹ x = x := by
            apply (σ ^ m₀).injective
            rw [show (σ ^ m₀) ((σ ^ m₀)⁻¹ x) = x by simp, hm₀_ret]
          rw [hinv, ih]
      rw [hz_eq, zpow_add, Equiv.Perm.mul_apply, zpow_natCast]
      have hcomm : (σ ^ ((m₀ : ℤ) * (z / (m₀ : ℤ)))) ((σ ^ r) x) =
          (σ ^ r) ((σ ^ ((m₀ : ℤ) * (z / (m₀ : ℤ)))) x) := by
        rw [← zpow_natCast σ r, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          ← zpow_add, ← zpow_add, add_comm]
      rw [hcomm, hzpow]
  have hm₀_eq_j : m₀ = j := by
    dsimp only [j]
    rw [← him_m₀, Finset.card_image_of_injective _ hinj_m₀, Finset.card_univ, Fintype.card_fin]
  change Function.Injective (fun k : Fin j => (σ ^ k.val) x) ∧
    Finset.univ.image (fun k : Fin j => (σ ^ k.val) x) = permCycleOf σ x ∧ (σ ^ j) x = x
  rw [← hm₀_eq_j]
  exact ⟨hinj_m₀, him_m₀, hm₀_ret⟩

/-- **Exact disjoint cycle-root count**: for any finite type `α` and prescribed cycle lengths
`len : Fin i → ℕ` with `∀ r, 1 ≤ len r` and `∑ r, len r ≤ Fintype.card α`, there are exactly
`(Fintype.card α)!` pairs `(σ, x)` where `x : Fin i → α` picks roots of `i` distinct cycles of `σ`
of lengths `len r`. -/
theorem card_disjointCycleRoots {i : ℕ} :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (len : Fin i → ℕ),
      (∀ r : Fin i, 1 ≤ len r) →
      (∑ r : Fin i, len r ≤ Fintype.card α) →
      (@Finset.filter (Equiv.Perm α × (Fin i → α))
        (fun p => IsDisjointCycleRoots len p.1 p.2) (Classical.decPred _) Finset.univ).card =
      Nat.factorial (Fintype.card α) := by
  induction i with
  | zero =>
    intro α _ _ len _ _
    have hfilt : (@Finset.filter (Equiv.Perm α × (Fin 0 → α))
        (fun p => IsDisjointCycleRoots len p.1 p.2) (Classical.decPred _) Finset.univ) =
        Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_fin, pow_zero, mul_one]
  | succ i ih =>
    intro α _ _ len hlen_pos hlen_sum
    classical
    set j : ℕ := len 0
    have hj : 1 ≤ j := hlen_pos 0
    let len' : Fin i → ℕ := fun r => len r.succ
    have hlen'_pos : ∀ r : Fin i, 1 ≤ len' r := fun r => hlen_pos r.succ
    have hsum_split : j + ∑ r : Fin i, len' r = ∑ r : Fin (i + 1), len r :=
      (Fin.sum_univ_succ len).symm
    have hj_le : j ≤ Fintype.card α := by omega
    -- Bijection with `(t : Fin j ↪ α) × {(σ', x') | IsDisjointCycleRoots len'}`.
    let Fiber (t : Fin j ↪ α) :=
      @Finset.filter
        (Equiv.Perm {y : α // y ∉ Finset.univ.image t} ×
          (Fin i → {y : α // y ∉ Finset.univ.image t}))
        (fun q => IsDisjointCycleRoots len' q.1 q.2) (Classical.decPred _) Finset.univ
    let Total := (Finset.univ : Finset (Fin j ↪ α)).sigma Fiber
    have hcard_total :
        (@Finset.filter (Equiv.Perm α × (Fin (i + 1) → α))
          (fun p => IsDisjointCycleRoots len p.1 p.2) (Classical.decPred _) Finset.univ).card =
        Total.card := by
      refine Finset.card_bij
        (fun p hp =>
          let hroot : IsDisjointCycleRoots len p.1 p.2 := (Finset.mem_filter.mp hp).2
          let horb := orbit_embedding_of_cycle_card p.1 (p.2 0)
          let hcard0 : (permCycleOf p.1 (p.2 0)).card = j := hroot.1 0
          let t : Fin j ↪ α :=
            ⟨fun k => (p.1 ^ k.val) (p.2 0), fun a b hab => by
              have h := horb.1 (a₁ := Fin.cast hcard0.symm a)
                (a₂ := Fin.cast hcard0.symm b) hab
              exact Fin.ext (by simpa using congrArg Fin.val h)⟩
          have ht_im : Finset.univ.image t = permCycleOf p.1 (p.2 0) := by
            rw [← horb.2.1]
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and, t]
            constructor
            · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hcard0.symm k, rfl⟩
            · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hcard0 k, rfl⟩
          let σ' : Equiv.Perm {y : α // y ∉ Finset.univ.image t} :=
            { toFun := fun y => ⟨p.1 y.val, fun hmem => by
                have hmem' : p.1 y.val ∈ permCycleOf p.1 (p.2 0) := ht_im ▸ hmem
                have hsc : p.1.SameCycle (p.2 0) (p.1 y.val) := (Finset.mem_filter.mp hmem').2
                have hy_sc : p.1.SameCycle (p.2 0) y.val :=
                  hsc.trans ⟨(-1 : ℤ), by simp⟩
                have hy_cyc : y.val ∈ permCycleOf p.1 (p.2 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_sc⟩
                exact y.property ((Finset.ext_iff.mp ht_im y.val).mpr hy_cyc)⟩
              invFun := fun y => ⟨p.1.symm y.val, fun hmem => by
                have hmem' : p.1.symm y.val ∈ permCycleOf p.1 (p.2 0) := ht_im ▸ hmem
                have hsc : p.1.SameCycle (p.2 0) (p.1.symm y.val) := (Finset.mem_filter.mp hmem').2
                have hy_sc : p.1.SameCycle (p.2 0) y.val :=
                  hsc.trans ⟨(1 : ℤ), by simp⟩
                have hy_cyc : y.val ∈ permCycleOf p.1 (p.2 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_sc⟩
                exact y.property ((Finset.ext_iff.mp ht_im y.val).mpr hy_cyc)⟩
              left_inv := fun y => Subtype.ext (Equiv.symm_apply_apply p.1 y.val)
              right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply p.1 y.val) }
          let x' : Fin i → {y : α // y ∉ Finset.univ.image t} := fun r =>
            ⟨p.2 r.succ, fun hmem => by
              rw [ht_im] at hmem
              exact hroot.2 0 r.succ (Fin.succ_ne_zero r).symm (Finset.mem_filter.mp hmem).2⟩
          ⟨t, (σ', x')⟩) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hroot⟩
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        set hcard0 : (permCycleOf p.1 (p.2 0)).card = j := hroot.1 0
        set horb := orbit_embedding_of_cycle_card p.1 (p.2 0)
        -- SameCycle on the subtype coincides with SameCycle on `α`.
        have hpow_sub : ∀ (σ' : Equiv.Perm {y : α // y ∉ Finset.univ.image
            (⟨fun k : Fin j => (p.1 ^ k.val) (p.2 0), fun a b hab => by
              have h := horb.1 (a₁ := Fin.cast hcard0.symm a)
                (a₂ := Fin.cast hcard0.symm b) hab
              exact Fin.ext (by simpa using congrArg Fin.val h)⟩ : Fin j ↪ α)})
            (hσ' : ∀ y, (σ' y).val = p.1 y.val) (z : ℤ) (y : _),
            ((σ' ^ z) y).val = (p.1 ^ z) y.val := by
          intro σ' hσ' z y
          induction z using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ', ih]
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            apply p.1.injective
            rw [← hσ', Equiv.Perm.inv_def, Equiv.Perm.inv_def,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact ih
        constructor
        · intro r
          refine Eq.trans ?_ (hroot.1 r.succ)
          refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro y hy
            rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, ?_⟩⟩
            have := congrArg Subtype.val hz
            rwa [hpow_sub _ (fun _ => rfl)] at this
          · intro y hy
            have hsc : p.1.SameCycle (p.2 r.succ) y := (Finset.mem_filter.mp hy).2
            have hy_not : y ∉ Finset.univ.image
                (⟨fun k : Fin j => (p.1 ^ k.val) (p.2 0), fun a b hab => by
                  have h := horb.1 (a₁ := Fin.cast hcard0.symm a)
                    (a₂ := Fin.cast hcard0.symm b) hab
                  exact Fin.ext (by simpa using congrArg Fin.val h)⟩ : Fin j ↪ α) := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
              have h0y : p.1.SameCycle (p.2 0) ((p.1 ^ k.val) (p.2 0)) := ⟨(k.val : ℤ), by simp⟩
              exact hroot.2 0 r.succ (Fin.succ_ne_zero r).symm (h0y.trans hsc.symm)
            refine ⟨⟨y, hy_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases hsc with ⟨z, hz⟩
            exact ⟨z, Subtype.ext (by rw [hpow_sub _ (fun _ => rfl)]; exact hz)⟩
        · intro r₁ r₂ hne ⟨z, hz⟩
          have hz' := congrArg Subtype.val hz
          rw [hpow_sub _ (fun _ => rfl)] at hz'
          exact hroot.2 r₁.succ r₂.succ (fun h => hne (Fin.succ_injective _ h)) ⟨z, hz'⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hroot₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, hroot₂⟩
        have ht_eq : ∀ k : Fin j, (p₁.1 ^ k.val) (p₁.2 0) = (p₂.1 ^ k.val) (p₂.2 0) := by
          intro k
          have hfst := congrArg Sigma.fst heq
          exact congrArg (fun (e : Fin j ↪ α) => e k) hfst
        have hx0_eq : p₁.2 0 = p₂.2 0 := by simpa using ht_eq ⟨0, hj⟩
        have horb₁ := orbit_embedding_of_cycle_card p₁.1 (p₁.2 0)
        have horb₂ := orbit_embedding_of_cycle_card p₂.1 (p₂.2 0)
        have hcard₁ : (permCycleOf p₁.1 (p₁.2 0)).card = j := hroot₁.1 0
        have hcard₂ : (permCycleOf p₂.1 (p₂.2 0)).card = j := hroot₂.1 0
        have hret₁ : (p₁.1 ^ j) (p₁.2 0) = p₁.2 0 := hcard₁ ▸ horb₁.2.2
        have hret₂ : (p₂.1 ^ j) (p₂.2 0) = p₂.2 0 := hcard₂ ▸ horb₂.2.2
        -- Both permutations agree on the cycle of `p₁.2 0` and on its complement.
        have hσ_eq : p₁.1 = p₂.1 := by
          ext y
          by_cases hy : ∃ k : Fin j, (p₁.1 ^ k.val) (p₁.2 0) = y
          · obtain ⟨k, rfl⟩ := hy
            have h1 : p₁.1 ((p₁.1 ^ k.val) (p₁.2 0)) = (p₁.1 ^ ((k.val + 1) % j)) (p₁.2 0) := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
              by_cases hlast : k.val + 1 = j
              · rw [hlast, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id, hret₁]
              · rw [Nat.mod_eq_of_lt (by omega)]
            have h2 : p₂.1 ((p₂.1 ^ k.val) (p₂.2 0)) = (p₂.1 ^ ((k.val + 1) % j)) (p₂.2 0) := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
              by_cases hlast : k.val + 1 = j
              · rw [hlast, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id, hret₂]
              · rw [Nat.mod_eq_of_lt (by omega)]
            rw [h1, ht_eq ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩, ← h2, ← ht_eq k]
          · -- `y` lies outside the first cycle, so `σ'` determines `p₁.1 y = p₂.1 y`.
            have hy_not₁ : y ∉ Finset.univ.image
                (⟨fun k : Fin j => (p₁.1 ^ k.val) (p₁.2 0), fun a b hab => by
                  have h := horb₁.1 (a₁ := Fin.cast hcard₁.symm a)
                    (a₂ := Fin.cast hcard₁.symm b) hab
                  exact Fin.ext (by simpa using congrArg Fin.val h)⟩ : Fin j ↪ α) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact hy ⟨k, hk⟩
            have hy_not₂ : y ∉ Finset.univ.image
                (⟨fun k : Fin j => (p₂.1 ^ k.val) (p₂.2 0), fun a b hab => by
                  have h := horb₂.1 (a₁ := Fin.cast hcard₂.symm a)
                    (a₂ := Fin.cast hcard₂.symm b) hab
                  exact Fin.ext (by simpa using congrArg Fin.val h)⟩ : Fin j ↪ α) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
              exact hy ⟨k, (ht_eq k).trans hk⟩
            have hlift : ∀ (t₁ t₂ : Fin j ↪ α)
                (q₁ : Equiv.Perm {z : α // z ∉ Finset.univ.image t₁} ×
                  (Fin i → {z : α // z ∉ Finset.univ.image t₁}))
                (q₂ : Equiv.Perm {z : α // z ∉ Finset.univ.image t₂} ×
                  (Fin i → {z : α // z ∉ Finset.univ.image t₂})),
                (⟨t₁, q₁⟩ : (t : Fin j ↪ α) × (Equiv.Perm {z : α // z ∉ Finset.univ.image t} ×
                  (Fin i → {z : α // z ∉ Finset.univ.image t}))) = ⟨t₂, q₂⟩ →
                ∀ (h₁ : y ∉ Finset.univ.image t₁) (h₂ : y ∉ Finset.univ.image t₂),
                  (q₁.1 ⟨y, h₁⟩).val = (q₂.1 ⟨y, h₂⟩).val := by
              rintro t₁ t₂ q₁ q₂ h h₁ h₂; cases h; rfl
            exact hlift _ _ _ _ heq hy_not₁ hy_not₂
        have hx_eq : p₁.2 = p₂.2 := by
          funext r
          refine Fin.cases hx0_eq (fun r' => ?_) r
          have hlift_x : ∀ (t₁ t₂ : Fin j ↪ α)
              (q₁ : Equiv.Perm {z : α // z ∉ Finset.univ.image t₁} ×
                (Fin i → {z : α // z ∉ Finset.univ.image t₁}))
              (q₂ : Equiv.Perm {z : α // z ∉ Finset.univ.image t₂} ×
                (Fin i → {z : α // z ∉ Finset.univ.image t₂})),
              (⟨t₁, q₁⟩ : (t : Fin j ↪ α) × (Equiv.Perm {z : α // z ∉ Finset.univ.image t} ×
                (Fin i → {z : α // z ∉ Finset.univ.image t}))) = ⟨t₂, q₂⟩ →
              (q₁.2 r').val = (q₂.2 r').val := by
            rintro t₁ t₂ q₁ q₂ h; cases h; rfl
          exact hlift_x _ _ _ _ heq
        exact Prod.ext hσ_eq hx_eq
      · intro z hz
        rcases Finset.mem_sigma.mp hz with ⟨_, hfib⟩
        rcases z with ⟨t, ⟨σ', x'⟩⟩
        have hroot' : IsDisjointCycleRoots len' σ' x' := (Finset.mem_filter.mp hfib).2
        let S : Finset α := Finset.univ.image t
        let σ : Equiv.Perm α := cycleOfEmb hj t * liftSubtypePerm S σ'
        let x : Fin (i + 1) → α := Fin.cons (t ⟨0, hj⟩) (fun r => (x' r).val)
        have hσ_mem : ∀ k : Fin j, σ (t k) = t ⟨(k.val + 1) % j, Nat.mod_lt _ (by omega)⟩ :=
          fun k => by
            simp only [σ, Equiv.Perm.mul_apply,
              liftSubtypePerm_apply_mem S σ' (Finset.mem_image_of_mem t (Finset.mem_univ k)),
              cycleOfEmb_apply_mem hj t k]
        have hσ_notMem : ∀ {y : α} (hy : y ∉ S), σ y = (σ' ⟨y, hy⟩).val := fun {y} hy => by
          simp only [σ, Equiv.Perm.mul_apply, liftSubtypePerm_apply_notMem S σ' hy,
            cycleOfEmb_apply_notMem hj t (σ' ⟨y, hy⟩).property]
        have hσ_pow_mem : ∀ m : ℕ, (σ ^ m) (t ⟨0, hj⟩) = t ⟨m % j, Nat.mod_lt _ (by omega)⟩ :=
          fun m => by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ_mem]
              congr 1; ext; dsimp only
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hσ_zpow_notMem : ∀ (z : ℤ) (y : {y : α // y ∉ S}),
            (σ ^ z) y.val = ((σ' ^ z) y).val := fun z y => by
          induction z using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            exact hσ_notMem ((σ' ^ (n : ℤ)) y).property
          | pred n ih =>
            rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            apply σ.injective
            change σ (σ⁻¹ (((σ' ^ (-(n : ℤ))) y).val)) = σ ((σ'⁻¹ ((σ' ^ (-(n : ℤ))) y)).val)
            rw [hσ_notMem (σ'⁻¹ ((σ' ^ (-(n : ℤ))) y)).property]
            simp
        have hcyc0 : permCycleOf σ (t ⟨0, hj⟩) = S := by
          ext y
          simp only [permCycleOf, Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
          constructor
          · rintro ⟨z, rfl⟩
            by_contra hy
            have hyS : (σ ^ z) (t ⟨0, hj⟩) ∉ S := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact hy ⟨k, hk⟩
            have hback := hσ_zpow_notMem (-z) ⟨(σ ^ z) (t ⟨0, hj⟩), hyS⟩
            rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Equiv.Perm.coe_one, id] at hback
            exact ((σ' ^ (-z)) ⟨(σ ^ z) (t ⟨0, hj⟩), hyS⟩).property
              (hback ▸ Finset.mem_image_of_mem t (Finset.mem_univ _))
          · rintro ⟨k, _, rfl⟩
            refine ⟨(k.val : ℤ), ?_⟩
            rw [zpow_natCast, hσ_pow_mem]
            congr 1; ext; exact Nat.mod_eq_of_lt k.isLt
        have hcard0 : (permCycleOf σ (x 0)).card = j := by
          simp only [x, Fin.cons_zero, hcyc0, S, Finset.card_image_of_injective _ t.injective,
            Finset.card_univ, Fintype.card_fin]
        have hroot_σ : IsDisjointCycleRoots len σ x := by
          constructor
          · intro r
            refine Fin.cases hcard0 (fun r' => ?_) r
            simp only [x, Fin.cons_succ]
            have hceq : (permCycleOf σ (x' r').val).card = (permCycleOf σ' (x' r')).card := by
              refine Finset.card_bij
                (fun y hy => ⟨y, fun hyS => by
                  rcases (Finset.mem_filter.mp hy).2 with ⟨z, rfl⟩
                  have := hσ_zpow_notMem z (x' r')
                  exact ((σ' ^ z) (x' r')).property (this ▸ hyS)⟩)
                (fun y hy => by
                  rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, Subtype.ext ?_⟩⟩
                  rw [← hσ_zpow_notMem z (x' r'), hz])
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun y hy => by
                  rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz⟩
                  refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, ?_⟩⟩, rfl⟩
                  rw [hσ_zpow_notMem z (x' r'), hz])
            rw [hceq]
            exact hroot'.1 r'
          · intro r₁ r₂ hne hsc
            revert hne hsc
            refine Fin.cases ?_ (fun r₁' => ?_) r₁
            · refine Fin.cases (fun h _ => absurd rfl h) (fun r₂' _ hsc => ?_) r₂
              have hm : x r₂'.succ ∈ permCycleOf σ (x 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
              simp only [x, Fin.cons_zero, Fin.cons_succ, hcyc0] at hm
              exact (x' r₂').property hm
            · refine Fin.cases (fun _ hsc => ?_) (fun r₂' hne' hsc => ?_) r₂
              · have hm : x r₁'.succ ∈ permCycleOf σ (x 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.symm⟩
                simp only [x, Fin.cons_zero, Fin.cons_succ, hcyc0] at hm
                exact (x' r₁').property hm
              · rcases hsc with ⟨z, hz⟩
                simp only [x, Fin.cons_succ] at hz
                rw [hσ_zpow_notMem z (x' r₁')] at hz
                exact hroot'.2 r₁' r₂' (fun h => hne' (congrArg Fin.succ h)) ⟨z, Subtype.ext hz⟩
        refine ⟨(σ, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_σ⟩, ?_⟩
        have hsigma_eq : ∀ (t₁ t₂ : Fin j ↪ α)
            (q₁ : Equiv.Perm {y : α // y ∉ Finset.univ.image t₁} ×
              (Fin i → {y : α // y ∉ Finset.univ.image t₁}))
            (q₂ : Equiv.Perm {y : α // y ∉ Finset.univ.image t₂} ×
              (Fin i → {y : α // y ∉ Finset.univ.image t₂})),
            t₁ = t₂ →
            (∀ y (h₁ : y ∉ Finset.univ.image t₁) (h₂ : y ∉ Finset.univ.image t₂),
              (q₁.1 ⟨y, h₁⟩).val = (q₂.1 ⟨y, h₂⟩).val) →
            (∀ r : Fin i, (q₁.2 r).val = (q₂.2 r).val) →
            (⟨t₁, q₁⟩ : (t : Fin j ↪ α) × (Equiv.Perm {y : α // y ∉ Finset.univ.image t} ×
              (Fin i → {y : α // y ∉ Finset.univ.image t}))) = ⟨t₂, q₂⟩ := by
          rintro t₁ _ q₁ q₂ rfl h1 h2
          congr 1
          refine Prod.ext ?_ ?_
          · ext y; exact h1 y.val y.property y.property
          · funext r; exact Subtype.ext (h2 r)
        refine hsigma_eq _ t _ (σ', x') ?_ (fun y _ hy => hσ_notMem hy) (fun _ => rfl)
        ext k
        simp only [Function.Embedding.coeFn_mk, x, Fin.cons_zero, hσ_pow_mem,
          Nat.mod_eq_of_lt k.isLt]
    rw [hcard_total, Finset.card_sigma]
    have hfib_card : ∀ t : Fin j ↪ α, (Fiber t).card = Nat.factorial (Fintype.card α - j) := by
      intro t
      have hcard_sub : Fintype.card {y : α // y ∉ Finset.univ.image t} = Fintype.card α - j := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe,
          Finset.card_image_of_injective _ t.injective, Finset.card_univ, Fintype.card_fin]
      have hsum' : ∑ r : Fin i, len' r ≤ Fintype.card {y : α // y ∉ Finset.univ.image t} := by
        rw [hcard_sub]; omega
      rw [← hcard_sub]
      exact ih len' hlen'_pos hsum'
    rw [Finset.sum_congr rfl fun t _ => hfib_card t, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, smul_eq_mul]
    have hdesc : ∀ (n m : ℕ), m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial :=
      fun n m => by
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hle
          rw [Nat.descFactorial_succ, mul_assoc, ← ihm (by omega)]
          have hfac : (n - m).factorial = (n - m) * (n - (m + 1)).factorial := by
            rw [show n - m = (n - (m + 1)) + 1 by omega, Nat.factorial_succ]
          rw [hfac]; ring
    exact hdesc (Fintype.card α) j hj_le

/-- **Unified cycle-subset expectation identity**:
for any `K, i, a, b : ℕ` with `1 ≤ a` and any weight `w : ℕ → ℝ`, the expectation over uniform
`σ : Equiv.Perm (Fin K)` of `∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card` equals
`(i!)⁻¹ * ∑ len with (∀ r, a ≤ len r ∧ len r ≤ b) ∧ (∑ r, len r ≤ K), ∏ r, w (len r) / len r`. -/
private lemma permCycle_eq_permCycleOf {K : ℕ} (σ : Equiv.Perm (Fin K)) (x : Fin K) :
    permCycle σ x = permCycleOf σ x := by
  ext y; simp [permCycle, permCycleOf]

theorem expect_cycle_subsets_eq {K i a b : ℕ} (ha : 1 ≤ a) (w : ℕ → ℝ) :
    (∑ σ : Equiv.Perm (Fin K),
      ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
    ((Nat.factorial i : ℝ)⁻¹) *
      ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
          (fun len => ∑ r : Fin i, (len r).val ≤ K),
        ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
  classical
  have hKfact_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hifact_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  -- For each `σ` and `S ∈ (testedCycles σ a b).powersetCard i`, there are `i! * ∏ C ∈ S, C.card`
  -- root tuples `x : Fin i → Fin K` whose cycles form the set `S`.
  have hordered : ∀ (σ : Equiv.Perm (Fin K)),
      ((Nat.factorial i : ℝ) *
        ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) =
      ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
          (fun len => ∑ r : Fin i, (len r).val ≤ K),
        ((@Finset.filter (Fin i → Fin K)
            (fun x => IsDisjointCycleRoots (fun r => (len r).val) σ x)
            (Classical.decPred _) Finset.univ).card : ℝ) *
          ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
    intro σ
    -- Each `x` maps to `S = image (permCycle σ) x`, and each `S` has `i! * ∏ C ∈ S, C.card` roots.
    let GoodX : Finset (Fin i → Fin K) :=
      Finset.univ.filter fun x =>
        (∀ r : Fin i, a ≤ (permCycle σ (x r)).card ∧ (permCycle σ (x r)).card ≤ b) ∧
        (∀ r₁ r₂ : Fin i, r₁ ≠ r₂ → ¬ σ.SameCycle (x r₁) (x r₂))
    -- 1. Partition `GoodX` by length profile `len : Fin i → Icc a b`.
    have hpart_len :
        (∑ x ∈ GoodX, ∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
        ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K),
          ((@Finset.filter (Fin i → Fin K)
              (fun x => IsDisjointCycleRoots (fun r => (len r).val) σ x)
              (Classical.decPred _) Finset.univ).card : ℝ) *
            ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
      let prof (x : Fin i → Fin K) (hx : x ∈ GoodX) : Fin i → Finset.Icc a b :=
        fun r => ⟨(permCycle σ (x r)).card, Finset.mem_Icc.mpr ((Finset.mem_filter.mp hx).2.1 r)⟩
      have hprof_sum : ∀ x (hx : x ∈ GoodX), ∑ r : Fin i, (prof x hx r).val ≤ K := by
        intro x hx
        have hdisj : Pairwise fun r₁ r₂ : Fin i =>
            Disjoint (permCycle σ (x r₁)) (permCycle σ (x r₂)) := by
          intro r₁ r₂ hne
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          have h1 : σ.SameCycle (x r₁) y := (mem_permCycle_iff σ _ _).mp hy₁
          have h2 : σ.SameCycle (x r₂) y := (mem_permCycle_iff σ _ _).mp hy₂
          exact (Finset.mem_filter.mp hx).2.2 r₁ r₂ hne (h1.trans h2.symm)
        have hle : (Finset.univ.biUnion fun r : Fin i => permCycle σ (x r)).card ≤ K := by
          simpa using Finset.card_le_univ (Finset.univ.biUnion fun r : Fin i => permCycle σ (x r))
        rw [Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj hne] at hle
        exact hle
      -- Group `GoodX` by `len`.
      have hgrp : ∀ x ∈ GoodX,
          (∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
          ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
              (fun len => ∑ r : Fin i, (len r).val ≤ K),
            if IsDisjointCycleRoots (fun r => (len r).val) σ x then
              ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ))
            else 0 := by
        intro x hx
        have hmem_prof : prof x hx ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprof_sum x hx⟩
        have huniq : ∀ len : Fin i → Finset.Icc a b,
            IsDisjointCycleRoots (fun r => (len r).val) σ x ↔ len = prof x hx := by
          intro len
          constructor
          · intro h
            funext r
            exact Subtype.ext ((permCycle_eq_permCycleOf σ (x r) ▸ h.1 r).symm)
          · rintro rfl
            exact ⟨fun r => by dsimp only [prof]; rw [permCycle_eq_permCycleOf],
              (Finset.mem_filter.mp hx).2.2⟩
        have hrew : ∀ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K),
            (if IsDisjointCycleRoots (fun r => (len r).val) σ x then
              ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ))
            else 0) =
            if len = prof x hx then ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) else 0 := by
          intro len _
          simp only [huniq len]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
        simp only [hmem_prof, ↓reduceIte, prof]
      rw [Finset.sum_congr rfl hgrp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun len hlen => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have heq_f : GoodX.filter (fun x => IsDisjointCycleRoots (fun r => (len r).val) σ x) =
          @Finset.filter (Fin i → Fin K)
            (fun x => IsDisjointCycleRoots (fun r => (len r).val) σ x)
            (Classical.decPred _) Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodX, and_iff_right_iff_imp]
        intro hroot
        refine ⟨fun r => ?_, hroot.2⟩
        have hmem := Finset.mem_Icc.mp (len r).property
        have heq : (permCycle σ (x r)).card = (len r).val := by
          rw [permCycle_eq_permCycleOf]; exact hroot.1 r
        omega
      exact_mod_cast congrArg Finset.card heq_f
    -- 2. Partition `GoodX` by unordered cycle set `S = image (permCycle σ) x`.
    have hpart_set :
        (∑ x ∈ GoodX, ∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
        (Nat.factorial i : ℝ) *
          ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card := by
      -- For each `S`, count `x ∈ GoodX` with `image (permCycle σ) x = S`.
      have hfiber_S : ∀ S ∈ (testedCycles σ a b).powersetCard i,
          (∑ x ∈ GoodX.filter (fun x => Finset.univ.image (fun r => permCycle σ (x r)) = S),
              ∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
            (Nat.factorial i : ℝ) * ∏ C ∈ S, w C.card := by
        intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
        -- Constant summand on this fiber!
        have hconst : ∀ x ∈ GoodX.filter
            (fun x => Finset.univ.image (fun r => permCycle σ (x r)) = S),
            (∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
              (∏ C ∈ S, w C.card) / (∏ C ∈ S, (C.card : ℝ)) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxG, him⟩
          have hinj : Function.Injective (fun r : Fin i => permCycle σ (x r)) := by
            intro r₁ r₂ heq
            dsimp only at heq
            by_contra hne
            have hmem : x r₂ ∈ permCycle σ (x r₁) := by
              rw [heq]; exact self_mem_permCycle σ (x r₂)
            exact (Finset.mem_filter.mp hxG).2.2 r₁ r₂ hne ((mem_permCycle_iff σ _ _).mp hmem)
          rw [← him, Finset.prod_div_distrib,
            Finset.prod_image (fun r₁ _ r₂ _ h => hinj h),
            Finset.prod_image (fun r₁ _ r₂ _ h => hinj h)]
        -- Cardinality of this fiber is `i! * ∏ C ∈ S, C.card`.
        have hcard_fib :
            (GoodX.filter (fun x => Finset.univ.image (fun r => permCycle σ (x r)) = S)).card =
              Nat.factorial i * ∏ C ∈ S, C.card := by
          -- Bijection with `(e : Fin i ≃ S) × (∀ r : Fin i, (e r).val)`.
          let Dom := (e : Fin i ≃ {C : Finset (Fin K) // C ∈ S}) ×
            (∀ r : Fin i, {y : Fin K // y ∈ (e r).val})
          have hbij :
              (GoodX.filter (fun x => Finset.univ.image (fun r => permCycle σ (x r)) = S)).card =
                Fintype.card Dom := by
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun x hx =>
                have hxG : x ∈ GoodX := (Finset.mem_filter.mp hx).1
                have him : Finset.univ.image (fun r => permCycle σ (x r)) = S :=
                  (Finset.mem_filter.mp hx).2
                have hinj : Function.Injective (fun r : Fin i => permCycle σ (x r)) := by
                  intro r₁ r₂ heq
                  dsimp only at heq
                  by_contra hne
                  have hmem : x r₂ ∈ permCycle σ (x r₁) := by
                    rw [heq]; exact self_mem_permCycle σ (x r₂)
                  exact (Finset.mem_filter.mp hxG).2.2 r₁ r₂ hne
                    ((mem_permCycle_iff σ _ _).mp hmem)
                have hbij_e : Function.Bijective (fun r : Fin i =>
                    (⟨permCycle σ (x r), him ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ :
                      {C : Finset (Fin K) // C ∈ S})) := by
                  refine ⟨fun r₁ r₂ h => hinj (congrArg Subtype.val h), fun C => ?_⟩
                  have hC : C.val ∈ Finset.univ.image (fun r => permCycle σ (x r)) :=
                    him.symm ▸ C.property
                  rcases Finset.mem_image.mp hC with ⟨r, _, hr⟩
                  exact ⟨r, Subtype.ext hr⟩
                ⟨Equiv.ofBijective _ hbij_e, fun r => ⟨x r, self_mem_permCycle σ (x r)⟩⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun x₁ _ x₂ _ heq => by
                funext r
                have hlift : ∀ (e₁ e₂ : Fin i ≃ {C : Finset (Fin K) // C ∈ S})
                    (y₁ : ∀ r : Fin i, {y : Fin K // y ∈ (e₁ r).val})
                    (y₂ : ∀ r : Fin i, {y : Fin K // y ∈ (e₂ r).val}),
                    (⟨e₁, y₁⟩ : Dom) = ⟨e₂, y₂⟩ → (y₁ r).val = (y₂ r).val := by
                  rintro e₁ e₂ y₁ y₂ h; cases h; rfl
                exact hlift _ _ _ _ heq)
              (fun d _ => by
                rcases d with ⟨e, y⟩
                let x : Fin i → Fin K := fun r => (y r).val
                have hcyc_eq : ∀ r : Fin i, permCycle σ (x r) = (e r).val := fun r => by
                  have hC_mem : (e r).val ∈ permCycles σ :=
                    (Finset.mem_filter.mp (hS_sub (e r).property)).1
                  rcases Finset.mem_image.mp hC_mem with ⟨z, _, hz⟩
                  rw [← hz]
                  have hyz : x r ∈ permCycle σ z := hz ▸ (y r).property
                  exact permCycle_eq_of_mem hyz
                have hx_good : x ∈ GoodX := by
                  refine Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, fun r => ?_, fun r₁ r₂ hne hsc => ?_⟩
                  · rw [hcyc_eq r]
                    exact (Finset.mem_filter.mp (hS_sub (e r).property)).2
                  · have hmem : x r₂ ∈ permCycle σ (x r₁) := (mem_permCycle_iff σ _ _).mpr hsc
                    have heq_cyc : permCycle σ (x r₂) = permCycle σ (x r₁) :=
                      permCycle_eq_of_mem hmem
                    rw [hcyc_eq r₂, hcyc_eq r₁] at heq_cyc
                    exact hne (e.injective (Subtype.ext heq_cyc.symm))
                have hx_im : Finset.univ.image (fun r => permCycle σ (x r)) = S := by
                  ext C
                  simp only [Finset.mem_image, Finset.mem_univ, true_and, hcyc_eq]
                  constructor
                  · rintro ⟨r, rfl⟩; exact (e r).property
                  · intro hC; exact ⟨e.symm ⟨C, hC⟩, by simp⟩
                refine ⟨x, Finset.mem_filter.mpr ⟨hx_good, hx_im⟩, ?_⟩
                have hdom_eq : ∀ (e₁ e₂ : Fin i ≃ {C : Finset (Fin K) // C ∈ S})
                    (y₁ : ∀ r : Fin i, {y : Fin K // y ∈ (e₁ r).val})
                    (y₂ : ∀ r : Fin i, {y : Fin K // y ∈ (e₂ r).val}),
                    e₁ = e₂ → (∀ r, (y₁ r).val = (y₂ r).val) → (⟨e₁, y₁⟩ : Dom) = ⟨e₂, y₂⟩ := by
                  rintro e₁ _ y₁ y₂ rfl h
                  congr 1; funext r; exact Subtype.ext (h r)
                refine hdom_eq _ e _ y ?_ (fun _ => rfl)
                exact Equiv.ext fun r => Subtype.ext (hcyc_eq r))
          rw [hbij, Fintype.card_sigma]
          have hfib_e : ∀ e : Fin i ≃ {C : Finset (Fin K) // C ∈ S},
              Fintype.card (∀ r : Fin i, {y : Fin K // y ∈ (e r).val}) = ∏ C ∈ S, C.card := by
            intro e
            rw [Fintype.card_pi]
            simp only [Fintype.card_coe]
            rw [Equiv.prod_comp e (fun C : {C : Finset (Fin K) // C ∈ S} => C.val.card),
              Finset.prod_coe_sort S (fun C : Finset (Fin K) => C.card)]
          rw [Finset.sum_congr rfl fun e _ => hfib_e e, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
          have hcard_e :
              Fintype.card (Fin i ≃ {C : Finset (Fin K) // C ∈ S}) = Nat.factorial i := by
            let e0 : Fin i ≃ {C : Finset (Fin K) // C ∈ S} :=
              Fintype.equivOfCardEq (by simp [hS_card])
            rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin i)) e0.symm),
              Fintype.card_perm, Fintype.card_fin]
          rw [hcard_e]
        have hprod_pos : (0 : ℝ) < ∏ C ∈ S, (C.card : ℝ) := by
          refine Finset.prod_pos fun C hC => ?_
          have hge : a ≤ C.card := (Finset.mem_filter.mp (hS_sub hC)).2.1
          exact Nat.cast_pos.mpr (by omega)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fib]
        push_cast
        field_simp [hprod_pos.ne']
      -- Sum `hfiber_S` over `S ∈ (testedCycles σ a b).powersetCard i`.
      have hgrp_S : ∀ x ∈ GoodX,
          (∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))) =
          ∑ S ∈ (testedCycles σ a b).powersetCard i,
            if Finset.univ.image (fun r => permCycle σ (x r)) = S then
              ∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))
            else 0 := by
        intro x hx
        have hmem_S : Finset.univ.image (fun r => permCycle σ (x r)) ∈
            (testedCycles σ a b).powersetCard i := by
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro C hC
            rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              (Finset.mem_filter.mp hx).2.1 r⟩
          · have hinj : Function.Injective (fun r : Fin i => permCycle σ (x r)) := by
              intro r₁ r₂ heq
              dsimp only at heq
              by_contra hne
              have hmem : x r₂ ∈ permCycle σ (x r₁) := by
                rw [heq]; exact self_mem_permCycle σ (x r₂)
              exact (Finset.mem_filter.mp hx).2.2 r₁ r₂ hne ((mem_permCycle_iff σ _ _).mp hmem)
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_ite_eq]
        simp only [hmem_S, ↓reduceIte]
      rw [Finset.sum_congr rfl hgrp_S, Finset.sum_comm]
      have hrew_S : ∀ S ∈ (testedCycles σ a b).powersetCard i,
          (∑ x ∈ GoodX, if Finset.univ.image (fun r => permCycle σ (x r)) = S then
              ∏ r : Fin i, (w (permCycle σ (x r)).card / ((permCycle σ (x r)).card : ℝ))
            else 0) =
          (Nat.factorial i : ℝ) * ∏ C ∈ S, w C.card := by
        intro S hS
        rw [← Finset.sum_filter]
        exact hfiber_S S hS
      rw [Finset.sum_congr rfl hrew_S, ← Finset.mul_sum]
    rw [← hpart_set, hpart_len]
  -- Sum `hordered σ` over all `σ : Equiv.Perm (Fin K)` and apply `card_disjointCycleRoots`.
  have htotal :
      (Nat.factorial i : ℝ) *
        (∑ σ : Equiv.Perm (Fin K), ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) =
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) *
        ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K),
          ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun σ _ => hordered σ, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun len hlen => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hsum_card :
        (∑ σ : Equiv.Perm (Fin K),
          (@Finset.filter (Fin i → Fin K)
            (fun x => IsDisjointCycleRoots (fun r => (len r).val) σ x)
            (Classical.decPred _) Finset.univ).card) =
        (@Finset.filter (Equiv.Perm (Fin K) × (Fin i → Fin K))
          (fun p => IsDisjointCycleRoots (fun r => (len r).val) p.1 p.2)
          (Classical.decPred _) Finset.univ).card := by
      simp only [Finset.card_filter]
      rw [← Finset.sum_product']
      rfl
    have hlen_pos : ∀ r : Fin i, 1 ≤ (len r).val := fun r => by
      have := (Finset.mem_Icc.mp (len r).property).1; omega
    have hlen_sum : ∑ r : Fin i, (len r).val ≤ Fintype.card (Fin K) := by
      rw [Fintype.card_fin]; exact (Finset.mem_filter.mp hlen).2
    have hroots := card_disjointCycleRoots (α := Fin K) (fun r => (len r).val) hlen_pos hlen_sum
    rw [← Nat.cast_sum, hsum_card, hroots, Fintype.card_perm, Fintype.card_fin]
  have h1 : (∑ σ : Equiv.Perm (Fin K),
      ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) =
      ((Nat.factorial i : ℝ)⁻¹) * (Fintype.card (Equiv.Perm (Fin K)) : ℝ) *
        ∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K),
          ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
    have := congrArg (fun x => (Nat.factorial i : ℝ)⁻¹ * x) htotal
    rw [← mul_assoc, inv_mul_cancel₀ hifact_pos.ne', one_mul, ← mul_assoc] at this
    exact this
  rw [h1]
  field_simp [hKfact_pos.ne']

/-- **Exponential MGF of total tested cycle length**:
for `1 ≤ a ≤ b`, `𝔼[exp(testedTotalLen σ a b / b)] ≤ exp(exp 1)`. -/
theorem expect_exp_testedTotalLen_div_le {K a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ σ : Equiv.Perm (Fin K), Real.exp ((testedTotalLen σ a b : ℝ) / (b : ℝ))) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    Real.exp (Real.exp 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : ℕ → ℝ := fun j => Real.exp ((j : ℝ) / (b : ℝ)) - 1
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j => by
    dsimp only [w]
    linarith [Real.one_le_exp (div_nonneg (Nat.cast_nonneg j) hb_pos.le)]
  -- Expand `exp(T / b) = ∏ C ∈ testedCycles σ a b, (1 + w C.card)`.
  have hexpand : ∀ σ : Equiv.Perm (Fin K),
      Real.exp ((testedTotalLen σ a b : ℝ) / (b : ℝ)) =
        ∑ i ∈ Finset.range (K + 1),
          ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card := by
    intro σ
    rw [testedTotalLen_eq_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    simp_rw [← div_eq_mul_inv]
    have hprod : ∏ C ∈ testedCycles σ a b, Real.exp ((C.card : ℝ) / (b : ℝ)) =
        ∏ C ∈ testedCycles σ a b, (1 + w C.card) :=
      Finset.prod_congr rfl fun C _ => by dsimp only [w]; ring
    rw [hprod, Finset.prod_one_add]
    have hle_K : (testedCycles σ a b).card ≤ K := by
      have h1 : (testedCycles σ a b).card ≤ (permCycles σ).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (permCycles σ).card ≤ K := by
        unfold permCycles
        calc (Finset.univ.image (permCycle σ)).card ≤ (Finset.univ : Finset (Fin K)).card :=
              Finset.card_image_le
          _ = K := by simp
      omega
    -- Partition `powerset` by cardinality `i ∈ range (K + 1)`.
    have hps : (testedCycles σ a b).powerset =
        (Finset.range (K + 1)).biUnion fun i => (testedCycles σ a b).powersetCard i := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro hS
        exact ⟨S.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_card hS) hle_K), hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    rw [hps, Finset.sum_biUnion]
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  simp_rw [hexpand]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  let W : ℝ := ∑ j ∈ Finset.Icc a b, (w j / (j : ℝ))
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ => div_nonneg (hw_nn j) (Nat.cast_nonneg j)
  -- Bound each `i`-th term by `W ^ i / i!`.
  have hterm_le : ∀ i ∈ Finset.range (K + 1),
      (∑ σ : Equiv.Perm (Fin K),
          ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
      W ^ i / (Nat.factorial i : ℝ) := by
    intro i _
    rw [expect_cycle_subsets_eq ha w, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdrop :
        (∑ len ∈ (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
            (fun len => ∑ r : Fin i, (len r).val ≤ K),
          ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ))) ≤
        ∑ len : Fin i → Finset.Icc a b,
          ∏ r : Fin i, (w (len r).val / ((len r).val : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun len _ _ => ?_
      exact Finset.prod_nonneg fun r _ => div_nonneg (hw_nn _) (Nat.cast_nonneg _)
    refine le_trans hdrop (le_of_eq ?_)
    have hprod := (Fintype.prod_sum (fun (_ : Fin i) (j : Finset.Icc a b) =>
      w j.val / (j.val : ℝ))).symm
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_coe_sort (Finset.Icc a b) (fun j => w j / (j : ℝ))
  -- Bound `W ≤ Real.exp 1` using `exp x - 1 ≤ exp 1 * x` for `x ∈ [0, 1]`.
  have hW_le : W ≤ Real.exp 1 := by
    have hexp_sec : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ Real.exp 1 * x := by
      intro x hx0 hx1
      let g : ℝ → ℝ := fun t => Real.exp 1 * t - (Real.exp t - 1)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp 1 - Real.exp t) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp 1 * s) (Real.exp 1) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.exp 1)
        have h2 : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t) t :=
          (Real.hasDerivAt_exp t).sub_const 1
        exact h1.fun_sub h2
      have hmono : MonotoneOn g (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv]
            have ht1 : t ≤ 1 := (interior_subset ht).2
            linarith [Real.exp_le_exp.mpr ht1])
      have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0] at hge
      dsimp only [g] at hge
      linarith
    calc W = ∑ j ∈ Finset.Icc a b, (w j / (j : ℝ)) := rfl
      _ ≤ ∑ _j ∈ Finset.Icc a b, (Real.exp 1 / (b : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1 := hexp_sec ((j : ℝ) / (b : ℝ)) (div_nonneg hj_pos.le hb_pos.le)
            ((div_le_one hb_pos).mpr (Nat.cast_le.mpr hjb))
          rw [div_le_div_iff₀ hj_pos hb_pos]
          dsimp only [w]
          have h2 : (Real.exp ((j : ℝ) / (b : ℝ)) - 1) * (b : ℝ) ≤ Real.exp 1 * (j : ℝ) := by
            have := mul_le_mul_of_nonneg_right h1 hb_pos.le
            rwa [mul_div_assoc', div_mul_cancel₀ _ hb_pos.ne'] at this
          linarith
      _ = ((Finset.Icc a b).card : ℝ) * (Real.exp 1 / (b : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (Real.exp 1 / (b : ℝ)) := by
          have hc : (Finset.Icc a b).card ≤ b := by rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
      _ = Real.exp 1 := mul_div_cancel₀ _ hb_pos.ne'
  calc (∑ i ∈ Finset.range (K + 1),
          (∑ σ : Equiv.Perm (Fin K),
            ∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ S, w C.card) /
            (Fintype.card (Equiv.Perm (Fin K)) : ℝ))
      ≤ ∑ i ∈ Finset.range (K + 1), W ^ i / (Nat.factorial i : ℝ) := Finset.sum_le_sum hterm_le
    _ ≤ Real.exp W := Real.sum_le_exp_of_nonneg hW_nn (K + 1)
    _ ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr hW_le

/-- **Exact factorial moments of the tested cycle count**:
for `1 ≤ a`, `i * b ≤ K`, and `λ = ∑ j ∈ Icc a b, 1 / j`,
`𝔼[Nat.choose (testedCycles σ a b).card i] = λ ^ i / i!`. -/
theorem expect_choose_testedCount_eq {K i a b : ℕ} (ha : 1 ≤ a) (hib : i * b ≤ K) :
    (∑ σ : Equiv.Perm (Fin K), (Nat.choose (testedCycles σ a b).card i : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
    (∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)) ^ i / (Nat.factorial i : ℝ) := by
  have h1 := expect_cycle_subsets_eq (K := K) (i := i) (a := a) (b := b) ha (fun _ => (1 : ℝ))
  have hlhs : ∀ σ : Equiv.Perm (Fin K),
      (∑ S ∈ (testedCycles σ a b).powersetCard i, ∏ _C ∈ S, (1 : ℝ)) =
        (Nat.choose (testedCycles σ a b).card i : ℝ) := fun σ => by
    simp [Finset.card_powersetCard]
  simp_rw [hlhs] at h1
  rw [h1, div_eq_inv_mul]
  congr 1
  have hall : (Finset.univ : Finset (Fin i → Finset.Icc a b)).filter
      (fun len => ∑ r : Fin i, (len r).val ≤ K) = Finset.univ := by
    ext len
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    calc ∑ r : Fin i, (len r).val
        ≤ ∑ _r : Fin i, b := Finset.sum_le_sum fun r _ => (Finset.mem_Icc.mp (len r).property).2
      _ = i * b := by simp
      _ ≤ K := hib
  rw [hall]
  simp only [one_div]
  have hprod : (∑ len : Fin i → Finset.Icc a b, ∏ r : Fin i, ((len r).val : ℝ)⁻¹) =
      ∏ _r : Fin i, ∑ j : Finset.Icc a b, ((j.val : ℝ)⁻¹) :=
    (Fintype.prod_sum (fun (_ : Fin i) (j : Finset.Icc a b) => ((j.val : ℝ)⁻¹))).symm
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Finset.sum_coe_sort (Finset.Icc a b) (fun j => (j : ℝ)⁻¹)

/-- **Algebraic Bonferroni upper bound**: for every `N, m : ℕ` with `Even m` and every `u ∈ [0, 1]`,
`(1 - u) ^ N ≤ ∑ i ∈ range (m + 1), (-1) ^ i * C(N, i) * u ^ i`. -/
theorem bonferroni_pow_one_sub_le (N m : ℕ) (hm : Even m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) ^ N ≤
      ∑ i ∈ Finset.range (m + 1), ((-1 : ℝ) ^ i * (Nat.choose N i : ℝ) * u ^ i) := by
  induction N with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ']
    have hzero : ∀ i ∈ Finset.range m,
        (-1 : ℝ) ^ (i + 1) * (Nat.choose 0 (i + 1) : ℝ) * u ^ (i + 1) = 0 := fun i _ => by simp
    rw [Finset.sum_eq_zero hzero, zero_add]
    simp
  | succ N ih =>
    rw [pow_succ', Finset.sum_range_succ']
    have hstep :
        (∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (N + 1) (k + 1) : ℝ) * u ^ (k + 1)) =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (Nat.choose N (k + 1) : ℝ) * u ^ (k + 1)) -
        u * (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) * u ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ', pow_succ']
      ring
    rw [hstep]
    have hsplit1 :
        (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose N i : ℝ) * u ^ i) =
        (∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ (k + 1) * (Nat.choose N (k + 1) : ℝ) * u ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ']
      simp
    have hsplit2 :
        (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose N i : ℝ) * u ^ i) =
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) * u ^ k) +
          (-1 : ℝ) ^ m * (Nat.choose N m : ℝ) * u ^ m :=
      Finset.sum_range_succ _ m
    have hnegeven : (-1 : ℝ) ^ m = 1 := hm.neg_one_pow
    have hcomb :
        (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (Nat.choose N (k + 1) : ℝ) * u ^ (k + 1)) -
          u * (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) * u ^ k) +
          (-1 : ℝ) ^ 0 * (Nat.choose (N + 1) 0 : ℝ) * u ^ 0 =
        (1 - u) * (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose N i : ℝ) * u ^ i) +
          (Nat.choose N m : ℝ) * u ^ (m + 1) := by
      have h12 : (∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose N (k + 1) : ℝ) * u ^ (k + 1)) + 1 =
          (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose N i : ℝ) * u ^ i) := hsplit1.symm
      rw [hnegeven] at hsplit2
      have hum : u ^ (m + 1) = u * u ^ m := pow_succ' u m
      rw [hum]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul] at hsplit2 ⊢
      nlinarith
    rw [hcomb]
    have hnonneg : 0 ≤ (Nat.choose N m : ℝ) * u ^ (m + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - u by linarith)
    linarith

/-- **Alternating exponential Taylor bound**: for every `x ≥ 0` and every `m : ℕ` with `Even m`,
`∑ i ∈ range (m + 1), (-x) ^ i / i! ≤ exp (-x) + x ^ (m + 1) / (m + 1)!`. -/
theorem sum_neg_pow_div_factorial_le (m : ℕ) (hm : Even m) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range (m + 1), (-x) ^ i / (Nat.factorial i : ℝ)) ≤
      Real.exp (-x) + x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  -- Prove by induction on `k` that for `f k t := ∑ i ∈ range (k+1), (-t)^i/i! - exp(-t)`:
  -- if `Even k`, `0 ≤ f k t ≤ t^(k+1)/(k+1)!`; if `Odd k`, `-t^(k+1)/(k+1)! ≤ f k t ≤ 0`.
  let f : ℕ → ℝ → ℝ := fun k t =>
    (∑ i ∈ Finset.range (k + 1), (-t) ^ i / (Nat.factorial i : ℝ)) - Real.exp (-t)
  have hf0 : ∀ k, f k 0 = 0 := fun k => by
    dsimp only [f]
    rw [Finset.sum_range_succ']
    have hz : ∀ i ∈ Finset.range k, (-0 : ℝ) ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) = 0 :=
      fun i _ => by simp
    rw [Finset.sum_eq_zero hz]
    simp
  have hf_deriv : ∀ k t, HasDerivAt (f (k + 1)) (-(f k t)) t := by
    intro k t
    have hsum : HasDerivAt
        (fun s => ∑ i ∈ Finset.range (k + 2), (-s) ^ i / (Nat.factorial i : ℝ))
        (-(∑ i ∈ Finset.range (k + 1), (-t) ^ i / (Nat.factorial i : ℝ))) t := by
      have hterm : ∀ i : ℕ, HasDerivAt (fun s => (-s) ^ i / (Nat.factorial i : ℝ))
          (if i = 0 then 0 else -((-t) ^ (i - 1) / (Nat.factorial (i - 1) : ℝ))) t := by
        intro i
        cases i with
        | zero => simp [hasDerivAt_const]
        | succ n =>
          have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
          have h2 := (h1.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          convert h2 using 1
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn1]
      have htot := HasDerivAt.fun_sum (u := Finset.range (k + 2)) fun i _ => hterm i
      convert htot using 1
      symm
      rw [Finset.sum_range_succ']
      simp [Finset.sum_neg_distrib]
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      convert this using 1
      · funext s; rfl
      · ring
    have hsub := hsum.sub hexp
    convert hsub using 1
    dsimp only [f]; ring
  have hmono_int : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ),
      (∀ t, HasDerivAt g (g' t) t) → g 0 = 0 → (∀ t ≥ 0, 0 ≤ g' t) → ∀ t ≥ 0, 0 ≤ g t := by
    intro g g' hg hg0 hnn t ht
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg s).continuousAt.continuousWithinAt)
        (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg s).deriv]; exact hnn s (le_of_lt (by simpa [interior_Ici] using hs)))
    have := hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    rwa [hg0] at this
  have hpow_deriv : ∀ n t,
      HasDerivAt (fun s : ℝ => s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        (t ^ n / (Nat.factorial n : ℝ)) t := by
    intro n t
    have h := ((hasDerivAt_id t).pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)
    convert h using 1
    · funext s; simp
    · simp only [id, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
  have hind : ∀ k : ℕ, ∀ t ≥ 0,
      (Even k → 0 ≤ f k t ∧ f k t ≤ t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ∧
      (Odd k → -(t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ≤ f k t ∧ f k t ≤ 0) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      have h0 : f 0 t = 1 - Real.exp (-t) := by simp [f]
      rw [h0]
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      constructor
      · linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
      · linarith [Real.add_one_le_exp (-t)]
    | succ k ih =>
      intro t ht
      constructor
      · intro hev
        have hodd : Odd k := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        constructor
        · exact hmono_int (f (k + 1)) (fun s => -f k s) (hf_deriv k) (hf0 (k + 1))
            (fun s hs => by linarith [((ih s hs).2 hodd).2]) t ht
        · have hdiff := hmono_int
            (fun s => s ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) - f (k + 1) s)
            (fun s => s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) + f k s)
            (fun s => by
              have := (hpow_deriv (k + 1) s).fun_sub (hf_deriv k s)
              simpa [sub_neg_eq_add] using this)
            (by simp [hf0])
            (fun s hs => by linarith [((ih s hs).2 hodd).1]) t ht
          linarith
      · intro hodd
        have hev : Even k := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        constructor
        · have hdiff := hmono_int
            (fun s => f (k + 1) s + s ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))
            (fun s => -f k s + s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (fun s => (hf_deriv k s).fun_add (hpow_deriv (k + 1) s))
            (by simp [hf0])
            (fun s hs => by linarith [((ih s hs).1 hev).2]) t ht
          linarith
        · have hneg := hmono_int (fun s => -f (k + 1) s) (fun s => f k s)
            (fun s => by simpa using (hf_deriv k s).fun_neg)
            (by simp [hf0])
            (fun s hs => ((ih s hs).1 hev).1) t ht
          linarith
  have hres := ((hind m x hx).1 hm).2
  dsimp only [f] at hres
  linarith

/-- **Expected geometric factor of tested cycle count**:
for `1 ≤ a`, even `m` with `m * b ≤ K`, `0 ≤ q ≤ 1 / 2`, and `λ = ∑ j ∈ Icc a b, 1 / j`:
`𝔼[(2 * q) ^ N] ≤ exp (-(1 - 2 q) * λ) + ((1 - 2 q) * λ) ^ (m + 1) / (m + 1)!`. -/
theorem expect_two_mul_q_pow_testedCount_le {K a b m : ℕ} (ha : 1 ≤ a) (hm : Even m)
    (hmb : m * b ≤ K) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : 2 * q ≤ 1) :
    let lam : ℝ := ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)
    let u : ℝ := 1 - 2 * q
    (∑ σ : Equiv.Perm (Fin K), (2 * q) ^ (testedCycles σ a b).card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    Real.exp (-u * lam) + (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  intro lam u
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg fun _ _ => by positivity
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hbonf : ∀ σ : Equiv.Perm (Fin K),
      (2 * q) ^ (testedCycles σ a b).card ≤
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (Nat.choose (testedCycles σ a b).card i : ℝ) * u ^ i := fun σ => by
    have h2q : 2 * q = 1 - u := by dsimp only [u]; ring
    rw [h2q]
    exact bonferroni_pow_one_sub_le _ m hm hu0 hu1
  calc (∑ σ : Equiv.Perm (Fin K), (2 * q) ^ (testedCycles σ a b).card) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
      ≤ (∑ σ : Equiv.Perm (Fin K),
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ i * (Nat.choose (testedCycles σ a b).card i : ℝ) * u ^ i) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hbonf σ) hN_pos.le
    _ = ∑ i ∈ Finset.range (m + 1), (-(u * lam)) ^ i / (Nat.factorial i : ℝ) := by
        rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hib : i * b ≤ K := le_trans (Nat.mul_le_mul_right b him) hmb
        have hmom := expect_choose_testedCount_eq (K := K) (i := i) (a := a) (b := b) ha hib
        have hpull :
            (∑ σ : Equiv.Perm (Fin K),
              (-1 : ℝ) ^ i * (Nat.choose (testedCycles σ a b).card i : ℝ) * u ^ i) /
              (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
            (-1 : ℝ) ^ i * u ^ i *
              ((∑ σ : Equiv.Perm (Fin K), (Nat.choose (testedCycles σ a b).card i : ℝ)) /
                (Fintype.card (Equiv.Perm (Fin K)) : ℝ)) := by
          have hrew : ∀ σ : Equiv.Perm (Fin K),
              (-1 : ℝ) ^ i * (Nat.choose (testedCycles σ a b).card i : ℝ) * u ^ i =
                ((-1 : ℝ) ^ i * u ^ i) * (Nat.choose (testedCycles σ a b).card i : ℝ) :=
            fun _ => by ring
          simp_rw [hrew, ← Finset.mul_sum, mul_div_assoc]
        rw [hpull, hmom]
        change (-1 : ℝ) ^ i * u ^ i * (lam ^ i / (Nat.factorial i : ℝ)) =
          (-(u * lam)) ^ i / (Nat.factorial i : ℝ)
        have hneg : (-(u * lam)) ^ i = (-1 : ℝ) ^ i * u ^ i * lam ^ i := by
          rw [neg_pow, mul_pow]; ring
        rw [hneg]; ring
    _ ≤ Real.exp (-(u * lam)) + (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
        sum_neg_pow_div_factorial_le m hm (mul_nonneg hu0 hlam0)
    _ = Real.exp (-u * lam) + (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
        rw [neg_mul]

/-! ### Section 6: Parameter assembly and the centered-bridge persistence theorem -/

private lemma sum_inv_Icc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹) := by
  have hstep : ∀ j : ℕ, 1 ≤ j →
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (j : ℝ)⁻¹ := fun j hj => by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hj1_pos.ne' hj_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    have hrew : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (j : ℝ)⁻¹ := by
      push_cast; field_simp [hj_pos.ne']; ring
    linarith
  have htel : ∀ n : ℕ, a ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ ∑ j ∈ Finset.Icc a n, ((j : ℝ)⁻¹) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      rcases eq_or_lt_of_le han with rfl | hlt
      · simp only [Finset.Icc_self, Finset.sum_singleton]
        exact hstep (n + 1) (by omega)
      · have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc a n := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hstep (n + 1) (by omega)
        linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div hb1_pos.ne' ha_pos.ne']
  exact htel b hab

private lemma sum_inv_Icc_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹) ≤ 1 + Real.log (b : ℝ) := by
  have hsub : ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹) ≤ ∑ j ∈ Finset.Icc 1 b, ((j : ℝ)⁻¹) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha le_rfl) fun _ _ _ => by
      positivity
  refine le_trans hsub ?_
  have hstep : ∀ j : ℕ, 2 ≤ j →
      (j : ℝ)⁻¹ ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := fun j hj => by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at h1
    have hrew : ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 = -((j : ℝ)⁻¹) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; field_simp [hj_pos.ne']; ring
    linarith
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, ((j : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · simp
      · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hstep (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h2
        linarith
  exact htel b (by omega)

/-- Fixed-`σ` conditional band probability bound: when `2 * testedTotalLen σ a b ≤ K`,
averaging over `(πc, πw)` yields at most `1 / |G| + 2 * q⁻¹ * (2 * q) ^ N(σ)`. -/
private theorem per_sigma_band_prob_le {K a b zMin : ℕ} {B₀ c₀ γ q : ℝ}
    (hK2 : 2 ≤ K) (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (c w : Fin K → Plane) (G D : Finset (Fin K)) (hGD : Disjoint G D)
    (hg_pos : 0 < G.card) (hD_ge : c₀ * (K : ℝ) ≤ (D.card : ℝ))
    (hsep : IsSeparatedCore c G D γ)
    (hq_pos : 0 < q) (hq_le_one : q ≤ 1)
    (hq_ge_zMin : ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin : ℝ) + 1) ≤ q)
    (hl_ge_c : 13 / c₀ ≤ Real.log (K : ℝ))
    (ha_ge : (K : ℝ) * (Real.log (K : ℝ)) ^ 2 / (G.card : ℝ) ≤ (a : ℝ))
    (hz_le : (zMin : ℝ) ≤ c₀ * (Real.log (K : ℝ)) ^ 2 / 2)
    (σ : Equiv.Perm (Fin K)) :
    (∑ πw : Equiv.Perm (Fin K),
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
            |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    (if 2 * testedTotalLen σ a b ≤ K then
      1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card
    else 1) := by
  set Pcard : ℕ := Fintype.card (Equiv.Perm (Fin K))
  have hPcard_pos : (0 : ℝ) < (Pcard : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hg_pos_r : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hg_pos
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set l : ℝ := Real.log (K : ℝ)
  have hl_nn : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  by_cases hT : 2 * testedTotalLen σ a b ≤ K
  · simp only [hT, ↓reduceIte]
    let N : ℕ := (testedCycles σ a b).card
    let eC : Fin N ≃ {X : Finset (Fin K) // X ∈ testedCycles σ a b} :=
      ((testedCycles σ a b).equivFin).symm
    let C : Fin N → Finset (Fin K) := fun r => (eC r).val
    have hC_disj : Pairwise fun r₁ r₂ : Fin N => Disjoint (C r₁) (C r₂) := fun r₁ r₂ hne => by
      have h1 : C r₁ ∈ permCycles σ := (Finset.mem_filter.mp (eC r₁).property).1
      have h2 : C r₂ ∈ permCycles σ := (Finset.mem_filter.mp (eC r₂).property).1
      have hneC : C r₁ ≠ C r₂ := fun h => hne (eC.injective (Subtype.ext h))
      exact permCycles_pairwiseDisjoint σ h1 h2 hneC
    have hbiU_eq : Finset.univ.biUnion C = (testedCycles σ a b).biUnion id := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id]
      constructor
      · rintro ⟨r, hr⟩; exact ⟨C r, (eC r).property, hr⟩
      · rintro ⟨X, hX, hu⟩; exact ⟨eC.symm ⟨X, hX⟩, by simpa [C] using hu⟩
    have hT' : 2 * (Finset.univ.biUnion C).card ≤ K := by
      rw [hbiU_eq]; exact hT
    obtain ⟨P⟩ := exists_slotPairing (Finset.univ.biUnion C) hT'
    have hper_w : ∀ πw : Equiv.Perm (Fin K),
        ((@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) ≤
        1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ N := by
      intro πw
      classical
      let E_band := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀
      let E_good := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        (∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)) ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀
      let E_low (r : Fin N) := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        goodPairCount G D πc P (C r) < zMin
      have hband_eq :
          (@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card = E_band.card := by
        refine congrArg Finset.card (Finset.ext fun πc => ?_)
        simp only [E_band, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨θ, hθ, hall⟩; exact ⟨θ, hθ, fun r => hall (C r) (eC r).property⟩
        · rintro ⟨θ, hθ, hall⟩
          exact ⟨θ, hθ, fun X hX => by simpa [C] using hall (eC.symm ⟨X, hX⟩)⟩
      have hsub : E_band ⊆ E_good ∪ Finset.univ.biUnion E_low := by
        intro πc hπc
        by_cases hg : ∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hg, (Finset.mem_filter.mp hπc).2⟩)
        · push Not at hg
          obtain ⟨r, hr⟩ := hg
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
      have hcard_split : (E_band.card : ℝ) ≤
          (E_good.card : ℝ) + ∑ r : Fin N, (E_low r).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le E_good (Finset.univ.biUnion E_low)
        have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin N))) (t := E_low)
        have hnat : E_band.card ≤ E_good.card + ∑ r : Fin N, (E_low r).card := by omega
        exact_mod_cast hnat
      have hgood_le : (E_good.card : ℝ) / (Pcard : ℝ) ≤ 2 * q⁻¹ * (2 * q) ^ N := by
        have h := tested_cycles_good_persist_le C hC_disj P c w G D hγ hsep πw zMin q
          hq_pos hq_le_one hq_ge_zMin
        have hceq : E_good.card = (@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => (∀ r : Fin N, zMin ≤ goodPairCount G D πc P (C r)) ∧
              ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
                |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card :=
          congrArg Finset.card (Finset.ext fun _ => by simp [E_good])
        rw [hceq]; exact h
      have hlow_r : ∀ r : Fin N, ((E_low r).card : ℝ) / (Pcard : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ := by
        intro r
        have hC_len : a ≤ (C r).card := (Finset.mem_filter.mp (eC r).property).2.1
        let μ : ℝ := (2 * (C r).card * G.card * D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)
        have hμ_ge : 2 * c₀ * l ^ 2 ≤ μ := by
          have hK1_le : ((K * (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
            have : K * (K - 1) ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left K (Nat.sub_le K 1)
            exact_mod_cast this
          have hK1_pos : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
          have hCr_ge : (K : ℝ) * l ^ 2 / (G.card : ℝ) ≤ ((C r).card : ℝ) :=
            le_trans ha_ge (Nat.cast_le.mpr hC_len)
          have h1 : (K : ℝ) * l ^ 2 ≤ ((C r).card : ℝ) * (G.card : ℝ) :=
            (div_le_iff₀ hg_pos_r).mp hCr_ge
          have hnum : 2 * c₀ * l ^ 2 * (K : ℝ) ^ 2 ≤
              2 * ((C r).card : ℝ) * (G.card : ℝ) * (D.card : ℝ) := by
            calc 2 * c₀ * l ^ 2 * (K : ℝ) ^ 2
                = 2 * ((K : ℝ) * l ^ 2) * (c₀ * (K : ℝ)) := by ring
              _ ≤ 2 * (((C r).card : ℝ) * (G.card : ℝ)) * (D.card : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hD_ge
                    (by positivity) (by positivity)
              _ = 2 * ((C r).card : ℝ) * (G.card : ℝ) * (D.card : ℝ) := by ring
          dsimp only [μ]
          rw [le_div_iff₀ hK1_pos]
          exact le_trans (mul_le_mul_of_nonneg_left hK1_le (by positivity)) hnum
        have hz_le_μ : (zMin : ℝ) ≤ μ / 4 := by linarith
        have hsub_low : E_low r ⊆ (@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => (goodPairCount G D πc P (C r) : ℝ) < μ / 4)
            (Classical.decPred _) Finset.univ) := by
          intro πc hπc
          simp only [E_low, Finset.mem_filter, Finset.mem_univ, true_and] at hπc ⊢
          have hlt : (goodPairCount G D πc P (C r) : ℝ) < (zMin : ℝ) := Nat.cast_lt.mpr hπc
          linarith
        have htail := goodPair_lower_tail_le hK2 P hGD
          (Finset.subset_biUnion_of_mem C (Finset.mem_univ r))
        have h1 : ((E_low r).card : ℝ) / (Pcard : ℝ) ≤ Real.exp (-μ / 13) :=
          le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_low))
            hPcard_pos.le) htail
        have h2 : Real.exp (-μ / 13) ≤ ((K : ℝ) ^ 2)⁻¹ := by
          have hexp_eq : ((K : ℝ) ^ 2)⁻¹ = Real.exp (-2 * l) := by
            rw [show -2 * l = -(2 * Real.log (K : ℝ)) by dsimp only [l]; ring, Real.exp_neg,
              show 2 * Real.log (K : ℝ) = Real.log ((K : ℝ) ^ 2) by
                rw [Real.log_pow]; push_cast; ring,
              Real.exp_log (by positivity)]
          rw [hexp_eq]
          refine Real.exp_le_exp.mpr ?_
          have hcl : 13 ≤ c₀ * l := by linarith [(div_le_iff₀ hc₀).mp hl_ge_c]
          have hcl2 : 13 * l ≤ c₀ * l ^ 2 := by
            have := mul_le_mul_of_nonneg_right hcl hl_nn
            linarith
          linarith
        exact le_trans h1 h2
      have hN_le_K : N ≤ K := by
        have h1 : (testedCycles σ a b).card ≤ (permCycles σ).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (permCycles σ).card ≤ K := by
          unfold permCycles
          calc (Finset.univ.image (permCycle σ)).card ≤ (Finset.univ : Finset (Fin K)).card :=
                Finset.card_image_le
            _ = K := by simp
        omega
      have hsum_low : (∑ r : Fin N, ((E_low r).card : ℝ)) / (Pcard : ℝ) ≤ 1 / (G.card : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
        calc ∑ r : Fin N, ((E_low r).card : ℝ) / (Pcard : ℝ)
            ≤ ∑ _r : Fin N, ((K : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun r _ => hlow_r r
          _ = (N : ℝ) * ((K : ℝ) ^ 2)⁻¹ := by simp
          _ ≤ (K : ℝ) * ((K : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN_le_K) (by positivity)
          _ = 1 / (K : ℝ) := by field_simp [hK_pos_r.ne']
          _ ≤ 1 / (G.card : ℝ) := by
              have hgK : G.card ≤ K := by simpa using Finset.card_le_univ G
              exact one_div_le_one_div_of_le hg_pos_r (Nat.cast_le.mpr hgK)
      rw [hband_eq]
      have hdiv_split := div_le_div_of_nonneg_right hcard_split hPcard_pos.le
      rw [add_div] at hdiv_split
      push_cast at hdiv_split
      linarith
    calc (∑ πw : Equiv.Perm (Fin K),
            ((@Finset.filter (Equiv.Perm (Fin K))
                (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
                  |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
                (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ)) / (Pcard : ℝ)
        ≤ (∑ _πw : Equiv.Perm (Fin K), (1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ N)) /
            (Pcard : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun πw _ => hper_w πw) hPcard_pos.le
      _ = 1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hPcard_pos.ne']
  · simp only [hT, ↓reduceIte]
    have h1 : ∀ πw : Equiv.Perm (Fin K),
        ((@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) ≤ 1 := fun πw => by
      rw [div_le_one hPcard_pos]
      have hle : (@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
            |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card ≤ Pcard := by
        simpa [Pcard] using Finset.card_le_univ _
      exact_mod_cast hle
    calc _ ≤ (∑ _πw : Equiv.Perm (Fin K), (1 : ℝ)) / (Pcard : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun πw _ => h1 πw) hPcard_pos.le
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hPcard_pos.ne']

/-- Remainder arithmetic bound `(u * lam) ^ (m + 1) / (m + 1)! ≤ (K ^ 2)⁻¹`. -/
private lemma bonferroni_rem_le {K m : ℕ} {u lam : ℝ}
    (hK_pos : (0 : ℝ) < (K : ℝ)) (hu_nn : 0 ≤ u) (hu_le : u ≤ 1)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 2 * Real.log (K : ℝ))
    (hm_ge : 20 * Real.log (K : ℝ) ≤ (m : ℝ)) :
    (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ := by
  set l : ℝ := Real.log (K : ℝ)
  have hfact_bound :
      (((m + 1 : ℕ) : ℝ) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ) ≤
        Real.exp ((m + 1 : ℕ) : ℝ) := by
    have hterm := Finset.single_le_sum (f := fun i => ((m + 1 : ℕ) : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))
    exact le_trans hterm (Real.sum_le_exp_of_nonneg (by positivity) (m + 2))
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hstep1 :
      (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
        (Real.exp 1 * (u * lam) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
    have h1 : (Real.exp 1) ^ (m + 1) = Real.exp ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [div_pow, mul_pow (Real.exp 1) (u * lam), h1, div_le_div_iff₀ hfac_pos (pow_pos hm1_pos _)]
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hfac_pos).mp hfact_bound)
      (pow_nonneg (mul_nonneg hu_nn hlam_nn) (m + 1))
    linarith
  have hbase_le : Real.exp 1 * (u * lam) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-1) := by
    have he_le : Real.exp 1 ≤ 256 / 81 := by
      have hq : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have hq_inv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
        rw [Real.exp_neg] at hq
        have hpos := Real.exp_pos (1 / 4 : ℝ)
        have := mul_le_mul_of_nonneg_right hq hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hq_inv 4
      have he4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he4] at hpow
      linarith [show (4 / 3 : ℝ) ^ 4 = 256 / 81 by norm_num]
    have hsq_lt : Real.exp 1 * Real.exp 1 ≤ 10 := by nlinarith [Real.exp_pos 1]
    have h1 : Real.exp 1 * (u * lam) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp 1 / 10 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]
      have hulam : u * lam ≤ 2 * l := by nlinarith
      have hm1_ge : 20 * l ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [Real.exp_pos 1]
    have h2 : Real.exp 1 / 10 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 10),
        ← mul_le_mul_iff_right₀ (Real.exp_pos 1), ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos 1).ne', one_mul]
      exact hsq_lt
    exact le_trans h1 h2
  have hpow_le : (Real.exp 1 * (u * lam) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
      (Real.exp (-1)) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) hbase_le (m + 1)
  have hexp_neg : (Real.exp (-1)) ^ (m + 1) ≤ ((K : ℝ) ^ 2)⁻¹ := by
    rw [← Real.exp_natCast_mul]
    have hexp_eq : ((K : ℝ) ^ 2)⁻¹ = Real.exp (-2 * l) := by
      rw [show -2 * l = -(2 * Real.log (K : ℝ)) by dsimp only [l]; ring, Real.exp_neg,
        show 2 * Real.log (K : ℝ) = Real.log ((K : ℝ) ^ 2) by
          rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    rw [hexp_eq]
    refine Real.exp_le_exp.mpr ?_
    have hl_nn : 0 ≤ l := by linarith
    push_cast; linarith
  exact le_trans hstep1 (le_trans hpow_le hexp_neg)

/-- Main exponential arithmetic bound `exp (-(1 - 2q) * lam) ≤ exp (4 * A) * (400 * l^3 / g)`. -/
private lemma bonferroni_main_le {K a b g : ℕ} {A l q lam : ℝ}
    (hK_pos : (0 : ℝ) < (K : ℝ)) (hg_pos : (0 : ℝ) < (g : ℝ)) (hgK : (g : ℝ) ≤ (K : ℝ))
    (hA_pos : 0 < A) (hl_ge_10 : 10 ≤ l) (ha_pos : 1 ≤ a)
    (hq_eq : q = A / l) (hlam_le : lam ≤ 2 * l)
    (hlam_ge : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ lam)
    (ha_lt : (a : ℝ) < (K : ℝ) * l ^ 2 / (g : ℝ) + 1)
    (hb1_gt : (K : ℝ) / (200 * l) < ((b + 1 : ℕ) : ℝ)) :
    Real.exp (-(1 - 2 * q) * lam) ≤ Real.exp (4 * A) * (400 * l ^ 3 / (g : ℝ)) := by
  have hl0 : l ≠ 0 := by linarith
  have h2qlam : 2 * q * lam ≤ 4 * A := by
    rw [hq_eq]
    calc 2 * (A / l) * lam ≤ 2 * (A / l) * (2 * l) :=
          mul_le_mul_of_nonneg_left hlam_le (by positivity)
      _ = 4 * A := by field_simp [hl0]; norm_num
  have hexp1 : Real.exp (-(1 - 2 * q) * lam) ≤ Real.exp (4 * A) * Real.exp (-lam) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hexp2 : Real.exp (-lam) ≤ (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by
    have h1 : Real.exp (-lam) ≤ Real.exp (-Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have hb1_pos_r : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.exp (-Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ))) = (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hb1_pos_r ha_pos_r), inv_div]
    exact le_trans h1 h2.le
  have ha_le : (a : ℝ) ≤ 2 * ((K : ℝ) * l ^ 2 / (g : ℝ)) := by
    have hge1 : 1 ≤ (K : ℝ) * l ^ 2 / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos, one_mul]
      have hl2 : 1 ≤ l ^ 2 := by nlinarith
      nlinarith
    linarith
  have hratio_le : (a : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ 400 * l ^ 3 / (g : ℝ) := by
    calc (a : ℝ) / ((b + 1 : ℕ) : ℝ)
        ≤ (2 * ((K : ℝ) * l ^ 2 / (g : ℝ))) / ((K : ℝ) / (200 * l)) :=
          div_le_div₀ (by positivity) ha_le (by positivity) hb1_gt.le
      _ = 400 * l ^ 3 / (g : ℝ) := by
          field_simp [hK_pos.ne', hg_pos.ne', hl0]; ring
  exact le_trans hexp1 (mul_le_mul_of_nonneg_left (le_trans hexp2 hratio_le) (Real.exp_pos _).le)

/-- **Centered-Bridge Persistence Estimate**:
for fixed `B₀, c₀, γ > 0`, there exists `C > 0` depending only on `(B₀, c₀, γ)` such that for
every `K ≥ 1`, arbitrary labeled vectors `c w : Fin K → Plane` (uniformly in `w` and all vector
magnitudes), and disjoint core label sets `G, D ⊆ Fin K` with `|G| ≥ 1`, `|D| ≥ c₀ K`, and
`IsSeparatedCore c G D γ` (either orientation), the probability that some `θ ∈ [0, 1]` puts every
projected prefix sum `S_j` (`0 ≤ j ≤ K`) of the centered bridge at most `B₀` satisfies
`bridgePersistProb c w B₀ ≤ C * (1 + Real.log K) ^ 4 / |G|`. -/
theorem centered_bridge_persistence {B₀ c₀ γ : ℝ} (_hB₀ : 0 < B₀) (hc₀ : 0 < c₀) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ} (_hK : 1 ≤ K) (c w : Fin K → Plane)
      (G D : Finset (Fin K)),
      Disjoint G D →
      1 ≤ G.card →
      c₀ * (K : ℝ) ≤ (D.card : ℝ) →
      IsSeparatedCore c G D γ →
      bridgePersistProb c w B₀ ≤ C * (1 + Real.log (K : ℝ)) ^ 4 / (G.card : ℝ) := by
  let M : ℝ := ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ)
  have hM_ge : 1 ≤ M := by
    dsimp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor (2 * B₀ / γ))]
  have hM_pos : 0 < M := by linarith
  let A : ℝ := M * Real.sqrt (2 / c₀)
  have hA_pos : 0 < A := mul_pos hM_pos (Real.sqrt_pos.mpr (by positivity))
  let L₀ : ℝ := max 10 (max (4 * A) (13 / c₀))
  let K₀ : ℕ := max 1000000 (Nat.ceil (Real.exp L₀))
  let C : ℝ := (K₀ : ℝ) + 400 + Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K hK c w G D hGD hg_pos hD_ge hsep
  set l : ℝ := Real.log (K : ℝ)
  have hl_nn : 0 ≤ l := Real.log_nonneg (by exact_mod_cast hK)
  have h1l4_ge : 1 ≤ (1 + l) ^ 4 := one_le_pow₀ (by linarith)
  have hg_pos_r : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hg_pos
  have hprob_le_one : bridgePersistProb c w B₀ ≤ 1 := by
    unfold bridgePersistProb
    have hcard_le : (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
        (fun p => bridgePersistEvent c w B₀ p.1 p.2) (Classical.decPred _) Finset.univ).card ≤
        (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
      calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))).card :=
            Finset.card_le_univ _
        _ = (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
            rw [Finset.card_univ, Fintype.card_prod, sq]
    have hden_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2) := by
      have : 0 < Fintype.card (Equiv.Perm (Fin K)) := Fintype.card_pos_iff.mpr ⟨1⟩
      positivity
    rw [div_le_one hden_pos]
    exact_mod_cast hcard_le
  -- Small `K < K₀`: trivial from `bridgePersistProb ≤ 1 ≤ C / G.card`.
  by_cases hK_small : K < K₀
  · have hg_lt : (G.card : ℝ) ≤ (K₀ : ℝ) := by
      have : G.card ≤ K := by simpa using Finset.card_le_univ G
      exact_mod_cast (le_of_lt (lt_of_le_of_lt this hK_small))
    have h1 : 1 ≤ C * (1 + l) ^ 4 / (G.card : ℝ) := by
      rw [le_div_iff₀ hg_pos_r, one_mul]
      have hK0_le_C : (K₀ : ℝ) ≤ C := by
        have hrest : 0 ≤ 400 + Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A := by
          positivity
        dsimp only [C]; linarith
      nlinarith
    exact le_trans hprob_le_one h1
  push Not at hK_small
  have hK_ge_mil : 1000000 ≤ K := le_trans (le_max_left _ _) hK_small
  have hK_ge_exp : Real.exp L₀ ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hK_small))
  have hl_ge_L₀ : L₀ ≤ l := by
    have := Real.log_le_log (Real.exp_pos L₀) hK_ge_exp
    rwa [Real.log_exp] at this
  have hl_ge_10 : 10 ≤ l := le_trans (le_max_left _ _) hl_ge_L₀
  have hl_ge_4A : 4 * A ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl_ge_L₀
  have hl_ge_c : 13 / c₀ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl_ge_L₀
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Show `400 * l ≤ K`, hence `2 ≤ K / (200 * l)`.
  have h400l_le_K : 400 * l ≤ (K : ℝ) := by
    have hsqrt_ge : 1000 ≤ Real.sqrt (K : ℝ) := by
      have h1000 : (1000 : ℝ) = Real.sqrt (1000000 : ℝ) := by
        rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1000]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge_mil)
    have hlog_sqrt : l = 2 * Real.log (Real.sqrt (K : ℝ)) := by
      have hsq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos_r.le
      calc l = Real.log (Real.sqrt (K : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (K : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt (K : ℝ)) ≤ Real.sqrt (K : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hK_pos_r)]
    have hsq_K : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
      Real.mul_self_sqrt hK_pos_r.le
    nlinarith
  -- Choose length window `[a, b]`.
  set a : ℕ := Nat.ceil ((K : ℝ) * l ^ 2 / (G.card : ℝ))
  set b : ℕ := Nat.floor ((K : ℝ) / (200 * l))
  have ha_pos : 1 ≤ a := by
    have hpos : 0 < (K : ℝ) * l ^ 2 / (G.card : ℝ) := by positivity
    exact Nat.ceil_pos.mpr hpos
  have hb_ge_2 : 2 ≤ (K : ℝ) / (200 * l) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hb_pos : 1 ≤ b := by
    have : 2 ≤ b := Nat.le_floor hb_ge_2
    omega
  -- If `b < a`, then `g < 400 * l^3 ≤ 400 * (1 + l)^4` and the bound `≤ 1` suffices.
  by_cases hab : b < a
  · have hratio : (K : ℝ) / (400 * l) < (K : ℝ) * l ^ 2 / (G.card : ℝ) := by
      have ha_gt : (b : ℝ) < (K : ℝ) * l ^ 2 / (G.card : ℝ) := by
        by_contra hle; push Not at hle
        have : a ≤ b := Nat.ceil_le.mpr hle
        omega
      have hb_ge : (K : ℝ) / (200 * l) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (K : ℝ) / (400 * l) ≤ (K : ℝ) / (200 * l) - 1 := by
        have h1 : (K : ℝ) / (200 * l) = 2 * ((K : ℝ) / (400 * l)) := by ring
        linarith
      linarith
    have hg_lt : (G.card : ℝ) < 400 * l ^ 3 := by
      rw [div_lt_div_iff₀ (by positivity) hg_pos_r] at hratio
      have : (K : ℝ) * (G.card : ℝ) < (K : ℝ) * (400 * l ^ 3) := by linarith
      nlinarith
    have h400_le_C : 400 ≤ C := by
      have hrest :
          0 ≤ (K₀ : ℝ) + Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A := by
        positivity
      dsimp only [C]; linarith
    have hl3_le : l ^ 3 ≤ (1 + l) ^ 4 := by nlinarith
    have h1 : 1 ≤ C * (1 + l) ^ 4 / (G.card : ℝ) := by
      rw [le_div_iff₀ hg_pos_r, one_mul]; nlinarith
    exact le_trans hprob_le_one h1
  push Not at hab
  -- Main regime: `K₀ ≤ K` and `1 ≤ a ≤ b`.
  -- Transfer via `bridgePersistProb_le_testedCycleBandProb`.
  have htrans := bridgePersistProb_le_testedCycleBandProb hK c w B₀
    (fun σ => testedCycles σ a b) (fun σ => Finset.filter_subset _ _)
  set Pcard : ℕ := Fintype.card (Equiv.Perm (Fin K))
  have hPcard_pos : (0 : ℝ) < (Pcard : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  -- Express the triple filter cardinality as a sum over `σ`, then `πw`, then `πc`.
  have htriple_sum :
      ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles p.1 a b,
            |proj2D θ (∑ i ∈ C, centeredBlockVec c w p.2.1 p.2.2 i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) / ((Pcard : ℝ) ^ 3) =
      (∑ σ : Equiv.Perm (Fin K),
        (∑ πw : Equiv.Perm (Fin K),
          ((@Finset.filter (Equiv.Perm (Fin K))
              (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
                |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
              (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ)) / (Pcard : ℝ)) /
        (Pcard : ℝ) := by
    have h1 :
        ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
            (fun p => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles p.1 a b,
              |proj2D θ (∑ i ∈ C, centeredBlockVec c w p.2.1 p.2.2 i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ σ : Equiv.Perm (Fin K), ∑ πw : Equiv.Perm (Fin K),
          ((@Finset.filter (Equiv.Perm (Fin K))
              (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
                |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
              (Classical.decPred _) Finset.univ).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_prod_type_right]
    rw [h1]
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun πw _ => ?_
    congr 1
    rw [← mul_inv, ← mul_inv]
    congr 1
    ring
  -- Define `q := A / l` and `zMin := ⌊c₀ * l^2 / 2⌋`.
  set q : ℝ := A / l
  have hq_pos : 0 < q := div_pos hA_pos (by linarith)
  have h2q_le : 2 * q ≤ 1 / 2 := by
    dsimp only [q]
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hq_le_one : q ≤ 1 := by linarith
  set zMin : ℕ := Nat.floor (c₀ * l ^ 2 / 2)
  have hq_ge_zMin : M / Real.sqrt ((zMin : ℝ) + 1) ≤ q := by
    have hgt : c₀ * l ^ 2 / 2 < (zMin : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsqrt_le : Real.sqrt (c₀ * l ^ 2 / 2) ≤ Real.sqrt ((zMin : ℝ) + 1) :=
      Real.sqrt_le_sqrt hgt.le
    have hsqrt_eq : M / Real.sqrt (c₀ * l ^ 2 / 2) = q := by
      dsimp only [q, A]
      have h1 : Real.sqrt (c₀ * l ^ 2 / 2) = l / Real.sqrt (2 / c₀) := by
        rw [show c₀ * l ^ 2 / 2 = l ^ 2 / (2 / c₀) by field_simp [hc₀.ne'],
          Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl_nn]
      rw [h1, div_div_eq_mul_div]
    rw [← hsqrt_eq]
    exact div_le_div_of_nonneg_left hM_pos.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  -- Bound the inner `(πc, πw)` probability for each fixed `σ` via `per_sigma_band_prob_le`.
  have hper_sigma : ∀ σ : Equiv.Perm (Fin K),
      (∑ πw : Equiv.Perm (Fin K),
        ((@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ)) / (Pcard : ℝ) ≤
      (if 2 * testedTotalLen σ a b ≤ K then
        1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card
      else 1) := fun σ =>
    per_sigma_band_prob_le (by omega : 2 ≤ K) hc₀ hγ c w G D hGD hg_pos hD_ge hsep
      hq_pos hq_le_one hq_ge_zMin hl_ge_c (Nat.le_ceil _) (Nat.floor_le (by positivity)) σ
  -- Combine `htrans`, `htriple_sum`, and `hper_sigma` by splitting the `σ` average into
  -- `Pr[2 * T > K] + 1 / g + 2 * q⁻¹ * 𝔼[(2 * q) ^ N]`.
  have hsplit_sigma :
      bridgePersistProb c w B₀ ≤
        ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) +
        1 / (G.card : ℝ) +
        2 * q⁻¹ *
          ((∑ σ : Equiv.Perm (Fin K), (2 * q) ^ (testedCycles σ a b).card) / (Pcard : ℝ)) := by
    have hpt : ∀ σ : Equiv.Perm (Fin K),
        (if 2 * testedTotalLen σ a b ≤ K then
          1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card
        else 1) ≤
        (if ¬ 2 * testedTotalLen σ a b ≤ K then (1 : ℝ) else 0) +
        1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card := fun σ => by
      have hnn1 : 0 ≤ 1 / (G.card : ℝ) := by positivity
      have hnn2 : 0 ≤ 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card := by positivity
      by_cases hT : 2 * testedTotalLen σ a b ≤ K
      · simp only [hT, not_true_eq_false, ↓reduceIte, zero_add, le_rfl]
      · simp only [hT, not_false_eq_true, ↓reduceIte]; linarith
    have hsum1 : bridgePersistProb c w B₀ ≤
        (∑ σ : Equiv.Perm (Fin K),
          ((if ¬ 2 * testedTotalLen σ a b ≤ K then (1 : ℝ) else 0) +
            1 / (G.card : ℝ) + 2 * q⁻¹ * (2 * q) ^ (testedCycles σ a b).card)) / (Pcard : ℝ) := by
      refine le_trans htrans ?_
      rw [htriple_sum]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun σ _ => le_trans (hper_sigma σ) (hpt σ)) hPcard_pos.le
    refine le_trans hsum1 (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    have hpartA :
        (∑ σ : Equiv.Perm (Fin K), if ¬2 * testedTotalLen σ a b ≤ K then (1 : ℝ) else 0) =
        ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬2 * testedTotalLen σ a b ≤ K)
            (Classical.decPred _) Finset.univ).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    have hpartB :
        (∑ _σ : Equiv.Perm (Fin K), (1 : ℝ) / (G.card : ℝ)) / (Pcard : ℝ) = 1 / (G.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hPcard_pos.ne']
    rw [hpartA, hpartB]
  -- Term 1: `Pr[2 * T > K] ≤ exp(exp 1) / G.card`.
  have hterm1 :
      ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
          (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) ≤
      Real.exp (Real.exp 1) / (G.card : ℝ) := by
    have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hb_le : (b : ℝ) ≤ (K : ℝ) / (200 * l) := Nat.floor_le (by positivity)
    have hK_div_2b : 100 * l ≤ (K : ℝ) / (2 * (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hb_le (show 0 ≤ 200 * l by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      linarith
    have hmarkov :
        ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
            (Classical.decPred _) Finset.univ).card : ℝ) * Real.exp ((K : ℝ) / (2 * (b : ℝ))) ≤
        ∑ σ : Equiv.Perm (Fin K), Real.exp ((testedTotalLen σ a b : ℝ) / (b : ℝ)) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ _ => ?_
      split_ifs with hgt
      · rw [Nat.cast_zero, zero_mul]
        exact (Real.exp_pos _).le
      · rw [Nat.cast_one, one_mul]
        refine Real.exp_le_exp.mpr ?_
        have hT_gt : (K : ℝ) < 2 * (testedTotalLen σ a b : ℝ) := by
          have : K < 2 * testedTotalLen σ a b := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) hb_pos_r]
        nlinarith
    have hmgf := expect_exp_testedTotalLen_div_le (K := K) ha_pos hab
    have hprob :
        ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) ≤
        Real.exp (Real.exp 1) * Real.exp (-(100 * l)) := by
      have h1 :
          ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
              (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) *
            Real.exp ((K : ℝ) / (2 * (b : ℝ))) ≤ Real.exp (Real.exp 1) := by
        rw [div_mul_eq_mul_div]
        exact le_trans (div_le_div_of_nonneg_right hmarkov hPcard_pos.le) hmgf
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((K : ℝ) / (2 * (b : ℝ))))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
      refine le_trans h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le)
    have hexp_100 : Real.exp (-(100 * l)) ≤ 1 / (G.card : ℝ) := by
      have h1 : Real.exp (-(100 * l)) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-l) = 1 / (K : ℝ) := by
        rw [Real.exp_neg, Real.exp_log hK_pos_r, one_div]
      have hgK : G.card ≤ K := by simpa using Finset.card_le_univ G
      exact le_trans h1 (h2 ▸ one_div_le_one_div_of_le hg_pos_r (Nat.cast_le.mpr hgK))
    have h3 := le_trans hprob (mul_le_mul_of_nonneg_left hexp_100 (Real.exp_pos _).le)
    rwa [mul_one_div] at h3
  -- Term 3: `2 * q⁻¹ * 𝔼[(2 * q) ^ N]` via `expect_two_mul_q_pow_testedCount_le`.
  let m : ℕ := 2 * Nat.ceil (10 * l)
  have hm_even : Even m := ⟨Nat.ceil (10 * l), by dsimp only [m]; ring⟩
  have hm_ge : 20 * l ≤ (m : ℝ) := by
    have h1 : 10 * l ≤ (Nat.ceil (10 * l) : ℝ) := Nat.le_ceil _
    dsimp only [m]; push_cast; linarith
  have hm_le : (m : ℝ) ≤ 22 * l := by
    have h1 : (Nat.ceil (10 * l) : ℝ) < 10 * l + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [m]; push_cast; linarith
  have hmb : m * b ≤ K := by
    have hb_le : (b : ℝ) ≤ (K : ℝ) / (200 * l) := Nat.floor_le (by positivity)
    have hprod : (m : ℝ) * (b : ℝ) ≤ (K : ℝ) := by
      calc (m : ℝ) * (b : ℝ) ≤ (22 * l) * ((K : ℝ) / (200 * l)) :=
            mul_le_mul hm_le hb_le (Nat.cast_nonneg b) (by positivity)
        _ = (22 / 200 : ℝ) * (K : ℝ) := by field_simp [show l ≠ 0 by linarith]
        _ ≤ (K : ℝ) := by linarith
    exact_mod_cast hprod
  have hbonf := expect_two_mul_q_pow_testedCount_le (K := K) ha_pos hm_even hmb hq_pos.le
    (by linarith : 2 * q ≤ 1)
  set lam : ℝ := ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)
  set u : ℝ := 1 - 2 * q
  have hlam_le : lam ≤ 2 * l := by
    have h1 := sum_inv_Icc_le_one_add_log ha_pos hab
    have hb_le_K : (b : ℝ) ≤ (K : ℝ) := by
      have hbl : (b : ℝ) ≤ (K : ℝ) / (200 * l) := Nat.floor_le (by positivity)
      have hdiv : (K : ℝ) / (200 * l) ≤ (K : ℝ) :=
        div_le_self hK_pos_r.le (by linarith)
      linarith
    have hlog_b : Real.log (b : ℝ) ≤ l :=
      Real.log_le_log (Nat.cast_pos.mpr hb_pos) hb_le_K
    linarith
  have hlam_ge : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ lam := sum_inv_Icc_ge_log ha_pos hab
  -- Bound `exp (-u * lam) ≤ exp (4 * A) * (400 * l^3 / g)`.
  have hexp_main : Real.exp (-u * lam) ≤ Real.exp (4 * A) * (400 * l ^ 3 / (G.card : ℝ)) := by
    have hgK : (G.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show G.card ≤ K by simpa using Finset.card_le_univ G)
    have hb1_gt : (K : ℝ) / (200 * l) < ((b + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((K : ℝ) / (200 * l))
      push_cast; exact this
    exact bonferroni_main_le hK_pos_r hg_pos_r hgK hA_pos hl_ge_10 ha_pos rfl
      hlam_le hlam_ge (Nat.ceil_lt_add_one (by positivity)) hb1_gt
  -- Bound `(u * lam) ^ (m + 1) / (m + 1)! ≤ (K : ℝ)⁻¹ ^ 2`.
  have hrem_le : (u * lam) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ :=
    bonferroni_rem_le hK_pos_r (by dsimp only [u]; linarith) (by dsimp only [u]; linarith)
      (Finset.sum_nonneg fun _ _ => by positivity) hlam_le hm_ge
  -- Final arithmetic assembly!
  have hterm3 :
      2 * q⁻¹ * ((∑ σ : Equiv.Perm (Fin K), (2 * q) ^ (testedCycles σ a b).card) / (Pcard : ℝ)) ≤
      (800 * Real.exp (4 * A) / A) * l ^ 4 / (G.card : ℝ) + (2 / A) / (G.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hbonf (add_le_add hexp_main hrem_le))
      (show 0 ≤ 2 * q⁻¹ by positivity)
    have hqinv : 2 * q⁻¹ = 2 * l / A := by dsimp only [q]; rw [inv_div]; ring
    rw [hqinv, mul_add] at h1
    have hpart1 : (2 * l / A) * (Real.exp (4 * A) * (400 * l ^ 3 / (G.card : ℝ))) =
        (800 * Real.exp (4 * A) / A) * l ^ 4 / (G.card : ℝ) := by
      field_simp [hA_pos.ne', hg_pos_r.ne']; ring
    have hpart2 : (2 * l / A) * ((K : ℝ) ^ 2)⁻¹ ≤ (2 / A) / (G.card : ℝ) := by
      have hl_le_K : l ≤ (K : ℝ) := by linarith [Real.log_le_sub_one_of_pos hK_pos_r]
      have hgK : (G.card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show G.card ≤ K by simpa using Finset.card_le_univ G)
      calc (2 * l / A) * ((K : ℝ) ^ 2)⁻¹
          ≤ (2 * (K : ℝ) / A) * ((K : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hA_pos.le)
              (by positivity)
        _ = (2 / A) / (K : ℝ) := by field_simp [hA_pos.ne', hK_pos_r.ne']
        _ ≤ (2 / A) / (G.card : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hg_pos_r hgK
    rw [hqinv]
    exact le_trans h1 (by linarith)
  have htot : bridgePersistProb c w B₀ ≤
      (Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A) * (1 + l) ^ 4 /
        (G.card : ℝ) := by
    have hl4_le : l ^ 4 ≤ (1 + l) ^ 4 := pow_le_pow_left₀ hl_nn (by linarith) 4
    have hcoef_nn : 0 ≤ 800 * Real.exp (4 * A) / A := by positivity
    have hscale :
        Real.exp (Real.exp 1) / (G.card : ℝ) + 1 / (G.card : ℝ) +
          (800 * Real.exp (4 * A) / A) * l ^ 4 / (G.card : ℝ) + (2 / A) / (G.card : ℝ) ≤
        (Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A) * (1 + l) ^ 4 /
          (G.card : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hg_pos_r.le
      have h2A : 0 ≤ 2 / A := by positivity
      have he1 : 0 ≤ Real.exp (Real.exp 1) := (Real.exp_pos _).le
      have hmul1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) * (1 + l) ^ 4 :=
        le_mul_of_one_le_right he1 h1l4_ge
      have hmul2 : (1 : ℝ) ≤ 1 * (1 + l) ^ 4 := by linarith
      have hmul3 : (800 * Real.exp (4 * A) / A) * l ^ 4 ≤
          (800 * Real.exp (4 * A) / A) * (1 + l) ^ 4 :=
        mul_le_mul_of_nonneg_left hl4_le hcoef_nn
      have hmul4 : 2 / A ≤ (2 / A) * (1 + l) ^ 4 := le_mul_of_one_le_right h2A h1l4_ge
      linarith
    linarith
  have hC_ge : Real.exp (Real.exp 1) + 1 + 800 * Real.exp (4 * A) / A + 2 / A ≤ C := by
    dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) K₀]
  exact le_trans htot (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hg_pos_r.le)

end Rwd
