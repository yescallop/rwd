/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.RangeRetaining
public import Rwd.TwoThirds.Main

/-!
# Triple-Contracted Marked Supporting Chord Bound and `O(n^(-2/3) (1 + log n)^(7/3))`

This module formalizes the unconditional `O(n^(-2/3) (1 + log n)^(7/3))` upper bound for the
Randomly Walked Dog problem (Wave 55B), shaving a full `(1 + log n)^(2/3)` factor off
`Rwd.maxTreatProb_le_two_thirds`:

1. **Triple-contracted marked supporting chord bound**
   (`StepList.prob_simple_hasMarkedSupportingChord_le_contracted`,
   `StepList.prob_simple_hasMarkedSupportingChord_le_exp`,
   `StepList.prob_simple_hasMarkedSupportingChord_le_div`):
   for a general-position step list `s : StepList n` (`n ≥ 24`) and any marked set
   `J : Finset (Fin n)`, contracting `t₀ = n / 12` triples retains both forward chord endpoints
   for at least `n - 6 * t₀` cyclic shifts, yielding
   `Pr(IsSimpleWalk π ∧ HasMarkedSupportingChord J π) ≤ (24 |J| L / n) * exp(-B / (20 n^2))`.
   Combined with `|J| * (k n / 6) ≤ B` and `β exp(-β / 20) ≤ 8`, this eliminates an entire `L`
   factor from Term 2 (`≤ 1152 L / k` instead of `216 L^2 / k`).
2. **Unconditional `O(n^(-2/3) (1 + log n)^(7/3))` master theorems**
   (`maxTreatProb_le_twoThirds_sevenThirds`, `StepList.treatProb_le_twoThirds_sevenThirds`):
   re-optimizing the five-term bound with `t = ⌈n^(2/3) / L^(4/3)⌉` and `h = ⌈n^(1/3) L^(11/6)⌉`
   proves `s.treatProb ≤ maxTreatProb n ≤ C * n^(-2/3) * (1 + log n)^(7/3)` for all `n ≥ 3`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Triple-contracted marked supporting chord bound -/

namespace StepList

open Classical in
/-- **Triple-Contracted Marked Supporting Chord Bound**: for any general-position step list
`s : StepList n`, marked set `J : Finset (Fin n)`, and contraction count `t₀ ≥ 1` with
`6 * t₀ < n`, letting `N = n - 2 * t₀`,
`Pr(IsSimpleWalk π ∧ HasMarkedSupportingChord J π)` is at most
`(n / (n - 6 t₀)) * ((2 |J| + 4 |J| H_{N - 2}) / (N - 1)) * exp(-65 t₀ B / (54 n (n-1) (n-2)))`,
where `B = s.badTripleCount`. -/
theorem prob_simple_hasMarkedSupportingChord_le_contracted {n t₀ : ℕ} (ht1 : 1 ≤ t₀)
    (ht6 : 6 * t₀ < n) (s : StepList n) (hgp : s.IsGeneralPosition) (J : Finset (Fin n)) :
    let N : ℕ := n - 2 * t₀
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π).card : ℝ) / (n.factorial : ℝ) ≤
      (n : ℝ) / ((n - 6 * t₀ : ℕ) : ℝ) *
        ((2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) *
        Real.exp (-(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  intro N
  have hn7 : 7 ≤ n := by omega
  have ht : 3 * t₀ ≤ n := by omega
  have hN5 : 5 ≤ N := by dsimp [N]; omega
  have hN3 : 3 ≤ N := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  let S_sc : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π
  let GoodQuad (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin N))
      (g : Fin t₀ → Equiv.Perm (Fin 3)) (r : Fin n) : Prop :=
    let σ := π * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r
    s.IsSimpleWalk σ ∧
    ∃ p q : Fin n,
      p ≠ q ∧
      σ p ∈ J ∧ σ ((finRotate n)⁻¹ q) ∈ J ∧
      3 * t₀ ≤ (layoutBase ht τ (p + r)).val ∧
      3 * t₀ ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val ∧
      ((∀ j : Fin n, j ≠ p → j ≠ q →
        det2 (s.waypoint σ q.val - s.waypoint σ p.val)
          (s.waypoint σ j.val - s.waypoint σ p.val) < 0) ∨
       (∀ j : Fin n, j ≠ p → j ≠ q →
        0 < det2 (s.waypoint σ q.val - s.waypoint σ p.val)
          (s.waypoint σ j.val - s.waypoint σ p.val)))
  -- Step 1: Lower bound — every `σ ∈ S_sc` survives at least `n - 6 * t₀` cyclic shifts `r`.
  have hLHS :
      (n - 6 * t₀) * N.factorial * 6 ^ t₀ * S_sc.card ≤
        ∑ π : Equiv.Perm (Fin n),
          ∑ τ : Equiv.Perm (Fin N),
            ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
    have hreidx : ∀ (τ : Equiv.Perm (Fin N)) (g : Fin t₀ → Equiv.Perm (Fin 3)),
        (n - 6 * t₀) * S_sc.card ≤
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
      let TripleSlots : Finset (Fin n) :=
        Finset.univ.filter fun x : Fin n ↦ (layoutBase ht τ x).val < 3 * t₀
      have hTS_card : TripleSlots.card = 3 * t₀ := by
        have : TripleSlots.card = (Finset.range (3 * t₀)).card := by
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
      have hper_σ : ∀ σ ∈ S_sc,
          n - 6 * t₀ ≤ (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card := by
        intro σ hσ
        obtain ⟨hsimp, p, q, hpq, hpJ, hqJ, hsup⟩ := (Finset.mem_filter.mp hσ).2
        let e₁ : Fin n := p
        let e₂ : Fin n := (finRotate n)⁻¹ q
        let BadR : Finset (Fin n) :=
          TripleSlots.image (fun x ↦ x - e₁) ∪ TripleSlots.image (fun x ↦ x - e₂)
        have hBadR_le : BadR.card ≤ 6 * t₀ := by
          have h1 := Finset.card_union_le
            (TripleSlots.image (fun x ↦ x - e₁)) (TripleSlots.image (fun x ↦ x - e₂))
          have hi1 : (TripleSlots.image (fun x ↦ x - e₁)).card ≤ 3 * t₀ :=
            le_trans Finset.card_image_le hTS_card.le
          have hi2 : (TripleSlots.image (fun x ↦ x - e₂)).card ≤ 3 * t₀ :=
            le_trans Finset.card_image_le hTS_card.le
          dsimp only [BadR]; omega
        have hGood_sub : Finset.univ \ BadR ⊆
            Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r := by
          intro r hr
          have hr_not : r ∉ BadR := (Finset.mem_sdiff.mp hr).2
          have h1 : 3 * t₀ ≤ (layoutBase ht τ (p + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p + r,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)
            dsimp [e₁]; abel
          have h2 : 3 * t₀ ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(finRotate n)⁻¹ q + r,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)
            dsimp [e₂]; abel
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hσ_eq :
              σ * (e r)⁻¹ * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r = σ := by
            dsimp only [e]; group
          dsimp only [GoodQuad]
          rw [hσ_eq]
          exact ⟨hsimp, p, q, hpq, hpJ, hqJ, h1, h2, hsup⟩
        calc n - 6 * t₀ ≤ n - BadR.card := Nat.sub_le_sub_left hBadR_le n
          _ = (Finset.univ \ BadR).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hGood_sub
      calc (n - 6 * t₀) * S_sc.card
          = ∑ _σ ∈ S_sc, (n - 6 * t₀) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ S_sc,
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_sum hper_σ
        _ ≤ ∑ σ : Equiv.Perm (Fin n),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hcard_G : Fintype.card (Fin t₀ → Equiv.Perm (Fin 3)) = 6 ^ t₀ := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; norm_num
    have hcard_N : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hsum_comm :
        (∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card) =
        ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
    rw [hsum_comm]
    calc (n - 6 * t₀) * N.factorial * 6 ^ t₀ * S_sc.card
        = ∑ _τ : Equiv.Perm (Fin N), ∑ _g : Fin t₀ → Equiv.Perm (Fin 3),
            (n - 6 * t₀) * S_sc.card := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_G, hcard_N, smul_eq_mul]
            ring
      _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card :=
          Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hreidx τ g
  -- Step 2: Upper bound for each fixed `π`: factor into contracted chord on `τ` and
  -- local bad-triple avoidance on `g`.
  let Mbound : ℝ :=
    (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hH_nn : 0 ≤ harmonicSum (N - 2) := by
    unfold harmonicSum
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hM_nonneg : 0 ≤ Mbound := by
    dsimp only [Mbound]
    have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (by positivity) hN1_pos.le
  have hRHS_per_π : ∀ π : Equiv.Perm (Fin n),
      ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
      ((6 : ℝ) ^ t₀ * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
    intro π
    let sCon : StepList N := contractStepList ht (by omega) s hgp π
    let JCon : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N ↦
        t₀ ≤ u.val ∧ π ⟨2 * t₀ + u.val, by have := u.isLt; omega⟩ ∈ J
    have hJCon_le : JCon.card ≤ J.card := by
      refine Finset.card_le_card_of_injOn
        (fun u : Fin N ↦ π ⟨2 * t₀ + u.val, by have := u.isLt; omega⟩) ?_ ?_
      · intro u hu
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.2
      · intro u₁ _ u₂ _ heq
        have hv := congrArg Fin.val (π.injective heq)
        dsimp at hv
        exact Fin.ext (by omega)
    let GoodTau : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun τ ↦
      sCon.HasMarkedSupportingChord JCon τ
    let GoodG : Finset (Fin t₀ → Equiv.Perm (Fin 3)) := Finset.univ.filter fun g ↦
      ∀ rb : Fin t₀, ¬ s.IsBadTripleOrder
        ((π * StepList.permBlock ht g) ⟨3 * rb.val, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 1, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 2, by omega⟩)
    have hQuad_imp : ∀ τ g r, GoodQuad π τ g r → τ ∈ GoodTau ∧ g ∈ GoodG := by
      intro τ g r hq
      obtain ⟨hsimp, p, q, hpq, hpJ, hqJ, hp_sing, hq_sing, hsup⟩ := hq
      let σ₀ : Equiv.Perm (Fin n) := π * StepList.permBlock ht g * layoutBase ht τ
      let σ : Equiv.Perm (Fin n) := σ₀ * Equiv.addRight r
      have hsimp₀ : s.IsSimpleWalk σ₀ := (isSimpleWalk_comp_addRight s σ₀ r).mp hsimp
      constructor
      · obtain ⟨a, ha_ge, ha_pos⟩ := layoutBase_singleton_of_ge ht τ (p + r) hp_sing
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
              have h2 := unitPos_le_n ht τ (show c.val + 1 ≤ n - 2 * t₀ by omega)
              have h3 := unitPos_succ_fin τ c
              have hw : 1 ≤ unitWidth t₀ (τ c) := by unfold unitWidth; split_ifs <;> omega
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
          have h2 := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t₀ by omega)
          have hw : 1 ≤ unitWidth t₀ (τ j) := by unfold unitWidth; split_ifs <;> omega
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
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp ha_ge, ?_⟩
          have h1 := (layoutBase_singleton ht τ a ha_ge).2
          have ha_fin : (⟨unitPos τ a.val, (layoutBase_singleton ht τ a ha_ge).1⟩ : Fin n) =
              p + r := Fin.ext ha_pos.symm
          have h2 : σ p = π ⟨2 * t₀ + (τ a).val, by have := (τ a).isLt; omega⟩ := by
            change π (StepList.permBlock ht g (layoutBase ht τ (p + r))) = _
            rw [← ha_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
          rwa [← h2]
        have hcb : (finRotate N)⁻¹ c = b := by
          dsimp only [c]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        have hτb_mem : τ ((finRotate N)⁻¹ c) ∈ JCon := by
          rw [hcb]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hb_ge, ?_⟩
          have h1 := (layoutBase_singleton ht τ b hb_ge).2
          have hb_fin : (⟨unitPos τ b.val, (layoutBase_singleton ht τ b hb_ge).1⟩ : Fin n) =
              (finRotate n)⁻¹ q + r := Fin.ext hb_pos.symm
          have h2 : σ ((finRotate n)⁻¹ q) =
              π ⟨2 * t₀ + (τ b).val, by have := (τ b).isLt; omega⟩ := by
            change π (StepList.permBlock ht g (layoutBase ht τ ((finRotate n)⁻¹ q + r))) = _
            rw [← hb_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
          rwa [← h2]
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
          have hmap_ne : ∀ j : Fin N, j ≠ a → j ≠ c →
              (-r + ⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) ≠ p ∧
              (-r + ⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) ≠ q := fun j hja hjc ↦ by
            refine ⟨fun h ↦ hja ((unitPos_strictMono τ).injective ?_),
              fun h ↦ hjc ((unitPos_strictMono τ).injective ?_)⟩
            · have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                  ⟨unitPos τ a.val, hpos_lt a⟩ := by
                have := congrArg (fun x : Fin n ↦ x + r) (h.trans hpa.symm)
                simpa using this
              exact congrArg Fin.val h1
            · have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                  ⟨unitPos τ c.val, hpos_lt c⟩ := by
                have := congrArg (fun x : Fin n ↦ x + r) (h.trans hqc.symm)
                simpa using this
              exact congrArg Fin.val h1
          rcases hsup with hneg | hpos
          · refine Or.inl fun j hja hjc ↦ ?_
            rw [hwp_rel c, hwp_rel a, hwp_rel j, hpa, hqc,
              sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
            exact hneg _ (hmap_ne j hja hjc).1 (hmap_ne j hja hjc).2
          · refine Or.inr fun j hja hjc ↦ ?_
            rw [hwp_rel c, hwp_rel a, hwp_rel j, hpa, hqc,
              sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
            exact hpos _ (hmap_ne j hja hjc).1 (hmap_ne j hja hjc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c, hac, hτa_mem, hτb_mem, hsupp_con⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun rb ↦ ?_⟩
        let j : Fin N := τ.symm ⟨rb.val, by omega⟩
        have hτj : τ j = ⟨rb.val, by omega⟩ := Equiv.apply_symm_apply τ _
        have hj_lt : (τ j).val < t₀ := by rw [hτj]; exact rb.isLt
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
        (∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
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
      calc _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
                if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0 :=
            Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hterm τ g
        _ = ∑ τ ∈ GoodTau, ∑ _g ∈ GoodG, n := by
            have h1 : ∀ τ : Equiv.Perm (Fin N),
                (∑ g : Fin t₀ → Equiv.Perm (Fin 3),
                  if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0) =
                if τ ∈ GoodTau then ∑ _g ∈ GoodG, n else 0 := fun τ ↦ by
              by_cases hτ : τ ∈ GoodTau <;> simp [hτ]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext τ; simp
        _ = n * GoodTau.card * GoodG.card := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
    have hTau_card : (GoodTau.card : ℝ) ≤ (N.factorial : ℝ) * Mbound := by
      have hres := sCon.card_hasMarkedSupportingChord_le hN3 JCon
      have hJ_r : (JCon.card : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJCon_le
      have hfrac_le :
          (2 * (JCon.card : ℝ) + 4 * (JCon.card : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1) ≤
          Mbound := by
        dsimp only [Mbound]
        apply div_le_div_of_nonneg_right _ hN1_pos.le
        nlinarith [hH_nn]
      exact le_trans hres (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
    have hG_card : (GoodG.card : ℝ) ≤ (6 : ℝ) ^ t₀ * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
      s.card_block_avoid_le ht π
    calc ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ)
        ≤ (n : ℝ) * (GoodTau.card : ℝ) * (GoodG.card : ℝ) := by exact_mod_cast hnat_bound
      _ ≤ (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
            ((6 : ℝ) ^ t₀ * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTau_card (by positivity)) hG_card
            (by positivity) (by positivity)
  -- Step 3: Sum over `π` via `sum_two_thirds_pow_badBlockCount_le` and divide.
  have hsum_exp :
      ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) ≤
        (n.factorial : ℝ) *
          Real.exp (-(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
    simpa [badTripleCount] using s.sum_two_thirds_pow_badBlockCount_le (by omega) ht
  have hcomb :
      ((n - 6 * t₀ : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t₀ * (S_sc.card : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
      ((6 : ℝ) ^ t₀ * ((n.factorial : ℝ) *
        Real.exp (-(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))))) := by
    have hLHS_R :
        ((n - 6 * t₀ : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t₀ * (S_sc.card : ℝ) ≤
        ∑ π : Equiv.Perm (Fin n),
          ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t₀ → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hLHS
      push_cast at h
      simpa [Nat.cast_sum] using h
    calc _ ≤ ∑ π : Equiv.Perm (Fin n),
              (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
              ((6 : ℝ) ^ t₀ * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) :=
          le_trans hLHS_R (Finset.sum_le_sum fun π _ ↦ hRHS_per_π π)
      _ = (n : ℝ) * ((N.factorial : ℝ) * Mbound) *
          ((6 : ℝ) ^ t₀ * ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_exp (by positivity)) (by positivity)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have h6t_pos : (0 : ℝ) < (6 : ℝ) ^ t₀ := by positivity
  have hn6t_pos : (0 : ℝ) < ((n - 6 * t₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 6 * t₀)
  change (S_sc.card : ℝ) / (n.factorial : ℝ) ≤ _
  rw [div_le_iff₀ hfac_pos]
  have h1 :
      ((n - 6 * t₀ : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t₀ * (S_sc.card : ℝ) ≤
      ((n - 6 * t₀ : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t₀ *
        ((n : ℝ) / ((n - 6 * t₀ : ℕ) : ℝ) * Mbound *
          Real.exp (-(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * (n.factorial : ℝ)) := by
    refine le_trans hcomb (le_of_eq ?_)
    field_simp [hn6t_pos.ne']
  exact le_of_mul_le_mul_left h1 (by positivity)

open Classical in
/-- **Exponential Marked Supporting Chord Bound (`t₀ = n / 12`)**: for every `n ≥ 24`,
general-position step list `s : StepList n`, and marked subset `J : Finset (Fin n)`,
`Pr(IsSimpleWalk π ∧ HasMarkedSupportingChord J π) ≤ (24 |J| (1 + log n) / n) * exp(-B / (20 n^2))`
where `B = s.badTripleCount`. -/
theorem prob_simple_hasMarkedSupportingChord_le_exp {n : ℕ} (hn : 24 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) (J : Finset (Fin n)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π).card : ℝ) / (n.factorial : ℝ) ≤
      (24 * (J.card : ℝ) * (1 + Real.log (n : ℝ)) / (n : ℝ)) *
        Real.exp (-(s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2)) := by
  let t₀ : ℕ := n / 12
  have ht1 : 1 ≤ t₀ := by dsimp [t₀]; omega
  have ht6 : 6 * t₀ < n := by dsimp [t₀]; omega
  let N : ℕ := n - 2 * t₀
  have hbase := s.prob_simple_hasMarkedSupportingChord_le_contracted ht1 ht6 hgp J
  dsimp only at hbase
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
  have hratio_le : (n : ℝ) / ((n - 6 * t₀ : ℕ) : ℝ) ≤ 2 := by
    have hpos : (0 : ℝ) < ((n - 6 * t₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 6 * t₀)
    rw [div_le_iff₀ hpos]
    have hnat : n ≤ 2 * (n - 6 * t₀) := by dsimp [t₀]; omega
    exact_mod_cast hnat
  have hN1_ge : (n : ℝ) / 2 ≤ (N : ℝ) - 1 := by
    have hnat : n + 2 ≤ 2 * N := by dsimp [N, t₀]; omega
    have hcast : (n : ℝ) + 2 ≤ 2 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hH_le : harmonicSum (N - 2) ≤ L := by
    refine le_trans (harmonicSum_le_one_add_log (by dsimp [N, t₀]; omega)) ?_
    dsimp only [L]
    linarith [Real.log_le_log
      (show (0 : ℝ) < ((N - 2 : ℕ) : ℝ) by exact_mod_cast (by dsimp [N, t₀]; omega : 0 < N - 2))
      (show ((N - 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast (by dsimp [N, t₀]; omega : N - 2 ≤ n))]
  have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
  have hchord_le :
      (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1) ≤
      12 * (J.card : ℝ) * L / (n : ℝ) := by
    have hnum :
        2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (N - 2) ≤ 6 * (J.card : ℝ) * L := by
      nlinarith
    calc _ ≤ (6 * (J.card : ℝ) * L) / ((n : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hN1_ge
      _ = 12 * (J.card : ℝ) * L / (n : ℝ) := by ring
  have hexp_le :
      Real.exp (-(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
      Real.exp (-(s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hB_nn : (0 : ℝ) ≤ (s.badTripleCount : ℝ) := Nat.cast_nonneg _
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden_pos : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
    have hstep :
        (s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2) ≤
        65 * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have ht_ge : (n : ℝ) ≤ 24 * (t₀ : ℝ) := by
        have hnat : n ≤ 24 * t₀ := by dsimp [t₀]; omega
        exact_mod_cast hnat
      have hprod_le : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h54 : 54 * (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
          20 * 65 * (t₀ : ℝ) * (n : ℝ) ^ 2 := by
        have h1 : 54 * (n : ℝ) ≤ 20 * 65 * (t₀ : ℝ) := by linarith
        exact mul_le_mul h1 hprod_le (by positivity) (by positivity)
      calc (s.badTripleCount : ℝ) * (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
          = (s.badTripleCount : ℝ) * (54 * (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
        _ ≤ (s.badTripleCount : ℝ) * (20 * 65 * (t₀ : ℝ) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h54 hB_nn
        _ = 65 * (t₀ : ℝ) * (s.badTripleCount : ℝ) * (20 * (n : ℝ) ^ 2) := by ring
    have hneg1 : -(65 : ℝ) * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        -(65 * (t₀ : ℝ) * (s.badTripleCount : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
    have hneg2 : -(s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2) =
        -((s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2)) := by ring
    rw [hneg1, hneg2]
    linarith
  have hH_nn : 0 ≤ harmonicSum (N - 2) := by
    unfold harmonicSum; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hprod_pref :
      (n : ℝ) / ((n - 6 * t₀ : ℕ) : ℝ) *
        ((2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) ≤
      24 * (J.card : ℝ) * L / (n : ℝ) := by
    calc _ ≤ 2 * (12 * (J.card : ℝ) * L / (n : ℝ)) :=
          mul_le_mul hratio_le hchord_le (by positivity) (by norm_num)
      _ = 24 * (J.card : ℝ) * L / (n : ℝ) := by ring
  exact le_trans hbase (mul_le_mul hprod_pref hexp_le (Real.exp_pos _).le (by positivity))

open Classical in
/-- **`L`-Saving Marked Supporting Chord Bound**: if `|J| * (k * n / 6) ≤ B` (`k > 0`, `n ≥ 24`),
combining `prob_simple_hasMarkedSupportingChord_le_exp` with `β exp(-β / 20) ≤ 8` yields
`Pr(IsSimpleWalk π ∧ HasMarkedSupportingChord J π) ≤ 1152 * (1 + log n) / k`. -/
theorem prob_simple_hasMarkedSupportingChord_le_div {n : ℕ} (hn : 24 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) (J : Finset (Fin n)) {k : ℝ} (hk : 0 < k)
    (hJ_B : (J.card : ℝ) * (k * (n : ℝ) / 6) ≤ (s.badTripleCount : ℝ)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π).card : ℝ) / (n.factorial : ℝ) ≤
      1152 * ((1 + Real.log (n : ℝ)) / k) := by
  have hbase := s.prob_simple_hasMarkedSupportingChord_le_exp hn hgp J
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
  let β : ℝ := (s.badTripleCount : ℝ) / ((n : ℝ) ^ 2)
  have hβ_nn : 0 ≤ β := by positivity
  have hβ_exp : β * Real.exp (-β / 20) ≤ 8 := by
    have h1 : β / 20 ≤ Real.exp (β / 20 - 1) := by
      have := Real.add_one_le_exp (β / 20 - 1)
      linarith
    have h2 : Real.exp (β / 20 - 1) = Real.exp (β / 20) / Real.exp 1 := Real.exp_sub _ _
    have he_gt : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h3 : β / 20 * Real.exp (-β / 20) ≤ 1 / Real.exp 1 := by
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-β / 20)).le
      have hcancel : Real.exp (β / 20) / Real.exp 1 * Real.exp (-β / 20) = 1 / Real.exp 1 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, show β / 20 + -β / 20 = 0 by ring,
          Real.exp_zero]
      rwa [hcancel] at hmul
    have h4 : 20 / Real.exp 1 ≤ 8 := by
      rw [div_le_iff₀ he_pos]
      linarith
    have h5 : β * Real.exp (-β / 20) ≤ 20 / Real.exp 1 := by
      have hmul20 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 20)
      linarith [show 20 * (β / 20 * Real.exp (-β / 20)) = β * Real.exp (-β / 20) by ring,
        show 20 * (1 / Real.exp 1) = 20 / Real.exp 1 by ring]
    exact le_trans h5 h4
  have hJ_le : (J.card : ℝ) / (n : ℝ) ≤ 6 * β / k := by
    dsimp only [β]
    rw [div_le_div_iff₀ hn_pos hk]
    have hkn : (J.card : ℝ) * k * (n : ℝ) ≤ 6 * (s.badTripleCount : ℝ) := by linarith
    have hrew : 6 * ((s.badTripleCount : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) =
        6 * (s.badTripleCount : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hrew, le_div_iff₀ hn_pos]
    exact hkn
  have hexp_eq : -(s.badTripleCount : ℝ) / (20 * (n : ℝ) ^ 2) = -β / 20 := by
    dsimp only [β]; ring
  refine le_trans hbase ?_
  rw [hexp_eq]
  have hpref_rew : 24 * (J.card : ℝ) * L / (n : ℝ) = 24 * L * ((J.card : ℝ) / (n : ℝ)) := by ring
  rw [hpref_rew]
  calc 24 * L * ((J.card : ℝ) / (n : ℝ)) * Real.exp (-β / 20)
      ≤ 24 * L * (6 * β / k) * Real.exp (-β / 20) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hJ_le (by positivity)) (Real.exp_pos _).le
    _ = 144 * (L / k) * (β * Real.exp (-β / 20)) := by ring
    _ ≤ 144 * (L / k) * 8 := mul_le_mul_of_nonneg_left hβ_exp (by positivity)
    _ = 1152 * (L / k) := by ring

open Classical in
/-- **Simple-Walk Angular-Alternative Reduction**: retains `s.IsSimpleWalk π` inside the marked
supporting-chord term, pairing directly with `prob_simple_hasMarkedSupportingChord_le_div`. -/
theorem treatProb_le_simple_supportingChord_add_two_protectedCorner {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁)
    (hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s.steps i) b₁ ∧ det2 b₀ (s.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s.steps i) ∧ det2 (s.steps i) b₁ = 0)) :
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁
    s.treatProb ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π).card : ℝ) / (n.factorial : ℝ) +
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) / (n.factorial : ℝ) := by
  intro J
  let S_chord : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ s.IsSimpleWalk π ∧ s.HasMarkedSupportingChord J π
  let S_prot : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π
  let S_prot_rev : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦
      s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ (π * reversePerm n)
  have hsub : (Finset.univ.filter s.IsSimpleWalk) ⊆ S_chord ∪ S_prot ∪ S_prot_rev := by
    intro π hπ
    have hsimp : s.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
    rcases s.exists_markedSupportingChord_or_protectedCorner hn hgp hD hno_ray π hsimp with
      h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h3⟩)
  have hrev_card : S_prot_rev.card = S_prot.card := by
    refine Finset.card_bij (fun π _ ↦ π * reversePerm n) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hs, hp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (s.isSimpleWalk_comp_reversePerm π).mpr hs, hp⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hs, hp⟩
      refine ⟨σ * (reversePerm n)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
      · exact (s.isSimpleWalk_comp_reversePerm _).mp (by rwa [mul_assoc, inv_mul_cancel, mul_one])
      · rwa [mul_assoc, inv_mul_cancel, mul_one]
  have hcard_le : (Finset.univ.filter s.IsSimpleWalk).card ≤ S_chord.card + 2 * S_prot.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S_chord ∪ S_prot) S_prot_rev
    have h3 := Finset.card_union_le S_chord S_prot
    omega
  have hprob_eq :
      s.treatProb = ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ) := by
    simp only [treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [hprob_eq]
  calc ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ)
      ≤ ((S_chord.card : ℝ) + 2 * (S_prot.card : ℝ)) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfac_pos.le
        exact_mod_cast hcard_le
    _ = (S_chord.card : ℝ) / (n.factorial : ℝ) + 2 * (S_prot.card : ℝ) / (n.factorial : ℝ) := by
        ring

end StepList

/-! ### Section 2: Core–tail disintegration averaging (self-contained) -/

private lemma cc_cyclicShift_eq_finRotate (n : ℕ) [NeZero n] (x : Fin n) :
    cyclicShift n x = finRotate n x := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [cyclicShift_apply]
    by_cases hlast : x = Fin.last m
    · rw [hlast, finRotate_last]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_last, Fin.val_zero]
      rcases m with _ | m'
      · simp
      · have h1 : (1 : Fin (m' + 2)).val = 1 := by
          change 1 % (m' + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_self]
    · apply Fin.ext
      have hlt : x.val < m := by
        have := x.isLt
        have hne : x.val ≠ m := fun h ↦ hlast (Fin.ext (by simpa [Fin.val_last] using h))
        omega
      rw [coe_finRotate, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), Fin.val_add]
      have h1 : (1 : Fin (m + 1)).val = 1 := by
        change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma cc_addRight_eq_cyclicShift_pow (n : ℕ) [NeZero n] (q : Fin n) :
    Equiv.addRight q = cyclicShift n ^ q.val := by
  have hpow : ∀ (r : ℕ) (x : Fin n), (cyclicShift n ^ r) x = x + Fin.ofNat n r := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
      have h1 : Fin.ofNat n (r + 1) = Fin.ofNat n r + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [h1]; abel
  ext x
  have h1 : (Equiv.addRight q) x = x + q := rfl
  have hq : Fin.ofNat n q.val = q := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt q.isLt])
  rw [h1, hpow q.val x, hq]

private lemma cc_mul_addRight_iff_of_mul_cyclicShift {n : ℕ} [NeZero n]
    (P : Equiv.Perm (Fin n) → Prop)
    (h1 : ∀ π : Equiv.Perm (Fin n), P (π * cyclicShift n) ↔ P π)
    (π : Equiv.Perm (Fin n)) (q : Fin n) :
    P (π * Equiv.addRight q) ↔ P π := by
  rw [cc_addRight_eq_cyclicShift_pow]
  induction q.val generalizing π with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, h1, ih]

private lemma cc_waypoint_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    s.waypoint (π * cyclicShift n) j.val =
      s.waypoint π ((cyclicShift n j).val) - s.steps (π 0) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · have hrot : cyclicShift (m + 1) j = finRotate (m + 1) j := cc_cyclicShift_eq_finRotate _ j
    rw [hrot]
    have hwp_step : ∀ k : ℕ, k ≤ m →
        s.waypoint (π * cyclicShift (m + 1)) k =
          s.waypoint π (k + 1) - s.steps (π 0) := by
      intro k hk
      induction k with
      | zero =>
        have h1 := s.waypoint_succ π 0
        rw [Fin.val_zero, s.waypoint_zero, zero_add] at h1
        rw [s.waypoint_zero, h1]
        ext <;> simp
      | succ r ih =>
        have hr_lt : r < m := by omega
        have hsucc1 := s.waypoint_succ (π * cyclicShift (m + 1)) ⟨r, by omega⟩
        have hsucc2 := s.waypoint_succ π ⟨r + 1, by omega⟩
        dsimp only at hsucc1 hsucc2
        rw [hsucc1, ih (by omega), hsucc2]
        have hcyc_r : cyclicShift (m + 1) ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
          rw [cc_cyclicShift_eq_finRotate]
          apply Fin.ext
          have hne : (⟨r, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        have hstep_eq : (π * cyclicShift (m + 1)) ⟨r, by omega⟩ = π ⟨r + 1, by omega⟩ := by
          rw [Equiv.Perm.coe_mul, Function.comp_apply, hcyc_r]
        rw [hstep_eq]
        ext <;> simp <;> ring
    by_cases hlast : j = Fin.last m
    · rw [hlast, finRotate_last, Fin.val_last, Fin.val_zero, hwp_step m le_rfl,
        s.waypoint_self, s.waypoint_zero]
    · have hlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun h ↦ hlast (Fin.ext (by simpa [Fin.val_last] using h))
        omega
      have hval : (finRotate (m + 1) j).val = j.val + 1 := by
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)]
      rw [hval]
      exact hwp_step j.val hlt.le

private lemma cc_isProtectedExposedCorner_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (b₀ b₁ : Plane) (π : Equiv.Perm (Fin n)) :
    s.IsProtectedExposedCorner b₀ b₁ (π * cyclicShift n) ↔
      s.IsProtectedExposedCorner b₀ b₁ π := by
  have hcyc_eq : cyclicShift n = finRotate n := Equiv.ext (cc_cyclicShift_eq_finRotate n)
  have hcomm : ∀ x : Fin n,
      cyclicShift n ((finRotate n)⁻¹ x) = (finRotate n)⁻¹ (cyclicShift n x) := by
    intro x
    rw [hcyc_eq]
    change finRotate n ((finRotate n).symm x) = (finRotate n).symm (finRotate n x)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
    refine ⟨cyclicShift n pos, d, hd0, hd1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using hu₀
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using hu₁
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hv₀
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hv₁
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using huv
    · intro j hj
      let j' := (cyclicShift n)⁻¹ j
      have hj'_eq : cyclicShift n j' = j := Equiv.apply_symm_apply _ _
      have hj'_ne : j' ≠ pos := fun h ↦ hj (by rw [← hj'_eq, h])
      have hlt := hmin j' hj'_ne
      rw [cc_waypoint_mul_cyclicShift, cc_waypoint_mul_cyclicShift, hj'_eq] at hlt
      have hsub : ∀ p q : Plane, det2 d (p - q) = det2 d p - det2 d q := fun p q ↦ by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsub, hsub] at hlt
      linarith
  · rintro ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
    let pos' := (cyclicShift n)⁻¹ pos
    have hpos'_eq : cyclicShift n pos' = pos := Equiv.apply_symm_apply _ _
    have hprev_eq : cyclicShift n ((finRotate n)⁻¹ pos') = (finRotate n)⁻¹ pos := by
      rw [hcomm, hpos'_eq]
    refine ⟨pos', d, hd0, hd1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq]; exact hu₀
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq]; exact hu₁
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hpos'_eq]; exact hv₀
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hpos'_eq]; exact hv₁
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq, hpos'_eq]; exact huv
    · intro j hj
      have hcj_ne : cyclicShift n j ≠ pos := fun h ↦
        hj ((cyclicShift n).injective (h.trans hpos'_eq.symm))
      have hlt := hmin (cyclicShift n j) hcj_ne
      rw [cc_waypoint_mul_cyclicShift, cc_waypoint_mul_cyclicShift, hpos'_eq]
      have hsub : ∀ p q : Plane, det2 d (p - q) = det2 d p - det2 d q := fun p q ↦ by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsub, hsub]
      linarith

private lemma cc_isFlaggedIncomingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    s.IsFlaggedIncomingCorner u (π * cyclicShift (m + 1)) ↔ s.IsFlaggedIncomingCorner u π := by
  have hadd : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j + 1) = cyclicShift (m + 1) j + 1 := by
    intro j; simp [cyclicShift_apply]
  have hsub : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j - 1) = cyclicShift (m + 1) j - 1 := by
    intro j; simp [cyclicShift_apply]
  constructor
  · rintro ⟨hsimp, j, hj, hcone⟩
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mp hsimp,
      cyclicShift (m + 1) j, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub] using hcone
  · rintro ⟨hsimp, j, hj, hcone⟩
    let j' := (cyclicShift (m + 1))⁻¹ j
    have hj'_eq : cyclicShift (m + 1) j' = j := Equiv.apply_symm_apply _ _
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mpr hsimp,
      j', ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hj'_eq] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub, hj'_eq] using hcone

private lemma cc_isFlaggedOutgoingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    s.IsFlaggedOutgoingCorner u (π * cyclicShift (m + 1)) ↔ s.IsFlaggedOutgoingCorner u π := by
  have hadd : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j + 1) = cyclicShift (m + 1) j + 1 := by
    intro j; simp [cyclicShift_apply]
  have hsub : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j - 1) = cyclicShift (m + 1) j - 1 := by
    intro j; simp [cyclicShift_apply]
  constructor
  · rintro ⟨hsimp, j, hj, hcone⟩
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mp hsimp,
      cyclicShift (m + 1) j, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub] using hcone
  · rintro ⟨hsimp, j, hj, hcone⟩
    let j' := (cyclicShift (m + 1))⁻¹ j
    have hj'_eq : cyclicShift (m + 1) j' = j := Equiv.apply_symm_apply _ _
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mpr hsimp,
      j', ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hj'_eq] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub, hj'_eq] using hcone

private lemma cc_card_weakComp_mul_factorials {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * ((k.factorial : ℝ) ^ 2) =
      (k : ℝ) * (k.factorial : ℝ) * ((n.factorial : ℝ) / (n : ℝ)) := by
  have hcard : (weakComp k (n - k)).card = Nat.choose (n - 1) (k - 1) := by
    rw [card_weakComp hk, show n - k + k - 1 = n - 1 by omega]
  have hch : Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial =
      (n - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    rwa [show n - 1 - (k - 1) = n - k by omega] at this
  have hfac_k : k * (k - 1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ k' => simpa using (Nat.factorial_succ k').symm
  have hfac_n : n * (n - 1).factorial = n.factorial := by
    cases n with
    | zero => omega
    | succ n' => simpa using (Nat.factorial_succ n').symm
  have hnat : (weakComp k (n - k)).card * (n - k).factorial * k.factorial * n =
      k * n.factorial := by
    rw [hcard]
    calc Nat.choose (n - 1) (k - 1) * (n - k).factorial * k.factorial * n
        = Nat.choose (n - 1) (k - 1) * (n - k).factorial * (k * (k - 1).factorial) * n := by
          rw [hfac_k]
      _ = k * (n * (Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial)) := by
          ring
      _ = k * (n * (n - 1).factorial) := by rw [hch]
      _ = k * n.factorial := by rw [hfac_n]
  have hreal : ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) *
      (n : ℝ) = (k : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp [hn_pos.ne']
  nlinarith

set_option maxHeartbeats 400000 in
-- Combines disintegration identity with empty-gap, size-bias, and protected-corner bounds.
open Classical in
private lemma cc_prob_unflaggedProtected_le {C_ret : ℝ} (hC_ret : 0 < C_ret)
    (hret : ∀ {m k K h : ℕ} [NeZero m] [NeZero k], K + 2 = k → 4 ≤ k →
      k < m + 1 → 1 ≤ h → ∀ {C : Finset (Fin (m + 1))}, C.card = k →
      ∀ (s : StepList (m + 1)) (b₀ b₁ : Plane), 0 < det2 b₀ b₁ →
      (∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁) →
      ∀ (W : TaggedWords C k),
      let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x ↦ det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
      let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x ↦ 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
      let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
      (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
      (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) ↦
        s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
        s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
        ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
          s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 +
        ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
          (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)))
    {m k K h j₀ : ℕ} [NeZero m] [NeZero k] (hK : K + 2 = k) (hk4 : 4 ≤ k)
    (hkm : k < m + 1) (hh1 : 1 ≤ h)
    {C : Finset (Fin (m + 1))} (hC : C.card = k) (s : StepList (m + 1))
    (b₀ b₁ : Plane) (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (hj₀_ge : 6 * (k : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) ≤
      (j₀ : ℝ)) :
    let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x ↦ det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
    let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x ↦ 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
    let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
    (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
    (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
      s.IsSimpleWalk π ∧
      s.IsProtectedExposedCorner b₀ b₁ π ∧
      ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨
        s.IsFlaggedOutgoingCorner u π)).card : ℝ) / (((m + 1).factorial : ℕ) : ℝ) ≤
      2 / (((m + 1 : ℕ) : ℝ) ^ 2) +
        C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 +
          ((j₀ : ℝ) / (k : ℝ)) * (16 * (1 + Real.log ((m + 1 : ℕ) : ℝ))) *
            (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 4 / (h : ℝ)) := by
  intro Cminus Cplus F hCm_ge hCp_ge
  let n : ℕ := m + 1
  have hn3 : 3 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hlog_k_le : 1 + Real.log (k : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk1)
      (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hkm.le)]
  have hlog_k_nn : 0 ≤ 1 + Real.log (k : ℝ) := by
    have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    linarith
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun π ↦
    s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π ∧
    ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π)
  have hP_cyc1 : ∀ π : Equiv.Perm (Fin (m + 1)), P (π * cyclicShift (m + 1)) ↔ P π := by
    intro π
    dsimp only [P]
    refine and_congr (s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup (m + 1)))
      (and_congr (cc_isProtectedExposedCorner_mul_cyclicShift s b₀ b₁ π) (not_congr ?_))
    constructor <;> rintro ⟨u, huF, h1 | h2⟩
    · exact ⟨u, huF, Or.inl ((cc_isFlaggedIncomingCorner_mul_cyclicShift s u π).mp h1)⟩
    · exact ⟨u, huF, Or.inr ((cc_isFlaggedOutgoingCorner_mul_cyclicShift s u π).mp h2)⟩
    · exact ⟨u, huF, Or.inl ((cc_isFlaggedIncomingCorner_mul_cyclicShift s u π).mpr h1)⟩
    · exact ⟨u, huF, Or.inr ((cc_isFlaggedOutgoingCorner_mul_cyclicShift s u π).mpr h2)⟩
  have hP_cyc : ∀ (π : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)),
      P (π * Equiv.addRight q) ↔ P π :=
    cc_mul_addRight_iff_of_mul_cyclicShift P hP_cyc1
  have hcard_notC : Fintype.card {x : Fin (m + 1) // x ∉ C} = m + 1 - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC]
  let eTail : Fin (m + 1 - k) ≃ {x : Fin (m + 1) // x ∉ C} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_notC])
  have hcyc_eq := card_filter_mul_eq_of_cyclic_inv C P hP_cyc
  have hdis_eq := sum_comp_tail_assemblePerm_eq hk1 hkm C hC eTail P
  let N_wc : ℕ := (weakComp k (n - k)).card
  have hN_wc_pos : (0 : ℝ) < (N_wc : ℝ) := by
    dsimp only [N_wc]
    rw [card_weakComp hk1]
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k + k - 1)
  have hfac_t_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := by positivity
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hfac_n_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnorm : ((Finset.univ.filter P).card : ℝ) / (n.factorial : ℝ) =
      (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) := by
    have h1 : (k : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        (n : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ) := by
      have h1nat : k * (Finset.univ.filter P).card =
          n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card := by
        rw [← hC]; convert hcyc_eq
      exact_mod_cast h1nat
    have h2 : (k.factorial : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ) =
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) := by
      have h2nat : k.factorial *
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card =
          ∑ c ∈ (weakComp k (n - k)).attach,
            ∑ ρ : Equiv.Perm (Fin (n - k)),
              (Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
                P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card := by
        convert hdis_eq
      exact_mod_cast h2nat
    have h3 := cc_card_weakComp_mul_factorials hk1 hkm
    have hsum_div :
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) =
        (∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ)) /
          ((k.factorial : ℝ) ^ 2) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div, ← h2]
    dsimp only [N_wc]
    have hmul_eq : (k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        (n : ℝ) * ((k.factorial : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ)) := by
      calc (k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ)
          = (k.factorial : ℝ) * ((k : ℝ) * ((Finset.univ.filter P).card : ℝ)) := by ring
        _ = (k.factorial : ℝ) * ((n : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ)) := by
            rw [h1]
        _ = (n : ℝ) * ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ)) := by
            ring
    have h3' : ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
        (n : ℝ) = (k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) := by
      calc ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
            (n : ℝ)
          = ((k : ℝ) * (k.factorial : ℝ) * ((n.factorial : ℝ) / (n : ℝ))) * (n : ℝ) := by rw [h3]
        _ = (k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) := by field_simp [hn_pos.ne']
    have hmul_n : ((Finset.univ.filter P).card : ℝ) *
        (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2) =
        ((k.factorial : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ)) *
          (n.factorial : ℝ) := by
      apply mul_right_cancel₀ hn_pos.ne'
      calc ((Finset.univ.filter P).card : ℝ) *
            (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2) *
            (n : ℝ)
          = ((Finset.univ.filter P).card : ℝ) *
              (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
                (n : ℝ)) := by ring
        _ = ((Finset.univ.filter P).card : ℝ) *
              ((k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by rw [h3']
        _ = ((k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ)) *
              (n.factorial : ℝ) := by ring
        _ = ((n : ℝ) * ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ))) *
              (n.factorial : ℝ) := by rw [hmul_eq]
        _ = ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π 0 ∈ C ∧ P π).card : ℝ)) *
              (n.factorial : ℝ) * (n : ℝ) := by ring
    have hden_ne : (k.factorial : ℝ) ^ 2 *
        (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ)) ≠ 0 := by positivity
    rw [one_div_mul_eq_div, div_div, div_eq_div_iff hfac_n_pos.ne' hden_ne]
    linarith [hmul_n]
  let GoodBound : ℝ := C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 5 +
    ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ))
  have hGood_nn : 0 ≤ GoodBound := by positivity
  have hterm_le : ∀ (c : {c // c ∈ weakComp k (n - k)}) (ρ : Equiv.Perm (Fin (n - k))),
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
        P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      (if j₀ ≤ zeroCount c.val then (1 : ℝ) else 0) + 1 / ((n : ℝ) ^ 2) + GoodBound := by
    intro c ρ
    let W := taggedWordsOfComp C eTail c.property ρ
    by_cases hj : j₀ ≤ zeroCount c.val
    · simp only [hj, ↓reduceIte]
      have hle1 : ((Finset.univ.filter
          fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
          P (W.assemblePerm αβ.1 αβ.2)).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hfac_k_pos)]
        have hcard_univ : Fintype.card ((Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k)) =
            k.factorial ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq
            (by rw [Fintype.card_fin, Fintype.card_coe, hC])), Fintype.card_perm, Fintype.card_fin]
          ring
        have hle := Finset.card_filter_le Finset.univ
          (fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
            P (W.assemblePerm αβ.1 αβ.2))
        rw [Finset.card_univ, hcard_univ] at hle
        exact_mod_cast hle
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by positivity
      linarith
    · simp only [hj, ↓reduceIte, zero_add]
      by_cases hD_big : 16 * L < taggedMeanCaptures s W
      · have hsub : (Finset.univ.filter
            fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
            P (W.assemblePerm αβ.1 αβ.2)) ⊆
            Finset.univ.filter fun αβ ↦ s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) :=
          fun αβ hαβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hαβ).2.1⟩
        have h1 : ((Finset.univ.filter
            fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
            P (W.assemblePerm αβ.1 αβ.2)).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
            Real.exp (-(taggedMeanCaptures s W) / 8) :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (sq_nonneg _)) (card_simple_assemblePerm_le_exp hk4 hkm hC s W)
        have h2 : Real.exp (-(taggedMeanCaptures s W) / 8) ≤ 1 / ((n : ℝ) ^ 2) := by
          have hexp_eq : 1 / ((n : ℝ) ^ 2) = Real.exp (-(2 * Real.log (n : ℝ))) := by
            rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn_pos, one_div]
            norm_cast
          rw [hexp_eq]
          apply Real.exp_le_exp.mpr
          dsimp only [L] at hD_big
          linarith
        linarith
      · push Not at hD_big hj
        have hret_W := hret hK hk4 hkm hh1 hC s b₀ b₁ hD htail_cone W hCm_ge hCp_ge
        have he_le : (W.emptyTags.card : ℝ) ≤ (j₀ : ℝ) := by
          rw [emptyTags_card_taggedWordsOfComp]
          exact_mod_cast hj.le
        have hterm1 : ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 ≤
            ((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 5 := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right he_le hk_pos.le) 2)
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 5) (pow_nonneg hlog_k_nn 5) (by positivity)
        have hD_nn : 0 ≤ taggedMeanCaptures s W := by
          unfold taggedMeanCaptures
          apply div_nonneg _ (by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            nlinarith)
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        have hterm2 : ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) ≤
            ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right he_le hk_pos.le)
            hD_big hD_nn (by positivity))
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 4) (pow_nonneg hlog_k_nn 4) (by positivity)
        have hmain : C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 +
            ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) ≤ GoodBound :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_ret.le
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by positivity
        linarith
  have hcard_rho : Fintype.card (Equiv.Perm (Fin (n - k))) = (n - k).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum_le :
      (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) ↦
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) ≤
      (((weakComp k (n - k)).filter fun c ↦ j₀ ≤ zeroCount c).card : ℝ) / (N_wc : ℝ) +
        1 / ((n : ℝ) ^ 2) + GoodBound := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ (weakComp k (n - k)).attach) ↦
      Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) ↦ hterm_le c ρ
    have h2 : ∑ c ∈ (weakComp k (n - k)).attach,
        ∑ _ρ : Equiv.Perm (Fin (n - k)),
          ((if j₀ ≤ zeroCount c.val then (1 : ℝ) else 0) + 1 / ((n : ℝ) ^ 2) + GoodBound) =
        ((n - k).factorial : ℝ) *
          ((((weakComp k (n - k)).filter fun c ↦ j₀ ≤ zeroCount c).card : ℝ) +
            (N_wc : ℝ) * (1 / ((n : ℝ) ^ 2) + GoodBound)) := by
      simp_rw [Finset.sum_const, Finset.card_univ, hcard_rho, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
        nsmul_eq_mul]
      dsimp only [N_wc]
      rw [Finset.sum_attach (weakComp k (n - k))
        (fun c ↦ if j₀ ≤ zeroCount c then (1 : ℝ) else 0), Finset.sum_boole]
      ring
    calc (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) * _
        ≤ (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
            (((n - k).factorial : ℝ) *
              ((((weakComp k (n - k)).filter fun c ↦ j₀ ≤ zeroCount c).card : ℝ) +
                (N_wc : ℝ) * (1 / ((n : ℝ) ^ 2) + GoodBound))) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((weakComp k (n - k)).filter fun c ↦ j₀ ≤ zeroCount c).card : ℝ) / (N_wc : ℝ) +
            1 / ((n : ℝ) ^ 2) + GoodBound := by
          field_simp [hN_wc_pos.ne', hfac_t_pos.ne']; ring
  have hzero_tail : (((weakComp k (n - k)).filter fun c ↦ j₀ ≤ zeroCount c).card : ℝ) /
      (N_wc : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := weakComp_many_zeros_prob_le_inv_sq hn3 hk1 hkm hj₀_ge
  rw [hnorm]
  have : 1 / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) = 2 / ((n : ℝ) ^ 2) := by ring
  linarith

/-! ### Section 3: Re-optimized five-term bound and `O(n^(-2/3) (1 + log n)^(7/3))` -/

/-- Parameter inequalities for `n ≥ 2 ^ 216` with `u = n ^ (1 / 36) ≥ 64`,
`t = ⌈n^(2/3) / L^(4/3)⌉`, and `h = ⌈n^(1/3) * L^(11/6)⌉`. -/
private lemma asymptotic_params_sevenThirds {n : ℕ} (hn : 2 ^ 216 ≤ n) :
    let L : ℝ := 1 + Real.log (n : ℝ)
    let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
    let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))
    let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6))
    1 ≤ L ∧ 4 ≤ t ∧ 1 ≤ h ∧ d_max ≤ t ∧ 3 * t + 2 ≤ n / 2 ∧
      7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) ∧
      (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) ∧
      (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) := by
  intro L d_max t h
  have hn_ge24 : 24 ≤ n :=
    le_trans (le_trans (by norm_num : 24 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 5 ≤ 216))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (2 : ℝ) ^ (216 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  clear hn
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 36)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_ge : (64 : ℝ) ≤ u := by
    have h64 : (64 : ℝ) = ((2 : ℝ) ^ (216 : ℕ)) ^ ((1 : ℝ) / 36) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h64]
    exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
  clear hn_ge
  have hn_eq : (n : ℝ) = u ^ (36 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) = u ^ (24 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn13 : (n : ℝ) ^ ((1 : ℝ) / 3) = u ^ (12 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hL_ge : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
  have hL_le : L ≤ u ^ 2 := by
    have hlog_le : Real.log (n : ℝ) ≤ 36 * (u - 1) := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : Real.log u = (1 / 36 : ℝ) * Real.log (n : ℝ) := by
        dsimp only [u]; rw [Real.log_rpow hn_pos]
      linarith
    dsimp only [L]
    nlinarith
  have hL43_le : L ^ ((4 : ℝ) / 3) ≤ u ^ (3 : ℕ) := by
    have h1 : L ^ ((4 : ℝ) / 3) ≤ (u ^ 2) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) hL_le (by norm_num)
    have h2 : (u ^ 2) ^ ((4 : ℝ) / 3) = u ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; norm_num
    have h3 : u ^ ((8 : ℝ) / 3) ≤ u ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : u ^ (3 : ℝ) = u ^ (3 : ℕ) := by norm_cast
    exact le_trans h1 (h2 ▸ le_trans h3 h4.le)
  have hL43_ge : 1 ≤ L ^ ((4 : ℝ) / 3) := Real.one_le_rpow hL_ge (by norm_num)
  have hL116_ge : 1 ≤ L ^ ((11 : ℝ) / 6) := Real.one_le_rpow hL_ge (by norm_num)
  have hratio_ge : u ^ (21 : ℕ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
    rw [hn23, le_div_iff₀ (by linarith)]
    calc u ^ (21 : ℕ) * L ^ ((4 : ℝ) / 3) ≤ u ^ (21 : ℕ) * u ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left hL43_le (by positivity)
      _ = u ^ (24 : ℕ) := by ring
  have ht_ge_u21 : u ^ (21 : ℕ) ≤ (t : ℝ) := le_trans hratio_ge (Nat.le_ceil _)
  have ht4 : 4 ≤ t := by
    have hu21 : (4 : ℝ) ≤ u ^ (21 : ℕ) :=
      le_trans (by linarith : (4 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 21 ≠ 0))
    exact_mod_cast (le_trans hu21 ht_ge_u21)
  have hh_prod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6) := by
    rw [hn13]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hL116_ge
  have hh1 : 1 ≤ h := by exact_mod_cast (le_trans hh_prod_ge1 (Nat.le_ceil _))
  have hd_le_t : d_max ≤ t := by
    have hsqrt_le : 4 * Real.sqrt ((n : ℝ) * L) ≤ u ^ (21 : ℕ) := by
      have hsq : (n : ℝ) * L ≤ (u ^ (19 : ℕ)) ^ 2 := by
        rw [hn_eq]
        calc u ^ (36 : ℕ) * L ≤ u ^ (36 : ℕ) * u ^ 2 :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = (u ^ (19 : ℕ)) ^ 2 := by ring
      have hsr : Real.sqrt ((n : ℝ) * L) ≤ u ^ (19 : ℕ) := by
        calc Real.sqrt ((n : ℝ) * L) ≤ Real.sqrt ((u ^ (19 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = u ^ (19 : ℕ) := Real.sqrt_sq (by positivity)
      have h4u : (4 : ℝ) ≤ u ^ 2 := by nlinarith
      calc 4 * Real.sqrt ((n : ℝ) * L) ≤ 4 * u ^ (19 : ℕ) := by linarith
        _ ≤ u ^ 2 * u ^ (19 : ℕ) := mul_le_mul_of_nonneg_right h4u (by positivity)
        _ = u ^ (21 : ℕ) := by ring
    have hcast : (d_max : ℝ) ≤ (t : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (le_trans hsqrt_le ht_ge_u21)
    exact_mod_cast hcast
  have h3t_le : 3 * t + 2 ≤ n / 2 := by
    have ht_le : (t : ℝ) ≤ u ^ (24 : ℕ) + 1 := by
      have h1 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) ≤ u ^ (24 : ℕ) := by
        rw [hn23, div_le_iff₀ (by linarith)]
        exact le_mul_of_one_le_right (by positivity) hL43_ge
      linarith
    have hu12_ge : (12 : ℝ) ≤ u ^ (12 : ℕ) :=
      le_trans (by linarith : (12 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 12 ≠ 0))
    have hu24_ge : (11 : ℝ) ≤ u ^ (24 : ℕ) :=
      le_trans (by linarith : (11 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 24 ≠ 0))
    have h2 : 6 * (t : ℝ) + 5 ≤ (n : ℝ) := by
      rw [hn_eq]
      have h1 : 6 * (t : ℝ) + 5 ≤ 6 * u ^ (24 : ℕ) + 11 := by linarith
      have h3 : 6 * u ^ (24 : ℕ) + 11 ≤ 12 * u ^ (24 : ℕ) := by linarith
      have h4 : 12 * u ^ (24 : ℕ) ≤ u ^ (12 : ℕ) * u ^ (24 : ℕ) :=
        mul_le_mul_of_nonneg_right hu12_ge (by positivity)
      have h5 : u ^ (12 : ℕ) * u ^ (24 : ℕ) = u ^ (36 : ℕ) := by ring
      linarith
    have hnat : 6 * t + 5 ≤ n := by exact_mod_cast h2
    omega
  have h7L : 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, hn_eq]
    have h2t : 2 * u ^ (21 : ℕ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
    have h2tsq : 4 * u ^ (42 : ℕ) ≤ ((2 * t : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2t 2
      linarith [show (2 * u ^ (21 : ℕ)) ^ 2 = 4 * u ^ (42 : ℕ) by ring]
    have h7 : 7 * L * u ^ (36 : ℕ) ≤ 7 * u ^ (38 : ℕ) := by
      calc 7 * L * u ^ (36 : ℕ) ≤ 7 * u ^ 2 * u ^ (36 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by norm_num))
              (by positivity)
        _ = 7 * u ^ (38 : ℕ) := by ring
    have h7u : 7 * u ^ (38 : ℕ) ≤ 4 * u ^ (42 : ℕ) := by
      have h74 : (7 : ℝ) ≤ 4 * u ^ (4 : ℕ) := by
        have : (7 : ℝ) ≤ u := by linarith
        have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 4 ≠ 0)
        linarith
      calc 7 * u ^ (38 : ℕ) ≤ (4 * u ^ (4 : ℕ)) * u ^ (38 : ℕ) :=
            mul_le_mul_of_nonneg_right h74 (by positivity)
        _ = 4 * u ^ (42 : ℕ) := by ring
    linarith
  have ht_le_2 : (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) :=
      le_trans (one_le_pow₀ (by linarith)) hratio_ge
    have h2 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hh_le_2 : (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) := by
    have h2 : (h : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  exact ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L, ht_le_2, hh_le_2⟩

set_option maxHeartbeats 800000 in
-- Five-term assembly combines high-depth, contracted-chord, flagged-flank, and disintegration.
open Classical in
/-- **Upgraded five-term bound for `maxTreatProb n`** (`n ≥ 2 ^ 216`) with Term 2 improved from
`O(L^2 / k)` to `O(L / k)` via triple-contracted marked supporting chords. -/
private lemma maxTreatProb_five_term_sevenThirds :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 2 ^ 216 ≤ n →
      let L : ℝ := 1 + Real.log (n : ℝ)
      let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
      let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))
      let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6))
      let k : ℕ := d_max + 2 * t
      maxTreatProb n ≤ C₀ * ((n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ)) := by
  obtain ⟨C_ret, hC_ret_pos, hret⟩ :=
    card_unflaggedProtected_assemblePerm_le (show (0 : ℝ) < 1 / 4 by norm_num)
  let C₀ : ℝ := max 1200 (300 * C_ret)
  refine ⟨C₀, by positivity, fun n hn ↦ ?_⟩
  intro L d_max t h k_ref
  obtain ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L, _, _⟩ := asymptotic_params_sevenThirds hn
  change 1 ≤ L at hL_ge
  change 4 ≤ t at ht4
  change 1 ≤ h at hh1
  change d_max ≤ t at hd_le_t
  change 3 * t + 2 ≤ n / 2 at h3t_le
  change 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) at h7L
  have hk_ref_eq : k_ref = d_max + 2 * t := rfl
  have hn24 : 24 ≤ n :=
    le_trans (le_trans (by norm_num : 24 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 5 ≤ 216))) hn
  clear hn
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_ref_pos : (0 : ℝ) < (k_ref : ℝ) := by exact_mod_cast (by omega : 0 < k_ref)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hfive_nn :
      0 ≤ (n : ℝ)⁻¹ ∧ 0 ≤ L / (k_ref : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 ∧
      0 ≤ (h : ℝ) / (n : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨s, hs_eq⟩ := (isGreatest_maxTreatProb hn3).1
  rw [← hs_eq]
  -- Case A: High Tukey depth (`¬ s.HasClosedDepth d_max`) gives `s.treatProb ≤ 4 / n`.
  by_cases hdepth : s.HasClosedDepth d_max
  swap
  · have hd_hi : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((d_max + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
      have h2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * L) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hn_pos.le)
      have h3 : 4 * Real.sqrt ((n : ℝ) * L) < (d_max : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
    have hhi := s.treatProb_le_two_div_of_highDepth hn4 (by omega : 1 ≤ d_max + 1)
      (by simpa using hdepth) hd_hi
    have h4n : 2 / ((n : ℝ) - 1) ≤ 4 * (n : ℝ)⁻¹ := by
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [div_le_iff₀ (by linarith)]
      have : 4 * (n : ℝ)⁻¹ * ((n : ℝ) - 1) = 4 - 4 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [this]
      have : 4 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    have hC0_ge : (4 : ℝ) ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]
  -- Case B: Low Tukey depth (`s.HasClosedDepth d_max`).
  obtain ⟨d', s', hd'1, hd'_le, hd'_lt, hs_le_s', hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn3 s hdepth
  refine le_trans hs_le_s' ?_
  have h2t : 2 * t + 2 ≤ n - d' := by omega
  obtain ⟨i_lo, i_hi, _, _, hlo_x, hhi_x, hD, hbot, htop, htail_c, hJ_triple⟩ :=
    s'.exists_tailInterval_and_marked_triple_bound hn4 hd'_lt.le (by omega) h2t hgp hdown
  let b₀ : Plane := -s'.steps i_lo
  let b₁ : Plane := -s'.steps i_hi
  have hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s'.steps i) b₁ ∧ det2 b₀ (s'.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s'.steps i) ∧ det2 (s'.steps i) b₁ = 0) := by
    intro i
    constructor
    · rintro ⟨hge, hzero⟩
      have hcol : det2 (s'.steps i_lo) (s'.steps i) = 0 := by
        have : det2 b₀ (s'.steps i) = -det2 (s'.steps i_lo) (s'.steps i) := by
          dsimp only [b₀]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      have hi_eq : i = i_lo := by
        by_contra hne
        have hdisj : Disjoint ({i_lo} : Finset (Fin n)) {i} :=
          Finset.disjoint_singleton.mpr (Ne.symm hne)
        have hne_univ : ({i_lo} : Finset (Fin n)) ∪ {i} ≠ Finset.univ := by
          intro hu
          have hcard := congrArg Finset.card hu
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          have hle := Finset.card_union_le ({i_lo} : Finset (Fin n)) {i}
          rw [Finset.card_singleton, Finset.card_singleton] at hle; omega
        have hdet := hgp.2 {i_lo} {i} hdisj (Finset.singleton_nonempty _)
          (Finset.singleton_nonempty _) hne_univ
        simp only [Finset.sum_singleton] at hdet
        exact hdet hcol
      rw [hi_eq] at hge
      have : det2 (s'.steps i_lo) b₁ = -det2 b₀ b₁ := by
        dsimp only [b₀]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    · rintro ⟨hge, hzero⟩
      have hcol : det2 (s'.steps i) (s'.steps i_hi) = 0 := by
        have : det2 (s'.steps i) b₁ = -det2 (s'.steps i) (s'.steps i_hi) := by
          dsimp only [b₁]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      have hi_eq : i = i_hi := by
        by_contra hne
        have hdisj : Disjoint ({i} : Finset (Fin n)) {i_hi} :=
          Finset.disjoint_singleton.mpr hne
        have hne_univ : ({i} : Finset (Fin n)) ∪ {i_hi} ≠ Finset.univ := by
          intro hu
          have hcard := congrArg Finset.card hu
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          have hle := Finset.card_union_le ({i} : Finset (Fin n)) {i_hi}
          rw [Finset.card_singleton, Finset.card_singleton] at hle; omega
        have hdet := hgp.2 {i} {i_hi} hdisj (Finset.singleton_nonempty _)
          (Finset.singleton_nonempty _) hne_univ
        simp only [Finset.sum_singleton] at hdet
        exact hdet hcol
      rw [hi_eq] at hge
      have : det2 b₀ (s'.steps i_hi) = -det2 b₀ b₁ := by
        dsimp only [b₁]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
  have hdich := s'.treatProb_le_simple_supportingChord_add_two_protectedCorner hn4 hgp hD hno_ray
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    0 < det2 b₀ (s'.steps j) ∧ 0 < det2 (s'.steps j) b₁
  -- Term 2: upgraded triple-contracted marked supporting chord bound `≤ 1152 * L / k_ref`.
  have hchord_le :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        s'.IsSimpleWalk π ∧ s'.HasMarkedSupportingChord J π).card : ℝ) / (n.factorial : ℝ) ≤
      1152 * (L / (k_ref : ℝ)) := by
    have hJ_B : (J.card : ℝ) * ((k_ref : ℝ) * (n : ℝ) / 6) ≤ (s'.badTripleCount : ℝ) := by
      have h1 : (J.card : ℝ) * ((t : ℝ) * ((n - d' - t : ℕ) : ℝ)) ≤
          (s'.badTripleCount : ℝ) := by exact_mod_cast hJ_triple
      have ht_ge_k : (k_ref : ℝ) / 3 ≤ (t : ℝ) := by
        have : k_ref ≤ 3 * t := by omega
        have : (k_ref : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast this
        linarith
      have hndt_ge : (n : ℝ) / 2 ≤ ((n - d' - t : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - d' - t) := by omega
        have : (n : ℝ) ≤ 2 * ((n - d' - t : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hprod_ge : (k_ref : ℝ) * (n : ℝ) / 6 ≤ (t : ℝ) * ((n - d' - t : ℕ) : ℝ) := by
        nlinarith [hk_ref_pos, hn_pos]
      exact le_trans (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)) h1
    exact s'.prob_simple_hasMarkedSupportingChord_le_div hn24 hgp J hk_ref_pos hJ_B
  -- Terms 1, 3, 4, 5 via flagged-flank and core–tail disintegration.
  rcases n with _ | m
  · omega
  have : NeZero m := ⟨by omega⟩
  let C : Finset (Fin (m + 1)) := s'.coreSet d' t
  let k' : ℕ := d' + 2 * t
  have : NeZero k' := ⟨by omega⟩
  have hk'_eq : k' = d' + 2 * t := rfl
  have hC_card : C.card = k' := s'.card_coreSet (by omega) hd'_lt.le (by omega) hgp hdown
  have hk'4 : 4 ≤ k' := by omega
  have hk'm : k' < m + 1 := by omega
  let K : ℕ := k' - 2
  have hK : K + 2 = k' := by omega
  let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
    Finset.univ.filter fun x ↦ det2 b₀ (s'.steps x.val) < 0 ∧ det2 b₁ (s'.steps x.val) < 0
  let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
    Finset.univ.filter fun x ↦ 0 < det2 b₀ (s'.steps x.val) ∧ 0 < det2 b₁ (s'.steps x.val)
  let F : Finset (Fin (m + 1)) := flaggedCoreSet s' b₀ b₁ Cminus Cplus h
  have hsplit :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) +
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π ∧
        ¬ (∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨
          s'.IsFlaggedOutgoingCorner u π)).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π) ⊆
        (Finset.univ.filter fun π ↦
          ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π) ∪
        (Finset.univ.filter fun π ↦
          s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π ∧
          ¬ (∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π)) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      by_cases hf : ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hf⟩)
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hflag_le :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) ≤ 32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hfl := s'.card_flaggedFlank_le (by omega : 2 ≤ m) hgp F
    have hF_le : (F.card : ℝ) ≤ 4 * (h : ℝ) := by
      exact_mod_cast card_flaggedCoreSet_le s' b₀ b₁ Cminus Cplus h
    have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge : (((m + 1 : ℕ) : ℝ)) / 2 ≤ (m : ℝ) := by
      have : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn4
      push_cast at this ⊢; linarith
    calc ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
            ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
            (((m + 1).factorial : ℕ) : ℝ)
        ≤ (4 * (F.card : ℝ) * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ)) /
            (((m + 1).factorial : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hfl hfac_pos.le
      _ = 4 * (F.card : ℝ) / (m : ℝ) := by field_simp [hfac_pos.ne', hm_pos.ne']
      _ ≤ 4 * (4 * (h : ℝ)) / ((((m + 1 : ℕ) : ℝ)) / 2) := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) hm_ge
      _ = 32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
  have htail_cone : ∀ z : Fin (m + 1), z ∉ C →
      0 ≤ det2 b₀ (-s'.steps z) ∧ 0 ≤ det2 (-s'.steps z) b₁ := by
    intro z hz
    have hz_tail : z ∈ s'.tailSet d' t := by
      dsimp only [C, StepList.coreSet] at hz
      rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at hz
      rcases hz with ⟨⟨hnp, hnb⟩, hnt⟩
      have hge_d : d' ≤ z.val := by
        by_contra hlt; apply hnp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hzN : z ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ d' ≤ i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_d⟩
      have hge_t : t ≤ s'.negRank d' z := by
        by_contra hlt; apply hnb; exact Finset.mem_filter.mpr ⟨hzN, by omega⟩
      have hlt_top : s'.negRank d' z < m + 1 - d' - t := by
        by_contra hge; apply hnt; exact Finset.mem_filter.mpr ⟨hzN, by omega⟩
      exact Finset.mem_filter.mpr ⟨hzN, hge_t, hlt_top⟩
    exact htail_c z hz_tail
  have hCm_ge : (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) := by
    have hsub : (s'.topTrim d' t).card ≤ Cminus.card := by
      have hcard_emb : (s'.topTrim d' t).card =
          ((s'.topTrim d' t).attach.image fun x ↦
            (⟨x.val, Finset.mem_union_right _ x.property⟩ : {y : Fin (m + 1) // y ∈ C})).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach).symm
        · intro a b hab
          exact Subtype.ext (congrArg (fun z : {y : Fin (m + 1) // y ∈ C} ↦ z.val) hab)
      rw [hcard_emb]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop a.val a.property⟩
    have htop_card : (s'.topTrim d' t).card = t :=
      s'.card_topTrim (by omega) hd'_lt.le (by omega) hgp hdown
    have hK_le : (K : ℝ) ≤ 3 * (t : ℝ) - 2 := by
      have : K + 2 ≤ 3 * t := by rw [hK, hk'_eq]; omega
      have hcast : (K : ℝ) + 2 ≤ 3 * (t : ℝ) := by exact_mod_cast this
      linarith
    have ht_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have hCm_r : (t : ℝ) ≤ (Cminus.card : ℝ) := by rw [← htop_card]; exact_mod_cast hsub
    linarith
  have hCp_ge : (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) := by
    have hsub : (s'.botTrim d' t).card ≤ Cplus.card := by
      have hcard_emb : (s'.botTrim d' t).card =
          ((s'.botTrim d' t).attach.image fun x ↦
            (⟨x.val, Finset.mem_union_left _ (Finset.mem_union_right _ x.property)⟩ :
              {y : Fin (m + 1) // y ∈ C})).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach).symm
        · intro a b hab
          exact Subtype.ext (congrArg (fun z : {y : Fin (m + 1) // y ∈ C} ↦ z.val) hab)
      rw [hcard_emb]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot a.val a.property⟩
    have hbot_card : (s'.botTrim d' t).card = t :=
      s'.card_botTrim (by omega) hd'_lt.le (by omega) hgp hdown
    have hK_le : (K : ℝ) ≤ 3 * (t : ℝ) - 2 := by
      have : K + 2 ≤ 3 * t := by rw [hK, hk'_eq]; omega
      have hcast : (K : ℝ) + 2 ≤ 3 * (t : ℝ) := by exact_mod_cast this
      linarith
    have ht_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have hCp_r : (t : ℝ) ≤ (Cplus.card : ℝ) := by rw [← hbot_card]; exact_mod_cast hsub
    linarith
  let j₀ : ℕ := Nat.ceil (6 * (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * L)
  have hunflag_le := cc_prob_unflaggedProtected_le hC_ret_pos hret hK hk'4 hk'm hh1 hC_card s'
    b₀ b₁ hD htail_cone (Nat.le_ceil _) hCm_ge hCp_ge
  have hj₀_ratio : (j₀ : ℝ) / (k' : ℝ) ≤ 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
    have h2t_le_k' : ((2 * t : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ k')
    have h7L' : 7 * L ≤ (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) :=
      le_trans h7L (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h2t_le_k' 2) hn_pos.le)
    have hj₀_lt : (j₀ : ℝ) < 6 * (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hj₀_le : (j₀ : ℝ) ≤ 7 * ((k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc] at hj₀_lt; linarith [hL_ge]
    have hk'_le_ref : (k' : ℝ) ≤ (k_ref : ℝ) := by exact_mod_cast (by omega : k' ≤ k_ref)
    calc (j₀ : ℝ) / (k' : ℝ)
        ≤ (7 * ((k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ))) / (k' : ℝ) :=
          div_le_div_of_nonneg_right hj₀_le hk'_pos.le
      _ = 7 * ((k' : ℝ) / ((m + 1 : ℕ) : ℝ)) := by field_simp [hk'_pos.ne', hn_pos.ne']
      _ ≤ 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          nlinarith [div_le_div_of_nonneg_right hk'_le_ref hn_pos.le]
  have h1sq_le : 2 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have : 2 * ((m + 1 : ℕ) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ 2 = 2 * ((m + 1 : ℕ) : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hterm_ret :
      C_ret * (((j₀ : ℝ) / (k' : ℝ)) ^ 2 * L ^ 5 +
        ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ)) ≤
      C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 +
        112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hC_ret_pos.le
    refine add_le_add ?_ ?_
    · have hsq := pow_le_pow_left₀ (by positivity) hj₀_ratio 2
      have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ L ^ 5 by positivity)
      linarith [show (7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ 2 * L ^ 5 =
        49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 by ring]
    · have hmul := mul_le_mul_of_nonneg_right hj₀_ratio
        (show 0 ≤ (16 * L) * L ^ 4 / (h : ℝ) by positivity)
      have hrew1 : ((j₀ : ℝ) / (k' : ℝ)) * ((16 * L) * L ^ 4 / (h : ℝ)) =
          ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ) := by ring
      have hrew2 : 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((16 * L) * L ^ 4 / (h : ℝ)) =
          112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ)) := by ring
      linarith
  have hC0_1200 : (1200 : ℝ) ≤ C₀ := le_max_left _ _
  have hC0_ret : 300 * C_ret ≤ C₀ := le_max_right _ _
  have htot :
      s'.treatProb ≤
        1152 * (L / (k_ref : ℝ)) +
        2 * (32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) + 2 * ((m + 1 : ℕ) : ℝ)⁻¹ +
          C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 +
            112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ)))) := by
    have h2split : 2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) =
      2 * (((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ)) := by ring
    dsimp only [J] at hchord_le
    linarith
  nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]

/-- **Unconditional `O(n^(-2/3) (1 + log n)^(7/3))` upper bound on `maxTreatProb n`**:
there exists an absolute constant `C > 0` such that for all `n ≥ 3`,
`p*(n) ≤ C * n^(-2/3) * (1 + Real.log n)^(7/3)`. -/
theorem maxTreatProb_le_twoThirds_sevenThirds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      maxTreatProb n ≤
        C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ ((7 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hfive⟩ := maxTreatProb_five_term_sevenThirds
  let N₁ : ℕ := 2 ^ 216
  let C : ℝ := max ((N₁ : ℝ) ^ ((2 : ℝ) / 3)) (50 * C₀)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL_ge : 1 ≤ L := by
    dsimp only [L]; linarith [Real.log_nonneg hn_ge_1]
  have hL_pos : 0 < L := by linarith
  have hL73_ge : 1 ≤ L ^ ((7 : ℝ) / 3) := Real.one_le_rpow hL_ge (by norm_num)
  by_cases hn_small : n < N₁
  · have hmax_le_one : maxTreatProb n ≤ 1 := by
      unfold maxTreatProb
      by_cases hne : (Set.range (StepList.treatProb (n := n))).Nonempty
      · exact csSup_le hne fun _ ⟨s, hs⟩ ↦ hs ▸ s.treatProb_le_one
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
    have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N₁ : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_small.le) (by norm_num)
    have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hC_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ C := le_trans hpow_le (le_max_left _ _)
    calc maxTreatProb n ≤ 1 := hmax_le_one
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) * 1 := by rw [hmul, mul_one]
      _ ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hL73_ge
            zero_le_one (by positivity)
  · push Not at hn_small
    have h5 := hfive n hn_small
    dsimp only at h5
    obtain ⟨_, _, _, hd_le_t, _, _, ht_le_2, hh_le_2⟩ := asymptotic_params_sevenThirds hn_small
    let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
    let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))
    let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6))
    let k : ℕ := d_max + 2 * t
    change d_max ≤ t at hd_le_t
    change (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) at ht_le_2
    change (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) at hh_le_2
    have ht_ge : (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) ≤ (t : ℝ) := Nat.le_ceil _
    have hh_ge : (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6) ≤ (h : ℝ) := Nat.le_ceil _
    have hk_ge : 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) ≤ (k : ℝ) := by
      have : (2 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
        dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d_max]
      linarith
    have hk_le : (k : ℝ) ≤ 6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by
      have h1 : (k : ℝ) ≤ 3 * (t : ℝ) := by
        have : k ≤ 3 * t := by dsimp only [k]; omega
        exact_mod_cast this
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
    have hh_pos : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (by positivity) hh_ge
    have hn_inv : (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ)
          = (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 : ℝ) / 3 + 1) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
    have hk_div_n : (k : ℝ) / (n : ℝ) ≤ 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      calc (k : ℝ) * L ^ ((4 : ℝ) / 3)
          ≤ (6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))) * L ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            have hne : L ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
            field_simp [hne]
        _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) := by rw [← hn_inv]; ring
    have hterm1 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one]
      calc (n : ℝ) ^ (-(1 : ℝ))
          ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num)
        _ = (n : ℝ) ^ (-(2 : ℝ) / 3) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hL73_ge (by positivity)
    have hterm2 : L / (k : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) := by
      rw [div_le_iff₀ hk_pos]
      have hmul_n : (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hmul_L : L ^ ((7 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) = L := by
        rw [← Real.rpow_sub hL_pos]; norm_num
      calc L = (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by
            calc L = 1 * (L ^ ((7 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by rw [hmul_L, one_mul]
              _ = ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                    (L ^ ((7 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by rw [hmul_n]
              _ = _ := by ring
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) *
              (2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by positivity
            linarith
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_ge (by positivity)
    have hterm3 :
        ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 ≤ 36 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
      have hsq : ((k : ℝ) / (n : ℝ)) ^ 2 ≤
          (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_div_n 2
      have hn_sq : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hL_sq : (L ^ ((4 : ℝ) / 3)) ^ 2 = L ^ ((8 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hL_div : L ^ (5 : ℕ) / L ^ ((8 : ℝ) / 3) = L ^ ((7 : ℝ) / 3) := by
        rw [← Real.rpow_natCast L 5, ← Real.rpow_sub hL_pos]; norm_num
      calc ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5
          ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) ^ 2 * L ^ 5 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 36 * ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 * (L ^ 5 / (L ^ ((4 : ℝ) / 3)) ^ 2) := by ring
        _ = 36 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
            rw [hn_sq, hL_sq, hL_div]; ring
    have hL116_le : L ^ ((11 : ℝ) / 6) ≤ L ^ ((7 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge (by norm_num)
    have hterm4 :
        (h : ℝ) / (n : ℝ) ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
      have hn_div : (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)
            = (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) / 3 - 1) := (Real.rpow_sub hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(2 : ℝ) / 3) := by norm_num
      calc (h : ℝ) / (n : ℝ)
          ≤ (2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hh_le_2 hn_pos.le
        _ = 2 * (((n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)) * L ^ ((11 : ℝ) / 6)) := by ring
        _ = 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) := by rw [hn_div]
        _ ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL116_le (by positivity)) (by norm_num)
    have hterm5 :
        ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) ≤
        6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
      have hnum : ((k : ℝ) / (n : ℝ)) * L ^ 5 ≤
          (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) * L ^ 5 :=
        mul_le_mul_of_nonneg_right hk_div_n (by positivity)
      have hn_sub :
          (n : ℝ) ^ (-(1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hL_comb : L ^ (5 : ℕ) / (L ^ ((4 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) =
          L ^ ((11 : ℝ) / 6) := by
        rw [← Real.rpow_natCast L 5, ← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]; norm_num
      calc ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ)
          ≤ ((6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) * L ^ 5) /
              ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hh_ge
        _ = 6 * (((n : ℝ) ^ (-(1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) *
              (L ^ 5 / (L ^ ((4 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)))) := by ring
        _ = 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((11 : ℝ) / 6)) := by rw [hn_sub, hL_comb]
        _ ≤ 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL116_le (by positivity)) (by norm_num)
    have hC_ge : 50 * C₀ ≤ C := le_max_right _ _
    have hsum :
        (n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) ≤
        50 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by
      have hpos_prod : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) := by positivity
      linarith
    have hmul_C0 := mul_le_mul_of_nonneg_left hsum hC₀_pos.le
    calc maxTreatProb n
        ≤ C₀ * ((n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
            (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ)) := h5
      _ ≤ C₀ * (50 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3))) := hmul_C0
      _ = (50 * C₀) * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) := by ring
      _ ≤ C * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((7 : ℝ) / 3) := by ring

/-- **Unconditional `O(n^(-2/3) (1 + log n)^(7/3))` upper bound for every admissible step list**:
there exists an absolute constant `C > 0` such that for every `n ≥ 3` and every `s : StepList n`,
`s.treatProb ≤ C * n^(-2/3) * (1 + Real.log n)^(7/3)`. -/
theorem StepList.treatProb_le_twoThirds_sevenThirds :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ s : StepList n,
      s.treatProb ≤
        C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ ((7 : ℝ) / 3) := by
  obtain ⟨C, hC_pos, hmax⟩ := maxTreatProb_le_twoThirds_sevenThirds
  exact ⟨C, hC_pos, fun hn s ↦ le_trans ((isGreatest_maxTreatProb hn).2 ⟨s, rfl⟩) (hmax _ hn)⟩

end Rwd

end
