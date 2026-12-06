/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.DeterministicMarkovCore

/-!
# End-to-End Geometric Deterministic-Markov Heavy-Core Theorem

Connects `Rwd.DeterministicMarkovCore.treatProb_le_exp_deterministicMarkovCore` directly to the
concrete geometric crossing lemma `Rwd.HeavyCoreTightGap.not_isSimpleWalk_of_perturbed_badTriple`,
discharging the abstract `havoid` hypothesis unconditionally via cyclic rotation to `p₀ = posIso r`.

Main theorem (`treatProb_le_exp_robustBadTriples`, `treatProb_le_one_div_robustBadTriples`):
For **any** step list `s : StepList n`, **any** core subset `H ⊆ Fin n` of size `m ≥ 4`, and
**any** threshold `τ > 0`,
$$
\mathrm{treatProb}(s) \le
  \exp\!\left(\frac{2 \log 2}{11} \frac{M_{\mathrm{dust}}(H)}{\tau} -
    \frac{|B_3^{\mathrm{robust}}(H, \tau)|}{22 (m - 1)(m - 2)}\right),
$$
with no extra geometric hypotheses. In particular, whenever
`|B_3^robust(H, τ)| / ((m - 1)(m - 2)) ≥ max(44 log(n - 1), 8 (log 2) M_dust(H) / τ)`,
we obtain `s.treatProb ≤ 1 / (n - 1) ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace DeterministicMarkovCore

open StepList CutAndInsertBias SubpermDisintegration HeavyCoreTightGap HeavyCoreCoupling

/-- Cyclic order of `0 < (p₁ - p₀).val < (p₂ - p₀).val < (p₃ - p₀).val` for 4 consecutive
elements `posIso r, posIso (r + 1), posIso (r + 2), posIso (r + 3)` when `m ≥ 4`. -/
private lemma cyclic_four_pos_lt {n m : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (H : Finset (Fin n)) (hH : H.card = m) (π : Equiv.Perm (Fin n)) (r : Fin m) :
    let posIso := (corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)
    let p₀ := (posIso r).val
    let p₁ := (posIso (r + 1)).val
    let p₂ := (posIso (r + 2)).val
    let p₃ := (posIso (r + 3)).val
    0 < (p₁ - p₀).val ∧ (p₁ - p₀).val < (p₂ - p₀).val ∧ (p₂ - p₀).val < (p₃ - p₀).val := by
  intro posIso p₀ p₁ p₂ p₃
  have hsub_val : ∀ x : Fin n,
      (x - p₀).val = if p₀.val ≤ x.val then x.val - p₀.val else x.val + n - p₀.val := by
    intro x; rw [Fin.val_sub]
    have hx := x.isLt; have hp := p₀.isLt
    split_ifs with hle
    · rw [show n - p₀.val + x.val = (x.val - p₀.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show n - p₀.val + x.val = x.val + n - p₀.val by omega, Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ a b : Fin m, a ≠ r → b ≠ r →
      (a - r).val < (b - r).val → ((posIso a).val - p₀).val < ((posIso b).val - p₀).val := by
    intro a b ha hb hlt
    rw [hsub_val, hsub_val]
    have hsub_m : ∀ x : Fin m,
        (x - r).val = if r.val ≤ x.val then x.val - r.val else x.val + m - r.val := by
      intro x; rw [Fin.val_sub]
      have hx := x.isLt; have hr := r.isLt
      split_ifs with hle
      · rw [show m - r.val + x.val = (x.val - r.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show m - r.val + x.val = x.val + m - r.val by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_m a, hsub_m b] at hlt
    have hra : r.val ≤ a.val ↔ p₀.val ≤ (posIso a).val.val := by
      simp [p₀]
    have hrb : r.val ≤ b.val ↔ p₀.val ≤ (posIso b).val.val := by
      simp [p₀]
    have ha_lt_b : a.val < b.val → (posIso a).val.val < (posIso b).val.val := fun h =>
      posIso.lt_iff_lt.mpr h
    have hp0_lt : p₀.val < n := p₀.isLt
    have hpa_lt : (posIso a).val.val < n := (posIso a).val.isLt
    have hpb_lt : (posIso b).val.val < n := (posIso b).val.isLt
    by_cases h1 : r.val ≤ a.val <;> by_cases h2 : r.val ≤ b.val
    · have hp1 := hra.mp h1; have hp2 := hrb.mp h2
      simp only [h1, h2, ↓reduceIte] at hlt
      simp only [hp1, hp2, ↓reduceIte]
      have := ha_lt_b (by omega); omega
    · have hp1 := hra.mp h1; have hp2 : ¬ p₀.val ≤ (posIso b).val.val := fun hc => h2 (hrb.mpr hc)
      simp only [hp1, hp2, ↓reduceIte]; omega
    · have hp1 : ¬ p₀.val ≤ (posIso a).val.val := fun hc => h1 (hra.mpr hc)
      have hp2 := hrb.mp h2
      simp only [h1, h2, ↓reduceIte] at hlt
      have := a.isLt; have := b.isLt; omega
    · have hp1 : ¬ p₀.val ≤ (posIso a).val.val := fun hc => h1 (hra.mpr hc)
      have hp2 : ¬ p₀.val ≤ (posIso b).val.val := fun hc => h2 (hrb.mpr hc)
      simp only [h1, h2, ↓reduceIte] at hlt
      simp only [hp1, hp2, ↓reduceIte]
      have := ha_lt_b (by omega); omega
  have hval_k : ∀ k : ℕ, k < m → (Fin.ofNat m k).val = k := fun k hk => by
    change k % m = k; exact Nat.mod_eq_of_lt hk
  have hne1 : r + 1 ≠ r := by
    intro h
    have h1 : (1 : Fin m) = 0 := by simpa using congrArg (fun x => x - r) h
    have hv := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Fin.val_zero] at hv; omega
  have hne2 : r + 2 ≠ r := by
    intro h
    have h2 : (2 : Fin m) = 0 := by simpa using congrArg (fun x => x - r) h
    have hv := congrArg Fin.val h2
    change 2 % m = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hne3 : r + 3 ≠ r := by
    intro h
    have h3 : (3 : Fin m) = 0 := by simpa using congrArg (fun x => x - r) h
    have hv := congrArg Fin.val h3
    change 3 % m = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h01 : 0 < (p₁ - p₀).val := by
    by_contra h0
    have heq : p₁ = p₀ := sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero]; omega))
    exact hne1 (posIso.injective (Subtype.ext heq))
  have h12 : (p₁ - p₀).val < (p₂ - p₀).val := by
    refine hstep (r + 1) (r + 2) hne1 hne2 ?_
    simp only [add_sub_cancel_left]
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
    change 1 < 2 % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h23 : (p₂ - p₀).val < (p₃ - p₀).val := by
    refine hstep (r + 2) (r + 3) hne2 hne3 ?_
    simp only [add_sub_cancel_left]
    change 2 % m < 3 % m; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨h01, h12, h23⟩

/-- Waypoint difference `waypoint π j - waypoint π i` for `i ≤ j ≤ n` equals the sum of steps
at indices `k ∈ Finset.Ico i j`. -/
private lemma waypoint_sub_eq_sum_Ico {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    s.waypoint π j - s.waypoint π i =
      ∑ k ∈ Finset.Ico i j, if h : k < n then s.steps (π ⟨k, h⟩) else 0 := by
  induction j with
  | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp
  | succ j ih =>
      by_cases hij' : i ≤ j
      · have hsucc := s.waypoint_succ π ⟨j, by omega⟩
        rw [Finset.sum_Ico_succ_top hij']
        have hlt : j < n := by omega
        simp only [hlt, ↓reduceDIte]
        have hind := ih hij' (by omega)
        rw [hsucc, ← hind]
        ext <;> simp <;> ring
      · have heq : i = j + 1 := by omega
        subst heq; simp

/-- **End-to-End Geometric Deterministic-Markov Heavy-Core Bound**:
For any `s : StepList n`, any core `H : Finset (Fin n)` of size `m ≥ 4`, and any `τ > 0`,
$$
\mathrm{treatProb}(s) \le
  \exp\!\left(\frac{2 \log 2}{11} \frac{M_{\mathrm{dust}}(H)}{\tau} -
    \frac{|B_3^{\mathrm{robust}}(H, \tau)|}{22 (m - 1)(m - 2)}\right).
$$ -/
theorem treatProb_le_exp_robustBadTriples {n m : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m) {τ : ℝ} (hτ : 0 < τ) :
    s.treatProb ≤
      Real.exp ((2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) -
        (((robustBadTriples s H hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22)) := by
  classical
  have hB : ∀ t ∈ robustBadTriples s H hH τ, IsDistinctTriple t := by
    intro t ht
    unfold robustBadTriples at ht
    exact (Finset.mem_filter.mp ht).2.1
  apply treatProb_le_exp_deterministicMarkovCore hm s H hH (robustBadTriples s H hH τ) hB hτ
  -- Discharge `havoid` geometrically via cyclic rotation to `p₀ = posIso r`!
  intro π σ hsimp r hgap1 hgap2 hmemB
  unfold robustBadTriples at hmemB
  obtain ⟨_, hD, hpert⟩ := (Finset.mem_filter.mp hmemB).2
  let π' := liftCorePerm H hH σ * π
  let posIso := (corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)
  let p₀ := (posIso r).val
  let p₁ := (posIso (r + 1)).val
  let p₂ := (posIso (r + 2)).val
  let p₃ := (posIso (r + 3)).val
  obtain ⟨h01, h12, h23⟩ := cyclic_four_pos_lt hm H hH π r
  have h3n : (p₃ - p₀).val < n := (p₃ - p₀).isLt
  -- Rotate `π'` by `p₀.val` so `p₀` moves to `0`, `p₁` to `j₁`, `p₂` to `j₂`.
  let d := p₀.val
  let π_rot := π' * (cyclicShift n) ^ d
  have hsimp_rot : s.IsSimpleWalk π_rot :=
    (s.isSimpleWalk_comp_dihedral π'
      (pow_mem (cyclicShift_mem_dihedralSubgroup n) d)).mpr hsimp
  have hshift_apply : ∀ k : Fin n, π_rot k = π' (k + p₀) := by
    intro k
    change π' (((cyclicShift n) ^ d) k) = π' (k + p₀)
    have hpow : ((cyclicShift n) ^ d) k = k + p₀ := by
      have h1 : ∀ t : ℕ, ((cyclicShift n) ^ t) k = k + Fin.ofNat n t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            change finRotate n (k + Fin.ofNat n t) = k + Fin.ofNat n (t + 1)
            cases n with
            | zero => exact absurd rfl (NeZero.ne 0)
            | succ n' =>
                rw [finRotate_apply, add_assoc]
                congr 1; apply Fin.ext; simp [Fin.val_add]
      rw [h1 d]
      congr 1; apply Fin.ext; change p₀.val % n = p₀.val; exact Nat.mod_eq_of_lt p₀.isLt
    rw [hpow]
  -- Match `s.steps (π_rot 0)`, `s.steps (π_rot j₁)`, `s.steps (π_rot j₂)` to `va, vb, vc`.
  let j₁ := (p₁ - p₀).val
  let j₂ := (p₂ - p₀).val
  have h01' : 0 < j₁ := h01
  have h12' : j₁ < j₂ := h12
  have h23' : j₂ < (p₃ - p₀).val := h23
  have hr12 : r + 1 + 1 = r + 2 := by
    rw [add_assoc]; congr 1; apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
    change (1 + 1) % m = 2 % m; rfl
  have hpos_eq : corePosSet H π' = corePosSet H π := by
    ext k; simp only [corePosSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact liftCorePerm_mul_mem_iff H hH σ π k
  have hcore_step : ∀ u : Fin m,
      (H.orderIsoOfFin hH (corePerm H hH π' u)).val = π' (posIso u).val := by
    intro u
    rw [corePerm_apply_val]
    have hcongr : ∀ {a b : Finset (Fin n)} (h : a = b) (ha : a.card = m) (hb : b.card = m),
        (a.orderIsoOfFin ha u).val = (b.orderIsoOfFin hb u).val := by
      intro a b h ha hb; subst h; rfl
    rw [hcongr hpos_eq (card_corePosSet H hH π') (card_corePosSet H hH π)]
  have hrot0 : π_rot ⟨0, by omega⟩ = (H.orderIsoOfFin hH (corePerm H hH π' r)).val := by
    rw [hshift_apply, hcore_step]; congr 1; apply Fin.ext; simp [p₀]
  have hrot1 : π_rot ⟨j₁, by omega⟩ = (H.orderIsoOfFin hH (corePerm H hH π' (r + 1))).val := by
    rw [hshift_apply, hcore_step]; congr 1
    have : (⟨j₁, by omega⟩ : Fin n) = p₁ - p₀ := Fin.ext rfl
    rw [this, sub_add_cancel]
  have hrot2 : π_rot ⟨j₂, by omega⟩ = (H.orderIsoOfFin hH (corePerm H hH π' (r + 2))).val := by
    rw [hshift_apply, hcore_step]; congr 1
    have : (⟨j₂, by omega⟩ : Fin n) = p₂ - p₀ := Fin.ext rfl
    rw [this, sub_add_cancel]
  -- Decompose `w = waypoint π_rot j₂ - waypoint π_rot 1 = vb + Δ₁ + Δ₂`.
  let vb := s.steps (H.orderIsoOfFin hH (corePerm H hH π' (r + 1))).val
  let Δ₁ : Plane := ∑ k ∈ Finset.Ico 1 j₁, if h : k < n then s.steps (π_rot ⟨k, h⟩) else 0
  let Δ₂ : Plane := ∑ k ∈ Finset.Ico (j₁ + 1) j₂, if h : k < n then s.steps (π_rot ⟨k, h⟩) else 0
  have hw : s.waypoint π_rot j₂ - s.waypoint π_rot 1 = vb + (Δ₁ + Δ₂) := by
    rw [waypoint_sub_eq_sum_Ico s π_rot (by omega) (by omega)]
    have hsplit1 : Finset.Ico 1 j₂ = Finset.Ico 1 j₁ ∪ Finset.Ico j₁ j₂ :=
      (Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ j₁) (by omega : j₁ ≤ j₂)).symm
    have hdisj1 : Disjoint (Finset.Ico 1 j₁) (Finset.Ico j₁ j₂) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := (Finset.mem_Ico.mp hk1).2; have := (Finset.mem_Ico.mp hk2).1; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have hsplit2 : Finset.Ico j₁ j₂ = insert j₁ (Finset.Ico (j₁ + 1) j₂) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : j₁ ∉ Finset.Ico (j₁ + 1) j₂ := by simp
    rw [hsplit2, Finset.sum_insert hnotmem]
    have hj1_lt : j₁ < n := by omega
    simp only [hj1_lt, ↓reduceDIte, hrot1]
    change Δ₁ + (vb + Δ₂) = vb + (Δ₁ + Δ₂)
    abel
  -- Bound `l1Norm Δ₁ ≤ gapDustMass r` and `l1Norm Δ₂ ≤ gapDustMass (r + 1)`.
  have hΔ1_le : l1Norm Δ₁ ≤ gapDustMass s H hH π r := by
    refine (l1Norm_sum_le _ _).trans ?_
    unfold gapDustMass
    refine le_of_eq (Finset.sum_bij (fun k hk => (⟨k, by
        have := (Finset.mem_Ico.mp hk).2; omega⟩ : Fin n) + p₀) ?_ ?_ ?_ ?_)
    · intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change 0 < ((⟨k, by omega⟩ : Fin n) + p₀ - p₀).val
        rw [add_sub_cancel_right]; exact hk1
      · change ((⟨k, by omega⟩ : Fin n) + p₀ - p₀).val < (p₁ - p₀).val
        rw [add_sub_cancel_right]; exact hk2
    · intro k₁ hk1 k₂ hk2 h
      have := add_right_cancel h
      exact congrArg Fin.val this
    · intro x hx
      obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
      refine ⟨(x - p₀).val, Finset.mem_Ico.mpr ⟨hx1, hx2⟩, ?_⟩
      have : (⟨(x - p₀).val, (x - p₀).isLt⟩ : Fin n) = x - p₀ := Fin.ext rfl
      rw [this, sub_add_cancel]
    · intro k hk
      have hkn : k < n := by have := (Finset.mem_Ico.mp hk).2; omega
      simp only [hkn, ↓reduceDIte, hshift_apply]
      have hmem_gap : (⟨k, hkn⟩ : Fin n) + p₀ ∈ gapDustPos H hH π r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change 0 < ((⟨k, hkn⟩ : Fin n) + p₀ - p₀).val
          rw [add_sub_cancel_right]; exact (Finset.mem_Ico.mp hk).1
        · change ((⟨k, hkn⟩ : Fin n) + p₀ - p₀).val < (p₁ - p₀).val
          rw [add_sub_cancel_right]; exact (Finset.mem_Ico.mp hk).2
      have hnotH := gapDustPos_notMem_H (by omega) H hH π r hmem_gap
      rw [liftCorePerm_mul_apply_of_notMem H hH σ π hnotH]
  have hΔ2_le : l1Norm Δ₂ ≤ gapDustMass s H hH π (r + 1) := by
    refine (l1Norm_sum_le _ _).trans ?_
    unfold gapDustMass
    refine le_of_eq (Finset.sum_bij (fun k hk => (⟨k, by
        have := (Finset.mem_Ico.mp hk).2; omega⟩ : Fin n) + p₀) ?_ ?_ ?_ ?_)
    · intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      have hkn : k < n := by omega
      have hsub_eq : (⟨k, hkn⟩ : Fin n) + p₀ - p₁ = (⟨k, hkn⟩ : Fin n) - (p₁ - p₀) := by abel
      have hsub_val : ((⟨k, hkn⟩ : Fin n) - (p₁ - p₀)).val = k - j₁ := by
        rw [Fin.val_sub]
        have h1 : j₁ < k := by omega
        change (n - j₁ + k) % n = k - j₁
        rw [show n - j₁ + k = (k - j₁) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hsub2_eq : p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) := by abel
      have hsub2_val : (p₂ - p₁).val = j₂ - j₁ := by
        rw [hsub2_eq, Fin.val_sub]
        change (n - j₁ + j₂) % n = j₂ - j₁
        rw [show n - j₁ + j₂ = (j₂ - j₁) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change 0 < ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val
        rw [hsub_eq, hsub_val]; omega
      · change ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val < ((posIso (r + 1 + 1)).val - p₁).val
        rw [hr12]; change ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val < (p₂ - p₁).val
        rw [hsub_eq, hsub_val, hsub2_val]; omega
    · intro k₁ _ k₂ _ h
      exact congrArg Fin.val (add_right_cancel h)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
      change 0 < (x - p₁).val at hx1
      change (x - p₁).val < ((posIso (r + 1 + 1)).val - p₁).val at hx2
      rw [hr12] at hx2
      change (x - p₁).val < (p₂ - p₁).val at hx2
      have hsub2_eq : p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) := by abel
      have hsub2_val : (p₂ - p₁).val = j₂ - j₁ := by
        rw [hsub2_eq, Fin.val_sub]
        change (n - j₁ + j₂) % n = j₂ - j₁
        rw [show n - j₁ + j₂ = (j₂ - j₁) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hxp0 : (x - p₀).val = j₁ + (x - p₁).val := by
        have hsum : x - p₀ = (p₁ - p₀) + (x - p₁) := by abel
        rw [hsum, Fin.val_add]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨(x - p₀).val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have : (⟨(x - p₀).val, (x - p₀).isLt⟩ : Fin n) = x - p₀ := Fin.ext rfl
      rw [this, sub_add_cancel]
    · intro k hk
      have hkn : k < n := by have := (Finset.mem_Ico.mp hk).2; omega
      simp only [hkn, ↓reduceDIte, hshift_apply]
      have hmem_gap : (⟨k, hkn⟩ : Fin n) + p₀ ∈ gapDustPos H hH π (r + 1) := by
        have hk1 := (Finset.mem_Ico.mp hk).1
        have hk2 := (Finset.mem_Ico.mp hk).2
        have hsub_eq : (⟨k, hkn⟩ : Fin n) + p₀ - p₁ = (⟨k, hkn⟩ : Fin n) - (p₁ - p₀) := by abel
        have hsub_val : ((⟨k, hkn⟩ : Fin n) - (p₁ - p₀)).val = k - j₁ := by
          rw [Fin.val_sub]
          change (n - j₁ + k) % n = k - j₁
          rw [show n - j₁ + k = (k - j₁) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hsub2_eq : p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) := by abel
        have hsub2_val : (p₂ - p₁).val = j₂ - j₁ := by
          rw [hsub2_eq, Fin.val_sub]
          change (n - j₁ + j₂) % n = j₂ - j₁
          rw [show n - j₁ + j₂ = (j₂ - j₁) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change 0 < ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val
          rw [hsub_eq, hsub_val]; omega
        · change ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val < ((posIso (r + 1 + 1)).val - p₁).val
          rw [hr12]; change ((⟨k, hkn⟩ : Fin n) + p₀ - p₁).val < (p₂ - p₁).val
          rw [hsub_eq, hsub_val, hsub2_val]; omega
      have hnotH := gapDustPos_notMem_H (by omega) H hH π (r + 1) hmem_gap
      rw [liftCorePerm_mul_apply_of_notMem H hH σ π hnotH]
  have hΔ_norm : l1Norm (Δ₁ + Δ₂) ≤ 2 * τ := by
    have htr := l1Norm_add_le Δ₁ Δ₂
    linarith
  obtain ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩ := hpert (Δ₁ + Δ₂) hΔ_norm
  have hnot_simp : ¬ s.IsSimpleWalk π_rot := by
    apply not_isSimpleWalk_of_nonAdj_det2_pos s π_rot (i := 0) (j := j₂)
      (by omega) (by omega) (by omega)
    · rw [hrot0, hrot2]; exact hD
    · rw [hrot2, hw]; exact hp1_lo
    · rw [hrot0, hrot2, hw]; exact hp1_hi
    · rw [hrot0, hw]; exact hp2_lo
    · rw [hrot0, hrot2, hw]; exact hp2_hi
  exact hnot_simp hsimp_rot

/-- **Explicit `1 / (n - 1)` End-to-End Geometric Deterministic-Markov Core Theorem**:
If `n ≥ 2`, `H : Finset (Fin n)` has size `m ≥ 4`, `τ > 0`, and
`μ_H(τ) = |robustBadTriples s H hH τ| / ((m - 1)(m - 2))` satisfies both
`44 * Real.log ((n : ℝ) - 1) ≤ μ_H(τ)` and `8 * Real.log 2 * (M_dust / τ) ≤ μ_H(τ)`,
then `s.treatProb ≤ 1 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_one_div_robustBadTriples {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 4 ≤ m) (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    {τ : ℝ} (hτ : 0 < τ)
    (hμ : 44 * Real.log ((n : ℝ) - 1) ≤
      ((robustBadTriples s H hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ))
    (hτ_cond : 8 * Real.log 2 * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) ≤
      ((robustBadTriples s H hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) :
    s.treatProb ≤ 1 / ((n : ℝ) - 1) := by
  have hbase := treatProb_le_exp_robustBadTriples hm s H hH hτ
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp_le :
      (2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) -
        (((robustBadTriples s H hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22) ≤
      -Real.log ((n : ℝ) - 1) := by
    linarith
  calc s.treatProb
      ≤ Real.exp (-Real.log ((n : ℝ) - 1)) := hbase.trans (Real.exp_le_exp.mpr hexp_le)
    _ = 1 / ((n : ℝ) - 1) := by rw [Real.exp_neg, Real.exp_log hn1_pos, one_div]

end DeterministicMarkovCore

end Rwd
