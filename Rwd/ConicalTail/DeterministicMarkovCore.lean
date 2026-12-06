/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.HeavyCoreTightGap
public import Rwd.ConicalTail.HeavyCoreCoupling

/-!
# Deterministic-Markov Heavy-Core Bound and `GL₂(ℝ)` Diagonal Rescaling

Establishes two universal, zero-concentration-tail tools for eliminating the `√(log n)` gap in
general planar step lists:

1. **`GL₂(ℝ)` Diagonal Rescaling (`exists_diagRescale_mass_concentration`)**:
   Every non-collinear `s : StepList n` is `GL₂(ℝ)`-equivalent (preserving `treatProb`) to a
   step list `s'` with `∑ |x_i| = ∑ |y_i| = 1`, total `ℓ¹`-length `2`, and at least `1 / 2`
   (i.e. `25%`) of the total `ℓ¹`-length carried by the negative-`y` subset `D = {i | y_i < 0}`.

2. **Deterministic-Markov Heavy-Core Bound (`treatProb_le_exp_deterministicMarkovCore`,
   `treatProb_le_one_div_deterministicMarkovCore`)**:
   For any core subset `H ⊆ Fin n` of size `m ≥ 4`, any threshold `τ > 0`, and the set
   `B_H(τ)` of `τ`-robust ordered bad triples in `H` (triples `(va, vb, vc)` whose `va`- and
   `vc`-edges still intersect under any intermediate dust perturbation `Δ` with `‖Δ‖₁ ≤ 2 τ`),
   conditioning on dust gap-runs via `SubpermDisintegration` and applying deterministic Markov
   (`∑ gapMass = M_dust`) plus `HeavyCoreCoupling` (`c = 11`) yields
   $$
   \mathrm{treatProb}(s) \le
     \exp\!\left(\frac{2 \log 2}{11} \frac{M_{\mathrm{dust}}}{\tau} - \frac{\mu_H(\tau)}{22}\right),
   $$
   where `μ_H(τ) = |B_H(τ)| / ((m - 1)(m - 2))`. In particular, whenever
   `μ_H(τ) ≥ 44 log(n - 1)` and `τ ≥ 8 (log 2) M_dust / μ_H(τ)`, we obtain
   `treatProb(s) ≤ 1 / (n - 1) ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace DeterministicMarkovCore

open StepList CutAndInsertBias SubpermDisintegration HeavyCoreTightGap HeavyCoreCoupling

/-! ### Part 1: `ℓ¹`-Norm and `GL₂(ℝ)` Diagonal Rescaling -/

/-- The `ℓ¹`-norm `|x| + |y|` on `Plane = ℝ × ℝ`. -/
def l1Norm (p : Plane) : ℝ := |p.1| + |p.2|

lemma l1Norm_nonneg (p : Plane) : 0 ≤ l1Norm p :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma l1Norm_add_le (p q : Plane) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  unfold l1Norm
  have h1 := abs_add_le p.1 q.1
  have h2 := abs_add_le p.2 q.2
  simp only [Prod.fst_add, Prod.snd_add]; linarith

lemma l1Norm_sum_le {ι : Type*} (S : Finset ι) (f : ι → Plane) :
    l1Norm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, l1Norm (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [l1Norm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := l1Norm_add_le (f a) (∑ x ∈ s, f x); linarith

/-- **`GL₂(ℝ)` Diagonal Rescaling Mass Concentration**:
If `X = ∑ |x_i| > 0` and `Y = ∑ |y_i| > 0`, then rescaling `(x, y) ↦ (x / X, y / Y)` preserves
`treatProb` and produces a step list `s'` with total `ℓ¹`-length `2` in which the negative-`y`
subset `D = {i | (s'.steps i).2 < 0}` carries `ℓ¹`-mass at least `1 / 2` (`25%` of total). -/
theorem exists_diagRescale_mass_concentration {n : ℕ} (s : StepList n)
    (hX : 0 < ∑ i : Fin n, |(s.steps i).1|)
    (hY : 0 < ∑ i : Fin n, |(s.steps i).2|) :
    ∃ s' : StepList n,
      s'.treatProb = s.treatProb ∧
      (∑ i : Fin n, l1Norm (s'.steps i) = 2) ∧
      (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (s'.steps i).2 < 0),
        l1Norm (s'.steps i) := by
  let X := ∑ i : Fin n, |(s.steps i).1|
  let Y := ∑ i : Fin n, |(s.steps i).2|
  let T : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun p => (p.1 / X, p.2 / Y)
      map_add' := fun p q => by ext <;> simp [add_div]
      map_smul' := fun c p => by ext <;> simp [mul_div_assoc]
      invFun := fun p => (p.1 * X, p.2 * Y)
      left_inv := fun p => by
        ext
        · exact div_mul_cancel₀ p.1 (ne_of_gt hX)
        · exact div_mul_cancel₀ p.2 (ne_of_gt hY)
      right_inv := fun p => by
        ext
        · exact mul_div_cancel_right₀ p.1 (ne_of_gt hX)
        · exact mul_div_cancel_right₀ p.2 (ne_of_gt hY) }
  let s' := s.mapLinear T
  have hsumX : ∑ i : Fin n, |(s'.steps i).1| = 1 := by
    have hstep : ∀ i : Fin n, |(s'.steps i).1| = |(s.steps i).1| / X := fun i => by
      change |(s.steps i).1 / X| = |(s.steps i).1| / X
      rw [abs_div, abs_of_pos hX]
    simp_rw [hstep, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (ne_of_gt hX)
  have hsumY : ∑ i : Fin n, |(s'.steps i).2| = 1 := by
    have hstep : ∀ i : Fin n, |(s'.steps i).2| = |(s.steps i).2| / Y := fun i => by
      change |(s.steps i).2 / Y| = |(s.steps i).2| / Y
      rw [abs_div, abs_of_pos hY]
    simp_rw [hstep, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (ne_of_gt hY)
  have hsumL1 : ∑ i : Fin n, l1Norm (s'.steps i) = 2 := by
    unfold l1Norm
    rw [Finset.sum_add_distrib, hsumX, hsumY]; norm_num
  -- Since `∑ (s'.steps i).2 = 0` and `∑ |(s'.steps i).2| = 1`, `∑_{y < 0} (-y) = 1 / 2`.
  have hzeroY : ∑ i : Fin n, (s'.steps i).2 = 0 := by
    have := congrArg Prod.snd s'.sum_eq_zero
    simpa [Prod.snd_sum] using this
  let D := Finset.univ.filter fun i : Fin n => (s'.steps i).2 < 0
  let U := Finset.univ.filter fun i : Fin n => ¬ ((s'.steps i).2 < 0)
  have hsum_neg : ∑ i ∈ D, (-(s'.steps i).2) = 1 / 2 := by
    have hsplit_abs : ∑ i ∈ D, |(s'.steps i).2| + ∑ i ∈ U, |(s'.steps i).2| = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact hsumY
    have hsplit_val : ∑ i ∈ D, (s'.steps i).2 + ∑ i ∈ U, (s'.steps i).2 = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact hzeroY
    have hD_abs : ∑ i ∈ D, |(s'.steps i).2| = ∑ i ∈ D, (-(s'.steps i).2) :=
      Finset.sum_congr rfl fun i hi => abs_of_neg (Finset.mem_filter.mp hi).2
    have hU_abs : ∑ i ∈ U, |(s'.steps i).2| = ∑ i ∈ U, (s'.steps i).2 :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (not_lt.mp (Finset.mem_filter.mp hi).2)
    rw [hD_abs, hU_abs] at hsplit_abs
    rw [Finset.sum_neg_distrib] at hsplit_abs ⊢
    linarith
  have hD_mass : (1 / 2 : ℝ) ≤ ∑ i ∈ D, l1Norm (s'.steps i) := by
    rw [← hsum_neg]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold l1Norm
    have hneg : (s'.steps i).2 < 0 := (Finset.mem_filter.mp hi).2
    rw [abs_of_neg hneg]
    linarith [abs_nonneg (s'.steps i).1]
  exact ⟨s', s.treatProb_mapLinear T, hsumL1, hD_mass⟩

/-! ### Part 2: Deterministic-Markov Heavy-Core Coupling Bound -/

/-- A distinct ordered triple `(a, b, c)` in `Fin m` is `τ`-robust for core `H` (`H.card = m`)
if `0 < det2 va vc` and every dust perturbation `Δ` with `l1Norm Δ ≤ 2 * τ` keeps
`det2 vc (vb + Δ)` and `det2 (vb + Δ) va` inside `[0, det2 va vc]`. -/
def IsRobustBadTriple {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (τ : ℝ) (t : Fin m × Fin m × Fin m) : Prop :=
  IsDistinctTriple t ∧
  let va := s.steps (H.orderIsoOfFin hH t.1).val
  let vb := s.steps (H.orderIsoOfFin hH t.2.1).val
  let vc := s.steps (H.orderIsoOfFin hH t.2.2).val
  0 < det2 va vc ∧
  ∀ Δ : Plane, l1Norm Δ ≤ 2 * τ →
    0 ≤ det2 vc (vb + Δ) ∧ det2 vc (vb + Δ) ≤ det2 va vc ∧
    0 ≤ det2 (vb + Δ) va ∧ det2 (vb + Δ) va ≤ det2 va vc

/-- The finset of `τ`-robust ordered bad core triples in `Fin m`. -/
noncomputable def robustBadTriples {n m : ℕ} (s : StepList n) (H : Finset (Fin n))
    (hH : H.card = m) (τ : ℝ) : Finset (Fin m × Fin m × Fin m) := by
  classical
  exact Finset.univ.filter (IsRobustBadTriple s H hH τ)

/-- The cyclic dust positions strictly between the `r`-th and `(r + 1)`-th core positions in `π`. -/
def gapDustPos {n m : ℕ} [NeZero n] [NeZero m] (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) (r : Fin m) : Finset (Fin n) :=
  let posIso := (corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)
  let p := (posIso r).val
  let q := (posIso (r + 1)).val
  Finset.univ.filter fun k : Fin n =>
    0 < (k - p).val ∧ (k - p).val < (q - p).val

/-- Total `ℓ¹`-mass of the dust steps lying in the `r`-th cyclic core gap of `π`. -/
def gapDustMass {n m : ℕ} [NeZero n] [NeZero m] (s : StepList n) (H : Finset (Fin n))
    (hH : H.card = m) (π : Equiv.Perm (Fin n)) (r : Fin m) : ℝ :=
  ∑ k ∈ gapDustPos H hH π r, l1Norm (s.steps (π k))

/-- Every position in `gapDustPos H hH π r` is a dust position (`π k ∉ H`). -/
lemma gapDustPos_notMem_H {n m : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m)
    (H : Finset (Fin n)) (hH : H.card = m) (π : Equiv.Perm (Fin n)) (r : Fin m)
    {k : Fin n} (hk : k ∈ gapDustPos H hH π r) :
    π k ∉ H := by
  let posIso := (corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)
  let p := (posIso r).val
  let q := (posIso (r + 1)).val
  obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hk).2
  intro hmemH
  have hk_core : k ∈ corePosSet H π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemH⟩
  let u : Fin m := posIso.symm ⟨k, hk_core⟩
  have hu_val : (posIso u).val = k := congrArg Subtype.val (posIso.apply_symm_apply ⟨k, hk_core⟩)
  have hkp : k ≠ p := fun h => by rw [h, sub_self, Fin.val_zero] at hpos; omega
  have hsub_val : ∀ x : Fin n,
      (x - p).val = if p.val ≤ x.val then x.val - p.val else x.val + n - p.val := by
    intro x; rw [Fin.val_sub]
    have hx := x.isLt; have hp := p.isLt
    split_ifs with hle
    · rw [show n - p.val + x.val = (x.val - p.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show n - p.val + x.val = x.val + n - p.val by omega,
        Nat.mod_eq_of_lt (by omega)]
  rw [hsub_val k, hsub_val q] at hlt
  by_cases hrlast : r.val + 1 < m
  · -- `r < r + 1`, so `p < q`.
    have hr_lt : r < r + 1 := by
      change r.val < (r + 1).val
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hrlast]
      omega
    have hpq : p.val < q.val := posIso.lt_iff_lt.mpr hr_lt
    simp only [hpq.le, ↓reduceIte] at hlt
    split_ifs at hlt with hpk
    · have hlt_kq : k.val < q.val := by omega
      have hlt_pk : p.val < k.val := by
        have : k.val ≠ p.val := fun h => hkp (Fin.ext h)
        omega
      have hu_gt : r < u := posIso.lt_iff_lt.mp (by
        change (posIso r).val.val < (posIso u).val.val; rw [hu_val]; exact hlt_pk)
      have hu_lt : u < r + 1 := posIso.lt_iff_lt.mp (by
        change (posIso u).val.val < (posIso (r + 1)).val.val; rw [hu_val]; exact hlt_kq)
      have hr1_val : (r + 1).val = r.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hrlast]
      have : r.val < u.val := hu_gt
      have : u.val < (r + 1).val := hu_lt
      omega
    · have := q.isLt; omega
  · -- `r.val = m - 1`, so `r + 1 = 0`, `q < p`.
    have hrl : r.val = m - 1 := by have := r.isLt; omega
    have hr1_0 : r + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hrl,
        show m - 1 + 1 = m by omega, Nat.mod_self, Fin.val_zero]
    have hr_gt0 : (0 : Fin m) < r := by
      change (0 : Fin m).val < r.val; rw [Fin.val_zero]; omega
    have hqp : q.val < p.val := by
      have : r + 1 < r := by rw [hr1_0]; exact hr_gt0
      exact posIso.lt_iff_lt.mpr this
    have hnotpq : ¬ p.val ≤ q.val := by omega
    simp only [hnotpq, ↓reduceIte] at hlt
    split_ifs at hlt with hpk
    · -- `p < k`, so `r < u`, impossible since `r.val = m - 1`!
      have hlt_pk : p.val < k.val := by
        have : k.val ≠ p.val := fun h => hkp (Fin.ext h)
        omega
      have hu_gt : r < u := posIso.lt_iff_lt.mp (by
        change (posIso r).val.val < (posIso u).val.val; rw [hu_val]; exact hlt_pk)
      have := u.isLt; change r.val < u.val at hu_gt; omega
    · -- `k < p` and `k < q`, so `u < r + 1 = 0`, impossible!
      have hlt_kq : k.val < q.val := by omega
      have hu_lt : u < r + 1 := posIso.lt_iff_lt.mp (by
        change (posIso u).val.val < (posIso (r + 1)).val.val; rw [hu_val]; exact hlt_kq)
      rw [hr1_0] at hu_lt
      exact absurd hu_lt (Fin.not_lt_zero u)

/-- The cyclic dust gaps `gapDustPos H hH π r` (`r : Fin m`) are pairwise disjoint. -/
private lemma pairwiseDisjoint_gapDustPos {n m : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m)
    (H : Finset (Fin n)) (hH : H.card = m) (π : Equiv.Perm (Fin n)) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (gapDustPos H hH π) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk1 hk2
  let posIso := (corePosSet H π).orderIsoOfFin (card_corePosSet H hH π)
  -- If `k ∈ gapDustPos r`, then `r` is the last core index before `k`.
  have hchar : ∀ r : Fin m, k ∈ gapDustPos H hH π r →
      (∀ s : Fin m, (posIso s).val.val < k.val → s ≤ r) ∧
      ((posIso r).val.val < k.val ∨ r.val = m - 1) := by
    intro r hkr
    obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hkr).2
    let p := (posIso r).val
    let q := (posIso (r + 1)).val
    have hsub_val : ∀ x : Fin n,
        (x - p).val = if p.val ≤ x.val then x.val - p.val else x.val + n - p.val := by
      intro x; rw [Fin.val_sub]
      have hx := x.isLt; have hp := p.isLt
      split_ifs with hle
      · rw [show n - p.val + x.val = (x.val - p.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show n - p.val + x.val = x.val + n - p.val by omega, Nat.mod_eq_of_lt (by omega)]
    have hkp : k ≠ p := fun h => by rw [h, sub_self, Fin.val_zero] at hpos; omega
    rw [hsub_val k, hsub_val q] at hlt
    by_cases hrlast : r.val + 1 < m
    · have hr_lt : r < r + 1 := by
        change r.val < (r + 1).val
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hrlast]
        omega
      have hpq : p.val < q.val := posIso.lt_iff_lt.mpr hr_lt
      simp only [hpq.le, ↓reduceIte] at hlt
      split_ifs at hlt with hpk
      · have hlt_pk : p.val < k.val := by
          have : k.val ≠ p.val := fun h => hkp (Fin.ext h); omega
        refine ⟨fun s hs => ?_, Or.inl hlt_pk⟩
        by_contra hnot; push Not at hnot
        have hr1_le : r + 1 ≤ s := by
          change (r + 1).val ≤ s.val
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
            Nat.mod_eq_of_lt hrlast]
          have : r.val < s.val := hnot; omega
        have hqs : q.val ≤ (posIso s).val.val := posIso.le_iff_le.mpr hr1_le
        omega
      · have := q.isLt; omega
    · have hrl : r.val = m - 1 := by have := r.isLt; omega
      exact ⟨fun s _ => by change s.val ≤ r.val; have := s.isLt; omega, Or.inr hrl⟩
  obtain ⟨h1_max, h1_lo⟩ := hchar r₁ hk1
  obtain ⟨h2_max, h2_lo⟩ := hchar r₂ hk2
  rcases h1_lo with h1lt | h1last
  · have hr1_le_r2 : r₁ ≤ r₂ := h2_max r₁ h1lt
    rcases h2_lo with h2lt | h2last
    · exact hne (le_antisymm hr1_le_r2 (h1_max r₂ h2lt))
    · -- `r₂.val = m - 1` and `p₁ < k`, so `k ∈ gapDustPos r₂` requires `k < p₀` or `p_{m-1} < k`.
      -- If `p_{m-1} < k`, then `r₂ ≤ r₁`, contradiction; if `k < p₀`, then `p₁ < p₀`, impossible!
      obtain ⟨hpos2, hlt2⟩ := (Finset.mem_filter.mp hk2).2
      change 0 < (k - (posIso r₂).val).val at hpos2
      change (k - (posIso r₂).val).val < ((posIso (r₂ + 1)).val - (posIso r₂).val).val at hlt2
      have hsub_val : ∀ x y : Fin n,
          (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + n - y.val := by
        intro x y; rw [Fin.val_sub]
        have hx := x.isLt; have hy := y.isLt
        split_ifs with hle
        · rw [show n - y.val + x.val = (x.val - y.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · rw [show n - y.val + x.val = x.val + n - y.val by omega, Nat.mod_eq_of_lt (by omega)]
      have hr21_0 : r₂ + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), h2last,
          show m - 1 + 1 = m by omega, Nat.mod_self, Fin.val_zero]
      have hq2p2 : (posIso (r₂ + 1)).val.val < (posIso r₂).val.val := by
        rw [hr21_0]
        exact posIso.lt_iff_lt.mpr (by change (0 : Fin m).val < r₂.val; rw [Fin.val_zero]; omega)
      rw [hsub_val, hsub_val] at hlt2
      have hnot : ¬ (posIso r₂).val.val ≤ (posIso (r₂ + 1)).val.val := by omega
      simp only [hnot, ↓reduceIte] at hlt2
      split_ifs at hlt2 with hkp2
      · have hkp2' : (posIso r₂).val.val < k.val := by
          have : k ≠ (posIso r₂).val := fun h => by rw [h, sub_self, Fin.val_zero] at hpos2; omega
          have : k.val ≠ (posIso r₂).val.val := fun h => this (Fin.ext h)
          omega
        exact hne (le_antisymm hr1_le_r2 (h1_max r₂ hkp2'))
      · have hk_lt_q2 : k.val < (posIso 0).val.val := by rw [← hr21_0]; omega
        have hp0_le_p1 : (posIso 0).val.val ≤ (posIso r₁).val.val :=
          posIso.le_iff_le.mpr (Fin.zero_le r₁)
        omega
  · rcases h2_lo with h2lt | h2last
    · have hr2_le_r1 : r₂ ≤ r₁ := h1_max r₂ h2lt
      obtain ⟨hpos1, hlt1⟩ := (Finset.mem_filter.mp hk1).2
      change 0 < (k - (posIso r₁).val).val at hpos1
      change (k - (posIso r₁).val).val < ((posIso (r₁ + 1)).val - (posIso r₁).val).val at hlt1
      have hsub_val : ∀ x y : Fin n,
          (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + n - y.val := by
        intro x y; rw [Fin.val_sub]
        have hx := x.isLt; have hy := y.isLt
        split_ifs with hle
        · rw [show n - y.val + x.val = (x.val - y.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · rw [show n - y.val + x.val = x.val + n - y.val by omega, Nat.mod_eq_of_lt (by omega)]
      have hr11_0 : r₁ + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), h1last,
          show m - 1 + 1 = m by omega, Nat.mod_self, Fin.val_zero]
      have hq1p1 : (posIso (r₁ + 1)).val.val < (posIso r₁).val.val := by
        rw [hr11_0]
        exact posIso.lt_iff_lt.mpr (by change (0 : Fin m).val < r₁.val; rw [Fin.val_zero]; omega)
      rw [hsub_val, hsub_val] at hlt1
      have hnot : ¬ (posIso r₁).val.val ≤ (posIso (r₁ + 1)).val.val := by omega
      simp only [hnot, ↓reduceIte] at hlt1
      split_ifs at hlt1 with hkp1
      · have hkp1' : (posIso r₁).val.val < k.val := by
          have : k ≠ (posIso r₁).val := fun h => by rw [h, sub_self, Fin.val_zero] at hpos1; omega
          have : k.val ≠ (posIso r₁).val.val := fun h => this (Fin.ext h)
          omega
        exact hne (le_antisymm (h2_max r₁ hkp1') hr2_le_r1)
      · have hk_lt_q1 : k.val < (posIso 0).val.val := by rw [← hr11_0]; omega
        have hp0_le_p2 : (posIso 0).val.val ≤ (posIso r₂).val.val :=
          posIso.le_iff_le.mpr (Fin.zero_le r₂)
        omega
    · exact hne (Fin.ext (by omega))

/-- **Deterministic Total Gap Mass Bound**:
`∑ r : Fin m, gapDustMass s H hH π r ≤ ∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)`. -/
lemma sum_gapDustMass_le {n m : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m) (s : StepList n)
    (H : Finset (Fin n)) (hH : H.card = m) (π : Equiv.Perm (Fin n)) :
    ∑ r : Fin m, gapDustMass s H hH π r ≤
      ∑ j ∈ Finset.univ \ H, l1Norm (s.steps j) := by
  unfold gapDustMass
  rw [← Finset.sum_biUnion (pairwiseDisjoint_gapDustPos hm H hH π)]
  have hsub : (Finset.univ.biUnion fun r : Fin m => gapDustPos H hH π r) ⊆
      Finset.univ.filter fun k : Fin n => π k ∉ H := by
    intro k hk
    obtain ⟨r, _, hkr⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gapDustPos_notMem_H hm H hH π r hkr⟩
  calc ∑ k ∈ Finset.univ.biUnion (fun r : Fin m => gapDustPos H hH π r), l1Norm (s.steps (π k))
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => π k ∉ H), l1Norm (s.steps (π k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => l1Norm_nonneg _
    _ = ∑ j ∈ Finset.univ \ H, l1Norm (s.steps j) := by
        refine Finset.sum_bij (fun k _ => π k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        · intro k₁ _ k₂ _ h; exact π.injective h
        · intro j hj
          exact ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_sdiff.mp hj).2⟩, π.apply_symm_apply j⟩

/-- **Deterministic Markov Wide-Gap Count**:
For any `τ > 0`, the number `W` of wide gaps (`τ < gapDustMass s H hH π r`) satisfies
`τ * W ≤ M_dust`. -/
lemma mul_card_wideGaps_le {n m : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m) (s : StepList n)
    (H : Finset (Fin n)) (hH : H.card = m) (π : Equiv.Perm (Fin n)) {τ : ℝ} (_hτ : 0 < τ) :
    τ * ((Finset.univ.filter fun r : Fin m => τ < gapDustMass s H hH π r).card : ℝ) ≤
      ∑ j ∈ Finset.univ \ H, l1Norm (s.steps j) := by
  let W := Finset.univ.filter fun r : Fin m => τ < gapDustMass s H hH π r
  calc τ * (W.card : ℝ)
      = ∑ _r ∈ W, τ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ W, gapDustMass s H hH π r :=
        Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
    _ ≤ ∑ r : Fin m, gapDustMass s H hH π r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
          Finset.sum_nonneg fun _ _ => l1Norm_nonneg _
    _ ≤ ∑ j ∈ Finset.univ \ H, l1Norm (s.steps j) := sum_gapDustMass_le hm s H hH π

/-- **Deterministic-Markov Heavy-Core Coupling Bound (Abstract Tight-Slot Form)**:
If for every background `π` and core permutation `σ`, any simple walk `liftCorePerm H hH σ * π`
avoids `B_H` at every slot `r : Fin m` whose two adjacent dust gaps are both tight
(`gapDustMass ≤ τ`), then
$$
\mathrm{treatProb}(s) \le
  \exp\!\left(\frac{2 \log 2}{11} \frac{M_{\mathrm{dust}}}{\tau} -
    \frac{|B_H|}{22 (m - 1)(m - 2)}\right).
$$ -/
theorem treatProb_le_exp_deterministicMarkovCore {n m : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B_H : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B_H, IsDistinctTriple t)
    {τ : ℝ} (hτ : 0 < τ)
    (havoid : ∀ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)),
      s.IsSimpleWalk (liftCorePerm H hH σ * π) →
      ∀ r : Fin m,
        gapDustMass s H hH π r ≤ τ →
        gapDustMass s H hH π (r + 1) ≤ τ →
        (corePerm H hH (liftCorePerm H hH σ * π) r,
         corePerm H hH (liftCorePerm H hH σ * π) (r + 1),
         corePerm H hH (liftCorePerm H hH σ * π) (r + 2)) ∉ B_H) :
    s.treatProb ≤
      Real.exp ((2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) -
        ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22)) := by
  classical
  have htreat : s.treatProb =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card : ℝ) /
        (n.factorial : ℝ) := by
    simp [StepList.treatProb, Fintype.card_subtype]
  rw [htreat]
  apply prob_le_of_liftCorePerm_bound H hH (fun π => s.IsSimpleWalk π)
  intro π
  let W := Finset.univ.filter fun r : Fin m => τ < gapDustMass s H hH π r
  let K := 2 * W.card
  have hbad_le : ∀ σ : Equiv.Perm (Fin m), s.IsSimpleWalk (liftCorePerm H hH σ * π) →
      badCycCount B_H (corePerm H hH (liftCorePerm H hH σ * π)) ≤ K := by
    intro σ hsimp
    let W_shift := W.image fun r : Fin m => r - 1
    have hsub : (Finset.univ.filter fun r : Fin m =>
        (corePerm H hH (liftCorePerm H hH σ * π) r,
         corePerm H hH (liftCorePerm H hH σ * π) (r + 1),
         corePerm H hH (liftCorePerm H hH σ * π) (r + 2)) ∈ B_H) ⊆ W ∪ W_shift := by
      intro r hr
      have hmem := (Finset.mem_filter.mp hr).2
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have h1 : gapDustMass s H hH π r ≤ τ := by
        by_contra hgt; push Not at hgt
        exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have h2 : gapDustMass s H hH π (r + 1) ≤ τ := by
        by_contra hgt; push Not at hgt
        exact hnot.2 (Finset.mem_image.mpr ⟨r + 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, add_sub_cancel_right r 1⟩)
      exact havoid π σ hsimp r h1 h2 hmem
    calc badCycCount B_H (corePerm H hH (liftCorePerm H hH σ * π))
        ≤ (W ∪ W_shift).card := Finset.card_le_card hsub
      _ ≤ W.card + W_shift.card := Finset.card_union_le W W_shift
      _ ≤ W.card + W.card := Nat.add_le_add_left Finset.card_image_le _
      _ = K := by omega
  have hθ : 0 ≤ Real.log 2 / 11 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hfib := prob_fiber_le_exp_of_badCycCount_le hm H hH B_H hB
    (fun π => s.IsSimpleWalk π) π K (Real.log 2 / 11) hθ hbad_le
  have hexp2 : Real.exp (-11 * (Real.log 2 / 11)) = 1 / 2 := by
    rw [show -11 * (Real.log 2 / 11) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hexp2] at hfib
  have hW_le : (W.card : ℝ) ≤ (∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ := by
    rw [le_div_iff₀ hτ, mul_comm]
    exact mul_card_wideGaps_le (by omega) s H hH π hτ
  have hK_le : (K : ℝ) * (Real.log 2 / 11) ≤
      (2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) := by
    have hK_cast : (K : ℝ) = 2 * (W.card : ℝ) := by exact_mod_cast rfl
    rw [hK_cast]
    have hlog_nn : 0 ≤ 2 * Real.log 2 / 11 := by positivity
    calc 2 * (W.card : ℝ) * (Real.log 2 / 11)
        = (2 * Real.log 2 / 11) * (W.card : ℝ) := by ring
      _ ≤ (2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) :=
          mul_le_mul_of_nonneg_left hW_le hlog_nn
  refine hfib.trans (Real.exp_le_exp.mpr ?_)
  linarith

/-- **Explicit `1 / (n - 1)` Corollary of Deterministic-Markov Heavy-Core Bound**:
Under the hypotheses of `treatProb_le_exp_deterministicMarkovCore`, if
`μ_H ≥ 44 * Real.log ((n : ℝ) - 1)` and `(8 * Real.log 2) * (M_dust / τ) ≤ μ_H`, then
`s.treatProb ≤ 1 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_one_div_deterministicMarkovCore {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 4 ≤ m) (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B_H : Finset (Fin m × Fin m × Fin m)) (hB : ∀ t ∈ B_H, IsDistinctTriple t)
    {τ : ℝ} (hτ : 0 < τ)
    (havoid : ∀ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)),
      s.IsSimpleWalk (liftCorePerm H hH σ * π) →
      ∀ r : Fin m,
        gapDustMass s H hH π r ≤ τ →
        gapDustMass s H hH π (r + 1) ≤ τ →
        (corePerm H hH (liftCorePerm H hH σ * π) r,
         corePerm H hH (liftCorePerm H hH σ * π) (r + 1),
         corePerm H hH (liftCorePerm H hH σ * π) (r + 2)) ∉ B_H)
    (hμ : 44 * Real.log ((n : ℝ) - 1) ≤ (B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ))
    (hτ_cond : 8 * Real.log 2 * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) ≤
      (B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ)) :
    s.treatProb ≤ 1 / ((n : ℝ) - 1) := by
  have hbase := treatProb_le_exp_deterministicMarkovCore hm s H hH B_H hB hτ havoid
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp_le :
      (2 * Real.log 2 / 11) * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ) -
        ((B_H.card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) / 22) ≤
      -Real.log ((n : ℝ) - 1) := by
    linarith
  calc s.treatProb
      ≤ Real.exp (-Real.log ((n : ℝ) - 1)) := hbase.trans (Real.exp_le_exp.mpr hexp_le)
    _ = 1 / ((n : ℝ) - 1) := by rw [Real.exp_neg, Real.exp_log hn1_pos, one_div]

end DeterministicMarkovCore

end Rwd
