/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.ContractedChord

/-!
# Wave 56A: `O((1 + log K)^3 / |G|)` Centered-Bridge Persistence and `O(n^(-2/3) (1 + log n)^2)`

This module formalizes the unconditional `O(n^(-2/3) (1 + log n)^2)` upper bound for the
Randomly Walked Dog problem (Wave 56A), shaving a full `(1 + log K)` factor off
`Rwd.centered_bridge_persistence` and a `(1 + log n)^(1/3)` factor off
`Rwd.maxTreatProb_le_twoThirds_sevenThirds`:

1. **Heterogeneous adaptive-direction bound** (`adaptive_direction_bound_het`):
   for all `N ≥ 0` and cycle-dependent anticoncentration bounds `q : Fin N → ℝ`,
   `Pr(∃ θ ∈ [0, 1], ∀ r, |proj2D θ (V r)| ≤ B₀) ≤ (∏ r, q r) + 2 * ∑ r₀, ∏ r ≠ r₀, q r`.
2. **Heterogeneous Bonferroni & exact omit-1 weighted cycle factorial moments**
   (`bonferroni_prod_one_sub_le`, `expect_prod_q_testedCycles_le`,
   `expect_sum_erase_prod_testedCycles_le`):
   for `u_j = 1 - q_j ∈ [0, 1]` and even `m` with `(m + 1) b ≤ K`,
   `𝔼[∏ q_{|C|}] ≤ exp(-λ_u) + λ_u^(m+1)/(m+1)!` and
   `𝔼[∑_{C₀} ∏_{C ≠ C₀} q_{|C|}] ≤ λ * (exp(-λ_u) + λ_u^(m+1)/(m+1)!)`.
3. **Cycle-length-dependent centered-bridge persistence** (`centered_bridge_persistence_cube`):
   with `a = ⌈(13 / c₀) K l / g⌉`, `b = ⌊K / (200 l)⌋`, `q_j = M / √(zMin(j) + 1)`, and elementary
   telescoping `1 / (j √j) ≤ 2 / √(j - 1) - 2 / √j`, proves
   `bridgePersistProb c w B₀ ≤ C(B₀, c₀, γ) * (1 + Real.log K)^3 / |G|`.
4. **Unconditional `O(n^(-2/3) (1 + log n)^2)` master theorems**
   (`maxTreatProb_le_twoThirds_logSq`, `StepList.treatProb_le_twoThirds_logSq`):
   propagating `L^3 / |G|` through the protected-corner assembly and re-optimizing with
   `t = ⌈n^(2/3) / L⌉` and `h = ⌈n^(1/3) * L^(3/2)⌉`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Heterogeneous adaptive-direction bound -/

/-- **Heterogeneous adaptive-direction bound (all `N ≥ 0`)**:
given `N` independent finite probability spaces `(Ω r, p r)` with planar vectors `V r` and
coordinate-dependent fixed-direction bounds `q r ≥ 0` on `|proj2D θ (V r)| ≤ B₀` for all
`θ ∈ [0, 1]`, the probability that some `θ ∈ [0, 1]` puts all `N` vectors in `[-B₀, B₀]` is at
most `(∏ r, q r) + 2 * ∑ r₀, ∏ r ∈ univ.erase r₀, q r`. -/
theorem adaptive_direction_bound_het {N : ℕ}
    {Ω : Fin N → Type*} [∀ r, Fintype (Ω r)]
    (p : ∀ r, Ω r → ℝ) (hp_nonneg : ∀ r x, 0 ≤ p r x) (hp_sum : ∀ r, ∑ x : Ω r, p r x = 1)
    (V : ∀ r, Ω r → Plane) (B₀ : ℝ) (q : Fin N → ℝ) (hq : ∀ r, 0 ≤ q r)
    (hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      (∑ x : Ω r, if |proj2D θ (V r x)| ≤ B₀ then p r x else 0) ≤ q r) :
    (∑ ω : ∀ r, Ω r,
      @ite ℝ (∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀)
        (Classical.propDecidable _) (∏ r, p r (ω r)) 0) ≤
    (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
  classical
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
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_le
  have hzero_le :
      (∑ ω : ∀ r, Ω r, if ∀ r : Fin N, |proj2D 0 (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ ∏ r : Fin N, q r := by
    rw [sum_prod_weight_indicator p (fun r x => |proj2D 0 (V r x)| ≤ B₀)]
    refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun x _ => ?_)
      (fun r _ => hfixed 0 ⟨le_rfl, zero_le_one⟩ r)
    split_ifs
    · exact hp_nonneg r x
    · exact le_rfl
  have hcand_le : ∀ (r₀ : Fin N) (s : Bool),
      (∑ ω : ∀ r, Ω r,
        if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤ ∏ r ∈ Finset.univ.erase r₀, q r := by
    intro r₀ s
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
    have hprod_sub : (∏ r : {r : Fin N // r ≠ r₀}, q r.val) = ∏ r ∈ Finset.univ.erase r₀, q r := by
      refine Finset.prod_bij (fun r _ => r.val)
        (fun r _ => Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    calc ∑ x : Ω r₀, ∑ y : (∀ r : {r : Fin N // r ≠ r₀}, Ω r.val),
            (if bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ r : Fin N, r ≠ r₀ →
                  |proj2D (bandCandRoot B₀ (V r₀ (e.symm (x, y) r₀)) s) (V r (e.symm (x, y) r))|
                    ≤ B₀
              then ∏ r, p r (e.symm (x, y) r) else 0)
        ≤ ∑ x : Ω r₀, p r₀ x * ∏ r ∈ Finset.univ.erase r₀, q r := by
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
            rw [hprod_ind, ← hprod_sub]
            refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun z _ => ?_)
              (fun r _ => hfixed θ₀ hθ₀ r.val)
            split_ifs
            · exact hp_nonneg r.val z
            · exact le_rfl
          · simp only [hθ₀, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (hp_nonneg r₀ x) (Finset.prod_nonneg fun r _ => hq r)
      _ = (∑ x : Ω r₀, p r₀ x) * ∏ r ∈ Finset.univ.erase r₀, q r := by rw [Finset.sum_mul]
      _ = ∏ r ∈ Finset.univ.erase r₀, q r := by rw [hp_sum r₀, one_mul]
  have hsum_cand :
      (∑ r₀ : Fin N, ∑ ω : ∀ r, Ω r, ∑ s : Bool,
        if bandCandRoot B₀ (V r₀ (ω r₀)) s ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ r : Fin N, r ≠ r₀ →
              |proj2D (bandCandRoot B₀ (V r₀ (ω r₀)) s) (V r (ω r))| ≤ B₀
        then ∏ r, p r (ω r) else 0) ≤
      2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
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
      _ ≤ ∑ r₀ : Fin N, ∑ _s : Bool, ∏ r ∈ Finset.univ.erase r₀, q r :=
          Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun s _ => hcand_le r₀ s
      _ = 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
          simp [Finset.mul_sum]
  have hgoal : (∑ ω : ∀ r, Ω r,
      if ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N, |proj2D θ (V r (ω r))| ≤ B₀
      then ∏ r, p r (ω r) else 0) ≤
      (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by linarith
  refine le_trans (le_of_eq ?_) hgoal
  refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl

/-- Heterogeneous coin-averaging persistence bound for pairwise disjoint tested cycles. -/
theorem tested_cycles_coin_persist_le_het {K N : ℕ} (C : Fin N → Finset (Fin K))
    (hdisj : Pairwise fun r₁ r₂ => Disjoint (C r₁) (C r₂))
    (P : SlotPairing (Finset.univ.biUnion C))
    (c w : Fin K → Plane) (G D : Finset (Fin K)) {γ B₀ : ℝ} (hγ : 0 < γ)
    (hsep : IsSeparatedCore c G D γ) (πc πw : Equiv.Perm (Fin K))
    (zMin : Fin N → ℕ) (hgood : ∀ r : Fin N, zMin r ≤ goodPairCount G D πc P (C r))
    (q : Fin N → ℝ) (hq_nn : ∀ r, 0 ≤ q r)
    (hq_ge : ∀ r, ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin r : ℝ) + 1) ≤ q r) :
    ((2 : ℝ) ^ (Finset.univ.biUnion C).card)⁻¹ *
      (∑ ε : {u : Fin K // u ∈ Finset.univ.biUnion C} → Bool,
        @ite ℝ (∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
            |proj2D θ (∑ i ∈ C r, centeredBlockVec c w (πc * slotSwapInv P ε) πw i)| ≤ B₀)
          (Classical.propDecidable _) (1 : ℝ) 0) ≤
    (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
  let tested : Finset (Fin K) := Finset.univ.biUnion C
  have huniq : ∀ u : {u : Fin K // u ∈ tested}, ∃! r : Fin N, u.val ∈ C r := fun u => by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp u.property
    refine ⟨r, hr, fun r' hr' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hr' hr
  let eProd : ({u : Fin K // u ∈ tested} → Bool) ≃
      (∀ r : Fin N, {u : Fin K // u ∈ C r} → Bool) :=
    { toFun := fun ε r u => ε ⟨u.val, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, u.property⟩⟩
      invFun := fun ω u =>
        let r := Classical.choose (huniq u)
        ω r ⟨u.val, (Classical.choose_spec (huniq u)).1⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun ω => by
        funext r u
        set u' : {u : Fin K // u ∈ tested} :=
          ⟨u.val, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, u.property⟩⟩
        have hr_eq : Classical.choose (huniq u') = r :=
          ((Classical.choose_spec (huniq u')).2 r u.property).symm
        have hdep : ∀ (r₁ r₂ : Fin N) (_ : r₁ = r₂) (pf₁ : u.val ∈ C r₁) (pf₂ : u.val ∈ C r₂),
            ω r₁ ⟨u.val, pf₁⟩ = ω r₂ ⟨u.val, pf₂⟩ := by rintro r₁ _ rfl _ _; rfl
        exact hdep _ _ hr_eq (Classical.choose_spec (huniq u')).1 u.property }
  let Ω : Fin N → Type := fun r => {u : Fin K // u ∈ C r} → Bool
  let p : ∀ r, Ω r → ℝ := fun r _ => ((2 : ℝ) ^ (C r).card)⁻¹
  let V : ∀ r, Ω r → Plane := fun r ε_r =>
    ∑ u : {u : Fin K // u ∈ C r},
      (c (if ε_r u then πc (P.partner u.val) else πc u.val) +
        w (πw u.val) - empiricalMean c w)
  have hcard_tested : tested.card = ∑ r : Fin N, (C r).card :=
    Finset.card_biUnion fun r₁ _ r₂ _ hne => hdisj hne
  have hprod_weight : ∀ ω : ∀ r, Ω r,
      (∏ r : Fin N, p r (ω r)) = ((2 : ℝ) ^ tested.card)⁻¹ := fun _ => by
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
    have hbit : eProd.symm ω ⟨u.val, hu_t⟩ = ω r u :=
      congrFun (congrFun (eProd.apply_symm_apply ω) r) u
    rw [hbit]
    cases ω r u <;> rfl
  have hp_nonneg : ∀ r x, 0 ≤ p r x := fun _ _ => by dsimp only [p]; positivity
  have hp_sum : ∀ r, ∑ x : Ω r, p r x = 1 := fun r => by
    dsimp only [p, Ω]
    have hcard : Fintype.card ({u : Fin K // u ∈ C r} → Bool) = 2 ^ (C r).card := by simp
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity)]
  have hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
      (∑ x : Ω r, if |proj2D θ (V r x)| ≤ B₀ then p r x else 0) ≤ q r := fun θ hθ r => by
    have h1 := single_cycle_coin_band_le (B₀ := B₀) P c w G D hγ hsep πc πw (C r) hθ
    have hsqrt : Real.sqrt ((zMin r : ℝ) + 1) ≤
        Real.sqrt ((goodPairCount G D πc P (C r) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right (hgood r) 1)
    have h2 : ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) /
          Real.sqrt ((goodPairCount G D πc P (C r) : ℝ) + 1) ≤
        ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin r : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsqrt
    exact le_trans h1 (le_trans h2 (hq_ge r))
  have hbound := adaptive_direction_bound_het p hp_nonneg hp_sum V B₀ q hq_nn hfixed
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

/-- Averaging `tested_cycles_coin_persist_le_het` over uniform `πc`. -/
theorem tested_cycles_good_persist_le_het {K N : ℕ} (C : Fin N → Finset (Fin K))
    (hdisj : Pairwise fun r₁ r₂ => Disjoint (C r₁) (C r₂))
    (P : SlotPairing (Finset.univ.biUnion C))
    (c w : Fin K → Plane) (G D : Finset (Fin K)) {γ B₀ : ℝ} (hγ : 0 < γ)
    (hsep : IsSeparatedCore c G D γ) (πw : Equiv.Perm (Fin K))
    (zMin : Fin N → ℕ) (q : Fin N → ℝ) (hq_nn : ∀ r, 0 ≤ q r)
    (hq_ge : ∀ r, ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin r : ℝ) + 1) ≤ q r) :
    ((@Finset.filter (Equiv.Perm (Fin K))
        (fun πc => (∀ r : Fin N, zMin r ≤ goodPairCount G D πc P (C r)) ∧
          ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
            |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
        (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
  let tested := Finset.univ.biUnion C
  let ind : Equiv.Perm (Fin K) → ℝ := fun πc =>
    @ite ℝ ((∀ r : Fin N, zMin r ≤ goodPairCount G D πc P (C r)) ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
      (Classical.propDecidable _) 1 0
  have hcard_sum :
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => (∀ r : Fin N, zMin r ≤ goodPairCount G D πc P (C r)) ∧
            ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
              |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ πc : Equiv.Perm (Fin K), ind πc := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun πc _ => ?_
    dsimp only [ind]; split_ifs <;> simp
  rw [hcard_sum, sum_perm_eq_avg_slotSwapInv P ind]
  have hB_nn : 0 ≤ (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r :=
    add_nonneg (Finset.prod_nonneg fun r _ => hq_nn r)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.prod_nonneg fun r _ => hq_nn r))
  have hinner : ∀ πc : Equiv.Perm (Fin K),
      ((2 : ℝ) ^ tested.card)⁻¹ *
        ∑ ε : {u : Fin K // u ∈ tested} → Bool, ind (πc * slotSwapInv P ε) ≤
      (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
    intro πc
    by_cases hgood : ∀ r : Fin N, zMin r ≤ goodPairCount G D πc P (C r)
    · have hcoin := tested_cycles_coin_persist_le_het C hdisj P c w G D hγ hsep πc πw zMin hgood
        q hq_nn hq_ge
      refine le_trans (le_of_eq ?_) hcoin
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hgood_ε : ∀ r : Fin N, zMin r ≤ goodPairCount G D (πc * slotSwapInv P ε) P (C r) :=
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
        dsimp only [ind]
        split_ifs with h1
        · exfalso
          apply hgood
          intro r
          have := h1.1 r
          rwa [goodPairCount_mul_slotSwapInv G D πc P ε
            (Finset.subset_biUnion_of_mem C (Finset.mem_univ r))] at this
        · rfl
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      exact hB_nn
  have hPcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  rw [Finset.mul_sum]
  calc (∑ πc : Equiv.Perm (Fin K), ((2 : ℝ) ^ tested.card)⁻¹ *
          ∑ ε : {u : Fin K // u ∈ tested} → Bool, ind (πc * slotSwapInv P ε)) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
      ≤ (∑ _πc : Equiv.Perm (Fin K),
          ((∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r)) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun πc _ => hinner πc) hPcard_pos.le
    _ = (∏ r : Fin N, q r) + 2 * ∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q r := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hPcard_pos.ne']

/-! ### Section 2: Heterogeneous Bonferroni and exact omit-1 weighted cycle factorial moments -/

/-- **Heterogeneous Bonferroni upper bound**: for any finite set `S`, weights `u : α → ℝ` with
`0 ≤ u x ≤ 1` on `S`, and even truncation order `m`,
`∏ x ∈ S, (1 - u x) ≤ ∑ i ∈ range (m + 1), (-1)^i * ∑ T ∈ S.powersetCard i, ∏ x ∈ T, u x`. -/
theorem bonferroni_prod_one_sub_le {α : Type*} (S : Finset α)
    (u : α → ℝ) (hu0 : ∀ x ∈ S, 0 ≤ u x) (hu1 : ∀ x ∈ S, u x ≤ 1)
    (m : ℕ) (hm : Even m) :
    ∏ x ∈ S, (1 - u x) ≤
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * ∑ T ∈ S.powersetCard i, ∏ x ∈ T, u x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_range_succ']
    have hzero : ∀ k ∈ Finset.range m,
        (-1 : ℝ) ^ (k + 1) * ∑ T ∈ (∅ : Finset α).powersetCard (k + 1), ∏ x ∈ T, u x = 0 := by
      intro k _
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, mul_zero]
    rw [Finset.sum_eq_zero hzero, zero_add]
    simp
  | insert a s ha ih =>
    have hua0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have hua1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hu0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hu1 x (Finset.mem_insert_of_mem hx))
    -- Pascal recurrence for elementary symmetric sums over `insert a s`.
    have hpascal : ∀ k : ℕ,
        (∑ T ∈ (insert a s).powersetCard (k + 1), ∏ x ∈ T, u x) =
        (∑ T ∈ s.powersetCard (k + 1), ∏ x ∈ T, u x) +
        u a * (∑ T ∈ s.powersetCard k, ∏ x ∈ T, u x) := by
      intro k
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          rw [Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
          have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro T hT₁ hT₂
        rcases Finset.mem_image.mp hT₂ with ⟨T', _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_insert_self a T'))
    let E (i : ℕ) : ℝ := ∑ T ∈ s.powersetCard i, ∏ x ∈ T, u x
    have hE0 : E 0 = 1 := by simp [E]
    have hEm_nn : 0 ≤ E m :=
      Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun x hx =>
        hu0 x (Finset.mem_insert_of_mem ((Finset.mem_powersetCard.mp hT).1 hx))
    have hrhs :
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * ∑ T ∈ (insert a s).powersetCard i, ∏ x ∈ T, u x) =
        (1 - u a) * (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * E i) + u a * E m := by
      rw [Finset.sum_range_succ']
      have hterm : ∀ k ∈ Finset.range m,
          (-1 : ℝ) ^ (k + 1) * ∑ T ∈ (insert a s).powersetCard (k + 1), ∏ x ∈ T, u x =
          (-1 : ℝ) ^ (k + 1) * E (k + 1) - u a * ((-1 : ℝ) ^ k * E k) := by
        intro k _
        rw [hpascal k, pow_succ']
        dsimp only [E]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : (-1 : ℝ) ^ 0 * ∑ T ∈ (insert a s).powersetCard 0, ∏ x ∈ T, u x = 1 := by simp
      rw [h0]
      have hsplit1 : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * E i) =
          (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * E (k + 1)) + 1 := by
        rw [Finset.sum_range_succ']; simp [hE0]
      have hsplit2 : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * E i) =
          (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * E k) + (-1 : ℝ) ^ m * E m :=
        Finset.sum_range_succ _ m
      rw [hm.neg_one_pow, one_mul] at hsplit2
      nlinarith
    rw [Finset.prod_insert ha, hrhs]
    have hmul := mul_le_mul_of_nonneg_left ih' (show 0 ≤ 1 - u a by linarith)
    have hrem : 0 ≤ u a * E m := mul_nonneg hua0 hEm_nn
    linarith

/-- **Heterogeneous weighted cycle factorial moment expectation**:
for `1 ≤ a`, `i * b ≤ K`, and any weight `u : ℕ → ℝ`,
`𝔼[∑ T ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ T, u C.card] = (∑ j ∈ Icc a b, u j / j)^i / i!`.
-/
theorem expect_weighted_cycle_subsets_eq {K i a b : ℕ} (ha : 1 ≤ a) (hib : i * b ≤ K)
    (u : ℕ → ℝ) :
    (∑ σ : Equiv.Perm (Fin K),
      ∑ T ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ T, u C.card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
    (∑ j ∈ Finset.Icc a b, u j / (j : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
  rw [expect_cycle_subsets_eq (K := K) (i := i) (a := a) (b := b) ha u, div_eq_inv_mul]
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
  have hprod : (∑ len : Fin i → Finset.Icc a b, ∏ r : Fin i, (u (len r).val / ((len r).val : ℝ))) =
      ∏ _r : Fin i, ∑ j : Finset.Icc a b, (u j.val / (j.val : ℝ)) :=
    (Fintype.prod_sum (fun (_ : Fin i) (j : Finset.Icc a b) => u j.val / (j.val : ℝ))).symm
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Finset.sum_coe_sort (Finset.Icc a b) (fun j => u j / (j : ℝ))

/-- **Heterogeneous expected product bound over tested cycles**:
for `1 ≤ a`, even `m` with `m * b ≤ K`, and `q : ℕ → ℝ` with `0 ≤ q j ≤ 1` on `Icc a b`,
letting `λ_u = ∑ j ∈ Icc a b, (1 - q j) / j`,
`𝔼[∏ C ∈ testedCycles σ a b, q C.card] ≤ exp(-λ_u) + λ_u^(m + 1) / (m + 1)!`. -/
theorem expect_prod_q_testedCycles_le {K a b m : ℕ} (ha : 1 ≤ a) (hm : Even m)
    (hmb : m * b ≤ K) {q : ℕ → ℝ} (hq0 : ∀ j ∈ Finset.Icc a b, 0 ≤ q j)
    (hq1 : ∀ j ∈ Finset.Icc a b, q j ≤ 1) :
    let lam_u : ℝ := ∑ j ∈ Finset.Icc a b, (1 - q j) / (j : ℝ)
    (∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    Real.exp (-lam_u) + lam_u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  intro lam_u
  let u : ℕ → ℝ := fun j => 1 - q j
  have hlam_nn : 0 ≤ lam_u := Finset.sum_nonneg fun j hj =>
    div_nonneg (by linarith [hq1 j hj]) (Nat.cast_nonneg j)
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hbonf : ∀ σ : Equiv.Perm (Fin K),
      (∏ C ∈ testedCycles σ a b, q C.card) ≤
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * ∑ T ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ T, u C.card := by
    intro σ
    have hrew : (∏ C ∈ testedCycles σ a b, q C.card) =
        ∏ C ∈ testedCycles σ a b, (1 - u C.card) :=
      Finset.prod_congr rfl fun C _ => by dsimp only [u]; ring
    rw [hrew]
    refine bonferroni_prod_one_sub_le (testedCycles σ a b) (fun C => u C.card) ?_ ?_ m hm
    · intro C hC
      have hmem : C.card ∈ Finset.Icc a b := Finset.mem_Icc.mpr (Finset.mem_filter.mp hC).2
      dsimp only [u]; linarith [hq1 C.card hmem]
    · intro C hC
      have hmem : C.card ∈ Finset.Icc a b := Finset.mem_Icc.mpr (Finset.mem_filter.mp hC).2
      dsimp only [u]; linarith [hq0 C.card hmem]
  calc (∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
      ≤ (∑ σ : Equiv.Perm (Fin K), ∑ i ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ i * ∑ T ∈ (testedCycles σ a b).powersetCard i, ∏ C ∈ T, u C.card) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hbonf σ) hN_pos.le
    _ = ∑ i ∈ Finset.range (m + 1), (-lam_u) ^ i / (Nat.factorial i : ℝ) := by
        rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hib : i * b ≤ K := le_trans (Nat.mul_le_mul_right b him) hmb
        have hmom := expect_weighted_cycle_subsets_eq (K := K) (i := i) (a := a) (b := b) ha hib u
        rw [← Finset.mul_sum, mul_div_assoc, hmom]
        change (-1 : ℝ) ^ i * (lam_u ^ i / (Nat.factorial i : ℝ)) =
          (-lam_u) ^ i / (Nat.factorial i : ℝ)
        have hneg : (-lam_u) ^ i = (-1 : ℝ) ^ i * lam_u ^ i := by rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg, mul_div_assoc]
    _ ≤ Real.exp (-lam_u) + lam_u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
        sum_neg_pow_div_factorial_le m hm hlam_nn

/-- Combinatorial double-counting identity: summing `∏ x ∈ U.erase x₀, f x` over `(U, x₀)` with
`|U| = i + 1` and `x₀ ∈ U` equals summing `∏ x ∈ T, f x` over `x₀ ∈ S` and
`T ∈ (S.erase x₀).powersetCard i`. -/
private lemma sum_powersetCard_succ_erase_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (i : ℕ) (f : α → ℝ) :
    (∑ U ∈ S.powersetCard (i + 1), ∑ x₀ ∈ U, ∏ x ∈ U.erase x₀, f x) =
      ∑ x₀ ∈ S, ∑ T ∈ (S.erase x₀).powersetCard i, ∏ x ∈ T, f x := by
  change (∑ U ∈ S.powersetCard (i + 1), ∑ x₀ ∈ U,
      (fun p : Σ _ : Finset α, α => ∏ x ∈ p.1.erase p.2, f x) ⟨U, x₀⟩) =
    ∑ x₀ ∈ S, ∑ T ∈ (S.erase x₀).powersetCard i,
      (fun q : Σ _ : α, Finset α => ∏ x ∈ q.2, f x) ⟨x₀, T⟩
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hU, hx₀⟩
    rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
    refine Finset.mem_sigma.mpr ⟨hUS hx₀, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · exact Finset.erase_subset_erase p.2 hUS
    · rw [Finset.card_erase_of_mem hx₀, hUcard]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨_, hx₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨_, hx₂⟩
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by
      have := congrArg Sigma.snd heq
      simpa using this
    have hU : p₁.1 = p₂.1 := by
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, h1, h2]
    exact Sigma.ext hU (heq_of_eq h2)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hx₀, hT⟩
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hx₀_not : q.1 ∉ q.2 := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
    refine ⟨⟨insert q.1 q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_self _ _⟩, ?_⟩
    · exact Finset.insert_subset hx₀ (Finset.Subset.trans hTsub (Finset.erase_subset _ _))
    · rw [Finset.card_insert_of_notMem hx₀_not, hTcard]
    · exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hx₀_not))
  · intro _ _; rfl

/-- **Exact omit-1 weighted cycle factorial moment identity**:
for `1 ≤ a`, `(i + 1) * b ≤ K`, and any `u : ℕ → ℝ`, differentiating
`expect_weighted_cycle_subsets_eq` for `u + t` at `t = 0` gives
`𝔼[∑ C₀ ∈ S, ∑ T ∈ (S.erase C₀).powersetCard i, ∏ C ∈ T, u C.card] = λ * λ_u^i / i!`. -/
theorem expect_omit_one_weighted_cycle_subsets_eq {K i a b : ℕ} (ha : 1 ≤ a)
    (hib : (i + 1) * b ≤ K) (u : ℕ → ℝ) :
    (∑ σ : Equiv.Perm (Fin K),
      ∑ C₀ ∈ testedCycles σ a b,
        ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
    (∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)) *
      ((∑ j ∈ Finset.Icc a b, u j / (j : ℝ)) ^ i / (Nat.factorial i : ℝ)) := by
  classical
  let lam : ℝ := ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)
  let lam_u : ℝ := ∑ j ∈ Finset.Icc a b, u j / (j : ℝ)
  let F : ℝ → ℝ := fun t =>
    (∑ σ : Equiv.Perm (Fin K),
      ∑ U ∈ (testedCycles σ a b).powersetCard (i + 1), ∏ C ∈ U, (u C.card + t)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
  let G : ℝ → ℝ := fun t =>
    (lam_u + t * lam) ^ (i + 1) / (Nat.factorial (i + 1) : ℝ)
  have hFG : F = G := by
    funext t
    dsimp only [F, G]
    rw [expect_weighted_cycle_subsets_eq (K := K) (i := i + 1) (a := a) (b := b) ha hib
      (fun j => u j + t)]
    congr 2
    have hsplit : ∑ j ∈ Finset.Icc a b, (u j + t) / (j : ℝ) = lam_u + t * lam := by
      dsimp only [lam_u, lam]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
    exact hsplit
  have hF_deriv : HasDerivAt F
      ((∑ σ : Equiv.Perm (Fin K),
        ∑ C₀ ∈ testedCycles σ a b,
          ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ)) 0 := by
    have houter : HasDerivAt
        (fun t => ∑ σ : Equiv.Perm (Fin K),
          ∑ U ∈ (testedCycles σ a b).powersetCard (i + 1), ∏ C ∈ U, (u C.card + t))
        (∑ σ : Equiv.Perm (Fin K),
          ∑ C₀ ∈ testedCycles σ a b,
            ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) 0 := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => ?_
      have hprod_deriv : ∀ (U : Finset (Finset (Fin K))),
          HasDerivAt (fun t => ∏ C ∈ U, (u C.card + t))
            (∑ C₀ ∈ U, ∏ C ∈ U.erase C₀, u C.card) 0 := fun U => by
        induction U using Finset.induction_on with
        | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
        | insert A S hAS ih =>
          have h1 : HasDerivAt (fun t : ℝ => u A.card + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (u A.card)
          have hmul := h1.mul ih
          have hfun : (fun t : ℝ => ∏ C ∈ insert A S, (u C.card + t)) =
              fun t => (u A.card + t) * ∏ C ∈ S, (u C.card + t) := by
            funext t; exact Finset.prod_insert hAS
          rw [hfun]
          convert hmul using 1
          rw [Finset.sum_insert hAS, Finset.erase_insert hAS, add_zero, one_mul, Finset.mul_sum]
          congr 1
          · exact Finset.prod_congr rfl fun _ _ => (add_zero _).symm
          · refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
            have hne : A ≠ C₀ := fun h => hAS (h ▸ hC₀)
            rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hAS])]
      have hU : ∀ U ∈ (testedCycles σ a b).powersetCard (i + 1),
          HasDerivAt (fun t => ∏ C ∈ U, (u C.card + t))
            (∑ C₀ ∈ U, ∏ C ∈ U.erase C₀, u C.card) 0 := fun U _ => hprod_deriv U
      have hsum := HasDerivAt.fun_sum hU
      rwa [sum_powersetCard_succ_erase_eq] at hsum
    exact houter.div_const (Fintype.card (Equiv.Perm (Fin K)) : ℝ)
  have hG_deriv : HasDerivAt G (lam * (lam_u ^ i / (Nat.factorial i : ℝ))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => lam_u + t * lam) lam 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * lam) lam 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const lam
      simpa using h1.const_add lam_u
    have hpow := (hlin.pow (i + 1)).div_const (Nat.factorial (i + 1) : ℝ)
    convert hpow using 1
    simp only [zero_mul, add_zero, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hifac : (Nat.factorial i : ℝ) ≠ 0 := by positivity
    field_simp [hi1, hifac]
  rw [hFG] at hF_deriv
  exact hF_deriv.unique hG_deriv

/-- **Omit-1 expected product bound over tested cycles**:
for `1 ≤ a`, even `m` with `(m + 1) * b ≤ K`, and `q : ℕ → ℝ` with `0 ≤ q j ≤ 1` on `Icc a b`,
letting `λ = ∑ j ∈ Icc a b, 1 / j` and `λ_u = ∑ j ∈ Icc a b, (1 - q j) / j`,
`𝔼[∑ C₀ ∈ S, ∏ C ∈ S.erase C₀, q C.card] ≤ λ * (exp(-λ_u) + λ_u^(m + 1) / (m + 1)!)`. -/
theorem expect_sum_erase_prod_testedCycles_le {K a b m : ℕ} (ha : 1 ≤ a) (hm : Even m)
    (hmb : (m + 1) * b ≤ K) {q : ℕ → ℝ} (hq0 : ∀ j ∈ Finset.Icc a b, 0 ≤ q j)
    (hq1 : ∀ j ∈ Finset.Icc a b, q j ≤ 1) :
    let lam : ℝ := ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)
    let lam_u : ℝ := ∑ j ∈ Finset.Icc a b, (1 - q j) / (j : ℝ)
    (∑ σ : Equiv.Perm (Fin K),
      ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    lam * (Real.exp (-lam_u) + lam_u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
  intro lam lam_u
  let u : ℕ → ℝ := fun j => 1 - q j
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun _ _ => by positivity
  have hlam_u_nn : 0 ≤ lam_u := Finset.sum_nonneg fun j hj =>
    div_nonneg (by linarith [hq1 j hj]) (Nat.cast_nonneg j)
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hbonf : ∀ (σ : Equiv.Perm (Fin K)) (C₀ : Finset (Fin K)), C₀ ∈ testedCycles σ a b →
      (∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) ≤
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i *
            ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card := by
    intro σ C₀ _
    have hrew : (∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) =
        ∏ C ∈ (testedCycles σ a b).erase C₀, (1 - u C.card) :=
      Finset.prod_congr rfl fun C _ => by dsimp only [u]; ring
    rw [hrew]
    refine bonferroni_prod_one_sub_le ((testedCycles σ a b).erase C₀) (fun C => u C.card) ?_ ?_ m hm
    · intro C hC
      have hmem : C.card ∈ Finset.Icc a b :=
        Finset.mem_Icc.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).2
      dsimp only [u]; linarith [hq1 C.card hmem]
    · intro C hC
      have hmem : C.card ∈ Finset.Icc a b :=
        Finset.mem_Icc.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hC)).2
      dsimp only [u]; linarith [hq0 C.card hmem]
  have hstep1 :
      (∑ σ : Equiv.Perm (Fin K),
        ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin K), ∑ C₀ ∈ testedCycles σ a b, ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i *
          ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun C₀ hC₀ => hbonf σ C₀ hC₀) hN_pos.le
  have hswap :
      (∑ σ : Equiv.Perm (Fin K), ∑ C₀ ∈ testedCycles σ a b, ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i *
          ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
      lam * ∑ i ∈ Finset.range (m + 1), (-lam_u) ^ i / (Nat.factorial i : ℝ) := by
    have hcomm1 : ∀ σ : Equiv.Perm (Fin K),
        (∑ C₀ ∈ testedCycles σ a b, ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i *
            ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card) =
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
          ∑ C₀ ∈ testedCycles σ a b,
            ∑ T ∈ ((testedCycles σ a b).erase C₀).powersetCard i, ∏ C ∈ T, u C.card := fun σ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hcomm1]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hib : (i + 1) * b ≤ K := le_trans (Nat.mul_le_mul_right b (Nat.add_le_add_right him 1)) hmb
    have hmom := expect_omit_one_weighted_cycle_subsets_eq (K := K) (i := i) (a := a) (b := b)
      ha hib u
    rw [← Finset.mul_sum, mul_div_assoc, hmom]
    change (-1 : ℝ) ^ i * (lam * (lam_u ^ i / (Nat.factorial i : ℝ))) =
      lam * ((-lam_u) ^ i / (Nat.factorial i : ℝ))
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  exact le_trans hstep1 (hswap ▸ mul_le_mul_of_nonneg_left
    (sum_neg_pow_div_factorial_le m hm hlam_u_nn) hlam_nn)

/-! ### Section 3: Elementary telescoping and `centered_bridge_persistence_cube` -/

/-- Elementary telescoping step: for `j ≥ 2`, `1 / (j * √j) ≤ 2 / √(j - 1) - 2 / √j`. -/
private lemma inv_mul_sqrt_le_two_diff {j : ℕ} (hj : 2 ≤ j) :
    1 / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤
      2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsj_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  have hsj1_pos : 0 < Real.sqrt ((j - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hj1_pos
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hdiff_sq : Real.sqrt (j : ℝ) ^ 2 - Real.sqrt ((j - 1 : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hj_pos.le, Real.sq_sqrt hj1_pos.le, hcast]; ring
  have hdiff_eq : (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) *
      (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)) = 1 := by
    linarith [hdiff_sq]
  have hsj1_le : Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hcast]; linarith)
  have hdiff_ge : 1 / (2 * Real.sqrt (j : ℝ)) ≤
      Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hsum_le : Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
      linarith
    have hdiff_nn : 0 ≤ Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ) := by linarith
    nlinarith
  have hrhs_eq : 2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ) =
      2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) := by
    field_simp [hsj1_pos.ne', hsj_pos.ne']
  rw [hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul_j : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le
  have h1 : 1 ≤ 2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) * Real.sqrt (j : ℝ) := by
    have := (div_le_iff₀ (by positivity)).mp hdiff_ge
    linarith
  have h2 : Real.sqrt ((j - 1 : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) := hsj1_le
  have h3 : Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ) ≤ (j : ℝ) := by
    nlinarith
  have h4 : Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ) ≤
      2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) * Real.sqrt (j : ℝ)) := by
    calc Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)
        ≤ (j : ℝ) := h3
      _ = 1 * (j : ℝ) := (one_mul _).symm
      _ ≤ (2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) * Real.sqrt (j : ℝ)) *
            (j : ℝ) := mul_le_mul_of_nonneg_right h1 hj_pos.le
      _ = 2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) *
            ((j : ℝ) * Real.sqrt (j : ℝ)) := by
            ring
  linarith

/-- Telescoping bound: for `2 ≤ a ≤ b`, `∑ j ∈ Icc a b, 1 / (j * √j) ≤ 3 / √a`. -/
private lemma sum_inv_mul_sqrt_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤ 3 / Real.sqrt (a : ℝ) := by
  have htel : ∀ n : ℕ, a ≤ n →
      ∑ j ∈ Finset.Icc a n, (2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ)) =
        2 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      rcases eq_or_lt_of_le han with rfl | hlt
      · simp
      · have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc a n := by simp
        rw [hIcc, Finset.sum_insert hnot, ih (by omega), Nat.add_sub_cancel]
        ring
  have hsum_le : ∑ j ∈ Finset.Icc a b, 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤
      2 / Real.sqrt ((a - 1 : ℕ) : ℝ) := by
    calc ∑ j ∈ Finset.Icc a b, 1 / ((j : ℝ) * Real.sqrt (j : ℝ))
        ≤ ∑ j ∈ Finset.Icc a b, (2 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 2 / Real.sqrt (j : ℝ)) :=
          Finset.sum_le_sum fun j hj => inv_mul_sqrt_le_two_diff (by
            have := (Finset.mem_Icc.mp hj).1; omega)
      _ = 2 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) := htel b hab
      _ ≤ 2 / Real.sqrt ((a - 1 : ℕ) : ℝ) := by
          have : 0 ≤ 2 / Real.sqrt (b : ℝ) := by positivity
          linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : (a : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hcomp : 2 / Real.sqrt ((a - 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt (a : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ha1_pos) (Real.sqrt_pos.mpr ha_pos)]
    have hsq : (2 * Real.sqrt (a : ℝ)) ^ 2 ≤ (3 * Real.sqrt ((a - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt ha1_pos.le]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  exact le_trans hsum_le hcomp

private lemma cbc_sum_inv_Icc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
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

private lemma cbc_sum_inv_Icc_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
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

private lemma cbc_bonferroni_rem_le {K m : ℕ} {lam : ℝ}
    (hK_pos : (0 : ℝ) < (K : ℝ))
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 2 * Real.log (K : ℝ))
    (hm_ge : 20 * Real.log (K : ℝ) ≤ (m : ℝ)) :
    lam ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ := by
  set l : ℝ := Real.log (K : ℝ)
  have hfact_bound :
      (((m + 1 : ℕ) : ℝ) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ) ≤
        Real.exp ((m + 1 : ℕ) : ℝ) := by
    have hterm := Finset.single_le_sum (f := fun i => ((m + 1 : ℕ) : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))
    exact le_trans hterm (Real.sum_le_exp_of_nonneg (by positivity) (m + 2))
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hstep1 :
      lam ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
        (Real.exp 1 * lam / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
    have h1 : (Real.exp 1) ^ (m + 1) = Real.exp ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [div_pow, mul_pow (Real.exp 1) lam, h1, div_le_div_iff₀ hfac_pos (pow_pos hm1_pos _)]
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hfac_pos).mp hfact_bound)
      (pow_nonneg hlam_nn (m + 1))
    linarith
  have hbase_le : Real.exp 1 * lam / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-1) := by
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
    have h1 : Real.exp 1 * lam / ((m + 1 : ℕ) : ℝ) ≤ Real.exp 1 / 10 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]
      have hm1_ge : 20 * l ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [Real.exp_pos 1]
    have h2 : Real.exp 1 / 10 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 10),
        ← mul_le_mul_iff_right₀ (Real.exp_pos 1), ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos 1).ne', one_mul]
      exact hsq_lt
    exact le_trans h1 h2
  have hpow_le : (Real.exp 1 * lam / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (Real.exp (-1)) ^ (m + 1) :=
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

/-- Fixed-`σ` conditional band probability bound with cycle-length-dependent `q_j`. -/
private theorem per_sigma_band_prob_le_het {K a b : ℕ} {B₀ c₀ γ : ℝ}
    (hK2 : 2 ≤ K) (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (c w : Fin K → Plane) (G D : Finset (Fin K)) (hGD : Disjoint G D)
    (hg_pos : 0 < G.card) (hD_ge : c₀ * (K : ℝ) ≤ (D.card : ℝ))
    (hsep : IsSeparatedCore c G D γ)
    (zMin : ℕ → ℕ) (q : ℕ → ℝ) (hq_nn : ∀ j, 0 ≤ q j)
    (hq_ge_zMin : ∀ j, ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ) / Real.sqrt ((zMin j : ℝ) + 1) ≤ q j)
    (ha_ge : (13 / c₀) * (K : ℝ) * Real.log (K : ℝ) / (G.card : ℝ) ≤ (a : ℝ))
    (hz_le : ∀ j, (zMin j : ℝ) ≤ c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ)))
    (σ : Equiv.Perm (Fin K)) :
    (∑ πw : Equiv.Perm (Fin K),
      ((@Finset.filter (Equiv.Perm (Fin K))
          (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
            |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin K)) : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) ≤
    (if 2 * testedTotalLen σ a b ≤ K then
      1 / (G.card : ℝ) +
        (∏ C ∈ testedCycles σ a b, q C.card) +
        2 * ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card
    else 1) := by
  set Pcard : ℕ := Fintype.card (Equiv.Perm (Fin K))
  have hPcard_pos : (0 : ℝ) < (Pcard : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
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
    have hT' : 2 * (Finset.univ.biUnion C).card ≤ K := by rw [hbiU_eq]; exact hT
    obtain ⟨P⟩ := exists_slotPairing (Finset.univ.biUnion C) hT'
    have hprod_eq : (∏ r : Fin N, q (C r).card) = ∏ X ∈ testedCycles σ a b, q X.card := by
      refine Finset.prod_bij (fun r _ => C r) (fun r _ => (eC r).property)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun X hX => ⟨eC.symm ⟨X, hX⟩, Finset.mem_univ _, by simp [C]⟩)
        (fun _ _ => rfl)
    have hsum_erase_eq :
        (∑ r₀ : Fin N, ∏ r ∈ Finset.univ.erase r₀, q (C r).card) =
        ∑ C₀ ∈ testedCycles σ a b, ∏ X ∈ (testedCycles σ a b).erase C₀, q X.card := by
      refine Finset.sum_bij (fun r₀ _ => C r₀) (fun r₀ _ => (eC r₀).property)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun C₀ hC₀ => ⟨eC.symm ⟨C₀, hC₀⟩, Finset.mem_univ _, by simp [C]⟩)
        (fun r₀ _ => ?_)
      refine Finset.prod_bij (fun r _ => C r)
        (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1
          (eC.injective (Subtype.ext h)), (eC r).property⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun X hX => by
          rcases Finset.mem_erase.mp hX with ⟨hne, hmem⟩
          refine ⟨eC.symm ⟨X, hmem⟩, Finset.mem_erase.mpr ⟨fun h => hne ?_, Finset.mem_univ _⟩,
            by simp [C]⟩
          have := congrArg (fun r => C r) h
          simpa [C] using this)
        (fun _ _ => rfl)
    have hper_w : ∀ πw : Equiv.Perm (Fin K),
        ((@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ X, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) ≤
        1 / (G.card : ℝ) +
          (∏ X ∈ testedCycles σ a b, q X.card) +
          2 * ∑ C₀ ∈ testedCycles σ a b, ∏ X ∈ (testedCycles σ a b).erase C₀, q X.card := by
      intro πw
      classical
      let E_band := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀
      let E_good := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        (∀ r : Fin N, zMin (C r).card ≤ goodPairCount G D πc P (C r)) ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
          |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀
      let E_low (r : Fin N) := Finset.univ.filter fun πc : Equiv.Perm (Fin K) =>
        goodPairCount G D πc P (C r) < zMin (C r).card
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
        by_cases hg : ∀ r : Fin N, zMin (C r).card ≤ goodPairCount G D πc P (C r)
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
      have hgood_le : (E_good.card : ℝ) / (Pcard : ℝ) ≤
          (∏ X ∈ testedCycles σ a b, q X.card) +
          2 * ∑ C₀ ∈ testedCycles σ a b, ∏ X ∈ (testedCycles σ a b).erase C₀, q X.card := by
        have h := tested_cycles_good_persist_le_het C hC_disj P c w G D hγ hsep πw
          (fun r => zMin (C r).card) (fun r => q (C r).card)
          (fun r => hq_nn _) (fun r => hq_ge_zMin _)
        rw [hprod_eq, hsum_erase_eq] at h
        have hceq : E_good.card = (@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => (∀ r : Fin N, zMin (C r).card ≤ goodPairCount G D πc P (C r)) ∧
              ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin N,
                |proj2D θ (∑ i ∈ C r, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card :=
          congrArg Finset.card (Finset.ext fun _ => by simp [E_good])
        rw [hceq]; exact h
      have hlow_r : ∀ r : Fin N, ((E_low r).card : ℝ) / (Pcard : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ := by
        intro r
        have hC_len : a ≤ (C r).card := (Finset.mem_filter.mp (eC r).property).2.1
        let μ : ℝ := (2 * (C r).card * G.card * D.card : ℝ) / ((K * (K - 1) : ℕ) : ℝ)
        have hμ_ge_2c : 2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) / (K : ℝ) ≤ μ := by
          have hK1_le : ((K * (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
            have : K * (K - 1) ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left K (Nat.sub_le K 1)
            exact_mod_cast this
          have hK1_pos : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
          dsimp only [μ]
          rw [div_le_div_iff₀ hK_pos_r hK1_pos]
          have hnum : 2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) * (K : ℝ) ^ 2 ≤
              2 * ((C r).card : ℝ) * (G.card : ℝ) * (D.card : ℝ) * (K : ℝ) := by
            have h1 : c₀ * (K : ℝ) * (K : ℝ) ≤ (D.card : ℝ) * (K : ℝ) :=
              mul_le_mul_of_nonneg_right hD_ge hK_pos_r.le
            have h2 : 0 ≤ 2 * ((C r).card : ℝ) * (G.card : ℝ) := by positivity
            nlinarith
          have hstep : 2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) * ((K * (K - 1) : ℕ) : ℝ) ≤
              2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hK1_le (by positivity)
          linarith
        have hz_le_μ : (zMin (C r).card : ℝ) ≤ μ / 4 := by
          have h1 := hz_le (C r).card
          have h2 : c₀ * ((C r).card : ℝ) * (G.card : ℝ) / (2 * (K : ℝ)) =
              (2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) / (K : ℝ)) / 4 := by ring
          linarith
        have hμ_ge_26l : 26 * l ≤ μ := by
          have hCr_ge : (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) ≤ ((C r).card : ℝ) :=
            le_trans ha_ge (Nat.cast_le.mpr hC_len)
          have h1 : (13 / c₀) * (K : ℝ) * l ≤ ((C r).card : ℝ) * (G.card : ℝ) :=
            (div_le_iff₀ hg_pos_r).mp hCr_ge
          have h2 : 26 * l ≤ 2 * c₀ * ((C r).card : ℝ) * (G.card : ℝ) / (K : ℝ) := by
            rw [le_div_iff₀ hK_pos_r]
            have h3 : 2 * c₀ * ((13 / c₀) * (K : ℝ) * l) = 26 * l * (K : ℝ) := by
              field_simp [hc₀.ne']; ring
            have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * c₀ by positivity)
            linarith
          linarith
        have hsub_low : E_low r ⊆ (@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => (goodPairCount G D πc P (C r) : ℝ) < μ / 4)
            (Classical.decPred _) Finset.univ) := by
          intro πc hπc
          simp only [E_low, Finset.mem_filter, Finset.mem_univ, true_and] at hπc ⊢
          have hlt : (goodPairCount G D πc P (C r) : ℝ) < (zMin (C r).card : ℝ) :=
            Nat.cast_lt.mpr hπc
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
          exact Real.exp_le_exp.mpr (by linarith)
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
        ≤ (∑ _πw : Equiv.Perm (Fin K), (1 / (G.card : ℝ) +
              (∏ X ∈ testedCycles σ a b, q X.card) +
              2 * ∑ C₀ ∈ testedCycles σ a b, ∏ X ∈ (testedCycles σ a b).erase C₀, q X.card)) /
            (Pcard : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun πw _ => hper_w πw) hPcard_pos.le
      _ = 1 / (G.card : ℝ) +
            (∏ X ∈ testedCycles σ a b, q X.card) +
            2 * ∑ C₀ ∈ testedCycles σ a b, ∏ X ∈ (testedCycles σ a b).erase C₀, q X.card := by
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

set_option maxHeartbeats 800000 in
-- Combines heterogeneous adaptive-direction, Bonferroni, omit-1 cycle identity, and telescoping.
/-- **Upgraded Centered-Bridge Persistence Estimate (`O((1 + log K)^3 / |G|)`)**:
for fixed `B₀, c₀, γ > 0`, there exists `C > 0` depending only on `(B₀, c₀, γ)` such that for
every `K ≥ 1`, arbitrary labeled vectors `c w : Fin K → Plane`, and disjoint core label sets
`G, D ⊆ Fin K` with `|G| ≥ 1`, `|D| ≥ c₀ K`, and `IsSeparatedCore c G D γ`,
`bridgePersistProb c w B₀ ≤ C * (1 + Real.log K) ^ 3 / |G|`. -/
theorem centered_bridge_persistence_cube {B₀ c₀ γ : ℝ} (_hB₀ : 0 < B₀) (hc₀ : 0 < c₀)
    (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ} (_hK : 1 ≤ K) (c w : Fin K → Plane)
      (G D : Finset (Fin K)),
      Disjoint G D →
      1 ≤ G.card →
      c₀ * (K : ℝ) ≤ (D.card : ℝ) →
      IsSeparatedCore c G D γ →
      bridgePersistProb c w B₀ ≤ C * (1 + Real.log (K : ℝ)) ^ 3 / (G.card : ℝ) := by
  let M : ℝ := ((1 + Nat.floor (2 * B₀ / γ) : ℕ) : ℝ)
  have hM_ge : 1 ≤ M := by
    dsimp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor (2 * B₀ / γ))]
  have hM_pos : 0 < M := by linarith
  let A : ℝ := M * Real.sqrt (2 / c₀)
  have hA_pos : 0 < A := mul_pos hM_pos (Real.sqrt_pos.mpr (by positivity))
  let L₀ : ℝ := max 10 (A ^ 2 * c₀)
  let K₀ : ℕ := max 1000000 (Nat.ceil (Real.exp L₀))
  let C : ℝ := (K₀ : ℝ) + 5200 / c₀ + Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K hK c w G D hGD hg_pos hD_ge hsep
  set l : ℝ := Real.log (K : ℝ)
  have hl_nn : 0 ≤ l := Real.log_nonneg (by exact_mod_cast hK)
  have h1l3_ge : 1 ≤ (1 + l) ^ 3 := one_le_pow₀ (by linarith)
  have hg_pos_r : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hg_pos
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₀_le_one : c₀ ≤ 1 := by
    have hDK : (D.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show D.card ≤ K by simpa using Finset.card_le_univ D)
    nlinarith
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
  -- Small `K < K₀`.
  by_cases hK_small : K < K₀
  · have hg_lt : (G.card : ℝ) ≤ (K₀ : ℝ) := by
      have : G.card ≤ K := by simpa using Finset.card_le_univ G
      exact_mod_cast (le_of_lt (lt_of_le_of_lt this hK_small))
    have hK0_le_C : (K₀ : ℝ) ≤ C := by
      have hrest : 0 ≤ 5200 / c₀ + Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀ := by
        positivity
      dsimp only [C]; linarith
    have h1 : 1 ≤ C * (1 + l) ^ 3 / (G.card : ℝ) := by
      rw [le_div_iff₀ hg_pos_r, one_mul]; nlinarith
    exact le_trans hprob_le_one h1
  push Not at hK_small
  have hK_ge_mil : 1000000 ≤ K := le_trans (le_max_left _ _) hK_small
  have hK_ge_exp : Real.exp L₀ ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hK_small))
  have hl_ge_L₀ : L₀ ≤ l := by
    have := Real.log_le_log (Real.exp_pos L₀) hK_ge_exp
    rwa [Real.log_exp] at this
  have hl_ge_10 : 10 ≤ l := le_trans (le_max_left _ _) hl_ge_L₀
  have hl_ge_A2c : A ^ 2 * c₀ ≤ l := le_trans (le_max_right _ _) hl_ge_L₀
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
  have hgK : (G.card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show G.card ≤ K by simpa using Finset.card_le_univ G)
  -- Wave 56A length window `[a, b]` with `a = ⌈(13 / c₀) K l / g⌉`.
  set a : ℕ := Nat.ceil ((13 / c₀) * (K : ℝ) * l / (G.card : ℝ))
  set b : ℕ := Nat.floor ((K : ℝ) / (200 * l))
  have ha_real_ge : 2 ≤ (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) := by
    rw [le_div_iff₀ hg_pos_r]
    have h13c : (13 : ℝ) ≤ 13 / c₀ := by rw [le_div_iff₀ hc₀]; nlinarith
    have h1 : 13 * (K : ℝ) * l ≤ (13 / c₀) * (K : ℝ) * l := by
      have : 0 ≤ (K : ℝ) * l := by positivity
      nlinarith
    nlinarith
  have ha_ge_2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans ha_real_ge (Nat.le_ceil _)
    exact_mod_cast this
  have ha_pos : 1 ≤ a := by omega
  have hb_ge_2 : 2 ≤ (K : ℝ) / (200 * l) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hb_pos : 1 ≤ b := by
    have : 2 ≤ b := Nat.le_floor hb_ge_2
    omega
  -- If `b < a`, then `g < (5200 / c₀) l^2 ≤ C (1 + l)^3`.
  by_cases hab : b < a
  · have hratio : (K : ℝ) / (400 * l) < (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) := by
      have ha_gt : (b : ℝ) < (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) := by
        by_contra hle; push Not at hle
        have : a ≤ b := Nat.ceil_le.mpr hle
        omega
      have hb_ge : (K : ℝ) / (200 * l) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (K : ℝ) / (400 * l) ≤ (K : ℝ) / (200 * l) - 1 := by
        have h1 : (K : ℝ) / (200 * l) = 2 * ((K : ℝ) / (400 * l)) := by ring
        linarith
      linarith
    have hg_lt : (G.card : ℝ) < (5200 / c₀) * l ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) hg_pos_r] at hratio
      have : (K : ℝ) * (G.card : ℝ) < (K : ℝ) * ((5200 / c₀) * l ^ 2) := by
        calc (K : ℝ) * (G.card : ℝ) < (13 / c₀) * (K : ℝ) * l * (400 * l) := hratio
          _ = (K : ℝ) * ((5200 / c₀) * l ^ 2) := by ring
      nlinarith
    have h5200_le_C : 5200 / c₀ ≤ C := by
      have hrest : 0 ≤ (K₀ : ℝ) + Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀ := by
        positivity
      dsimp only [C]; linarith
    have hl2_le : l ^ 2 ≤ (1 + l) ^ 3 := by nlinarith
    have h1 : 1 ≤ C * (1 + l) ^ 3 / (G.card : ℝ) := by
      rw [le_div_iff₀ hg_pos_r, one_mul]
      have h2 : (5200 / c₀) * l ^ 2 ≤ (5200 / c₀) * (1 + l) ^ 3 :=
        mul_le_mul_of_nonneg_left hl2_le (by positivity)
      have h3 : (5200 / c₀) * (1 + l) ^ 3 ≤ C * (1 + l) ^ 3 :=
        mul_le_mul_of_nonneg_right h5200_le_C (by positivity)
      linarith
    exact le_trans hprob_le_one h1
  push Not at hab
  -- Main regime: `K₀ ≤ K` and `2 ≤ a ≤ b`.
  have htrans := bridgePersistProb_le_testedCycleBandProb hK c w B₀
    (fun σ => testedCycles σ a b) (fun σ => Finset.filter_subset _ _)
  set Pcard : ℕ := Fintype.card (Equiv.Perm (Fin K))
  have hPcard_pos : (0 : ℝ) < (Pcard : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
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
    congr 1; rw [← mul_inv, ← mul_inv]; congr 1; ring
  -- Cycle-length-dependent `zMin j` and `q j`.
  let zMin : ℕ → ℕ := fun j => Nat.floor (c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ)))
  let q : ℕ → ℝ := fun j => M / Real.sqrt ((zMin j : ℝ) + 1)
  have hq_nn : ∀ j, 0 ≤ q j := fun j => by dsimp only [q]; positivity
  have hq_le_A : ∀ j : ℕ, 1 ≤ j →
      q j ≤ A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) / Real.sqrt (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hgt : c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ)) < (zMin j : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsqrt_le : Real.sqrt (c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ))) ≤
        Real.sqrt ((zMin j : ℝ) + 1) := Real.sqrt_le_sqrt hgt.le
    have hsqrt_eq : M / Real.sqrt (c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ))) =
        A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) / Real.sqrt (j : ℝ) := by
      dsimp only [A]
      have hrew : c₀ * (j : ℝ) * (G.card : ℝ) / (2 * (K : ℝ)) =
          (j : ℝ) / ((2 / c₀) * ((K : ℝ) / (G.card : ℝ))) := by
        field_simp [hc₀.ne', hK_pos_r.ne', hg_pos_r.ne']
      rw [hrew, Real.sqrt_div hj_pos.le, Real.sqrt_mul (by positivity),
        div_div_eq_mul_div, mul_assoc]
    rw [← hsqrt_eq]
    exact div_le_div_of_nonneg_left hM_pos.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  have hq_le_one : ∀ j ∈ Finset.Icc a b, q j ≤ 1 := by
    intro j hj
    have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := hq_le_A j (by omega)
    refine le_trans h1 ?_
    rw [div_le_one (Real.sqrt_pos.mpr hj_pos)]
    have hsq : (A * Real.sqrt ((K : ℝ) / (G.card : ℝ))) ^ 2 ≤ (Real.sqrt (j : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hj_pos.le]
      have hj_ge : (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) ≤ (j : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hja)
      have hA2 : A ^ 2 * ((K : ℝ) / (G.card : ℝ)) ≤ (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) := by
        have h13 : A ^ 2 ≤ (13 / c₀) * l := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
        have hmul := mul_le_mul_of_nonneg_right h13 (show 0 ≤ (K : ℝ) / (G.card : ℝ) by positivity)
        linarith [show (13 / c₀) * l * ((K : ℝ) / (G.card : ℝ)) =
          (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) by ring]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hper_sigma : ∀ σ : Equiv.Perm (Fin K),
      (∑ πw : Equiv.Perm (Fin K),
        ((@Finset.filter (Equiv.Perm (Fin K))
            (fun πc => ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ C ∈ testedCycles σ a b,
              |proj2D θ (∑ i ∈ C, centeredBlockVec c w πc πw i)| ≤ B₀)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ)) / (Pcard : ℝ) ≤
      (if 2 * testedTotalLen σ a b ≤ K then
        1 / (G.card : ℝ) +
          (∏ C ∈ testedCycles σ a b, q C.card) +
          2 * ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card
      else 1) := fun σ =>
    per_sigma_band_prob_le_het (by omega : 2 ≤ K) hc₀ hγ c w G D hGD hg_pos hD_ge hsep
      zMin q hq_nn (fun _ => le_rfl) (Nat.le_ceil _) (fun _ => Nat.floor_le (by positivity)) σ
  have hsplit_sigma :
      bridgePersistProb c w B₀ ≤
        ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) +
        1 / (G.card : ℝ) +
        (∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) / (Pcard : ℝ) +
        2 * ((∑ σ : Equiv.Perm (Fin K),
            ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
          (Pcard : ℝ)) := by
    have hpt : ∀ σ : Equiv.Perm (Fin K),
        (if 2 * testedTotalLen σ a b ≤ K then
          1 / (G.card : ℝ) +
            (∏ C ∈ testedCycles σ a b, q C.card) +
            2 * ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card
        else 1) ≤
        (if ¬ 2 * testedTotalLen σ a b ≤ K then (1 : ℝ) else 0) +
        1 / (G.card : ℝ) +
        (∏ C ∈ testedCycles σ a b, q C.card) +
        2 * ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card := fun σ => by
      have hnn1 : 0 ≤ 1 / (G.card : ℝ) := by positivity
      have hnn2 : 0 ≤ ∏ C ∈ testedCycles σ a b, q C.card :=
        Finset.prod_nonneg fun C _ => hq_nn _
      have hnn3 : 0 ≤ 2 * ∑ C₀ ∈ testedCycles σ a b,
          ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => hq_nn _)
      by_cases hT : 2 * testedTotalLen σ a b ≤ K
      · simp only [hT, not_true_eq_false, ↓reduceIte, zero_add, le_rfl]
      · simp only [hT, not_false_eq_true, ↓reduceIte]; linarith
    have hsum1 : bridgePersistProb c w B₀ ≤
        (∑ σ : Equiv.Perm (Fin K),
          ((if ¬ 2 * testedTotalLen σ a b ≤ K then (1 : ℝ) else 0) +
            1 / (G.card : ℝ) +
            (∏ C ∈ testedCycles σ a b, q C.card) +
            2 * ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card)) /
          (Pcard : ℝ) := by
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
  -- Term 1: `Pr[2 * T > K] ≤ exp(exp 1) / |G|`.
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
      · rw [Nat.cast_zero, zero_mul]; exact (Real.exp_pos _).le
      · rw [Nat.cast_one, one_mul]
        refine Real.exp_le_exp.mpr ?_
        have hT_gt : (K : ℝ) < 2 * (testedTotalLen σ a b : ℝ) := by
          have : K < 2 * testedTotalLen σ a b := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) hb_pos_r]; nlinarith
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
      exact le_trans h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le)
    have hexp_100 : Real.exp (-(100 * l)) ≤ 1 / (G.card : ℝ) := by
      have h1 : Real.exp (-(100 * l)) ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-l) = 1 / (K : ℝ) := by
        rw [Real.exp_neg, Real.exp_log hK_pos_r, one_div]
      exact le_trans h1 (h2 ▸ one_div_le_one_div_of_le hg_pos_r hgK)
    have h3 := le_trans hprob (mul_le_mul_of_nonneg_left hexp_100 (Real.exp_pos _).le)
    rwa [mul_one_div] at h3
  -- Terms 3 & 4: heterogeneous Bonferroni + omit-1 cycle identity with `m = 2 ⌈10 l⌉`.
  let m : ℕ := 2 * Nat.ceil (10 * l)
  have hm_even : Even m := ⟨Nat.ceil (10 * l), by dsimp only [m]; ring⟩
  have hm_ge : 20 * l ≤ (m : ℝ) := by
    have h1 : 10 * l ≤ (Nat.ceil (10 * l) : ℝ) := Nat.le_ceil _
    dsimp only [m]; push_cast; linarith
  have hm_le : (m : ℝ) ≤ 22 * l := by
    have h1 : (Nat.ceil (10 * l) : ℝ) < 10 * l + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [m]; push_cast; linarith
  have hm1b : (m + 1) * b ≤ K := by
    have hb_le : (b : ℝ) ≤ (K : ℝ) / (200 * l) := Nat.floor_le (by positivity)
    have hprod : ((m + 1 : ℕ) : ℝ) * (b : ℝ) ≤ (K : ℝ) := by
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 23 * l := by push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) * (b : ℝ) ≤ (23 * l) * ((K : ℝ) / (200 * l)) :=
            mul_le_mul hm1_le hb_le (Nat.cast_nonneg b) (by positivity)
        _ = (23 / 200 : ℝ) * (K : ℝ) := by field_simp [show l ≠ 0 by linarith]
        _ ≤ (K : ℝ) := by linarith
    exact_mod_cast hprod
  have hmb : m * b ≤ K := le_trans (Nat.mul_le_mul_right b (Nat.le_succ m)) hm1b
  set lam : ℝ := ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹)
  set lam_u : ℝ := ∑ j ∈ Finset.Icc a b, (1 - q j) / (j : ℝ)
  have hlam_le : lam ≤ 2 * l := by
    have h1 : lam ≤ 1 + Real.log (b : ℝ) := cbc_sum_inv_Icc_le_one_add_log ha_pos hab
    have hb_le_K : (b : ℝ) ≤ (K : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (div_le_self hK_pos_r.le (by linarith))
    have hlog_b : Real.log (b : ℝ) ≤ l := Real.log_le_log (Nat.cast_pos.mpr hb_pos) hb_le_K
    linarith
  have hlam_ge : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ lam := cbc_sum_inv_Icc_ge_log ha_pos hab
  have hlam_u_nn : 0 ≤ lam_u := Finset.sum_nonneg fun j hj =>
    div_nonneg (by linarith [hq_le_one j hj]) (Nat.cast_nonneg j)
  have hlam_u_le : lam_u ≤ 2 * l := by
    have hle : lam_u ≤ lam := Finset.sum_le_sum fun j hj => by
      rw [div_eq_mul_inv]
      have h1 : 1 - q j ≤ 1 := by linarith [hq_nn j]
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((j : ℝ)⁻¹) by positivity)
      simpa using this
    linarith
  -- Telescoping bound: `∑ j ∈ Icc a b, q j / j ≤ 1`.
  have hsum_q_le : ∑ j ∈ Finset.Icc a b, q j / (j : ℝ) ≤ 1 := by
    have hstep : ∑ j ∈ Finset.Icc a b, q j / (j : ℝ) ≤
        A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) *
          ∑ j ∈ Finset.Icc a b, 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := hq_le_A j (by omega)
      calc q j / (j : ℝ)
          ≤ (A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) / Real.sqrt (j : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right h1 hj_pos.le
        _ = A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) * (1 / ((j : ℝ) * Real.sqrt (j : ℝ))) := by ring
    have htel := sum_inv_mul_sqrt_le ha_ge_2 hab
    have hprod : A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) * (3 / Real.sqrt (a : ℝ)) ≤ 1 := by
      have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hrew : A * Real.sqrt ((K : ℝ) / (G.card : ℝ)) * (3 / Real.sqrt (a : ℝ)) =
          (3 * A * Real.sqrt ((K : ℝ) / (G.card : ℝ))) / Real.sqrt (a : ℝ) := by ring
      rw [hrew, div_le_one (Real.sqrt_pos.mpr ha_pos_r)]
      have hsq : (3 * A * Real.sqrt ((K : ℝ) / (G.card : ℝ))) ^ 2 ≤ (Real.sqrt (a : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha_pos_r.le]
        have ha_ge : (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
        have h9 : 9 * A ^ 2 ≤ (13 / c₀) * l := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; nlinarith
        have hmul := mul_le_mul_of_nonneg_right h9 (show 0 ≤ (K : ℝ) / (G.card : ℝ) by positivity)
        have hrew1 : (3 * A) ^ 2 * ((K : ℝ) / (G.card : ℝ)) =
            9 * A ^ 2 * ((K : ℝ) / (G.card : ℝ)) := by ring
        have hrew2 : (13 / c₀) * l * ((K : ℝ) / (G.card : ℝ)) =
            (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) := by ring
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    exact le_trans hstep (le_trans (mul_le_mul_of_nonneg_left htel (by positivity)) hprod)
  have hlam_diff : lam_u = lam - ∑ j ∈ Finset.Icc a b, q j / (j : ℝ) := by
    dsimp only [lam_u, lam]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_div, one_div]
  have hexp_main : Real.exp (-lam_u) ≤ Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) := by
    have h1 : Real.exp (-lam_u) ≤ Real.exp 1 * Real.exp (-lam) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-lam) ≤ (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by
      have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hb1_pos_r : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.exp (-lam) ≤ Real.exp (-Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hlog_eq : Real.exp (-Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ))) =
          (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hb1_pos_r ha_pos_r), inv_div]
      exact le_trans hlog hlog_eq.le
    have ha_le : (a : ℝ) ≤ 2 * ((13 / c₀) * (K : ℝ) * l / (G.card : ℝ)) := by
      have ha_lt := Nat.ceil_lt_add_one
        (show 0 ≤ (13 / c₀) * (K : ℝ) * l / (G.card : ℝ) by positivity)
      linarith
    have hb1_gt : (K : ℝ) / (200 * l) < ((b + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((K : ℝ) / (200 * l))
      push_cast; exact this
    have hratio : (a : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ (5200 / c₀) * l ^ 2 / (G.card : ℝ) := by
      calc (a : ℝ) / ((b + 1 : ℕ) : ℝ)
          ≤ (2 * ((13 / c₀) * (K : ℝ) * l / (G.card : ℝ))) / ((K : ℝ) / (200 * l)) :=
            div_le_div₀ (by positivity) ha_le (by positivity) hb1_gt.le
        _ = (5200 / c₀) * l ^ 2 / (G.card : ℝ) := by
            field_simp [hK_pos_r.ne', hg_pos_r.ne', hc₀.ne', show l ≠ 0 by linarith]; ring
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hratio) (Real.exp_pos _).le)
  have hrem_le : lam_u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ ((K : ℝ) ^ 2)⁻¹ :=
    cbc_bonferroni_rem_le hK_pos_r hlam_u_nn hlam_u_le hm_ge
  have hbonf0 := expect_prod_q_testedCycles_le (K := K) ha_pos hm_even hmb
    (fun j _ => hq_nn j) hq_le_one
  have hbonf1 := expect_sum_erase_prod_testedCycles_le (K := K) ha_pos hm_even hm1b
    (fun j _ => hq_nn j) hq_le_one
  have hB_le : Real.exp (-lam_u) + lam_u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
      Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) + ((K : ℝ) ^ 2)⁻¹ :=
    add_le_add hexp_main hrem_le
  have h12lam : 1 + 2 * lam ≤ 5 * l := by linarith
  have hterm34 :
      (∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) / (Pcard : ℝ) +
      2 * ((∑ σ : Equiv.Perm (Fin K),
          ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
        (Pcard : ℝ)) ≤
      (26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) + 5 / (G.card : ℝ) := by
    have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun _ _ => by positivity
    have hcomb :
        (∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) / (Pcard : ℝ) +
        2 * ((∑ σ : Equiv.Perm (Fin K),
            ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
          (Pcard : ℝ)) ≤
        (1 + 2 * lam) * (Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) + ((K : ℝ) ^ 2)⁻¹) := by
      have h2 := mul_le_mul_of_nonneg_left
        (le_trans hbonf1 (mul_le_mul_of_nonneg_left hB_le hlam_nn))
        (by norm_num : (0 : ℝ) ≤ 2)
      have h0 := le_trans hbonf0 hB_le
      have hadd := add_le_add h0 h2
      refine le_trans hadd (le_of_eq ?_)
      ring
    have hRHS_nn : 0 ≤ Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) + ((K : ℝ) ^ 2)⁻¹ :=
      add_nonneg (mul_nonneg (Real.exp_pos 1).le
        (div_nonneg (mul_nonneg (div_nonneg (by norm_num) hc₀.le) (sq_nonneg l)) hg_pos_r.le))
        (inv_nonneg.mpr (sq_nonneg _))
    have h5l := mul_le_mul_of_nonneg_right h12lam hRHS_nn
    have hpart1 : 5 * l * (Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ))) =
        (26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) := by ring
    have hpart2 : 5 * l * ((K : ℝ) ^ 2)⁻¹ ≤ 5 / (G.card : ℝ) := by
      have hl_le_K : l ≤ (K : ℝ) := by linarith [Real.log_le_sub_one_of_pos hK_pos_r]
      calc 5 * l * ((K : ℝ) ^ 2)⁻¹
          ≤ 5 * (K : ℝ) * ((K : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 5 / (K : ℝ) := by field_simp [hK_pos_r.ne']
        _ ≤ 5 / (G.card : ℝ) := div_le_div_of_nonneg_left (by norm_num) hg_pos_r hgK
    calc _ ≤ (1 + 2 * lam) *
            (Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) + ((K : ℝ) ^ 2)⁻¹) := hcomb
      _ ≤ (5 * l) *
            (Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ)) + ((K : ℝ) ^ 2)⁻¹) := h5l
      _ = 5 * l * (Real.exp 1 * ((5200 / c₀) * l ^ 2 / (G.card : ℝ))) +
            5 * l * ((K : ℝ) ^ 2)⁻¹ := mul_add _ _ _
      _ ≤ (26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) + 5 / (G.card : ℝ) :=
            add_le_add hpart1.le hpart2
  have hcomb_final : bridgePersistProb c w B₀ ≤
      Real.exp (Real.exp 1) / (G.card : ℝ) + 1 / (G.card : ℝ) +
        ((26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) + 5 / (G.card : ℝ)) := by
    calc bridgePersistProb c w B₀
        ≤ ((@Finset.filter (Equiv.Perm (Fin K)) (fun σ => ¬ 2 * testedTotalLen σ a b ≤ K)
              (Classical.decPred _) Finset.univ).card : ℝ) / (Pcard : ℝ) +
            1 / (G.card : ℝ) +
            ((∑ σ : Equiv.Perm (Fin K), ∏ C ∈ testedCycles σ a b, q C.card) / (Pcard : ℝ) +
              2 * ((∑ σ : Equiv.Perm (Fin K),
                ∑ C₀ ∈ testedCycles σ a b, ∏ C ∈ (testedCycles σ a b).erase C₀, q C.card) /
              (Pcard : ℝ))) := by
          simpa [add_assoc] using hsplit_sigma
      _ ≤ Real.exp (Real.exp 1) / (G.card : ℝ) + 1 / (G.card : ℝ) +
            ((26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) + 5 / (G.card : ℝ)) :=
          add_le_add (add_le_add hterm1 le_rfl) hterm34
  have htot : bridgePersistProb c w B₀ ≤
      (Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀) * (1 + l) ^ 3 / (G.card : ℝ) := by
    have hl3_le : l ^ 3 ≤ (1 + l) ^ 3 := pow_le_pow_left₀ hl_nn (by linarith) 3
    have hscale :
        Real.exp (Real.exp 1) / (G.card : ℝ) + 1 / (G.card : ℝ) +
          ((26000 * Real.exp 1 / c₀) * l ^ 3 / (G.card : ℝ) + 5 / (G.card : ℝ)) ≤
        (Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀) * (1 + l) ^ 3 / (G.card : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hg_pos_r.le
      have h1 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 1) * (1 + l) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos _).le h1l3_ge
      have h2 : (6 : ℝ) ≤ 6 * (1 + l) ^ 3 := by linarith [h1l3_ge]
      have hcoef_nn : 0 ≤ 26000 * Real.exp 1 / c₀ :=
        div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hc₀.le
      have h3 : (26000 * Real.exp 1 / c₀) * l ^ 3 ≤ (26000 * Real.exp 1 / c₀) * (1 + l) ^ 3 :=
        mul_le_mul_of_nonneg_left hl3_le hcoef_nn
      have hsum := add_le_add (add_le_add h1 h2) h3
      refine le_trans (le_of_eq (by ring)) (le_trans hsum (le_of_eq (by ring)))
    exact le_trans hcomb_final hscale
  have hC_ge : Real.exp (Real.exp 1) + 6 + 26000 * Real.exp 1 / c₀ ≤ C := by
    have hnn : 0 ≤ (K₀ : ℝ) + 5200 / c₀ :=
      add_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) hc₀.le)
    dsimp only [C]; linarith [hnn]
  exact le_trans htot (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge (le_trans zero_le_one h1l3_ge)) hg_pos_r.le)


/-! ### Section 4: Conditional `O((1 + log k)^3 / r)` exposure bound -/

namespace ProtectedCorner

/-- **Conditional half-interval bound on the `b₀`-half** (`O((1 + log k)^3 / r₀)`):
for any `c₀ > 0`, there exists `C_hi > 0` depending only on `c₀` such that whenever `K ≥ 1`,
the flank `u` lies in `C⁻` and `v` lies in `C⁺` (with `C⁻, C⁺` disjoint in `C`), `G₀` is a subset
of `r₀ ≥ 1` core labels in either `C⁻` (with `X ≤ -1/2`) or `C⁺` (with `X ≥ 1/2`), and the
opposite class has at least `c₀ K` residual labels (excluding `u, v`), we have
`pinnedExposedHiProb ≤ C_hi * (1 + Real.log k)^3 / r₀`, including `r₀ = 1`. -/
theorem pinnedExposedHiProb_le_cube {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
      (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ C})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₀ : Finset {x : Fin n // x ∈ C}) (_hG₀_pos : 1 ≤ G₀.card)
      (_hG₀_sep :
        (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C_hi * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by
  obtain ⟨Ccb, hCcb_pos, hcb⟩ :=
    centered_bridge_persistence_cube (B₀ := 2) (c₀ := c₀) (γ := 1 / 4)
      (by norm_num) hc₀ (by norm_num)
  refine ⟨max 1 (2 * Ccb), by positivity, ?_⟩
  intro n k K _ hK hKpos C W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ hG₀_pos hG₀_sep
  have hk_ge_3 : 3 ≤ k := by omega
  have hlog_le : Real.log (K : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by exact_mod_cast hKpos) (by exact_mod_cast (by omega : K ≤ k))
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hKpos)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := le_trans hlogK_nn hlog_le
  have h1lk4 : 1 ≤ (1 + Real.log (k : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
  have h1lK4_le : (1 + Real.log (K : ℝ)) ^ 3 ≤ (1 + Real.log (k : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  -- Case 1: `G₀.card = 1` (rank one).
  by_cases hG1 : G₀.card = 1
  · have hprob1 : pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤ 1 := by
      unfold pinnedExposedHiProb
      have hden : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2) := by
        have : 0 < Fintype.card (Equiv.Perm (Fin K)) := Fintype.card_pos_iff.mpr ⟨1⟩
        positivity
      rw [div_le_one hden]
      have hcard_le : (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => IsExposedAfterHi s
            (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
              (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
            u.val v.val b₀ b₁)
          (Classical.decPred _) Finset.univ).card ≤
          (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
        calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))).card :=
              Finset.card_le_univ _
          _ = (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
              rw [Finset.card_univ, Fintype.card_prod, sq]
      exact_mod_cast hcard_le
    have hC1 : (1 : ℝ) ≤ max 1 (2 * Ccb) := le_max_left _ _
    have hbound1 : (1 : ℝ) ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by
      rw [hG1]; push_cast; rw [div_one]; nlinarith
    exact le_trans hprob1 hbound1
  -- Case 2: `2 ≤ G₀.card`.
  have hG2 : 2 ≤ G₀.card := by omega
  let Φ := normCoord b₀ b₁ (s.steps u.val) (s.steps v.val)
  let c_hi : Fin K → Plane := fun r => halfHiMap (-Φ (s.steps (eC r).val.val))
  let w_hi : Fin K → Plane := fun r => halfHiMap (-Φ (W.wordDisp s (eT r).val))
  have hprob_le_bridge :
      pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        bridgePersistProb c_hi w_hi 2 := by
    unfold pinnedExposedHiProb bridgePersistProb
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact isExposedAfterHi_implies_bridgePersistEvent hK hKpos W s u v huv t₀ t₁ ht ht₀ side
        eC eT b₀ b₁ hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap p.1 p.2 hp
  -- Helper to map a subset `S ⊆ {x // x ≠ u ∧ x ≠ v}` into `Finset (Fin K)` via `eC.symm`.
  let embedRes (S : Finset {x : Fin n // x ∈ C}) : Finset (Fin K) :=
    Finset.univ.filter fun r => (eC r).val ∈ S
  have hcard_embed : ∀ (S : Finset {x : Fin n // x ∈ C}),
      u ∉ S → v ∉ S → (embedRes S).card = S.card := fun S huS hvS => by
    refine Finset.card_bij (fun r _ => (eC r).val)
      (fun r hr => by simpa [embedRes] using hr)
      (fun r₁ _ r₂ _ h => eC.injective (Subtype.ext h))
      (fun x hx => by
        have hne_u : x ≠ u := fun h => huS (h ▸ hx)
        have hne_v : x ≠ v := fun h => hvS (h ▸ hx)
        refine ⟨eC.symm ⟨x, hne_u, hne_v⟩, ?_, by simp⟩
        simp [embedRes, hx])
  -- Helper to bound `((S \ {u, v}).card)` when `S` is disjoint from `{v}` or `{u}`.
  rcases hG₀_sep with ⟨hGsub, hGprop⟩ | ⟨hGsub, hGprop⟩
  · -- `G₀ ⊆ Cminus`
    have hv_not_Cminus : v ∉ Cminus := Finset.disjoint_left.mp hdisj hv_mem
    have hv_not_G₀ : v ∉ G₀ := fun h => hv_not_Cminus (hGsub h)
    have hu_not_Cplus : u ∉ Cplus := Finset.disjoint_right.mp hdisj hu_mem
    let G_res := embedRes (G₀.erase u)
    let D_res := embedRes (Cplus.erase v)
    have hG_card : G_res.card = (G₀.erase u).card :=
      hcard_embed _ (Finset.notMem_erase u G₀) (fun h => hv_not_G₀ (Finset.erase_subset _ _ h))
    have hD_card : D_res.card = (Cplus.erase v).card :=
      hcard_embed _ (fun h => hu_not_Cplus (Finset.erase_subset _ _ h))
        (Finset.notMem_erase v Cplus)
    have hG_ge_half : (G₀.card : ℝ) / 2 ≤ (G_res.card : ℝ) := by
      rw [hG_card]
      have h1 : G₀.card - 1 ≤ (G₀.erase u).card := by
        have := Finset.pred_card_le_card_erase (s := G₀) (a := u)
        omega
      have h2 : (G₀.card : ℝ) / 2 ≤ ((G₀.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        linarith [show (2 : ℝ) ≤ G₀.card by exact_mod_cast hG2]
      exact le_trans h2 (by exact_mod_cast h1)
    have hG_pos : 1 ≤ G_res.card := by
      rw [hG_card]
      have := Finset.pred_card_le_card_erase (s := G₀) (a := u)
      omega
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < G₀.card)
    have hc₀_le_D : c₀ * (K : ℝ) ≤ (D_res.card : ℝ) := by
      rw [hD_card]; exact (hGprop g₀ hg₀).2
    have hGD_disj : Disjoint G_res D_res := by
      rw [Finset.disjoint_left]
      intro r hrG hrD
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hrG hrD
      exact Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ hrD)
        (hGsub (Finset.erase_subset _ _ hrG))
    have hsep : IsSeparatedCore c_hi G_res D_res (1 / 4) := by
      left
      intro i hi j hj
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hiG : (eC i).val ∈ G₀ := Finset.erase_subset _ _ hi
      have hjC : (eC j).val ∈ Cplus := Finset.erase_subset _ _ hj
      have hXi : (Φ (s.steps (eC i).val.val)).1 ≤ -(1 / 2) := (hGprop _ hiG).1
      have hYi : (Φ (s.steps (eC i).val.val)).2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ (hGsub hiG)).2 ha₁.le
      have hXj : 0 ≤ (Φ (s.steps (eC j).val.val)).1 :=
        div_nonneg (hCplus _ hjC).1 ha₀.le
      have hYj : 0 ≤ (Φ (s.steps (eC j).val.val)).2 :=
        div_nonneg (hCplus _ hjC).2 ha₁.le
      simp only [c_hi, halfHiMap, Prod.fst_neg, Prod.snd_neg]
      constructor <;> linarith
    have hcb_res := hcb hKpos c_hi w_hi G_res D_res hGD_disj hG_pos hc₀_le_D hsep
    have hG_pos_r : (0 : ℝ) < (G_res.card : ℝ) := Nat.cast_pos.mpr hG_pos
    have hG₀_pos_r : (0 : ℝ) < (G₀.card : ℝ) := Nat.cast_pos.mpr hG₀_pos
    calc pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
        ≤ bridgePersistProb c_hi w_hi 2 := hprob_le_bridge
      _ ≤ Ccb * (1 + Real.log (K : ℝ)) ^ 3 / (G_res.card : ℝ) := hcb_res
      _ ≤ Ccb * (1 + Real.log (k : ℝ)) ^ 3 / ((G₀.card : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1lK4_le hCcb_pos.le)
            (by positivity) hG_ge_half
      _ = (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by ring
      _ ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hG₀_pos_r.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- `G₀ ⊆ Cplus`
    have hu_not_Cplus : u ∉ Cplus := Finset.disjoint_right.mp hdisj hu_mem
    have hu_not_G₀ : u ∉ G₀ := fun h => hu_not_Cplus (hGsub h)
    have hv_not_Cminus : v ∉ Cminus := Finset.disjoint_left.mp hdisj hv_mem
    let G_res := embedRes (G₀.erase v)
    let D_res := embedRes (Cminus.erase u)
    have hG_card : G_res.card = (G₀.erase v).card :=
      hcard_embed _ (fun h => hu_not_G₀ (Finset.erase_subset _ _ h)) (Finset.notMem_erase v G₀)
    have hD_card : D_res.card = (Cminus.erase u).card :=
      hcard_embed _ (Finset.notMem_erase u Cminus)
        (fun h => hv_not_Cminus (Finset.erase_subset _ _ h))
    have hG_ge_half : (G₀.card : ℝ) / 2 ≤ (G_res.card : ℝ) := by
      rw [hG_card]
      have h1 : G₀.card - 1 ≤ (G₀.erase v).card := by
        have := Finset.pred_card_le_card_erase (s := G₀) (a := v)
        omega
      have h2 : (G₀.card : ℝ) / 2 ≤ ((G₀.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        linarith [show (2 : ℝ) ≤ G₀.card by exact_mod_cast hG2]
      exact le_trans h2 (by exact_mod_cast h1)
    have hG_pos : 1 ≤ G_res.card := by
      rw [hG_card]
      have := Finset.pred_card_le_card_erase (s := G₀) (a := v)
      omega
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < G₀.card)
    have hc₀_le_D : c₀ * (K : ℝ) ≤ (D_res.card : ℝ) := by
      rw [hD_card]; exact (hGprop g₀ hg₀).2
    have hGD_disj : Disjoint G_res D_res := by
      rw [Finset.disjoint_left]
      intro r hrG hrD
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hrG hrD
      exact Finset.disjoint_left.mp hdisj (hGsub (Finset.erase_subset _ _ hrG))
        (Finset.erase_subset _ _ hrD)
    have hsep : IsSeparatedCore c_hi G_res D_res (1 / 4) := by
      right
      intro i hi j hj
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hiG : (eC i).val ∈ G₀ := Finset.erase_subset _ _ hi
      have hjC : (eC j).val ∈ Cminus := Finset.erase_subset _ _ hj
      have hXi : (1 / 2 : ℝ) ≤ (Φ (s.steps (eC i).val.val)).1 := (hGprop _ hiG).1
      have hYi : 0 ≤ (Φ (s.steps (eC i).val.val)).2 :=
        div_nonneg (hCplus _ (hGsub hiG)).2 ha₁.le
      have hXj : (Φ (s.steps (eC j).val.val)).1 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ hjC).1 ha₀.le
      have hYj : (Φ (s.steps (eC j).val.val)).2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ hjC).2 ha₁.le
      simp only [c_hi, halfHiMap, Prod.fst_neg, Prod.snd_neg]
      constructor <;> linarith
    have hcb_res := hcb hKpos c_hi w_hi G_res D_res hGD_disj hG_pos hc₀_le_D hsep
    have hG₀_pos_r : (0 : ℝ) < (G₀.card : ℝ) := Nat.cast_pos.mpr hG₀_pos
    calc pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
        ≤ bridgePersistProb c_hi w_hi 2 := hprob_le_bridge
      _ ≤ Ccb * (1 + Real.log (K : ℝ)) ^ 3 / (G_res.card : ℝ) := hcb_res
      _ ≤ Ccb * (1 + Real.log (k : ℝ)) ^ 3 / ((G₀.card : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1lK4_le hCcb_pos.le)
            (by positivity) hG_ge_half
      _ = (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by ring
      _ ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hG₀_pos_r.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Conditional half-interval bound on the `b₁`-half** (`O((1 + log k)^3 / r₁)`):
symmetric to `pinnedExposedHiProb_le`, using `Y`-projections and `halfLoMap`. -/
theorem pinnedExposedLoProb_le_cube {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
      (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ C})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₁ : Finset {x : Fin n // x ∈ C}) (_hG₁_pos : 1 ≤ G₁.card)
      (_hG₁_sep :
        (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₁.card : ℝ) := by
  obtain ⟨C_hi, hC_hi_pos, hhi⟩ := pinnedExposedHiProb_le_cube hc₀
  refine ⟨C_hi, hC_hi_pos, ?_⟩
  intro n k K _ hK hKpos C W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₁ hG₁_pos hG₁_sep
  have hswap_prob :
      pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ =
        pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₁ b₀ := by
    classical
    unfold pinnedExposedLoProb pinnedExposedHiProb
    congr 1
    refine congrArg Nat.cast (Finset.card_bij (fun p _ => p)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α₁, α₀, h1, h0, by linarith, hhalf, ?_⟩⟩
        simpa [add_comm] using hmin)
      (fun _ _ _ _ h => h)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨α₁, α₀, h1, h0, by linarith, hhalf, ?_⟩⟩,
          rfl⟩
        simpa [add_comm] using hmin))
  rw [hswap_prob]
  have hCplus_swap : ∀ x ∈ Cplus, 0 ≤ det2 b₁ (s.steps x.val) ∧ 0 ≤ det2 b₀ (s.steps x.val) :=
    fun x hx => ⟨(hCplus x hx).2, (hCplus x hx).1⟩
  have hCminus_swap : ∀ x ∈ Cminus, det2 b₁ (s.steps x.val) ≤ 0 ∧ det2 b₀ (s.steps x.val) ≤ 0 :=
    fun x hx => ⟨(hCminus x hx).2, (hCminus x hx).1⟩
  have hG₁_swap :
      (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
        (normCoord b₁ b₀ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
        c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
      (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
        (1 / 2 : ℝ) ≤ (normCoord b₁ b₀ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
        c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
    rcases hG₁_sep with ⟨hsub, hprop⟩ | ⟨hsub, hprop⟩
    · left; refine ⟨hsub, fun g hg => ?_⟩
      simpa [normCoord] using hprop g hg
    · right; refine ⟨hsub, fun g hg => ?_⟩
      simpa [normCoord] using hprop g hg
  exact hhi hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₁ b₀
    hu₁ hu₀ hv₁ hv₀ ha₁ ha₀ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus_swap hCminus_swap G₁ hG₁_pos hG₁_swap

/-- **Combined full-cone conditional exposure bound** (`O((1 + log k)^3 * (1/r₀ + 1/r₁))`):
combining both halves of `cone(b₀, b₁)` yields the conditional bound ready for the pair-counting
argument over `r₀` and `r₁`. -/
theorem pinnedExposedProb_le_cube {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {Cset : Finset (Fin n)} (W : TaggedWords Cset k) (s : StepList n)
      (u v : {x : Fin n // x ∈ Cset}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ Cset} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ Cset})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₀ G₁ : Finset {x : Fin n // x ∈ Cset}) (_hG₀_pos : 1 ≤ G₀.card) (_hG₁_pos : 1 ≤ G₁.card)
      (_hG₀_sep :
        (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)))
      (_hG₁_sep :
        (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C * (1 + Real.log (k : ℝ)) ^ 3 * (1 / (G₀.card : ℝ) + 1 / (G₁.card : ℝ)) := by
  obtain ⟨C_hi, hC_hi_pos, hhi⟩ := pinnedExposedHiProb_le_cube hc₀
  obtain ⟨C_lo, hC_lo_pos, hlo⟩ := pinnedExposedLoProb_le_cube hc₀
  refine ⟨max C_hi C_lo, by positivity, ?_⟩
  intro n k K _ hK hKpos Cset W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ G₁ hG₀_pos hG₁_pos hG₀_sep hG₁_sep
  have h1 := hhi hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ hG₀_pos hG₀_sep
  have h2 := hlo hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₁ hG₁_pos hG₁_sep
  have hsum := pinnedExposedProb_le_hi_add_lo hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
  have hk_ge_3 : 3 ≤ k := by omega
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have h1l4 : 0 ≤ (1 + Real.log (k : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
  have hG₀_nn : (0 : ℝ) ≤ (G₀.card : ℝ) := by positivity
  have hG₁_nn : (0 : ℝ) ≤ (G₁.card : ℝ) := by positivity
  have hhi_max : C_hi * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) ≤
      max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hG₀_nn
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h1l4
  have hlo_max : C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₁.card : ℝ) ≤
      max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₁.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hG₁_nn
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h1l4
  calc pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
      ≤ pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ +
        pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := hsum
    _ ≤ max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₀.card : ℝ) +
        max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 3 / (G₁.card : ℝ) :=
        add_le_add (le_trans h1 hhi_max) (le_trans h2 hlo_max)
    _ = max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 3 * (1 / (G₀.card : ℝ) + 1 / (G₁.card : ℝ)) := by
        ring

end ProtectedCorner

/-! ### Section 5: Upgraded retained-multiset protected-corner bound (`L^4` and `L^3 / h`) -/

private theorem cbc_adjacent_empty_sum_le {α : Type*} (S : Finset α) (r₀ r₁ : α → ℕ)
    (k e : ℕ) (hk : 2 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (hr₀_ge : ∀ p ∈ S, 1 ≤ r₀ p) (hr₀_le : ∀ p ∈ S, r₀ p ≤ k)
    (hr₁_ge : ∀ p ∈ S, 1 ≤ r₁ p) (hr₁_le : ∀ p ∈ S, r₁ p ≤ k)
    (hfiber₀ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₀ p = m).card ≤ 2 * k)
    (hfiber₁ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₁ p = m).card ≤ 2 * k) :
    ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
      ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 3 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)) ≤
    4 * C * ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) * (1 + Real.log (k : ℝ)) ^ 4 := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hL_nn : 0 ≤ 1 + Real.log (k : ℝ) := by linarith
  have hs₀ := sum_pair_inv_rank_le S r₀ k (2 * k) hk1 hr₀_ge hr₀_le hfiber₀
  have hs₁ := sum_pair_inv_rank_le S r₁ k (2 * k) hk1 hr₁_ge hr₁_le hfiber₁
  have hsum :
      ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 3 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)) ≤
      4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 4 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hadd : ∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ) ≤
        4 * (k : ℝ) * (1 + Real.log (k : ℝ)) := by
      push_cast at hs₀ hs₁
      linarith
    calc C * (1 + Real.log (k : ℝ)) ^ 3 *
          (∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ))
        ≤ C * (1 + Real.log (k : ℝ)) ^ 3 * (4 * (k : ℝ) * (1 + Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = 4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 4 := by ring
  by_cases he0 : e = 0
  · subst he0; simp
  · have he_ge_1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he0
    have hwt_nn : 0 ≤ (e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) := by
      have : 0 ≤ (e : ℝ) - 1 := by linarith
      positivity
    calc ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 3 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))
        ≤ ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum hwt_nn
      _ = 4 * C * ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) *
          (1 + Real.log (k : ℝ)) ^ 4 := by
          field_simp [hk_pos.ne']

/-- Helper: if `-z ∈ cone(b₀, b₁)` (`0 < det2 b₀ b₁`), `z ≠ 0`, `u ∈ Cminus`, `v ∈ Cplus`,
and `0 < det2 u v`, then `InOpenCone z u v`. -/
private lemma cbc_inOpenCone_of_tail_cone {b₀ b₁ : Plane}
    (hD : 0 < det2 b₀ b₁) {u v z : Plane} (hz_ne : z ≠ 0)
    (hu₀ : det2 b₀ u < 0) (hu₁ : det2 b₁ u < 0)
    (hv₀ : 0 < det2 b₀ v) (hv₁ : 0 < det2 b₁ v)
    (huv : 0 < det2 u v)
    (hz₀ : 0 ≤ det2 b₀ (-z)) (hz₁ : 0 ≤ det2 (-z) b₁) :
    InOpenCone z u v := by
  -- Express `-z = α₀ • b₀ + α₁ • b₁` with `α₀, α₁ ≥ 0` and `0 < α₀ + α₁`.
  let α₀ : ℝ := det2 (-z) b₁ / det2 b₀ b₁
  let α₁ : ℝ := det2 b₀ (-z) / det2 b₀ b₁
  have hα₀ : 0 ≤ α₀ := div_nonneg hz₁ hD.le
  have hα₁ : 0 ≤ α₁ := div_nonneg hz₀ hD.le
  have hdecomp : -z = α₀ • b₀ + α₁ • b₁ := by
    ext <;> dsimp only [α₀, α₁] <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hD.ne'] <;> simp only [det2, Prod.fst_neg, Prod.snd_neg] <;> ring
  have hα_pos : 0 < α₀ + α₁ := by
    by_contra hle
    push Not at hle
    have h0 : α₀ = 0 := by linarith
    have h1 : α₁ = 0 := by linarith
    rw [h0, h1, zero_smul, zero_smul, add_zero] at hdecomp
    exact hz_ne (neg_eq_zero.mp hdecomp)
  -- Express `-z = a • u + b • v` via Cramer's rule; both `a, b > 0`.
  let a : ℝ := det2 (-z) v / det2 u v
  let b : ℝ := det2 u (-z) / det2 u v
  have hdet_zv : 0 < det2 (-z) v := by
    rw [hdecomp]
    have heq : det2 (α₀ • b₀ + α₁ • b₁) v = α₀ * det2 b₀ v + α₁ * det2 b₁ v := by
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq]
    rcases eq_or_lt_of_le hα₀ with h0 | h0
    · rw [← h0, zero_mul, zero_add]; exact mul_pos (by linarith) hv₁
    · have : 0 ≤ α₁ * det2 b₁ v := mul_nonneg hα₁ hv₁.le
      linarith [mul_pos h0 hv₀]
  have hdet_uz : 0 < det2 u (-z) := by
    rw [hdecomp]
    have heq : det2 u (α₀ • b₀ + α₁ • b₁) = α₀ * (-det2 b₀ u) + α₁ * (-det2 b₁ u) := by
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq]
    rcases eq_or_lt_of_le hα₀ with h0 | h0
    · rw [← h0, zero_mul, zero_add]; exact mul_pos (by linarith) (by linarith)
    · have : 0 ≤ α₁ * (-det2 b₁ u) := mul_nonneg hα₁ (by linarith)
      linarith [mul_pos h0 (by linarith : 0 < -det2 b₀ u)]
  refine ⟨a, b, div_pos hdet_zv huv, div_pos hdet_uz huv, ?_⟩
  ext <;> dsimp only [a, b] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [huv.ne'] <;> simp only [det2, Prod.fst_neg, Prod.snd_neg] <;> ring

open Classical in
/-- Pair-wise `b`-projection top set choosing the flank with larger `|det2 b ·|`. -/
private noncomputable def cbc_pairTopSet {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) :
    Finset {x : Fin n // x ∈ C} :=
  if |det2 b (s.steps v.val)| ≤ |det2 b (s.steps u.val)| then
    projTopSet s b Cminus u
  else
    projTopSet s b Cplus v

open Classical in
/-- Pair-wise `b`-projection rank `r(u, v) = (cbc_pairTopSet s b Cminus Cplus u v).card`. -/
private noncomputable def cbc_pairRank {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) : ℕ :=
  (cbc_pairTopSet s b Cminus Cplus u v).card

private lemma cbc_pairRank_pos {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) :
    1 ≤ cbc_pairRank s b Cminus Cplus u v := by
  unfold cbc_pairRank cbc_pairTopSet
  split_ifs
  · rw [card_projTopSet]; exact projRank_pos s b Cminus u
  · rw [card_projTopSet]; exact projRank_pos s b Cplus v

private lemma cbc_pairRank_le_card {n k : ℕ} {C : Finset (Fin n)} (hC : C.card = k) (s : StepList n)
    (b : Plane) (Cminus Cplus : Finset {x : Fin n // x ∈ C})
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus) :
    cbc_pairRank s b Cminus Cplus u v ≤ k := by
  have hsub : ∀ S : Finset {x : Fin n // x ∈ C}, S.card ≤ k := fun S => by
    have := Finset.card_le_univ S
    rwa [Fintype.card_coe, hC] at this
  unfold cbc_pairRank cbc_pairTopSet
  split_ifs
  · rw [card_projTopSet]; exact le_trans (projRank_le_card s b Cminus hu) (hsub Cminus)
  · rw [card_projTopSet]; exact le_trans (projRank_le_card s b Cplus hv) (hsub Cplus)

open Classical in
private lemma card_cbc_pairRank_fiber_le {n k : ℕ} {C : Finset (Fin n)} (hC : C.card = k)
    (s : StepList n) (b : Plane) (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (r : ℕ) :
    ((Cminus ×ˢ Cplus).filter fun uv =>
      cbc_pairRank s b Cminus Cplus uv.1 uv.2 = r).card ≤ 2 * k := by
  have hle_k : ∀ S : Finset {x : Fin n // x ∈ C}, S.card ≤ k := fun S => by
    have := Finset.card_le_univ S; rwa [Fintype.card_coe, hC] at this
  let A := (Cminus ×ˢ Cplus).filter fun uv => projRank s b Cminus uv.1 = r
  let B := (Cminus ×ˢ Cplus).filter fun uv => projRank s b Cplus uv.2 = r
  have hsub :
      ((Cminus ×ˢ Cplus).filter fun uv => cbc_pairRank s b Cminus Cplus uv.1 uv.2 = r) ⊆ A ∪ B := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨hmem, hr⟩
    unfold cbc_pairRank cbc_pairTopSet at hr
    split_ifs at hr
    · rw [card_projTopSet] at hr
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hr⟩)
    · rw [card_projTopSet] at hr
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hr⟩)
  have hA : A.card ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd
      (fun uv huv => Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp huv)).1).2) ?_) (hle_k Cplus)
    intro uv₁ h₁ uv₂ h₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hm₁, hr₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hm₂, hr₂⟩
    have hu : uv₁.1 = uv₂.1 := projRank_injOn s b Cminus
      (Finset.mem_product.mp hm₁).1 (Finset.mem_product.mp hm₂).1 (hr₁.trans hr₂.symm)
    exact Prod.ext hu heq
  have hB : B.card ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst
      (fun uv huv => Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp huv)).1).1) ?_) (hle_k Cminus)
    intro uv₁ h₁ uv₂ h₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hm₁, hr₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hm₂, hr₂⟩
    have hv : uv₁.2 = uv₂.2 := projRank_injOn s b Cplus
      (Finset.mem_product.mp hm₁).2 (Finset.mem_product.mp hm₂).2 (hr₁.trans hr₂.symm)
    exact Prod.ext heq hv
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A B
  omega

/-- Separation property of `cbc_pairTopSet` for the first coordinate (`b₀`). -/
private lemma cbc_pairTopSet_sep_fst {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    {Cminus Cplus : Finset {x : Fin n // x ∈ C}} {c₀ : ℝ} {K : ℕ}
    (hCm : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0)
    (hCp : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val))
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus)
    (hCm_ge : c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ))
    (hCp_ge : c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ)) :
    let G₀ := cbc_pairTopSet s b₀ Cminus Cplus u v
    (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
      (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤
        -(1 / 2) ∧ c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
    (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
      (1 / 2 : ℝ) ≤
        (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
      c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
  have hu₀ : det2 b₀ (s.steps u.val) < 0 := (hCm u hu).1
  have hv₀ : 0 < det2 b₀ (s.steps v.val) := (hCp v hv).1
  have hspan : det2 b₀ (s.steps v.val - s.steps u.val) =
      det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hspan_pos : 0 < det2 b₀ (s.steps v.val - s.steps u.val) := by linarith
  have herase_p : c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ) := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩)]
    simp; linarith
  have herase_m : c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ) := by
    rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
    simp; linarith
  dsimp only [cbc_pairTopSet]
  split_ifs with hle
  · left
    refine ⟨fun g hg => ?_, fun g hg => ⟨?_, herase_p⟩⟩
    · rcases Finset.mem_insert.mp hg with rfl | hfilt
      · exact hu
      · exact (Finset.mem_filter.mp hfilt).1
    · have hg_mem : g ∈ Cminus := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact hu
        · exact (Finset.mem_filter.mp hfilt).1
      have hg₀ : det2 b₀ (s.steps g.val) < 0 := (hCm g hg_mem).1
      have habs_ge : |det2 b₀ (s.steps u.val)| ≤ |det2 b₀ (s.steps g.val)| := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact le_rfl
        · rcases (Finset.mem_filter.mp hfilt).2 with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
      rw [abs_of_neg hu₀, abs_of_neg hg₀] at habs_ge
      rw [abs_of_pos hv₀, abs_of_neg hu₀] at hle
      change det2 b₀ (s.steps g.val) / det2 b₀ (s.steps v.val - s.steps u.val) ≤ -(1 / 2)
      rw [div_le_iff₀ hspan_pos]
      linarith
  · right
    push Not at hle
    refine ⟨fun g hg => ?_, fun g hg => ⟨?_, herase_m⟩⟩
    · rcases Finset.mem_insert.mp hg with rfl | hfilt
      · exact hv
      · exact (Finset.mem_filter.mp hfilt).1
    · have hg_mem : g ∈ Cplus := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact hv
        · exact (Finset.mem_filter.mp hfilt).1
      have hg₀ : 0 < det2 b₀ (s.steps g.val) := (hCp g hg_mem).1
      have habs_ge : |det2 b₀ (s.steps v.val)| ≤ |det2 b₀ (s.steps g.val)| := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact le_rfl
        · rcases (Finset.mem_filter.mp hfilt).2 with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
      rw [abs_of_pos hv₀, abs_of_pos hg₀] at habs_ge
      rw [abs_of_pos hv₀, abs_of_neg hu₀] at hle
      change (1 / 2 : ℝ) ≤ det2 b₀ (s.steps g.val) / det2 b₀ (s.steps v.val - s.steps u.val)
      rw [le_div_iff₀ hspan_pos]
      linarith

/-- Separation property of `cbc_pairTopSet` for the second coordinate (`b₁`). -/
private lemma cbc_pairTopSet_sep_snd {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    {Cminus Cplus : Finset {x : Fin n // x ∈ C}} {c₀ : ℝ} {K : ℕ}
    (hCm : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0)
    (hCp : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val))
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus)
    (hCm_ge : c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ))
    (hCp_ge : c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ)) :
    let G₁ := cbc_pairTopSet s b₁ Cminus Cplus u v
    (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
      (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤
        -(1 / 2) ∧ c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
    (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
      (1 / 2 : ℝ) ≤
        (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
      c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
  have h := cbc_pairTopSet_sep_fst s b₁ b₀
    (fun x hx => (hCm x hx).symm) (fun x hx => (hCp x hx).symm)
    hu hv hCm_ge hCp_ge
  rcases h with ⟨hsub, hprop⟩ | ⟨hsub, hprop⟩
  · left; exact ⟨hsub, fun g hg => by simpa [ProtectedCorner.normCoord] using hprop g hg⟩
  · right; exact ⟨hsub, fun g hg => by simpa [ProtectedCorner.normCoord] using hprop g hg⟩

/-- Helper: cyclic-shift `W.assemblePerm α β` to place `W.words (β (i₀ - 1))` at `0 .. L - 1`,
`α i₀` at `L`, `α (i₀ + 1)` at `L + 1`, and `W.words (β (i₀ + 1))` at `L + 2 .. L + 1 + R`,
assuming `W.words (β i₀) = []` and `4 ≤ k`. -/
private lemma cbc_exists_captured_neighbor_at_corner {m k : ℕ} [NeZero m] [NeZero k]
    (hk4 : 4 ≤ k) (hkm : k < m + 1) {C : Finset (Fin (m + 1))} (W : TaggedWords C k)
    (s : StepList (m + 1)) (b₀ b₁ : Plane) (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (α : Fin k ≃ {x : Fin (m + 1) // x ∈ C}) (β : Equiv.Perm (Fin k))
    (hsimp : s.IsSimpleWalk (W.assemblePerm α β))
    (i₀ : Fin k)
    (hu₀ : det2 b₀ (s.steps (α i₀).val) < 0) (hu₁ : det2 b₁ (s.steps (α i₀).val) < 0)
    (hv₀ : 0 < det2 b₀ (s.steps (α (i₀ + 1)).val)) (hv₁ : 0 < det2 b₁ (s.steps (α (i₀ + 1)).val))
    (huv : 0 < det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val))
    (hempty : W.words (β i₀) = [])
    (hL_ne : W.words (β (i₀ - 1)) ≠ []) (hR_ne : W.words (β (i₀ + 1)) ≠ []) :
    IsCapturedInRect (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (W.wordDisp s (β (i₀ - 1))) ∨
      IsCapturedInRect (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (W.wordDisp s (β (i₀ + 1))) := by
  have hn4 : 4 ≤ m + 1 := by omega
  let L : ℕ := (W.words (β (i₀ - 1))).length
  let R : ℕ := (W.words (β (i₀ + 1))).length
  have hL1 : 1 ≤ L := List.length_pos_of_ne_nil hL_ne
  have hR1 : 1 ≤ R := List.length_pos_of_ne_nil hR_ne
  -- Shift `W.assemblePerm α β` to slot `i₀ - 1`, then shift 1 step further past `(α (i₀ - 1)).val`!
  let α' : Fin k ≃ {x : Fin (m + 1) // x ∈ C} := (TaggedWords.shiftPerm k (i₀ - 1)).trans α
  let β' : Equiv.Perm (Fin k) := β * TaggedWords.shiftPerm k (i₀ - 1)
  have h2_eq : (2 : Fin k) = 1 + 1 := by
    apply Fin.ext
    change 2 % k = (1 % k + 1 % k) % k
    rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : 2 < k)]
  have hα'1 : α' 1 = α i₀ := by
    simp [α', TaggedWords.shiftPerm_apply]
  have hα'2 : α' 2 = α (i₀ + 1) := by
    simp only [α', Equiv.trans_apply, TaggedWords.shiftPerm_apply, h2_eq]
    congr 1; abel
  have hβ'0 : β' 0 = β (i₀ - 1) := by simp [β', TaggedWords.shiftPerm_apply]
  have hβ'1 : β' 1 = β i₀ := by
    simp [β', TaggedWords.shiftPerm_apply]
  have hβ'2 : β' 2 = β (i₀ + 1) := by
    simp only [β', Equiv.Perm.coe_mul, Function.comp_apply, TaggedWords.shiftPerm_apply, h2_eq]
    congr 1; abel
  -- Expand the first 3 blocks of `W.assembledList α' β'`.
  have hlist' : ∃ tailRest : List (Fin (m + 1)),
      W.assembledList α' β' =
        (α' 0).val :: (W.words (β (i₀ - 1)) ++
          (α i₀).val :: (α (i₀ + 1)).val :: (W.words (β (i₀ + 1)) ++ tailRest)) := by
    unfold TaggedWords.assembledList
    rcases k with _ | k₁
    · omega
    · rcases k₁ with _ | k₂
      · omega
      · rcases k₂ with _ | k₃
        · omega
        · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
            List.flatten_cons, List.flatten_cons, List.flatten_cons]
          simp only [TaggedWords.blockList, List.cons_append]
          have h1_eq : (0 : Fin (k₃ + 2)).succ = (1 : Fin (k₃ + 3)) := rfl
          have h2_eq : (0 : Fin (k₃ + 1)).succ.succ = (2 : Fin (k₃ + 3)) := rfl
          rw [h1_eq, h2_eq, hα'1, hα'2, hβ'0, hβ'1, hβ'2, hempty, List.nil_append]
          exact ⟨_, rfl⟩
  rcases hlist' with ⟨tailRest, hlist_eq⟩
  -- Length bound `L + 2 + R ≤ m` (since `(α' 0).val` is outside the `L + 2 + R` slice!).
  have hlen_tot : (W.assembledList α' β').length = m + 1 := W.length_assembledList α' β'
  have hlen_eq : 1 + (L + (1 + (1 + (R + tailRest.length)))) = m + 1 := by
    have := congrArg List.length hlist_eq
    simp only [List.length_cons, List.length_append, hlen_tot] at this
    dsimp only [L, R]; omega
  have hLR : L + 2 + R ≤ m + 1 := by omega
  -- Define `π := W.assemblePerm α' β' * cyclicShift (m + 1)` so index `0` starts at `W.words
  -- (β (i₀ - 1))`!
  let π : Equiv.Perm (Fin (m + 1)) := W.assemblePerm α' β' * cyclicShift (m + 1)
  have hsimp_π : s.IsSimpleWalk π := by
    obtain ⟨q, hq⟩ := ProtectedCorner.assemblePerm_shift W α β (i₀ - 1)
    have hsimp' : s.IsSimpleWalk (W.assemblePerm α' β') := by
      rw [show W.assemblePerm α' β' = W.assemblePerm α β * cyclicShift (m + 1) ^ q from hq]
      exact (s.isSimpleWalk_comp_dihedral (W.assemblePerm α β)
        (Subgroup.pow_mem (dihedralSubgroup (m + 1))
          (cyclicShift_mem_dihedralSubgroup (m + 1)) q)).mpr hsimp
    exact (s.isSimpleWalk_comp_cyclicShift (W.assemblePerm α' β')).mpr hsimp'
  -- Step extraction lemma for `π ⟨j, _⟩` when `j < L + 2 + R`.
  have hπ_get : ∀ j : ℕ, (hj : j < m) →
      π ⟨j, by omega⟩ =
        (W.words (β (i₀ - 1)) ++ (α i₀).val :: (α (i₀ + 1)).val ::
          (W.words (β (i₀ + 1)) ++ tailRest))[j]'(by
            have := congrArg List.length hlist_eq
            simp only [List.length_cons, hlen_tot] at this; omega) := by
    intro j hj
    dsimp only [π]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply]
    have hadd : (⟨j, by omega⟩ + 1 : Fin (m + 1)).val = j + 1 := by
      change (j + 1 % (m + 1)) % (m + 1) = j + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega)]
    rw [TaggedWords.assemblePerm_apply]
    simp only [hadd, hlist_eq, List.getElem_cons_succ]
  have hπL : π ⟨L, by omega⟩ = (α i₀).val := by
    rw [hπ_get L (by omega), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  have hπL1 : π ⟨L + 1, by omega⟩ = (α (i₀ + 1)).val := by
    rw [hπ_get (L + 1) (by omega), List.getElem_append_right (by omega : L ≤ L + 1)]
    have hsub : L + 1 - (W.words (β (i₀ - 1))).length = 1 := by dsimp only [L]; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  have hπ_left : ∀ j : Fin L, π ⟨j.val, by omega⟩ = (W.words (β (i₀ - 1)))[j.val]'j.isLt := by
    intro j
    rw [hπ_get j.val (by omega), List.getElem_append_left j.isLt]
  have hπ_right : ∀ j : Fin R, π ⟨L + 2 + j.val, by omega⟩ =
      (W.words (β (i₀ + 1)))[j.val]'j.isLt := by
    intro j
    rw [hπ_get (L + 2 + j.val) (by omega),
      List.getElem_append_right (by omega : L ≤ L + 2 + j.val)]
    have hsub : L + 2 + j.val - (W.words (β (i₀ - 1))).length = j.val + 2 := by
      dsimp only [L]; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_append_left j.isLt]
  -- Every tail step `x ∉ C` has `affineCoord u v (-s.steps x)` in `[0, ∞)²`.
  have hcone_aff : ∀ x : Fin (m + 1), x ∉ C →
      0 ≤ (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) (-s.steps x)).1 ∧
      0 ≤ (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) (-s.steps x)).2 := by
    intro x hx
    obtain ⟨a, b, ha, hb, heq⟩ := cbc_inOpenCone_of_tail_cone hD (s.nonzero x)
      hu₀ hu₁ hv₀ hv₁ huv (htail_cone x hx).1 (htail_cone x hx).2
    have h1 : (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (-s.steps x)).1 = a := by
      rw [heq]; unfold affineCoord
      have : det2 (a • s.steps (α i₀).val + b • s.steps (α (i₀ + 1)).val)
          (s.steps (α (i₀ + 1)).val) =
          a * det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) := by
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, mul_div_cancel_right₀ _ huv.ne']
    have h2 : (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (-s.steps x)).2 = b := by
      rw [heq]; unfold affineCoord
      have : det2 (s.steps (α i₀).val)
          (a • s.steps (α i₀).val + b • s.steps (α (i₀ + 1)).val) =
          b * det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) := by
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, mul_div_cancel_right₀ _ huv.ne']
    rw [h1, h2]
    exact ⟨ha.le, hb.le⟩
  have hcap := exists_captured_neighbor_of_isSimpleWalk hn4 s π L L R le_rfl hL1 hR1 hLR
    (by rwa [hπL, hπL1])
    (fun j _ hj2 => by
      rw [hπL, hπL1, show π j = π ⟨j.val, by omega⟩ from rfl, hπ_left ⟨j.val, hj2⟩]
      exact hcone_aff _ (W.mem_words_not_mem_core (List.getElem_mem hj2)))
    (fun j hj1 hj2 => by
      rw [hπL, hπL1]
      have hltR : j.val - (L + 2) < R := by omega
      have hj_eq : j = ⟨L + 2 + (j.val - (L + 2)), by omega⟩ :=
        Fin.ext (show j.val = L + 2 + (j.val - (L + 2)) by omega)
      rw [hj_eq, hπ_right ⟨j.val - (L + 2), hltR⟩]
      exact hcone_aff _ (W.mem_words_not_mem_core (List.getElem_mem hltR)))
    hsimp_π
  have hsum_list : ∀ (M : List (Fin (m + 1))),
      TaggedWords.listDisp s M = ∑ j : Fin M.length, s.steps (M[j.val]'j.isLt) := by
    intro M
    induction M with
    | nil => simp [TaggedWords.listDisp]
    | cons x xs ihM =>
      rw [TaggedWords.listDisp_cons, ihM]
      symm
      exact Fin.sum_univ_succ (fun j : Fin (xs.length + 1) =>
        s.steps ((x :: xs)[j.val]'j.isLt))
  have hWL_sum : ∑ j : Fin (m + 1) with L - L ≤ j.val ∧ j.val < L, s.steps (π j) =
      W.wordDisp s (β (i₀ - 1)) := by
    unfold TaggedWords.wordDisp
    rw [hsum_list]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, j.isLt⟩,
        Fin.ext rfl⟩)
      (fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2.2
        simpa using congrArg s.steps (hπ_left ⟨j.val, hlt⟩))
  have hWR_sum : ∑ j : Fin (m + 1) with L + 2 ≤ j.val ∧ j.val < L + 2 + R, s.steps (π j) =
      W.wordDisp s (β (i₀ + 1)) := by
    unfold TaggedWords.wordDisp
    rw [hsum_list]
    refine Finset.sum_bij (fun j hj => ⟨j.val - (L + 2), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.val - (L + 2) = j₂.val - (L + 2) := congrArg Fin.val h
        omega))
      (fun j _ => ⟨⟨L + 2 + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; have := j.isLt; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have h1 := (Finset.mem_filter.mp hj).2
        have hltR : j.val - (L + 2) < R := by omega
        have hjeq : j = ⟨L + 2 + (j.val - (L + 2)), by omega⟩ :=
          Fin.ext (show j.val = L + 2 + (j.val - (L + 2)) by omega)
        conv_lhs => rw [hjeq]
        exact congrArg s.steps (hπ_right ⟨j.val - (L + 2), hltR⟩))
  rwa [hπL, hπL1, hWL_sum, hWR_sum] at hcap

open Classical in
/-- Covering lemma for `card_unflaggedProtected_assemblePerm_le_cube`: every `(α, β)` yielding a
simple
walk with an unflagged protected exposed counterclockwise corner falls into either the
adjacent-empty union `E_empty` or the unflagged captured-nonempty union `E_nonempty`. -/
private lemma cbc_unflaggedProtected_subset_union {m k h : ℕ} [NeZero m] [NeZero k] (hk4 : 4 ≤ k)
    (hkm : k < m + 1) {C : Finset (Fin (m + 1))} (s : StepList (m + 1)) (b₀ b₁ : Plane)
    (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (W : TaggedWords C k) :
    let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
    let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
    let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
    let PinExp : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Fin k → Fin k →
        TaggedWords.CaptureSide →
        Finset ((Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k)) :=
      fun u v t₀ t₁ side =>
        Finset.univ.filter fun αβ =>
          TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
          ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
    let Target := Finset.univ.filter
      fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
      s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
      s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
      ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
        s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))
    let E_empty :=
      (Cminus ×ˢ Cplus).biUnion fun uv =>
        W.emptyTags.biUnion fun t₀ =>
          (W.emptyTags.erase t₀).biUnion fun t₁ =>
            PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
    let UnflagPairs := (Cminus ×ˢ Cplus).filter fun uv => uv.1.val ∉ F ∧ uv.2.val ∉ F
    let CapTags : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Finset (Fin k) :=
      fun u v => Finset.univ.filter fun t₁ =>
        W.words t₁ ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)
    let E_nonempty :=
      UnflagPairs.biUnion fun uv =>
        W.emptyTags.biUnion fun t₀ =>
          (CapTags uv.1 uv.2).biUnion fun t₁ =>
            PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
    Target ⊆ E_empty ∪ E_nonempty := by
  intro Cminus Cplus F PinExp Target E_empty UnflagPairs CapTags E_nonempty
  rintro ⟨α, β⟩ hαβ
  rcases (Finset.mem_filter.mp hαβ).2 with ⟨hsimp, hprot, hunflag⟩
  let π := W.assemblePerm α β
  rcases hprot with ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
  let u₀ : Fin (m + 1) := π ((finRotate (m + 1))⁻¹ pos)
  let v₀ : Fin (m + 1) := π pos
  have huC : u₀ ∈ C := by
    by_contra hnot
    have h2 := (htail_cone u₀ hnot).2
    have : det2 (-s.steps u₀) b₁ = det2 b₁ (s.steps u₀) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  have hvC : v₀ ∈ C := by
    by_contra hnot
    have h1 := (htail_cone v₀ hnot).1
    have : det2 b₀ (-s.steps v₀) = -det2 b₀ (s.steps v₀) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  let u : {x : Fin (m + 1) // x ∈ C} := ⟨u₀, huC⟩
  let v : {x : Fin (m + 1) // x ∈ C} := ⟨v₀, hvC⟩
  have hu_mem : u ∈ Cminus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀, hu₁⟩
  have hv_mem : v ∈ Cplus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀, hv₁⟩
  -- Find slot `i₀ = α.symm u`, show `W.words (β i₀) = []` and `α (i₀ + 1) = v`.
  let i₀ : Fin k := α.symm u
  have hα_i₀ : α i₀ = u := Equiv.apply_symm_apply α u
  -- Shift to slot `i₀`: `u₀` is at index `0` of `π' = W.assemblePerm α' β'`.
  let α' : Fin k ≃ {x : Fin (m + 1) // x ∈ C} := (TaggedWords.shiftPerm k i₀).trans α
  let β' : Equiv.Perm (Fin k) := β * TaggedWords.shiftPerm k i₀
  obtain ⟨q, hq⟩ := ProtectedCorner.assemblePerm_shift W α β i₀
  let π' : Equiv.Perm (Fin (m + 1)) := W.assemblePerm α' β'
  have hπ'_eq : π' = π * cyclicShift (m + 1) ^ q := hq
  have hlist' : W.assembledList α' β' =
      u₀ :: (W.words (β i₀) ++ (α (i₀ + 1)).val ::
        (W.words (β (i₀ + 1)) ++ (List.ofFn fun j : Fin (k - 2) =>
          W.blockList α' β' ⟨j.val + 2, by omega⟩).flatten)) := by
    unfold TaggedWords.assembledList
    rcases k with _ | k₁
    · omega
    · rcases k₁ with _ | k₂
      · omega
      · rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
        simp only [TaggedWords.blockList, List.cons_append]
        have hα0 : (α' 0).val = u₀ := by simp [α', TaggedWords.shiftPerm_apply, hα_i₀, u]
        have hα1 : (α' 1).val = (α (i₀ + 1)).val := by
          simp [α', TaggedWords.shiftPerm_apply, add_comm]
        have hβ0 : β' 0 = β i₀ := by simp [β', TaggedWords.shiftPerm_apply]
        have hβ1 : β' 1 = β (i₀ + 1) := by simp [β', TaggedWords.shiftPerm_apply, add_comm]
        have hsucc0 : Fin.succ (0 : Fin (k₂ + 1)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1 + 1)])
        rw [hsucc0, hα0, hα1, hβ0, hβ1]
        congr 4
  have hπ'0 : π' 0 = u₀ := by
    rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
    simp only [Fin.val_zero, hlist', List.getElem_cons_zero]
  -- In `π' = π * cyclicShift^q`, the step at `1` is the step immediately after `u₀` in `π`,
  -- which is `π pos = v₀`!
  have hπ'1 : π' ⟨1, by omega⟩ = v₀ := by
    have h0_eq : (cyclicShift (m + 1) ^ q) 0 = (finRotate (m + 1))⁻¹ pos := by
      apply π.injective
      change (π * cyclicShift (m + 1) ^ q) 0 = u₀
      rw [← hπ'_eq, hπ'0]
    have h1_eq : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = pos := by
      have hstep : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ =
          cyclicShift (m + 1) ((cyclicShift (m + 1) ^ q) 0) := by
        have : (⟨1, by omega⟩ : Fin (m + 1)) = cyclicShift (m + 1) 0 := by
          rw [cyclicShift_apply]; apply Fin.ext
          change 1 = (0 + 1 % (m + 1)) % (m + 1)
          rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
        rw [this, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          ← pow_succ, ← pow_succ']
      rw [hstep, h0_eq]
      have hcyc_rot : ∀ x : Fin (m + 1), cyclicShift (m + 1) x = finRotate (m + 1) x := fun x => by
        rw [cyclicShift_apply]
        by_cases hlast : x = Fin.last m
        · rw [hlast, finRotate_last]
          apply Fin.ext
          rw [Fin.val_add, Fin.val_last, Fin.val_zero]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.mod_self]
        · apply Fin.ext
          have hlt : x.val < m := by
            have := x.isLt
            have hne : x.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
            omega
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast), Fin.val_add]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.mod_eq_of_lt (by omega)]
      rw [hcyc_rot]; exact Equiv.apply_symm_apply _ _
    rw [hπ'_eq, Equiv.Perm.coe_mul, Function.comp_apply, h1_eq]
  have hβi₀_empty : W.words (β i₀) = [] := by
    cases hw : W.words (β i₀) with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx1 : π' ⟨1, by omega⟩ = x := by
        rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
        simp [hlist', hw]
      have hxv : x = v₀ := hx1.symm.trans hπ'1
      have hx_notC : x ∉ C := W.mem_words_not_mem_core (by rw [hw]; exact List.mem_cons_self ..)
      exact hx_notC (hxv ▸ hvC)
  have hα_i₀1 : α (i₀ + 1) = v := by
    apply Subtype.ext
    have h1 : π' ⟨1, by omega⟩ = (α (i₀ + 1)).val := by
      rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
      simp [hlist', hβi₀_empty]
    exact h1.symm.trans hπ'1
  -- Exposure `IsExposedAfter s π u₀ b₀ b₁` follows directly from `hmin` and Cramer's rule on `d`.
  have hexp : ProtectedCorner.IsExposedAfter s π u₀ b₀ b₁ := by
    let α₀ : ℝ := det2 d b₁ / det2 b₀ b₁
    let α₁ : ℝ := det2 b₀ d / det2 b₀ b₁
    have hα₀ : 0 < α₀ := div_pos hd1 hD
    have hα₁ : 0 < α₁ := div_pos hd0 hD
    have hd_eq : α₀ • b₀ + α₁ • b₁ = d := by
      ext <;> dsimp only [α₀, α₁] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> field_simp [hD.ne'] <;> simp only [det2] <;> ring
    refine ⟨α₀, α₁, hα₀.le, hα₁.le, by linarith, fun j => ?_⟩
    rw [hd_eq]
    -- `s.waypoint π ((π.symm u₀).val + 1) = s.waypoint π pos.val`.
    have hwp_u : s.waypoint π ((π.symm u₀).val + 1) = s.waypoint π pos.val := by
      have hsym : π.symm u₀ = (finRotate (m + 1))⁻¹ pos :=
        (Equiv.symm_apply_eq π).mpr rfl
      rw [hsym]
      generalize hprev : (finRotate (m + 1))⁻¹ pos = prev
      have hrot : finRotate (m + 1) prev = pos := by
        rw [← hprev]; exact Equiv.apply_symm_apply _ _
      by_cases hlast : prev = Fin.last m
      · rw [hlast, Fin.val_last, s.waypoint_self, ← hrot, hlast, finRotate_last, Fin.val_zero,
          s.waypoint_zero]
      · have hval : (finRotate (m + 1) prev).val = prev.val + 1 := by
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast)]
        rw [← hval, hrot]
    rw [hwp_u]
    by_cases hj : j.val = m + 1
    · rw [hj, s.waypoint_self, ← s.waypoint_zero π]
      by_cases hp0 : (0 : Fin (m + 1)) = pos
      · rw [show (0 : ℕ) = pos.val from congrArg Fin.val hp0]
      · exact (hmin 0 hp0).le
    · let jf : Fin (m + 1) := ⟨j.val, by omega⟩
      by_cases hjp : jf = pos
      · rw [show j.val = pos.val from congrArg Fin.val hjp]
      · exact (hmin jf hjp).le
  -- Distinctness of neighboring tags `β (i₀ - 1) ≠ β i₀` and `β (i₀ + 1) ≠ β i₀`.
  have hi_sub_ne : i₀ - 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin k) = 0 := by
      have := congrArg (fun x => i₀ - x) h; simpa using this
    have := congrArg Fin.val h1
    change 1 % k = 0 at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hi_add_ne : i₀ + 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin k) = 0 := by
      have := congrArg (fun x => x - i₀) h; simpa using this
    have := congrArg Fin.val h1
    change 1 % k = 0 at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have htL_ne : β (i₀ - 1) ≠ β i₀ := fun h => hi_sub_ne (β.injective h)
  have htR_ne : β (i₀ + 1) ≠ β i₀ := fun h => hi_add_ne (β.injective h)
  have ht₀_mem : β i₀ ∈ W.emptyTags := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβi₀_empty⟩
  -- Branch on whether either outer neighboring gap is empty!
  by_cases hL_empty : W.words (β (i₀ - 1)) = []
  · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩,
      Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
        Finset.mem_biUnion.mpr ⟨β (i₀ - 1),
          Finset.mem_erase.mpr ⟨htL_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_empty⟩⟩,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
  · by_cases hR_empty : W.words (β (i₀ + 1)) = []
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩,
        Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
          Finset.mem_biUnion.mpr ⟨β (i₀ + 1),
            Finset.mem_erase.mpr ⟨htR_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_empty⟩⟩,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
    · -- Both outer gaps are nonempty!
      -- First show `u.val ∉ F` and `v.val ∉ F` using `hunflag`!
      -- Predecessor of `u₀` in `π` is the last element of `W.words (β (i₀ - 1))` (a tail step!),
      -- and successor of `v₀` in `π` is the first element of `W.words (β (i₀ + 1))` (a tail step!).
      have hpred_notC : π (((finRotate (m + 1))⁻¹ pos) - 1) ∉ C := by
        -- Shift `π'` backward by 1: the last element of `W.assembledList α' β'` is the last
        -- element of `W.words (β (i₀ - 1))`!
        have hlast_mem : π' (Fin.last m) ∈ W.words (β (i₀ - 1)) := by
          -- `W.blockList α' β' (Fin.last (k - 1))` ends with `W.words (β (i₀ - 1))`!
          let lastK : Fin k := ⟨k - 1, by omega⟩
          have hlast_blk : β' lastK = β (i₀ - 1) := by
            simp only [β', Equiv.Perm.coe_mul, Function.comp_apply, TaggedWords.shiftPerm_apply]
            congr 1
            have hlast_neg : lastK = -1 := by
              apply Fin.ext
              rw [Fin.val_neg']
              have h1k : (1 : Fin k).val = 1 := by
                change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [h1k, Nat.mod_eq_of_lt (by omega)]
            rw [hlast_neg]; abel
          have hne_last : W.words (β' lastK) ≠ [] := by rw [hlast_blk]; exact hL_empty
          have hgetLast : (W.assembledList α' β').getLast (by
              intro hnil
              have := W.length_assembledList α' β'
              rw [hnil, List.length_nil] at this; omega) =
              (W.words (β' lastK)).getLast hne_last := by
            unfold TaggedWords.assembledList
            have hlast_ofFn :
                (List.ofFn (W.blockList α' β')) =
                  (List.ofFn (W.blockList α' β')).dropLast ++
                    [W.blockList α' β' lastK] := by
              have hne : List.ofFn (W.blockList α' β') ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              conv_lhs => rw [← List.dropLast_append_getLast hne]
              congr 2
              rw [List.getLast_eq_getElem]
              simp [List.getElem_ofFn, lastK]
            have hflat_eq : (List.ofFn (W.blockList α' β')).flatten =
                (List.ofFn (W.blockList α' β')).dropLast.flatten ++ W.blockList α' β' lastK := by
              conv_lhs => rw [hlast_ofFn]
              simp only [List.flatten_append, List.flatten_singleton]
            have hne_blk : W.blockList α' β' lastK ≠ [] := by simp [TaggedWords.blockList]
            have hgl : ((List.ofFn (W.blockList α' β')).dropLast.flatten ++
                W.blockList α' β' lastK).getLast (by simp [hne_blk]) =
                (W.words (β' lastK)).getLast hne_last := by
              rw [List.getLast_append_of_ne_nil _ hne_blk]
              exact List.getLast_cons hne_last
            exact (List.getLast_congr _ _ hflat_eq).trans hgl
          have hpi_last : π' (Fin.last m) = (W.assembledList α' β').getLast (by
              intro hnil; have := W.length_assembledList α' β'
              rw [hnil, List.length_nil] at this; omega) := by
            rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply,
              List.getLast_eq_getElem]
            congr 1
            rw [W.length_assembledList, Fin.val_last]; omega
          rw [hpi_last, hgetLast, ← hlast_blk]
          exact List.getLast_mem hne_last
        have hidx : (cyclicShift (m + 1) ^ q) (Fin.last m) = ((finRotate (m + 1))⁻¹ pos) - 1 := by
          have h0_eq : (cyclicShift (m + 1) ^ q) 0 = (finRotate (m + 1))⁻¹ pos := by
            apply π.injective
            change (π * cyclicShift (m + 1) ^ q) 0 = u₀
            rw [← hπ'_eq, hπ'0]
          have hlast_eq : (Fin.last m : Fin (m + 1)) = 0 - 1 := by
            apply Fin.ext
            rw [Fin.val_last, zero_sub, Fin.val_neg']
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
          have hpow_add : ∀ (q' : ℕ) (x : Fin (m + 1)),
              (cyclicShift (m + 1) ^ q') x = x + Fin.ofNat (m + 1) q' := by
            intro q'
            induction q' with
            | zero => intro x; simp
            | succ r ih =>
              intro x
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
              have h1 : Fin.ofNat (m + 1) (r + 1) = Fin.ofNat (m + 1) r + 1 := by
                apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
              rw [h1]; abel
          rw [hpow_add q] at h0_eq ⊢
          rw [hlast_eq, ← h0_eq]
          abel
        have hmem_w : π (((finRotate (m + 1))⁻¹ pos) - 1) ∈ W.words (β (i₀ - 1)) := by
          rw [← hidx]
          change (π * cyclicShift (m + 1) ^ q) (Fin.last m) ∈ W.words (β (i₀ - 1))
          rwa [← hπ'_eq]
        exact W.mem_words_not_mem_core hmem_w
      have hsucc_notC : π (pos + 1) ∉ C := by
        -- In `π'`, index `0` is `u₀`, index `1` is `v₀`, and index `2` is the head of
        -- `W.words (β (i₀ + 1))`.
        cases hwR : W.words (β (i₀ + 1)) with
        | nil => exact absurd hwR hR_empty
        | cons y ys =>
          have h2_val : π' ⟨2, by omega⟩ = y := by
            rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
            simp [hlist', hβi₀_empty, hwR]
          have hidx2 : (cyclicShift (m + 1) ^ q) ⟨2, by omega⟩ = pos + 1 := by
            have h1_eq : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = pos := by
              apply π.injective
              change (π * cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = v₀
              rw [← hπ'_eq, hπ'1]
            have hpow_add : ∀ (q' : ℕ) (x : Fin (m + 1)),
                (cyclicShift (m + 1) ^ q') x = x + Fin.ofNat (m + 1) q' := by
              intro q'
              induction q' with
              | zero => intro x; simp
              | succ r ih =>
                intro x
                rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
                have h1 : Fin.ofNat (m + 1) (r + 1) = Fin.ofNat (m + 1) r + 1 := by
                  apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
                rw [h1]; abel
            rw [hpow_add q] at h1_eq ⊢
            have h21 : (⟨2, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ + 1 := by
              apply Fin.ext
              change 2 = (1 + 1 % (m + 1)) % (m + 1)
              rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1),
                Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
            have hsub2 := congrArg (fun x => x + 1) h1_eq
            rw [h21]
            abel_nf at hsub2 ⊢
            exact hsub2
          have hy_eq : π (pos + 1) = y := by
            rw [← hidx2]
            change (π * cyclicShift (m + 1) ^ q) ⟨2, by omega⟩ = y
            rwa [← hπ'_eq]
          rw [hy_eq]
          exact W.mem_words_not_mem_core (by rw [hwR]; exact List.mem_cons_self ..)
      have hprev_add1 : ((finRotate (m + 1))⁻¹ pos) + 1 = pos := by
        have hcyc : ∀ x : Fin (m + 1), x + 1 = finRotate (m + 1) x := fun x => by
          by_cases hlast : x = Fin.last m
          · rw [hlast, finRotate_last]; apply Fin.ext
            rw [Fin.val_add, Fin.val_last, Fin.val_zero]
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.mod_self]
          · apply Fin.ext
            have hlt : x.val < m := by
              have := x.isLt
              have hne : x.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
              omega
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast), Fin.val_add]
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.mod_eq_of_lt (by omega)]
        rw [hcyc]; exact Equiv.apply_symm_apply _ _
      have hu_notF : u.val ∉ F := fun huF => hunflag ⟨u.val, huF, Or.inl ⟨hsimp,
        (finRotate (m + 1))⁻¹ pos, rfl, by
          rw [hprev_add1]
          exact cbc_inOpenCone_of_tail_cone hD (s.nonzero _) hu₀ hu₁ hv₀ hv₁ huv
            (htail_cone _ hpred_notC).1 (htail_cone _ hpred_notC).2⟩⟩
      have hv_notF : v.val ∉ F := fun hvF => hunflag ⟨v.val, hvF, Or.inr ⟨hsimp,
        pos, rfl, by
          have hsub1 : pos - 1 = (finRotate (m + 1))⁻¹ pos := by
            conv_lhs => rw [← hprev_add1]
            exact add_sub_cancel_right _ _
          rw [hsub1]
          exact cbc_inOpenCone_of_tail_cone hD (s.nonzero _) hu₀ hu₁ hv₀ hv₁ huv
            (htail_cone _ hsucc_notC).1 (htail_cone _ hsucc_notC).2⟩⟩
      -- Apply 1D-IVT corner-rectangle capture!
      have hcap_lr := cbc_exists_captured_neighbor_at_corner hk4 hkm W s b₀ b₁ hD htail_cone
        α β hsimp i₀ (by rwa [hα_i₀]) (by rwa [hα_i₀]) (by rwa [hα_i₀1]) (by rwa [hα_i₀1])
        (by rwa [hα_i₀, hα_i₀1]) hβi₀_empty hL_empty hR_empty
      rw [hα_i₀, hα_i₀1] at hcap_lr
      rcases hcap_lr with hcapL | hcapR
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, hu_notF, hv_notF⟩,
          Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
            Finset.mem_biUnion.mpr ⟨β (i₀ - 1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_empty, hcapL⟩,
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, hu_notF, hv_notF⟩,
          Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
            Finset.mem_biUnion.mpr ⟨β (i₀ + 1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_empty, hcapR⟩,
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)

set_option maxHeartbeats 800000 in
-- Combining adjacent-empty and captured-nonempty Finset union bounds in one theorem.
open Classical in
/-- **Retained-multiset conditional protected-corner bound**: for any `c₀ > 0` there exists
`C_ret > 0` such that for any `m ≥ 3`, `4 ≤ k < m + 1`, `K + 2 = k`, `1 ≤ h`, step list
`s : StepList (m + 1)`, core set `C` (`|C| = k`), boundary rays `b₀, b₁` (`det2 b₀ b₁ > 0`)
with `-z ∈ cone(b₀, b₁)` for all `z ∉ C`, classes `Cminus, Cplus` of size at least `c₀ K + 1`,
and any fixed `W : TaggedWords C k`, the fraction of `(α, β)` yielding a simple walk with an
unflagged protected exposed counterclockwise corner is at most
`C_ret * ((e / k)^2 * (1 + log k)^4 + (e / k) * D * (1 + log k)^3 / h)`,
where `e = W.emptyTags.card` and `D = taggedMeanCaptures s W`. -/
theorem card_unflaggedProtected_assemblePerm_le_cube {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_ret : ℝ, 0 < C_ret ∧ ∀ {m k K h : ℕ} [NeZero m] [NeZero k], K + 2 = k → 4 ≤ k →
      k < m + 1 → 1 ≤ h → ∀ {C : Finset (Fin (m + 1))}, C.card = k →
      ∀ (s : StepList (m + 1)) (b₀ b₁ : Plane), 0 < det2 b₀ b₁ →
      (∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁) →
      ∀ (W : TaggedWords C k),
      let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
      let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
      let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
      c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
      c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
        s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
        s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
        ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
          s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4 +
        ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
          (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by
  obtain ⟨C_pc, hC_pc_pos, hpc⟩ := ProtectedCorner.pinnedExposedProb_le_cube hc₀
  refine ⟨64 * C_pc, by positivity, ?_⟩
  intro m k K h _ _ hK hk4 hkm hh1 C hC s b₀ b₁ hD htail_cone W Cminus Cplus F hCm_ge hCp_ge
  have hKpos : 1 ≤ K := by omega
  have hCm_prop : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0 :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hCp_prop : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val) :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hdisj_pm : Disjoint Cplus Cminus := by
    rw [Finset.disjoint_left]
    intro x hxp hxm
    linarith [(hCp_prop x hxp).1, (hCm_prop x hxm).1]
  -- Define the pinned-exposed event set `PinExp u v t₀ t₁ side`.
  let PinExp : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Fin k → Fin k →
      TaggedWords.CaptureSide →
      Finset ((Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k)) :=
    fun u v t₀ t₁ side =>
      Finset.univ.filter fun αβ =>
        TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
        ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
  -- Upper bound on `(PinExp u v t₀ t₁ side).card / (k!)^2` for captured `t₁`.
  have hPinExp_le : ∀ (u v : {x : Fin (m + 1) // x ∈ C}) (hu : u ∈ Cminus) (hv : v ∈ Cplus)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (hcap : IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)),
      ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
            (1 / (cbc_pairRank s b₀ Cminus Cplus u v : ℝ) +
             1 / (cbc_pairRank s b₁ Cminus Cplus u v : ℝ))) := by
    intro u v hu hv t₀ t₁ ht ht₀ side hcap
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_pm (h ▸ hv) hu
    have hcard_eC : Fintype.card {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} = K := by
      have h1 : Fintype.card {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} =
          ((Finset.univ.erase u).erase v : Finset {y : Fin (m + 1) // y ∈ C}).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp [and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hC]
      omega
    have hcard_eT : Fintype.card {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} = K := by
      have h1 : Fintype.card {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} =
          ((Finset.univ.erase t₀).erase t₁ : Finset (Fin k)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext t; simp [and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let eC : Fin K ≃ {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_eC])
    let eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_eT])
    rcases hcap with ⟨lam, mu, hlam0, hlam1, hmu0, hmu1, hcap_eq⟩
    have ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val) := by
      have : det2 b₀ (s.steps v.val - s.steps u.val) =
          det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [(hCm_prop u hu).1, (hCp_prop v hv).1]
    have ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val) := by
      have : det2 b₁ (s.steps v.val - s.steps u.val) =
          det2 b₁ (s.steps v.val) - det2 b₁ (s.steps u.val) := by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [(hCm_prop u hu).2, (hCp_prop v hv).2]
    have hprob := hpc hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
      (hCm_prop u hu).1.le (hCm_prop u hu).2.le (hCp_prop v hv).1.le (hCp_prop v hv).2.le
      ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap_eq
      Cplus Cminus hdisj_pm hu hv
      (fun x hx => ⟨(hCp_prop x hx).1.le, (hCp_prop x hx).2.le⟩)
      (fun x hx => ⟨(hCm_prop x hx).1.le, (hCm_prop x hx).2.le⟩)
      (cbc_pairTopSet s b₀ Cminus Cplus u v) (cbc_pairTopSet s b₁ Cminus Cplus u v)
      (cbc_pairRank_pos s b₀ Cminus Cplus u v) (cbc_pairRank_pos s b₁ Cminus Cplus u v)
      (cbc_pairTopSet_sep_fst s b₀ b₁ hCm_prop hCp_prop hu hv hCm_ge hCp_ge)
      (cbc_pairTopSet_sep_snd s b₀ b₁ hCm_prop hCp_prop hu hv hCm_ge hCp_ge)
    have hcard_eq := card_isPinned_and_isExposedAfter_eq hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
    have hfac_ratio :
        (k : ℝ) * ((K.factorial : ℝ) ^ 2) / ((k.factorial : ℝ) ^ 2) =
          1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) := by
      have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * (K.factorial : ℝ) := by
        have hnat : k.factorial = k * (k - 1) * K.factorial := by
          rw [← hK, Nat.factorial_succ, Nat.factorial_succ]
          have : K + 2 - 1 = K + 1 := by omega
          rw [this]; ring
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [← hcast]
        exact_mod_cast hnat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hKfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
      rw [hk_fac]
      field_simp [hk_pos.ne', hk1_pos.ne', hKfac_pos.ne']
    change ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ _
    have heq_div : ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) =
        (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ProtectedCorner.pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := by
      rw [hcard_eq, mul_div_right_comm, hfac_ratio]
    rw [heq_div]
    exact mul_le_mul_of_nonneg_left hprob (by positivity)
  -- Step 1: Cover the target event by `E_empty ∪ E_nonempty`.
  let Target := Finset.univ.filter
    fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
    s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
    s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
    ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
      s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))
  let E_empty :=
    (Cminus ×ˢ Cplus).biUnion fun uv =>
      W.emptyTags.biUnion fun t₀ =>
        (W.emptyTags.erase t₀).biUnion fun t₁ =>
          PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
  let UnflagPairs := (Cminus ×ˢ Cplus).filter fun uv => uv.1.val ∉ F ∧ uv.2.val ∉ F
  let CapTags : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Finset (Fin k) :=
    fun u v => Finset.univ.filter fun t₁ =>
      W.words t₁ ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)
  let E_nonempty :=
    UnflagPairs.biUnion fun uv =>
      W.emptyTags.biUnion fun t₀ =>
        (CapTags uv.1 uv.2).biUnion fun t₁ =>
          PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
  have hcover : Target ⊆ E_empty ∪ E_nonempty :=
    cbc_unflaggedProtected_subset_union hk4 hkm s b₀ b₁ hD htail_cone W
  -- Step 2: Bound `|E_empty| / (k!)^2`.
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
  have hE_empty_le : (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4) := by
    have hcard_E : (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) := by
      have hnat : E_empty.card ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ W.emptyTags.erase t₀,
            ((PinExp uv.1 uv.2 t₀ t₁ .left).card + (PinExp uv.1 uv.2 t₀ t₁ .right).card) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun uv _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₀ _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₁ _ => ?_)
        exact Finset.card_union_le _ _
      have hcast : (E_empty.card : ℝ) ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ W.emptyTags.erase t₀,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ)) := by exact_mod_cast hnat
      rw [div_le_iff₀ hfac_pos]
      calc (E_empty.card : ℝ) ≤ _ := hcast
        _ = (∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))) *
              ((k.factorial : ℝ) ^ 2) := by
          simp_rw [Finset.sum_mul, add_mul, div_mul_cancel₀ _ hfac_pos.ne']
    -- For empty `t₁`, `wordDisp s t₁ = 0` is trivially captured with `lam = 0, mu = 0`.
    have hcap_empty : ∀ (u v : {x : Fin (m + 1) // x ∈ C}) (t₁ : Fin k), W.words t₁ = [] →
        IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁) := fun u v t₁ ht₁ =>
      ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp [W.wordDisp_of_empty s ht₁]⟩
    have hsum_le :
        ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
        2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) := by
      have hterm : ∀ uv ∈ Cminus ×ˢ Cplus,
          ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
          2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
              ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
            (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) := by
        intro uv huv
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        let B := (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
            (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
             1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)))
        have h1 :
            ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
            ∑ t₀ ∈ W.emptyTags, ∑ _t₁ ∈ W.emptyTags.erase t₀, (B + B) := by
          refine Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun t₁ ht₁ => ?_
          have htne : t₀ ≠ t₁ := (Finset.mem_erase.mp ht₁).1.symm
          have ht₀_e : W.words t₀ = [] := (Finset.mem_filter.mp ht₀).2
          have ht₁_e : W.words t₁ = [] := (Finset.mem_filter.mp (Finset.mem_erase.mp ht₁).2).2
          exact add_le_add
            (hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .left (hcap_empty uv.1 uv.2 t₁ ht₁_e))
            (hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .right (hcap_empty uv.1 uv.2 t₁ ht₁_e))
        refine le_trans h1 (le_of_eq ?_)
        have hcard_e : ∑ t₀ ∈ W.emptyTags, ((W.emptyTags.erase t₀).card : ℝ) =
            (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) := by
          by_cases he0 : W.emptyTags.card = 0
          · rw [Finset.card_eq_zero.mp he0]; simp
          · have he1 : 1 ≤ W.emptyTags.card := Nat.pos_of_ne_zero he0
            have hcon : ∀ t₀ ∈ W.emptyTags,
                ((W.emptyTags.erase t₀).card : ℝ) = (W.emptyTags.card : ℝ) - 1 := fun t₀ ht₀ => by
              rw [Finset.card_erase_of_mem ht₀, Nat.cast_sub he1]; simp
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard_e]
        dsimp only [B]; ring
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hadj := cbc_adjacent_empty_sum_le (Cminus ×ˢ Cplus)
      (fun uv => cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2)
      (fun uv => cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2)
      k W.emptyTags.card (by omega) hC_pc_pos.le
      (fun uv huv => cbc_pairRank_pos s b₀ Cminus Cplus uv.1 uv.2)
      (fun uv huv => cbc_pairRank_le_card hC s b₀ Cminus Cplus
        (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2)
      (fun uv huv => cbc_pairRank_pos s b₁ Cminus Cplus uv.1 uv.2)
      (fun uv huv => cbc_pairRank_le_card hC s b₁ Cminus Cplus
        (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2)
      (fun r _ => card_cbc_pairRank_fiber_le hC s b₀ Cminus Cplus r)
      (fun r _ => card_cbc_pairRank_fiber_le hC s b₁ Cminus Cplus r)
    -- `cbc_adjacent_empty_sum_le` gives `≤ 16 * C_pc * (e / k)^2 * (1 + log k)^4`
    -- (up to factor 2 for `side`).
    have hsum_adj :
        2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) ≤
        64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4) := by
      have he_le : ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) ≤
          16 * C_pc * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4 := by
        rw [← Finset.mul_sum] at hadj
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hratio : (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) / ((k : ℝ) - 1) ^ 2 ≤
            4 * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hk1_pos)]
          have he_nn : (0 : ℝ) ≤ (W.emptyTags.card : ℝ) := Nat.cast_nonneg _
          have h1 : (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) ≤
              (W.emptyTags.card : ℝ) ^ 2 := by nlinarith
          have h2 : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by nlinarith
          have h3 : 4 * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * ((k : ℝ) - 1) ^ 2 =
              (W.emptyTags.card : ℝ) ^ 2 * (4 * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := by
            field_simp [hk_pos.ne']
          rw [h3]
          have h4 : 1 ≤ 4 * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]; linarith
          nlinarith [sq_nonneg (W.emptyTags.card : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * C_pc by positivity))
          (show 0 ≤ (1 + Real.log (k : ℝ)) ^ 4 by positivity)
        have hrew : ∑ uv ∈ Cminus ×ˢ Cplus,
            C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) =
            C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
              ∑ uv ∈ Cminus ×ˢ Cplus,
                (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                 1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) := by
          rw [Finset.mul_sum]
        rw [hrew]
        linarith
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hterm_nn : 0 ≤ C_pc * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 *
          (1 + Real.log (k : ℝ)) ^ 4 := by positivity
      linarith
    exact le_trans hcard_E (le_trans hsum_le hsum_adj)
  -- Step 3: Bound `|E_nonempty| / (k!)^2`.
  have hE_nonempty_le : (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
        (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by
    have hcard_E : (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) := by
      have hnat : E_nonempty.card ≤ ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ CapTags uv.1 uv.2,
            ((PinExp uv.1 uv.2 t₀ t₁ .left).card + (PinExp uv.1 uv.2 t₀ t₁ .right).card) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun uv _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₀ _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₁ _ => ?_)
        exact Finset.card_union_le _ _
      have hcast : (E_nonempty.card : ℝ) ≤ ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ CapTags uv.1 uv.2,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ)) := by exact_mod_cast hnat
      rw [div_le_iff₀ hfac_pos]
      calc (E_nonempty.card : ℝ) ≤ _ := hcast
        _ = (∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))) *
              ((k.factorial : ℝ) ^ 2) := by
          simp_rw [Finset.sum_mul, add_mul, div_mul_cancel₀ _ hfac_pos.ne']
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have h1l4_nn : 0 ≤ (1 + Real.log (k : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
    -- For every unflagged `(u, v)`, `h < cbc_pairRank b₀` and `h < cbc_pairRank b₁`.
    have hrank_gt_h : ∀ uv ∈ UnflagPairs,
        (h : ℝ) ≤ (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) ∧
        (h : ℝ) ≤ (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) := by
      intro uv huv
      rcases Finset.mem_filter.mp huv with ⟨hmem, huF, hvF⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      have hu_gt : h < projRank s b₀ Cminus uv.1 ∧ h < projRank s b₁ Cminus uv.1 := by
        constructor <;> (by_contra hle; push Not at hle; apply huF)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨uv.1, Finset.mem_filter.mpr ⟨hu, Or.inl hle⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨uv.1, Finset.mem_filter.mpr ⟨hu, Or.inr hle⟩, rfl⟩)
      have hv_gt : h < projRank s b₀ Cplus uv.2 ∧ h < projRank s b₁ Cplus uv.2 := by
        constructor <;> (by_contra hle; push Not at hle; apply hvF)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨uv.2, Finset.mem_filter.mpr ⟨hv, Or.inl hle⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨uv.2, Finset.mem_filter.mpr ⟨hv, Or.inr hle⟩, rfl⟩)
      constructor
      · unfold cbc_pairRank cbc_pairTopSet
        split_ifs <;> rw [card_projTopSet]
        · exact_mod_cast hu_gt.1.le
        · exact_mod_cast hv_gt.1.le
      · unfold cbc_pairRank cbc_pairTopSet
        split_ifs <;> rw [card_projTopSet]
        · exact_mod_cast hu_gt.2.le
        · exact_mod_cast hv_gt.2.le
    -- Each unflagged `(u, v, t₀, t₁)` contributes at most
    -- `4 / (k (k - 1)^2) * C_pc (1 + log k)^3 / h`.
    have hterm_le :
        ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
        (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) *
          ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
            C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun uv huv => ?_
      rcases Finset.mem_filter.mp huv with ⟨hmem, _, _⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      have ⟨hr0, hr1⟩ := hrank_gt_h uv huv
      have hinv_le : 1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
          1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 2 / (h : ℝ) := by
        have h1 : 1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 1 / (h : ℝ) :=
          one_div_le_one_div_of_le hh_pos hr0
        have h2 : 1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 1 / (h : ℝ) :=
          one_div_le_one_div_of_le hh_pos hr1
        have h2h : (1 : ℝ) / (h : ℝ) + 1 / (h : ℝ) = 2 / (h : ℝ) := by ring
        linarith
      have hsingle : ∀ t₀ ∈ W.emptyTags, ∀ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
          (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) := by
        intro t₀ ht₀ t₁ ht₁
        have ht₀_e : W.words t₀ = [] := (Finset.mem_filter.mp ht₀).2
        rcases (Finset.mem_filter.mp ht₁).2 with ⟨ht₁_ne, hcap⟩
        have htne : t₀ ≠ t₁ := fun h => ht₁_ne (h ▸ ht₀_e)
        have hL := hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .left hcap
        have hR := hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .right hcap
        have hboth :
            2 * ((1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
                (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                 1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)))) ≤
            (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) := by
          have hfac_nn : 0 ≤ 2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              (C_pc * (1 + Real.log (k : ℝ)) ^ 3) := by positivity
          calc 2 * ((1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                (C_pc * (1 + Real.log (k : ℝ)) ^ 3 *
                  (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                   1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))))
              = (2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                  (C_pc * (1 + Real.log (k : ℝ)) ^ 3)) *
                  (1 / (cbc_pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                   1 / (cbc_pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) := by ring
            _ ≤ (2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                  (C_pc * (1 + Real.log (k : ℝ)) ^ 3)) * (2 / (h : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv_le hfac_nn
            _ = (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc *
                  (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) := by
                  ring
        linarith
      calc ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))
          ≤ ∑ _t₀ ∈ W.emptyTags, ∑ _t₁ ∈ CapTags uv.1 uv.2,
              ((4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) :=
            Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun t₁ ht₁ => hsingle t₀ ht₀ t₁ ht₁
        _ = ((CapTags uv.1 uv.2).card : ℝ) *
              ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    -- Bound `∑ uv ∈ UnflagPairs, (CapTags uv.1 uv.2).card ≤ k * (k - 1) * taggedMeanCaptures s W`.
    have hcap_sum_le :
        (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) ≤
          (k : ℝ) * ((k : ℝ) - 1) * taggedMeanCaptures s W := by
      unfold taggedMeanCaptures
      have hk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith
      rw [mul_div_cancel₀ _ hk1_pos.ne']
      calc ∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)
          ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ((CapTags uv.1 uv.2).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ∑ t : Fin k, ∑ uv ∈ Cminus ×ˢ Cplus,
              if W.words t ≠ [] ∧
                IsCapturedInRect (s.steps uv.1.val) (s.steps uv.2.val) (W.wordDisp s t)
              then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun uv _ => ?_
            unfold CapTags
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        _ ≤ ∑ t : Fin k, ∑ u : {x : Fin (m + 1) // x ∈ C}, ∑ v ∈ Finset.univ.erase u,
              if W.words t ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t)
              then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.sum_product]
            refine le_trans (Finset.sum_le_sum fun u hu =>
              Finset.sum_le_sum_of_subset_of_nonneg
                (show Cplus ⊆ Finset.univ.erase u from fun v hv => Finset.mem_erase.mpr
                  ⟨fun h => Finset.disjoint_left.mp hdisj_pm (h ▸ hv) hu, Finset.mem_univ _⟩)
                (fun _ _ _ => by split_ifs <;> norm_num)) ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun u =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    -- Combine!
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    have hcoeff_nn : 0 ≤ (W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
        C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by norm_num) (mul_nonneg hk_pos.le (sq_nonneg _))))
        hC_pc_pos.le) h1l4_nn) hh_pos.le
    refine le_trans hcard_E (le_trans hterm_le ?_)
    calc (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) *
            ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ))
        ≤ ((k : ℝ) * ((k : ℝ) - 1) * taggedMeanCaptures s W) *
            ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              C_pc * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hcap_sum_le hcoeff_nn
      _ = 4 * C_pc * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) * taggedMeanCaptures s W *
            (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hh_pos.ne']
      _ ≤ 64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
            (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by
          have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            linarith
          have hdiv_le : (W.emptyTags.card : ℝ) / ((k : ℝ) - 1) ≤
              2 * ((W.emptyTags.card : ℝ) / (k : ℝ)) := by
            rw [div_le_iff₀ hk1_pos]
            have : 2 * ((W.emptyTags.card : ℝ) / (k : ℝ)) * ((k : ℝ) - 1) =
                (W.emptyTags.card : ℝ) * (2 * ((k : ℝ) - 1) / (k : ℝ)) := by ring
            rw [this]
            have hge1 : 1 ≤ 2 * ((k : ℝ) - 1) / (k : ℝ) := by
              rw [le_div_iff₀ hk_pos]; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) W.emptyTags.card]
          have hD_nn : 0 ≤ taggedMeanCaptures s W := by
            unfold taggedMeanCaptures
            apply div_nonneg _ (by positivity)
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hrest_nn : 0 ≤ C_pc * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) := by
            positivity
          have hrew1 : 4 * C_pc * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) *
              taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) =
              4 * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) *
                (C_pc * taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by ring
          have hrew2 : 64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) =
              64 * ((W.emptyTags.card : ℝ) / (k : ℝ)) *
                (C_pc * taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) := by ring
          rw [hrew1, hrew2]
          have hek_nn : 0 ≤ (W.emptyTags.card : ℝ) / (k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hrest_nn
  -- Step 4: Combine `E_empty` and `E_nonempty`!
  have hTarget_le : (Target.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) +
      (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hfac_pos.le
    exact_mod_cast le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  change (Target.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ _
  linarith

/-! ### Section 6: Core–tail disintegration averaging (`L^4` and `L^3 / h`) -/

private lemma cbc_cyclicShift_eq_finRotate (n : ℕ) [NeZero n] (x : Fin n) :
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

private lemma cbc_addRight_eq_cyclicShift_pow (n : ℕ) [NeZero n] (q : Fin n) :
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

private lemma cbc_mul_addRight_iff_of_mul_cyclicShift {n : ℕ} [NeZero n]
    (P : Equiv.Perm (Fin n) → Prop)
    (h1 : ∀ π : Equiv.Perm (Fin n), P (π * cyclicShift n) ↔ P π)
    (π : Equiv.Perm (Fin n)) (q : Fin n) :
    P (π * Equiv.addRight q) ↔ P π := by
  rw [cbc_addRight_eq_cyclicShift_pow]
  induction q.val generalizing π with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, h1, ih]

private lemma cbc_waypoint_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    s.waypoint (π * cyclicShift n) j.val =
      s.waypoint π ((cyclicShift n j).val) - s.steps (π 0) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · have hrot : cyclicShift (m + 1) j = finRotate (m + 1) j := cbc_cyclicShift_eq_finRotate _ j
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
          rw [cbc_cyclicShift_eq_finRotate]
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

private lemma cbc_isProtectedExposedCorner_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (b₀ b₁ : Plane) (π : Equiv.Perm (Fin n)) :
    s.IsProtectedExposedCorner b₀ b₁ (π * cyclicShift n) ↔
      s.IsProtectedExposedCorner b₀ b₁ π := by
  have hcyc_eq : cyclicShift n = finRotate n := Equiv.ext (cbc_cyclicShift_eq_finRotate n)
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
      rw [cbc_waypoint_mul_cyclicShift, cbc_waypoint_mul_cyclicShift, hj'_eq] at hlt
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
      rw [cbc_waypoint_mul_cyclicShift, cbc_waypoint_mul_cyclicShift, hpos'_eq]
      have hsub : ∀ p q : Plane, det2 d (p - q) = det2 d p - det2 d q := fun p q ↦ by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsub, hsub]
      linarith

private lemma cbc_isFlaggedIncomingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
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

private lemma cbc_isFlaggedOutgoingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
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

private lemma cbc_card_weakComp_mul_factorials {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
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
private lemma cbc_prob_unflaggedProtected_le {C_ret : ℝ} (hC_ret : 0 < C_ret)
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
      C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4 +
        ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
          (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)))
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
        C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 4 +
          ((j₀ : ℝ) / (k : ℝ)) * (16 * (1 + Real.log ((m + 1 : ℕ) : ℝ))) *
            (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 3 / (h : ℝ)) := by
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
      (and_congr (cbc_isProtectedExposedCorner_mul_cyclicShift s b₀ b₁ π) (not_congr ?_))
    constructor <;> rintro ⟨u, huF, h1 | h2⟩
    · exact ⟨u, huF, Or.inl ((cbc_isFlaggedIncomingCorner_mul_cyclicShift s u π).mp h1)⟩
    · exact ⟨u, huF, Or.inr ((cbc_isFlaggedOutgoingCorner_mul_cyclicShift s u π).mp h2)⟩
    · exact ⟨u, huF, Or.inl ((cbc_isFlaggedIncomingCorner_mul_cyclicShift s u π).mpr h1)⟩
    · exact ⟨u, huF, Or.inr ((cbc_isFlaggedOutgoingCorner_mul_cyclicShift s u π).mpr h2)⟩
  have hP_cyc : ∀ (π : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)),
      P (π * Equiv.addRight q) ↔ P π :=
    cbc_mul_addRight_iff_of_mul_cyclicShift P hP_cyc1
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
    have h3 := cbc_card_weakComp_mul_factorials hk1 hkm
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
  let GoodBound : ℝ := C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 4 +
    ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 3 / (h : ℝ))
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
        have hterm1 : ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4 ≤
            ((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 4 := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right he_le hk_pos.le) 2)
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 4) (pow_nonneg hlog_k_nn 4) (by positivity)
        have hD_nn : 0 ≤ taggedMeanCaptures s W := by
          unfold taggedMeanCaptures
          apply div_nonneg _ (by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            nlinarith)
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        have hterm2 : ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ) ≤
            ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 3 / (h : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right he_le hk_pos.le)
            hD_big hD_nn (by positivity))
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 3) (pow_nonneg hlog_k_nn 3) (by positivity)
        have hmain : C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 4 +
            ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 3 / (h : ℝ)) ≤ GoodBound :=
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


/-! ### Section 7: Re-optimized five-term bound and `O(n^(-2/3) (1 + log n)^2)` -/

/-- Parameter inequalities for `n ≥ 2 ^ 120` with `u = n ^ (1 / 24) ≥ 32`,
`t = ⌈n^(2/3) / L⌉`, and `h = ⌈n^(1/3) * L^(3/2)⌉`. -/
private lemma asymptotic_params_logSq {n : ℕ} (hn : 2 ^ 120 ≤ n) :
    let L : ℝ := 1 + Real.log (n : ℝ)
    let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
    let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
    let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))
    1 ≤ L ∧ 4 ≤ t ∧ 1 ≤ h ∧ d_max ≤ t ∧ 3 * t + 2 ≤ n / 2 ∧
      7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) ∧
      (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) ∧
      (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) := by
  intro L d_max t h
  have hn_ge24 : 24 ≤ n :=
    le_trans (le_trans (by norm_num : 24 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 5 ≤ 120))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (2 : ℝ) ^ (120 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  clear hn
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 24)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_ge : (32 : ℝ) ≤ u := by
    have h32 : (32 : ℝ) = ((2 : ℝ) ^ (120 : ℕ)) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
  clear hn_ge
  have hn_eq : (n : ℝ) = u ^ (24 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) = u ^ (16 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn13 : (n : ℝ) ^ ((1 : ℝ) / 3) = u ^ (8 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hL_ge : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
  have hL_le : L ≤ u ^ 2 := by
    have hlog_le : Real.log (n : ℝ) ≤ 24 * u := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : Real.log u = (1 / 24 : ℝ) * Real.log (n : ℝ) := by
        dsimp only [u]; rw [Real.log_rpow hn_pos]
      linarith
    dsimp only [L]
    nlinarith
  have hL32_ge : 1 ≤ L ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL_ge (by norm_num)
  have hratio_ge : u ^ (14 : ℕ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L := by
    rw [hn23, le_div_iff₀ (by linarith)]
    calc u ^ (14 : ℕ) * L ≤ u ^ (14 : ℕ) * u ^ 2 :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ = u ^ (16 : ℕ) := by ring
  have ht_ge_u14 : u ^ (14 : ℕ) ≤ (t : ℝ) := le_trans hratio_ge (Nat.le_ceil _)
  have ht4 : 4 ≤ t := by
    have hu14 : (4 : ℝ) ≤ u ^ (14 : ℕ) :=
      le_trans (by linarith : (4 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 14 ≠ 0))
    exact_mod_cast (le_trans hu14 ht_ge_u14)
  have hh_prod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2) := by
    rw [hn13]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hL32_ge
  have hh1 : 1 ≤ h := by exact_mod_cast (le_trans hh_prod_ge1 (Nat.le_ceil _))
  have hd_le_t : d_max ≤ t := by
    have hsqrt_le : 4 * Real.sqrt ((n : ℝ) * L) ≤ u ^ (14 : ℕ) := by
      have hsq : (n : ℝ) * L ≤ (u ^ (13 : ℕ)) ^ 2 := by
        rw [hn_eq]
        calc u ^ (24 : ℕ) * L ≤ u ^ (24 : ℕ) * u ^ 2 :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = (u ^ (13 : ℕ)) ^ 2 := by ring
      have hsr : Real.sqrt ((n : ℝ) * L) ≤ u ^ (13 : ℕ) := by
        calc Real.sqrt ((n : ℝ) * L) ≤ Real.sqrt ((u ^ (13 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = u ^ (13 : ℕ) := Real.sqrt_sq (by positivity)
      calc 4 * Real.sqrt ((n : ℝ) * L) ≤ 4 * u ^ (13 : ℕ) := by linarith
        _ ≤ u * u ^ (13 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = u ^ (14 : ℕ) := by ring
    have hcast : (d_max : ℝ) ≤ (t : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (le_trans hsqrt_le ht_ge_u14)
    exact_mod_cast hcast
  have h3t_le : 3 * t + 2 ≤ n / 2 := by
    have ht_le : (t : ℝ) ≤ u ^ (16 : ℕ) + 1 := by
      have h1 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ u ^ (16 : ℕ) := by
        rw [hn23, div_le_iff₀ (by linarith)]
        exact le_mul_of_one_le_right (by positivity) hL_ge
      linarith
    have hu8_ge : (12 : ℝ) ≤ u ^ (8 : ℕ) :=
      le_trans (by linarith : (12 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 8 ≠ 0))
    have hu16_ge : (11 : ℝ) ≤ u ^ (16 : ℕ) :=
      le_trans (by linarith : (11 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 16 ≠ 0))
    have h2 : 6 * (t : ℝ) + 5 ≤ (n : ℝ) := by
      rw [hn_eq]
      have h1 : 6 * (t : ℝ) + 5 ≤ 6 * u ^ (16 : ℕ) + 11 := by linarith
      have h3 : 6 * u ^ (16 : ℕ) + 11 ≤ 12 * u ^ (16 : ℕ) := by linarith
      have h4 : 12 * u ^ (16 : ℕ) ≤ u ^ (8 : ℕ) * u ^ (16 : ℕ) :=
        mul_le_mul_of_nonneg_right hu8_ge (by positivity)
      have h5 : u ^ (8 : ℕ) * u ^ (16 : ℕ) = u ^ (24 : ℕ) := by ring
      linarith
    have hnat : 6 * t + 5 ≤ n := by exact_mod_cast h2
    omega
  have h7L : 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, hn_eq]
    have h2t : 2 * u ^ (14 : ℕ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
    have h2tsq : 4 * u ^ (28 : ℕ) ≤ ((2 * t : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2t 2
      linarith [show (2 * u ^ (14 : ℕ)) ^ 2 = 4 * u ^ (28 : ℕ) by ring]
    have h7 : 7 * L * u ^ (24 : ℕ) ≤ 7 * u ^ (26 : ℕ) := by
      calc 7 * L * u ^ (24 : ℕ) ≤ 7 * u ^ 2 * u ^ (24 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by norm_num))
              (by positivity)
        _ = 7 * u ^ (26 : ℕ) := by ring
    have h7u : 7 * u ^ (26 : ℕ) ≤ 4 * u ^ (28 : ℕ) := by
      have h74 : (7 : ℝ) ≤ 4 * u ^ 2 := by nlinarith
      calc 7 * u ^ (26 : ℕ) ≤ (4 * u ^ 2) * u ^ (26 : ℕ) :=
            mul_le_mul_of_nonneg_right h74 (by positivity)
        _ = 4 * u ^ (28 : ℕ) := by ring
    linarith
  have ht_le_2 : (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L :=
      le_trans (one_le_pow₀ (by linarith)) hratio_ge
    have h2 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hh_le_2 : (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) := by
    have h2 : (h : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  exact ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L, ht_le_2, hh_le_2⟩

set_option maxHeartbeats 800000 in
-- Five-term assembly combines high-depth, contracted-chord, flagged-flank, and L^3 disintegration.
open Classical in
/-- **Wave 56A upgraded five-term bound for `maxTreatProb n`** (`n ≥ 2 ^ 120`) with Term 2 = `L / k`
(contracted chords) and Terms 3 & 5 improved from `L^5` to `L^4`
(`centered_bridge_persistence_cube`).
-/
private lemma maxTreatProb_five_term_logSq :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 2 ^ 120 ≤ n →
      let L : ℝ := 1 + Real.log (n : ℝ)
      let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
      let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
      let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))
      let k : ℕ := d_max + 2 * t
      maxTreatProb n ≤ C₀ * ((n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 4 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ)) := by
  obtain ⟨C_ret, hC_ret_pos, hret⟩ :=
    card_unflaggedProtected_assemblePerm_le_cube (show (0 : ℝ) < 1 / 4 by norm_num)
  let C₀ : ℝ := max 1200 (300 * C_ret)
  refine ⟨C₀, by positivity, fun n hn ↦ ?_⟩
  intro L d_max t h k_ref
  obtain ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L, _, _⟩ := asymptotic_params_logSq hn
  change 1 ≤ L at hL_ge
  change 4 ≤ t at ht4
  change 1 ≤ h at hh1
  change d_max ≤ t at hd_le_t
  change 3 * t + 2 ≤ n / 2 at h3t_le
  change 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) at h7L
  have hk_ref_eq : k_ref = d_max + 2 * t := rfl
  have hn24 : 24 ≤ n :=
    le_trans (le_trans (by norm_num : 24 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 5 ≤ 120))) hn
  clear hn
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_ref_pos : (0 : ℝ) < (k_ref : ℝ) := by exact_mod_cast (by omega : 0 < k_ref)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hfive_nn :
      0 ≤ (n : ℝ)⁻¹ ∧ 0 ≤ L / (k_ref : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) ^ 2 * L ^ 4 ∧
      0 ≤ (h : ℝ) / (n : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ) :=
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
  -- Term 2: triple-contracted marked supporting chord bound `≤ 1152 * L / k_ref`.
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
  -- Terms 1, 3, 4, 5 via flagged-flank and L^3 core–tail disintegration.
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
  have hunflag_le := cbc_prob_unflaggedProtected_le hC_ret_pos hret hK hk'4 hk'm hh1 hC_card s'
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
      C_ret * (((j₀ : ℝ) / (k' : ℝ)) ^ 2 * L ^ 4 +
        ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 3 / (h : ℝ)) ≤
      C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 4 +
        112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 4 / (h : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hC_ret_pos.le
    refine add_le_add ?_ ?_
    · have hsq := pow_le_pow_left₀ (by positivity) hj₀_ratio 2
      have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ L ^ 4 by positivity)
      linarith [show (7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ 2 * L ^ 4 =
        49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 4 by ring]
    · have hmul := mul_le_mul_of_nonneg_right hj₀_ratio
        (show 0 ≤ (16 * L) * L ^ 3 / (h : ℝ) by positivity)
      have hrew1 : ((j₀ : ℝ) / (k' : ℝ)) * ((16 * L) * L ^ 3 / (h : ℝ)) =
          ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 3 / (h : ℝ) := by ring
      have hrew2 : 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((16 * L) * L ^ 3 / (h : ℝ)) =
          112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 4 / (h : ℝ)) := by ring
      linarith
  have hC0_1200 : (1200 : ℝ) ≤ C₀ := le_max_left _ _
  have hC0_ret : 300 * C_ret ≤ C₀ := le_max_right _ _
  have htot :
      s'.treatProb ≤
        1152 * (L / (k_ref : ℝ)) +
        2 * (32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) + 2 * ((m + 1 : ℕ) : ℝ)⁻¹ +
          C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 4 +
            112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 4 / (h : ℝ)))) := by
    have h2split : 2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) =
      2 * (((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ)) := by ring
    dsimp only [J] at hchord_le
    linarith
  nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]

/-- **Unconditional `O(n^(-2/3) (1 + log n)^2)` upper bound on `maxTreatProb n`**:
there exists an absolute constant `C > 0` such that for all `n ≥ 3`,
`p*(n) ≤ C * n^(-2/3) * (1 + Real.log n)^2`. -/
theorem maxTreatProb_le_twoThirds_logSq :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      maxTreatProb n ≤
        C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ (2 : ℕ) := by
  obtain ⟨C₀, hC₀_pos, hfive⟩ := maxTreatProb_five_term_logSq
  let N₁ : ℕ := 2 ^ 120
  let C : ℝ := max ((N₁ : ℝ) ^ ((2 : ℝ) / 3)) (50 * C₀)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hL_ge : 1 ≤ L := by
    dsimp only [L]; linarith [Real.log_nonneg hn_ge_1]
  have hL_pos : 0 < L := by linarith
  have hL2_ge : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL_ge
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
      _ ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hL2_ge
            zero_le_one (by positivity)
  · push Not at hn_small
    have h5 := hfive n hn_small
    dsimp only at h5
    obtain ⟨_, _, _, hd_le_t, _, _, ht_le_2, hh_le_2⟩ := asymptotic_params_logSq hn_small
    let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
    let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
    let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))
    let k : ℕ := d_max + 2 * t
    change d_max ≤ t at hd_le_t
    change (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) at ht_le_2
    change (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) at hh_le_2
    have ht_ge : (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ (t : ℝ) := Nat.le_ceil _
    have hh_ge : (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2) ≤ (h : ℝ) := Nat.le_ceil _
    have hk_ge : 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) ≤ (k : ℝ) := by
      have : (2 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
        dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d_max]
      linarith
    have hk_le : (k : ℝ) ≤ 6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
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
    have hk_div_n : (k : ℝ) / (n : ℝ) ≤ 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L := by
      rw [div_le_div_iff₀ hn_pos hL_pos]
      calc (k : ℝ) * L
          ≤ (6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L)) * L :=
            mul_le_mul_of_nonneg_right hk_le hL_pos.le
        _ = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hL_pos.ne']
        _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) := by rw [← hn_inv]; ring
    have hterm1 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) := by
      rw [← Real.rpow_neg_one]
      calc (n : ℝ) ^ (-(1 : ℝ))
          ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num)
        _ = (n : ℝ) ^ (-(2 : ℝ) / 3) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hL2_ge (by positivity)
    have hterm2 : L / (k : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) := by
      rw [div_le_iff₀ hk_pos]
      have hmul_n : (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc L = (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
            calc L = 1 * (L ^ (2 : ℕ) / L) := by field_simp [hL_pos.ne']
              _ = ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) * (L ^ (2 : ℕ) / L) := by
                    rw [hmul_n]
              _ = _ := by ring
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) * (2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L := by positivity
            linarith
        _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_ge (by positivity)
    have hterm3 :
        ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 4 ≤ 36 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by
      have hsq : ((k : ℝ) / (n : ℝ)) ^ 2 ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_div_n 2
      have hn_sq : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      calc ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 4
          ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) ^ 2 * L ^ 4 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 36 * ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 * (L ^ 4 / L ^ 2) := by ring
        _ = 36 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by
            rw [hn_sq]; field_simp [hL_pos.ne']
    have hL32_le : L ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast L 2]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge (by norm_num)
    have hterm4 :
        (h : ℝ) / (n : ℝ) ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by
      have hn_div : (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)
            = (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) / 3 - 1) := (Real.rpow_sub hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(2 : ℝ) / 3) := by norm_num
      calc (h : ℝ) / (n : ℝ)
          ≤ (2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hh_le_2 hn_pos.le
        _ = 2 * (((n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ)) * L ^ ((3 : ℝ) / 2)) := by ring
        _ = 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) := by rw [hn_div]
        _ ≤ 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL32_le (by positivity)) (by norm_num)
    have hterm5 :
        ((k : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ) ≤
        6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by
      have hnum : ((k : ℝ) / (n : ℝ)) * L ^ 4 ≤
          (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) * L ^ 4 :=
        mul_le_mul_of_nonneg_right hk_div_n (by positivity)
      have hn_sub :
          (n : ℝ) ^ (-(1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hL_comb : L ^ (4 : ℕ) / (L * L ^ ((3 : ℝ) / 2)) = L ^ ((3 : ℝ) / 2) := by
        have h1 : L * L ^ ((3 : ℝ) / 2) = L ^ ((5 : ℝ) / 2) := by
          calc L * L ^ ((3 : ℝ) / 2) = L ^ (1 : ℝ) * L ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
            _ = L ^ ((1 : ℝ) + (3 : ℝ) / 2) := (Real.rpow_add hL_pos _ _).symm
            _ = L ^ ((5 : ℝ) / 2) := by norm_num
        rw [h1, ← Real.rpow_natCast L 4, ← Real.rpow_sub hL_pos]; norm_num
      calc ((k : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ)
          ≤ ((6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) * L ^ 4) /
              ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hh_ge
        _ = 6 * (((n : ℝ) ^ (-(1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) *
              (L ^ 4 / (L * L ^ ((3 : ℝ) / 2)))) := by ring
        _ = 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ ((3 : ℝ) / 2)) := by rw [hn_sub, hL_comb]
        _ ≤ 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL32_le (by positivity)) (by norm_num)
    have hC_ge : 50 * C₀ ≤ C := le_max_right _ _
    have hsum :
        (n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 4 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ) ≤
        50 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by
      have hpos_prod : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) := by positivity
      linarith
    have hmul_C0 := mul_le_mul_of_nonneg_left hsum hC₀_pos.le
    calc maxTreatProb n
        ≤ C₀ * ((n : ℝ)⁻¹ + L / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 4 +
            (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 4 / (h : ℝ)) := h5
      _ ≤ C₀ * (50 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ))) := hmul_C0
      _ = (50 * C₀) * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) := by ring
      _ ≤ C * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ (2 : ℕ) := by ring

/-- **Unconditional `O(n^(-2/3) (1 + log n)^2)` upper bound for every admissible step list**:
there exists an absolute constant `C > 0` such that for every `n ≥ 3` and every `s : StepList n`,
`s.treatProb ≤ C * n^(-2/3) * (1 + Real.log n)^2`. -/
theorem StepList.treatProb_le_twoThirds_logSq :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ s : StepList n,
      s.treatProb ≤
        C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ (2 : ℕ) := by
  obtain ⟨C, hC_pos, hmax⟩ := maxTreatProb_le_twoThirds_logSq
  exact ⟨C, hC_pos, fun hn s ↦ le_trans ((isGreatest_maxTreatProb hn).2 ⟨s, rfl⟩) (hmax _ hn)⟩

end Rwd

end
