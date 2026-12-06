/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Rwd.Symmetries

/-!
# Exact `2 / (n - 1)` Theorem for Parallel-`U` Depth-3 Step Lists

For EVERY `m ≥ 1` (`n = m + 3 ≥ 4`) and EVERY zero-sum planar step list `s : StepList (m + 3)`
consisting of:
* `3` arbitrary downward/horizontal steps `d₁, d₂, d₃` (`dᵢ.2 ≤ 0`), and
* `m` parallel upward steps `(0, y_j)` with arbitrary positive heights `y_j > 0`,

this module proves the **exact** bound
$$s.\mathrm{treatProb} \le \frac{2}{(m + 3 : ℝ) - 1}$$
for **all** `n ≥ 4` (no general position, no asymptotic threshold, no three-ray restriction).

## Proof Overview
1. **Sign-Normalization (`0 ≤ d₁.1 ∧ 0 ≤ d₂.1`)**: Since `d₁.1 + d₂.1 + d₃.1 = 0`, at least two
   of `d₁.1, d₂.1, d₃.1` share a sign; horizontal reflection `(x, y) ↦ (-x, y)` and a cyclic
   relabeling of `(0, 1, 2)` reduce to `0 ≤ d₁.1` and `0 ≤ d₂.1`.
2. **Reversal & Cyclic Shift Reduction**: Reversal swaps cyclic orders `(0, 1, 2)` and `(0, 2, 1)`,
   and cyclic shifts root `0` at position `0`, reducing `s.treatProb ≤ 2 / (m + 2)` to
   `|R_{012}| ≤ (m + 1) * m!`.
3. **Degenerate Vertical Case (`d₁.1 = 0 ∨ d₂.1 = 0`)**: 180-degree vertical overlap forces
   `(p₁, p₂)` to be uniquely determined (`|R_{012}| ≤ m!`).
4. **Strict Case (`0 < d₁.1 ∧ 0 < d₂.1`)**:
   - **IVT Barrier**: If `b ≥ 1` and `c ≥ 1`, edge `d₃` crosses `d₁ ∪ A ∪ d₂`.
   - **Complementary Thresholds**: With `t = d₁.1 / (d₁.1 + d₂.1) ∈ (0, 1)`,
     `b = 0` forces `Y(A) < Θ_b := (1 - t) H + (1 - t) d₁.2 - t d₂.2`, and
     `c = 0` forces `Y(A) < Θ_c := -t d₃.2 - d₁.2`, with `Θ_b + Θ_c = H` exact!
   - **Reversal Involution on `Fin (m + 1) × S_m`**: `(a, σ) ↦ (m - a, σ * reversePerm m)` satisfies
     `S_a(σ) + S_{m-a}(σ^R) = H = Θ_b + Θ_c`, yielding `|R_b| + |R_c| ≤ (m + 1) * m!`.
-/

@[expose] public section

namespace Rwd

namespace Depth3ParallelU

open Finset

/-! ### Section 1: Pure Combinatorial Reversal-Involution Bound -/

/-- Prefix sum of `y : Fin m → ℝ` along `σ : Equiv.Perm (Fin m)` of length `a`. -/
def prefSum {m : ℕ} (y : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (a : ℕ) : ℝ :=
  ∑ i : Fin m with i.val < a, y (σ i)

/-- Reversal identity: `prefSum y σ a + prefSum y (σ * reversePerm m) (m - a) = ∑ i, y i`. -/
lemma prefSum_add_rev {m : ℕ} (y : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) {a : ℕ} (ha : a ≤ m) :
    prefSum y σ a + prefSum y (σ * reversePerm m) (m - a) = ∑ i : Fin m, y i := by
  unfold prefSum
  have hrev : ∑ i : Fin m with i.val < m - a, y ((σ * reversePerm m) i) =
      ∑ j : Fin m with a ≤ j.val, y (σ j) := by
    refine Finset.sum_bij (fun i _ => reversePerm m i) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change a ≤ (Fin.rev i).val; rw [Fin.val_rev]; omega
    · intro _ _ _ _ h; exact (reversePerm m).injective h
    · intro j hj
      have hjge := (Finset.mem_filter.mp hj).2
      refine ⟨reversePerm m j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (Fin.rev j).val < m - a; rw [Fin.val_rev]; omega
      · exact Fin.rev_rev j
    · intro i _; rw [Equiv.Perm.mul_apply]
  rw [hrev, ← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2; omega)]
  have huniv : (Finset.univ.filter fun i : Fin m => i.val < a) ∪
      (Finset.univ.filter fun j : Fin m => a ≤ j.val) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [huniv, Equiv.sum_comp σ y]

open Classical in
/-- **Complementary Prefix-Sum Involution Bound**:
If `Θ₁ + Θ₂ = ∑ i, y i`, then the number of pairs `(a, σ) ∈ Fin (m + 1) × Perm (Fin m)`
with `prefSum y σ a < Θ₁` plus the number with `prefSum y σ a < Θ₂` is at most `(m + 1) * m!`. -/
theorem card_prefSum_lt_add_le {m : ℕ} (y : Fin m → ℝ) (Θ₁ Θ₂ : ℝ)
    (hΘ : Θ₁ + Θ₂ = ∑ i : Fin m, y i) :
    (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
      prefSum y p.2 p.1.val < Θ₁).card +
    (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
      prefSum y p.2 p.1.val < Θ₂).card ≤ (m + 1) * m.factorial := by
  let A := Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
    prefSum y p.2 p.1.val < Θ₁
  let B := Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
    prefSum y p.2 p.1.val < Θ₂
  let inv : Fin (m + 1) × Equiv.Perm (Fin m) → Fin (m + 1) × Equiv.Perm (Fin m) :=
    fun p => (⟨m - p.1.val, by omega⟩, p.2 * reversePerm m)
  have hinv_inj : Function.Injective inv := by
    rintro ⟨a₁, σ₁⟩ ⟨a₂, σ₂⟩ h
    simp only [inv, Prod.mk.injEq] at h
    have ha : a₁ = a₂ := Fin.ext (by have := congrArg Fin.val h.1; dsimp at this; omega)
    exact Prod.ext ha (mul_right_cancel h.2)
  have hdisj : Disjoint A (Finset.image inv B) := Finset.disjoint_left.mpr fun p hA hB => by
    have hp1 : prefSum y p.2 p.1.val < Θ₁ := (Finset.mem_filter.mp hA).2
    rcases Finset.mem_image.mp hB with ⟨q, hq, rfl⟩
    have hq2 : prefSum y q.2 q.1.val < Θ₂ := (Finset.mem_filter.mp hq).2
    have hsum := prefSum_add_rev y q.2 (Nat.le_of_lt_succ q.1.isLt)
    dsimp [inv] at hp1
    linarith
  have hcardB : (Finset.image inv B).card = B.card := Finset.card_image_of_injective B hinv_inj
  calc A.card + B.card = A.card + (Finset.image inv B).card := by rw [hcardB]
    _ = (A ∪ Finset.image inv B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).card :=
        Finset.card_le_univ _
    _ = (m + 1) * m.factorial := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
          Fintype.card_fin]

/-! ### Section 2: Helper Lemmas for Rooted `(0, 1, 2)` Walks -/

private lemma cyclicShift_pow_val_d3 {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicShift n) ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply]
    have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
    rw [Fin.val_add, ih, h1, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Contradiction helper: two distinct times `t₁, t₂ ∈ [0, N]` with `t₁ ≠ 0`, `t₁ ≠ N`, and
`s.walk π t₁ = s.walk π t₂` contradict `s.IsSimpleWalk π`. -/
private lemma not_isSimpleWalk_of_eq_walk {N : ℕ} (s : StepList N) (π : Equiv.Perm (Fin N))
    (hsimp : s.IsSimpleWalk π) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (N : ℝ)) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (N : ℝ))
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < (N : ℝ)) (hne : t₁ ≠ t₂)
    (heq : s.walk π t₁ = s.walk π t₂) : False := by
  by_cases h0 : s.walk π t₁ = 0
  · have hsub : ({(0 : ℝ), t₁, (N : ℝ)} : Set ℝ) ⊆ s.preimageInWalk π 0 := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨⟨le_rfl, Nat.cast_nonneg N⟩, s.walk_zero π⟩
      · exact ⟨ht₁, h0⟩
      · exact ⟨⟨Nat.cast_nonneg N, le_rfl⟩, s.walk_n π⟩
    have h0t : (0 : ℝ) ≠ t₁ := ne_of_lt ht₁_pos
    have h0N : (0 : ℝ) ≠ (N : ℝ) := ne_of_lt (lt_trans ht₁_pos ht₁_lt)
    have htN : t₁ ≠ (N : ℝ) := ne_of_lt ht₁_lt
    have hcard3 : ({(0 : ℝ), t₁, (N : ℝ)} : Set ℝ).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [h0t, h0N]),
        Set.encard_insert_of_notMem (by simp [htN]), Set.encard_singleton]
      norm_num
    have hle := Set.encard_le_encard hsub
    rw [hcard3, hsimp.1] at hle
    exact absurd hle (by decide)
  · have hcard1 := hsimp.2 (s.walk π t₁) ⟨t₁, ht₁, rfl⟩ h0
    have hsub : ({t₁, t₂} : Set ℝ) ⊆ s.preimageInWalk π (s.walk π t₁) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨ht₁, rfl⟩
      · exact ⟨ht₂, heq.symm⟩
    have hcard2 : ({t₁, t₂} : Set ℝ).encard = 2 := by
      rw [Set.encard_insert_of_notMem (by simp [hne]), Set.encard_singleton]
      norm_num
    have hle := Set.encard_le_encard hsub
    rw [hcard2, hcard1] at hle
    exact absurd hle (by decide)

/-- Horizontal reflection `(x, y) ↦ (-x, y)` as a linear equivalence of `Plane`. -/
private def reflectXLinear : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun p q => by ext <;> simp [add_comm]
      map_smul' := fun r p => by ext <;> simp }
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun p q => by ext <;> simp [add_comm]
      map_smul' := fun r p => by ext <;> simp }
    (by ext <;> simp)
    (by ext <;> simp)

/-! ### Section 3: Main Bound Under `0 ≤ d₁.1 ∧ 0 ≤ d₂.1` -/

set_option maxHeartbeats 800000 in
-- Large self-contained geometric + combinatorial case analysis
open Classical in
/-- Core bound when `0 ≤ (s.steps 0).1` and `0 ≤ (s.steps 1).1`:
`s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1)`. -/
theorem treatProb_le_of_nonneg_x {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 3))
    (hd0y : (s.steps ⟨0, by omega⟩).2 ≤ 0)
    (hd1y : (s.steps ⟨1, by omega⟩).2 ≤ 0)
    (hd2y : (s.steps ⟨2, by omega⟩).2 ≤ 0)
    (hd0x : 0 ≤ (s.steps ⟨0, by omega⟩).1)
    (hd1x : 0 ≤ (s.steps ⟨1, by omega⟩).1)
    (hUx : ∀ j : Fin m, (s.steps ⟨3 + j.val, by omega⟩).1 = 0)
    (hUy : ∀ j : Fin m, 0 < (s.steps ⟨3 + j.val, by omega⟩).2) :
    s.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
  let N := m + 3
  have : NeZero N := ⟨by omega⟩
  let d0 : Plane := s.steps ⟨0, by omega⟩
  let d1 : Plane := s.steps ⟨1, by omega⟩
  let d2 : Plane := s.steps ⟨2, by omega⟩
  let y : Fin m → ℝ := fun j => (s.steps ⟨3 + j.val, by omega⟩).2
  set H : ℝ := ∑ j : Fin m, y j
  have hH_pos : 0 < H := Finset.sum_pos (fun j _ => hUy j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hUx' : ∀ x : Fin N, 3 ≤ x.val → (s.steps x).1 = 0 := fun x hx => by
    have heq : x = ⟨3 + (x.val - 3), by have := x.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hUx ⟨x.val - 3, by have := x.isLt; omega⟩
  have hUy' : ∀ x : Fin N, 3 ≤ x.val → 0 < (s.steps x).2 := fun x hx => by
    have heq : x = ⟨3 + (x.val - 3), by have := x.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hUy ⟨x.val - 3, by have := x.isLt; omega⟩
  -- Zero-sum relations: `d0.1 + d1.1 + d2.1 = 0` and `d0.2 + d1.2 + d2.2 + H = 0`
  have hsum_all : d0 + d1 + d2 + (0, H) = (0 : Plane) := by
    have h0 := s.sum_eq_zero
    have hsplit : ∑ i : Fin N, s.steps i =
        d0 + d1 + d2 + ∑ j : Fin m, s.steps ⟨3 + j.val, by omega⟩ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [add_assoc]
      abel_nf
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; exact Fin.ext (by dsimp; omega)
    have hsumU : ∑ j : Fin m, s.steps ⟨3 + j.val, by omega⟩ = (0, H) := by
      ext
      · rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun j _ => hUx j
      · rw [Prod.snd_sum]
    rw [hsplit, hsumU] at h0; exact h0
  have hsum_x : d0.1 + d1.1 + d2.1 = 0 := by
    have := congrArg Prod.fst hsum_all
    simp only [Prod.fst_add, Prod.fst_zero] at this; linarith
  have hsum_y : d0.2 + d1.2 + d2.2 + H = 0 := by
    have := congrArg Prod.snd hsum_all
    simp only [Prod.snd_add, Prod.snd_zero] at this; linarith
  -- Rooted simple permutations with `π 0 = 0`
  let Sroot := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π
  let R1 := Sroot.filter fun π => (π.symm ⟨1, by omega⟩).val < (π.symm ⟨2, by omega⟩).val
  let R2 := Sroot.filter fun π => (π.symm ⟨2, by omega⟩).val < (π.symm ⟨1, by omega⟩).val
  -- Step 1: `Sroot ⊆ R1 ∪ R2` and `R2.card = R1.card` via reversal + shift
  have hSroot_sub : Sroot ⊆ R1 ∪ R2 := by
    intro π hπ
    rw [Finset.mem_union]
    have hne : (π.symm ⟨1, by omega⟩).val ≠ (π.symm ⟨2, by omega⟩).val := fun h => by
      have h' := π.symm.injective (Fin.ext h); simp [Fin.ext_iff] at h'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hπ, hlt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hπ, hgt⟩)
  have hR2_eq_R1 : R2.card = R1.card := by
    -- Map `π ↦ π * reversePerm N * cyclicShift N`? Note `(rev * shift) 0 = rev 1 = N - 2`,
    -- better: `g = reversePerm N * (cyclicShift N)⁻¹` sends `0 ↦ N - 1 ↦ 0`? Check:
    -- `g(0) = rev(N - 1) = 0`, `g(k) = rev(k - 1) = N - k` for `1 ≤ k < N`!
    let g : Equiv.Perm (Fin N) := reversePerm N * (cyclicShift N)⁻¹
    have hg_mem : g ∈ dihedralSubgroup N :=
      mul_mem (reversePerm_mem_dihedralSubgroup N) (inv_mem (cyclicShift_mem_dihedralSubgroup N))
    have hg0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      change (Fin.rev ((cyclicShift N)⁻¹ ⟨0, by omega⟩)).val = 0
      rw [Fin.val_rev, cyclicShift_inv_apply]
      have h0eq : (⟨0, by omega⟩ : Fin N) = 0 := Fin.ext rfl
      rw [h0eq, zero_sub]
      have hneg1 : ((-1 : Fin N)).val = N - 1 := by
        have h1 : (1 : Fin N).val = 1 := Fin.val_one (m + 1)
        have hne : (1 : Fin N) ≠ 0 := fun h => by
          have := congrArg Fin.val h; rw [h1, Fin.val_zero] at this; omega
        rw [Fin.val_neg' (1 : Fin N), h1]; simp
      rw [hneg1]; omega
    have hg_pos : ∀ k : Fin N, 1 ≤ k.val → (g k).val = N - k.val := fun k hk => by
      change (Fin.rev ((cyclicShift N)⁻¹ k)).val = N - k.val
      rw [Fin.val_rev, cyclicShift_inv_apply]
      have hne : k ≠ 0 := fun h => by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
      rw [Fin.val_sub_one_of_ne_zero hne]; omega
    have hg_inv : g * g = 1 := by
      ext k
      by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [Equiv.Perm.mul_apply, hk0, hg0, hg0]; rfl
      · rw [Equiv.Perm.mul_apply]
        have hg1 := hg_pos k (by omega)
        have hg2 := hg_pos (g k) (by have := k.isLt; omega)
        change (g (g k)).val = k.val; omega
    have hinv_symm : ∀ (π : Equiv.Perm (Fin N)) (x : Fin N),
        (π * g).symm x = g (π.symm x) := fun π x => by
      change (π * g)⁻¹ x = g (π⁻¹ x)
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      have : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg_inv
      rw [this]
    refine Finset.card_bij (fun π _ => π * g) ?_ ?_ ?_
    · intro π hπ
      have ⟨hS, hord⟩ := Finset.mem_filter.mp hπ
      have ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (s.isSimpleWalk_comp_dihedral π hg_mem).mpr hsimp⟩, ?_⟩
      · rw [Equiv.Perm.mul_apply, hg0, hπ0]
      · rw [hinv_symm, hinv_symm]
        have hp1 : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have h1 := π.apply_symm_apply ⟨1, by omega⟩
          rw [he, hπ0] at h1
          simp at h1
        have hp2 : 1 ≤ (π.symm ⟨2, by omega⟩).val := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have h2 := π.apply_symm_apply ⟨2, by omega⟩
          rw [he, hπ0] at h2
          simp [Fin.ext_iff] at h2
        rw [hg_pos _ hp1, hg_pos _ hp2]
        have := (π.symm ⟨1, by omega⟩).isLt
        have := (π.symm ⟨2, by omega⟩).isLt
        omega
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      have ⟨hS, hord⟩ := Finset.mem_filter.mp hπ
      have ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hS).2
      refine ⟨π * g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (s.isSimpleWalk_comp_dihedral π hg_mem).mpr hsimp⟩, ?_⟩,
        by rw [mul_assoc, hg_inv, mul_one]⟩
      · rw [Equiv.Perm.mul_apply, hg0, hπ0]
      · rw [hinv_symm, hinv_symm]
        have hp1 : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have h1 := π.apply_symm_apply ⟨1, by omega⟩
          rw [he, hπ0] at h1
          simp at h1
        have hp2 : 1 ≤ (π.symm ⟨2, by omega⟩).val := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have h2 := π.apply_symm_apply ⟨2, by omega⟩
          rw [he, hπ0] at h2
          simp [Fin.ext_iff] at h2
        rw [hg_pos _ hp1, hg_pos _ hp2]
        have := (π.symm ⟨1, by omega⟩).isLt
        have := (π.symm ⟨2, by omega⟩).isLt
        omega
  -- Step 2: Core combinatorial bound `R1.card ≤ (m + 1) * m!`
  have hR1_le : R1.card ≤ (m + 1) * m.factorial := by
    -- Helper: for any `π ∈ R1`, every index `i` outside `{0, p₁, p₂}` has `(π i).val ≥ 3`
    have hU_pos : ∀ (π : Equiv.Perm (Fin N)), π ∈ R1 → ∀ i : Fin N,
        i.val ≠ 0 → i.val ≠ (π.symm ⟨1, by omega⟩).val → i.val ≠ (π.symm ⟨2, by omega⟩).val →
        3 ≤ (π i).val := by
      intro π hπ i h0 h1 h2
      have hπ0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2.1
      by_contra hlt; push Not at hlt
      have h012 : (π i).val = 0 ∨ (π i).val = 1 ∨ (π i).val = 2 := by omega
      rcases h012 with hc | hc | hc
      · have := congrArg Fin.val (π.injective ((Fin.ext hc).trans hπ0.symm)); dsimp at this; omega
      · have := congrArg Fin.val (π.symm_apply_apply i)
        rw [show π i = ⟨1, by omega⟩ from Fin.ext hc] at this; omega
      · have := congrArg Fin.val (π.symm_apply_apply i)
        rw [show π i = ⟨2, by omega⟩ from Fin.ext hc] at this; omega
    -- Helper: vertical 180-degree overlap when a vertical downward step is adjacent to a U-step
    have hno_vert_after : ∀ (π : Equiv.Perm (Fin N)), s.IsSimpleWalk π →
        ∀ (k : Fin N) (hk : k.val + 1 < N),
        (s.steps (π k)).1 = 0 → (s.steps (π k)).2 < 0 →
        (s.steps (π ⟨k.val + 1, hk⟩)).1 = 0 → 0 < (s.steps (π ⟨k.val + 1, hk⟩)).2 →
        False := by
      intro π hsimp k hk hx1 hy1 hx2 hy2
      let u1 := -(s.steps (π k)).2
      let u2 := (s.steps (π ⟨k.val + 1, hk⟩)).2
      have hu1 : 0 < u1 := by dsimp [u1]; linarith
      have hu2 : 0 < u2 := hy2
      let δ : ℝ := min (u1 / 2) (u2 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ / u1 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hu1 two_pos]; have := min_le_left (u1 / 2) (u2 / 2); linarith
      have hδ2 : δ / u2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hu2 two_pos]; have := min_le_right (u1 / 2) (u2 / 2); linarith
      let t₁ : ℝ := (k.val : ℝ) + (1 - δ / u1)
      let t₂ : ℝ := ((k.val + 1 : ℕ) : ℝ) + δ / u2
      have ht₁_mem : t₁ ∈ Set.Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
        have : 0 < δ / u1 := div_pos hδ hu1
        exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
      have ht₂_mem : t₂ ∈ Set.Icc (((k.val + 1 : ℕ) : ℝ)) ((((k.val + 1 : ℕ) : ℝ)) + 1) := by
        have : 0 < δ / u2 := div_pos hδ hu2
        exact ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
      have hwalk_eq : s.walk π t₁ = s.walk π t₂ := by
        rw [s.walk_eq_on_Icc π k ht₁_mem, s.walk_eq_on_Icc π ⟨k.val + 1, hk⟩ ht₂_mem,
          s.waypoint_succ π k]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hx1, hx2, mul_zero, add_zero]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t₁, t₂]
          have h1 : (k.val : ℝ) + (1 - δ / u1) - (k.val : ℝ) = 1 - δ / u1 := by ring
          have h2 : ((k.val + 1 : ℕ) : ℝ) + δ / u2 - ((k.val + 1 : ℕ) : ℝ) = δ / u2 := by ring
          rw [h1, h2]
          have hmul1 : (δ / u1) * (s.steps (π k)).2 = -δ := by
            have : (s.steps (π k)).2 = -u1 := by dsimp [u1]; ring
            rw [this]; field_simp [ne_of_gt hu1]
          have hmul2 : (δ / u2) * (s.steps (π ⟨k.val + 1, hk⟩)).2 = δ := by
            change (δ / u2) * u2 = δ; field_simp [ne_of_gt hu2]
          linarith [show (1 - δ / u1) * (s.steps (π k)).2 =
              (s.steps (π k)).2 - (δ / u1) * (s.steps (π k)).2 by ring]
      have ht₁_pos : 0 < t₁ := by
        have : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg k.val; dsimp [t₁]; linarith
      have ht₁_lt : t₁ < (N : ℝ) := by
        have hkN : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ N)
        have hdu : 0 < δ / u1 := div_pos hδ hu1
        push_cast at hkN; dsimp [t₁]; linarith
      have ht₂_le : t₂ ≤ (N : ℝ) := by
        have hkN : ((k.val + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.val + 2 ≤ N)
        push_cast at hkN; dsimp [t₂]; push_cast; linarith
      have ht₂_nn : 0 ≤ t₂ := by
        have hkn : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hdu : 0 < δ / u2 := div_pos hδ hu2
        dsimp [t₂]; linarith
      have ht₁_ne_t₂ : t₁ ≠ t₂ := by
        have h1 : 0 < δ / u1 := div_pos hδ hu1
        have h2 : 0 < δ / u2 := div_pos hδ hu2
        dsimp [t₁, t₂]; push_cast; linarith
      exact not_isSimpleWalk_of_eq_walk s π hsimp ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩
        ⟨ht₂_nn, ht₂_le⟩
        ht₁_pos ht₁_lt ht₁_ne_t₂ hwalk_eq
    have hno_vert_before : ∀ (π : Equiv.Perm (Fin N)), s.IsSimpleWalk π →
        ∀ (k : Fin N) (hk : k.val + 1 < N),
        (s.steps (π k)).1 = 0 → 0 < (s.steps (π k)).2 →
        (s.steps (π ⟨k.val + 1, hk⟩)).1 = 0 → (s.steps (π ⟨k.val + 1, hk⟩)).2 < 0 →
        False := by
      intro π hsimp k hk hx1 hy1 hx2 hy2
      -- Identical direct vertical-overlap calculation:
      let u1 := (s.steps (π k)).2
      let u2 := -(s.steps (π ⟨k.val + 1, hk⟩)).2
      have hu1 : 0 < u1 := hy1
      have hu2 : 0 < u2 := by dsimp [u2]; linarith
      let δ : ℝ := min (u1 / 2) (u2 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ / u1 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hu1 two_pos]; have := min_le_left (u1 / 2) (u2 / 2); linarith
      have hδ2 : δ / u2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hu2 two_pos]; have := min_le_right (u1 / 2) (u2 / 2); linarith
      let t₁ : ℝ := (k.val : ℝ) + (1 - δ / u1)
      let t₂ : ℝ := ((k.val + 1 : ℕ) : ℝ) + δ / u2
      have ht₁_mem : t₁ ∈ Set.Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
        have : 0 < δ / u1 := div_pos hδ hu1
        exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
      have ht₂_mem : t₂ ∈ Set.Icc (((k.val + 1 : ℕ) : ℝ)) ((((k.val + 1 : ℕ) : ℝ)) + 1) := by
        have : 0 < δ / u2 := div_pos hδ hu2
        exact ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
      have hwalk_eq : s.walk π t₁ = s.walk π t₂ := by
        rw [s.walk_eq_on_Icc π k ht₁_mem, s.walk_eq_on_Icc π ⟨k.val + 1, hk⟩ ht₂_mem,
          s.waypoint_succ π k]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hx1, hx2, mul_zero, add_zero]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t₁, t₂]
          have h1 : (k.val : ℝ) + (1 - δ / u1) - (k.val : ℝ) = 1 - δ / u1 := by ring
          have h2 : ((k.val + 1 : ℕ) : ℝ) + δ / u2 - ((k.val + 1 : ℕ) : ℝ) = δ / u2 := by ring
          rw [h1, h2]
          have hmul1 : (δ / u1) * (s.steps (π k)).2 = δ := by
            change (δ / u1) * u1 = δ; field_simp [ne_of_gt hu1]
          have hmul2 : (δ / u2) * (s.steps (π ⟨k.val + 1, hk⟩)).2 = -δ := by
            have : (s.steps (π ⟨k.val + 1, hk⟩)).2 = -u2 := by dsimp [u2]; ring
            rw [this]; field_simp [ne_of_gt hu2]
          linarith [show (1 - δ / u1) * (s.steps (π k)).2 =
              (s.steps (π k)).2 - (δ / u1) * (s.steps (π k)).2 by ring]
      have ht₁_pos : 0 < t₁ := by
        have : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg k.val; dsimp [t₁]; linarith
      have ht₁_lt : t₁ < (N : ℝ) := by
        have hkN : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ N)
        have hdu : 0 < δ / u1 := div_pos hδ hu1
        push_cast at hkN; dsimp [t₁]; linarith
      have ht₂_le : t₂ ≤ (N : ℝ) := by
        have hkN : ((k.val + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.val + 2 ≤ N)
        push_cast at hkN; dsimp [t₂]; push_cast; linarith
      have ht₂_nn : 0 ≤ t₂ := by
        have hkn : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hdu : 0 < δ / u2 := div_pos hδ hu2
        dsimp [t₂]; linarith
      have ht₁_ne_t₂ : t₁ ≠ t₂ := by
        have h1 : 0 < δ / u1 := div_pos hδ hu1
        have h2 : 0 < δ / u2 := div_pos hδ hu2
        dsimp [t₁, t₂]; push_cast; linarith
      exact not_isSimpleWalk_of_eq_walk s π hsimp ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩
        ⟨ht₂_nn, ht₂_le⟩
        ht₁_pos ht₁_lt ht₁_ne_t₂ hwalk_eq
    -- Split into Case A (`d0.1 = 0 ∨ d1.1 = 0`) vs Case B (`0 < d0.1 ∧ 0 < d1.1`)
    by_cases hdeg : d0.1 = 0 ∨ d1.1 = 0
    · -- Degenerate case: `(p₁, p₂)` is uniquely fixed, so `R1.card ≤ m! ≤ (m + 1) * m!`
      have hp_fixed : ∃ (p1 p2 : ℕ), ∀ π ∈ R1,
          (π.symm ⟨1, by omega⟩).val = p1 ∧ (π.symm ⟨2, by omega⟩).val = p2 := by
        rcases hdeg with hd0_0 | hd1_0
        · refine ⟨1, m + 2, fun π hπ => ?_⟩
          have ⟨hS, hord⟩ := Finset.mem_filter.mp hπ
          have ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hS).2
          have hd0_neg : d0.2 < 0 := lt_of_le_of_ne hd0y fun h0 =>
            s.nonzero ⟨0, by omega⟩ (Prod.ext hd0_0 h0)
          have hp1_pos : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ0] at h1
            simp at h1
          have hp1_eq : (π.symm ⟨1, by omega⟩).val = 1 := by
            by_contra hne
            have h3 := hU_pos π hπ ⟨1, by omega⟩ (by change 1 ≠ 0; omega)
              (by change 1 ≠ _; omega) (by change 1 ≠ _; omega)
            have hx1 : (s.steps (π ⟨1, by omega⟩)).1 = 0 := hUx' _ h3
            have hy1 : 0 < (s.steps (π ⟨1, by omega⟩)).2 := hUy' _ h3
            exact hno_vert_after π hsimp ⟨0, by omega⟩ (by dsimp; omega)
              (by rw [hπ0]; exact hd0_0) (by rw [hπ0]; exact hd0_neg) hx1 hy1
          have hp2_eq : (π.symm ⟨2, by omega⟩).val = m + 2 := by
            by_contra hne
            have hlt : (π.symm ⟨2, by omega⟩).val < m + 2 := by
              have := (π.symm ⟨2, by omega⟩).isLt; omega
            -- Shift `π` by `m + 2` so `π (m + 2)` is at pos 0 and `π 0 = 0` is at pos 1!
            let τ := π * (cyclicShift N) ^ (m + 2)
            have hτ_simp : s.IsSimpleWalk τ :=
              (s.isSimpleWalk_comp_dihedral π
                (pow_mem (cyclicShift_mem_dihedralSubgroup N) _)).mpr hsimp
            have hτ0 : τ ⟨0, by omega⟩ = π ⟨m + 2, by omega⟩ := by
              rw [Equiv.Perm.mul_apply]; congr 1; apply Fin.ext
              rw [cyclicShift_pow_val_d3]; simp [Nat.mod_eq_of_lt (by omega : m + 2 < N)]
            have hτ1 : τ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
              rw [Equiv.Perm.mul_apply, ← hπ0]; congr 1; apply Fin.ext
              rw [cyclicShift_pow_val_d3]; dsimp
              have h1N : (1 : Fin N).val = 1 := Fin.val_one m
              change (1 + (m + 2)) % N = 0
              have : 1 + (m + 2) = N := by omega
              rw [this, Nat.mod_self]
            have h3 := hU_pos π hπ ⟨m + 2, by omega⟩ (by change m + 2 ≠ 0; omega)
              (by change m + 2 ≠ _; omega) (by change m + 2 ≠ _; omega)
            exact hno_vert_before τ hτ_simp ⟨0, by omega⟩ (by change 0 + 1 < N; omega)
              (by rw [hτ0]; exact hUx' _ h3) (by rw [hτ0]; exact hUy' _ h3)
              (by rw [hτ1]; exact hd0_0) (by rw [hτ1]; exact hd0_neg)
          exact ⟨hp1_eq, hp2_eq⟩
        · refine ⟨1, 2, fun π hπ => ?_⟩
          have ⟨hS, hord⟩ := Finset.mem_filter.mp hπ
          have ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hS).2
          have hd1_neg : d1.2 < 0 := lt_of_le_of_ne hd1y fun h0 =>
            s.nonzero ⟨1, by omega⟩ (Prod.ext hd1_0 h0)
          have hp1_pos : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ0] at h1
            simp at h1
          have hp1_eq : (π.symm ⟨1, by omega⟩).val = 1 := by
            by_contra hne
            let k : Fin N :=
              ⟨(π.symm ⟨1, by omega⟩).val - 1, by have := (π.symm ⟨1, by omega⟩).isLt; omega⟩
            have hk_val : k.val = (π.symm ⟨1, by omega⟩).val - 1 := rfl
            have h3 := hU_pos π hπ k (by omega) (by omega) (by omega)
            have hk_lt : k.val + 1 < N := by have := (π.symm ⟨2, by omega⟩).isLt; omega
            have hk1 : (⟨k.val + 1, hk_lt⟩ : Fin N) = π.symm ⟨1, by omega⟩ :=
              Fin.ext (by change k.val + 1 = _; omega)
            exact hno_vert_before π hsimp k hk_lt (hUx' _ h3) (hUy' _ h3)
              (by rw [hk1, π.apply_symm_apply]; exact hd1_0)
              (by rw [hk1, π.apply_symm_apply]; exact hd1_neg)
          have hp2_eq : (π.symm ⟨2, by omega⟩).val = 2 := by
            by_contra hne
            have h3 := hU_pos π hπ ⟨2, by omega⟩ (by change 2 ≠ 0; omega)
              (by change 2 ≠ _; omega) (by change 2 ≠ _; omega)
            have hp1_f : (⟨1, by omega⟩ : Fin N) = π.symm ⟨1, by omega⟩ := Fin.ext hp1_eq.symm
            exact hno_vert_after π hsimp ⟨1, by omega⟩ (by change 1 + 1 < N; omega)
              (by rw [hp1_f, π.apply_symm_apply]; exact hd1_0)
              (by rw [hp1_f, π.apply_symm_apply]; exact hd1_neg)
              (hUx' _ h3) (hUy' _ h3)
          exact ⟨hp1_eq, hp2_eq⟩
      obtain ⟨p1, p2, hp_eq⟩ := hp_fixed
      -- When `(p₁, p₂)` is fixed, `π` is determined by its bijection on the remaining `m` slots
      have hcard_le : R1.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
        by_cases hneR : R1.Nonempty
        · obtain ⟨π₀, hπ₀⟩ := hneR
          have ⟨hp1₀, hp2₀⟩ := hp_eq π₀ hπ₀
          have hord₀ := (Finset.mem_filter.mp hπ₀).2
          have hp1_pos : 1 ≤ p1 := by
            have hπ₀0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₀).1).2.1
            by_contra h0; push Not at h0
            have he : π₀.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π₀.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ₀0] at h1
            simp at h1
          have hp2_lt : p2 < N := by rw [← hp2₀]; exact (π₀.symm ⟨2, by omega⟩).isLt
          have hp1_lt_p2 : p1 < p2 := by omega
          -- Map `i : Fin m` to the `i`-th slot outside `{0, p1, p2}`
          let slot : Fin m → Fin N := fun i =>
            if i.val < p1 - 1 then ⟨i.val + 1, by omega⟩
            else if i.val < p2 - 2 then ⟨i.val + 2, by omega⟩
            else ⟨i.val + 3, by omega⟩
          have hslot_inj : Function.Injective slot := fun i₁ i₂ h => by
            have hv := congrArg Fin.val h; dsimp only [slot] at hv
            by_cases h1 : i₁.val < p1 - 1 <;> by_cases h2 : i₂.val < p1 - 1
            · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega)
            · simp only [h1, h2, ↓reduceIte] at hv
              by_cases h2' : i₂.val < p2 - 2 <;>
                simp only [h2', ↓reduceIte] at hv <;> exact Fin.ext (by omega)
            · simp only [h1, h2, ↓reduceIte] at hv
              by_cases h1' : i₁.val < p2 - 2 <;>
                simp only [h1', ↓reduceIte] at hv <;> exact Fin.ext (by omega)
            · simp only [h1, h2, ↓reduceIte] at hv
              by_cases h1' : i₁.val < p2 - 2 <;> by_cases h2' : i₂.val < p2 - 2 <;>
                simp only [h1', h2', ↓reduceIte] at hv <;> exact Fin.ext (by omega)
          have hslot_ne :
              ∀ i : Fin m, (slot i).val ≠ 0 ∧ (slot i).val ≠ p1 ∧ (slot i).val ≠ p2 := by
            intro i; dsimp only [slot]
            by_cases h1 : i.val < p1 - 1
            · simp only [h1, ↓reduceIte]; omega
            · by_cases h2 : i.val < p2 - 2 <;> simp only [h1, h2, ↓reduceIte] <;> omega
          have hmk : ∀ π ∈ R1, ∃ σ : Equiv.Perm (Fin m),
              ∀ i : Fin m, (σ i).val = (π (slot i)).val - 3 := by
            intro π hπ
            have ⟨hp1π, hp2π⟩ := hp_eq π hπ
            let f : Fin m → Fin m := fun i =>
              ⟨(π (slot i)).val - 3, by have := (π (slot i)).isLt; omega⟩
            have hf_inj : Function.Injective f := fun i₁ i₂ h => by
              have hv := congrArg Fin.val h; dsimp [f] at hv
              have hne1 := hslot_ne i₁
              have hne2 := hslot_ne i₂
              have hg1 := hU_pos π hπ (slot i₁) hne1.1 (by omega) (by omega)
              have hg2 := hU_pos π hπ (slot i₂) hne2.1 (by omega) (by omega)
              exact hslot_inj (π.injective (Fin.ext (by omega)))
            exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun _ => rfl⟩
          choose σOf hσOf using hmk
          refine Finset.card_le_card_of_injOn (fun π => if h : π ∈ R1 then σOf π h else 1)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro π₁ h₁ π₂ h₂ heq
          have h₁' : π₁ ∈ R1 := Finset.mem_coe.mp h₁
          have h₂' : π₂ ∈ R1 := Finset.mem_coe.mp h₂
          simp only [dite_eq_left h₁', dite_eq_left h₂'] at heq
          have hπ₁0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).2.1
          have hπ₂0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).2.1
          have ⟨hp1₁, hp2₁⟩ := hp_eq π₁ h₁'
          have ⟨hp1₂, hp2₂⟩ := hp_eq π₂ h₂'
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj, hπ₁0, hπ₂0]
          · by_cases hj1 : j.val = p1
            · have hj1' : j = π₁.symm ⟨1, by omega⟩ := Fin.ext (by omega)
              have hj2' : j = π₂.symm ⟨1, by omega⟩ := Fin.ext (by omega)
              rw [hj1', π₁.apply_symm_apply, ← hj1', hj2', π₂.apply_symm_apply]
            · by_cases hj2 : j.val = p2
              · have hj1' : j = π₁.symm ⟨2, by omega⟩ := Fin.ext (by omega)
                have hj2' : j = π₂.symm ⟨2, by omega⟩ := Fin.ext (by omega)
                rw [hj1', π₁.apply_symm_apply, ← hj1', hj2', π₂.apply_symm_apply]
              · -- `j = slot i` for a unique `i : Fin m`
                have hex : ∃ i : Fin m, slot i = j := by
                  by_cases hlt1 : j.val < p1
                  · refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
                    dsimp [slot]; rw [ite_eq_left (by omega)]; dsimp; omega
                  · by_cases hlt2 : j.val < p2
                    · refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
                      dsimp [slot]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
                      dsimp; omega
                    · refine ⟨⟨j.val - 3, by omega⟩, Fin.ext ?_⟩
                      dsimp [slot]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                      dsimp; omega
                obtain ⟨i, rfl⟩ := hex
                have hv1 := hσOf π₁ h₁' i
                have hv2 := hσOf π₂ h₂' i
                rw [heq] at hv1
                have hne_i := hslot_ne i
                have hg1 := hU_pos π₁ h₁' (slot i) hne_i.1 (by omega) (by omega)
                have hg2 := hU_pos π₂ h₂' (slot i) hne_i.1 (by omega) (by omega)
                omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hneR]; simp
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard_le
      calc R1.card ≤ m.factorial := hcard_le
        _ = 1 * m.factorial := (one_mul _).symm
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
    · -- Case B: `0 < d0.1 ∧ 0 < d1.1` (strict horizontal ordering `0 < xA < xB`)
      push Not at hdeg
      have hd0x_pos : 0 < d0.1 := lt_of_le_of_ne hd0x (Ne.symm hdeg.1)
      have hd1x_pos : 0 < d1.1 := lt_of_le_of_ne hd1x (Ne.symm hdeg.2)
      let xA : ℝ := d0.1
      let xB : ℝ := d0.1 + d1.1
      have hxB_pos : 0 < xB := by dsimp [xB]; linarith
      let t : ℝ := xA / xB
      have ht_pos : 0 < t := div_pos hd0x_pos hxB_pos
      have ht_lt1 : t < 1 := by rw [div_lt_one hxB_pos]; dsimp [xA, xB]; linarith
      let Θb : ℝ := (1 - t) * H + (1 - t) * d0.2 - t * d1.2
      let Θc : ℝ := -t * d2.2 - d0.2
      have hΘ_sum : Θb + Θc = H := by
        dsimp [Θb, Θc]; linarith [show t * (d0.2 + d1.2 + d2.2 + H) = 0 by rw [hsum_y, mul_zero]]
      -- Helper: waypoint coordinates for `π ∈ R1`
      have hwp_coords : ∀ (π : Equiv.Perm (Fin N)) (hπ : π ∈ R1),
          let p1 := (π.symm ⟨1, by omega⟩).val
          let p2 := (π.symm ⟨2, by omega⟩).val
          (∀ k : ℕ, 1 ≤ k → k ≤ p1 → (s.waypoint π k).1 = xA) ∧
          (∀ k : ℕ, p1 + 1 ≤ k → k ≤ p2 → (s.waypoint π k).1 = xB) ∧
          (∀ k : ℕ, p2 + 1 ≤ k → k ≤ N → (s.waypoint π k).1 = 0) := by
        intro π hπ
        have hπ0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2.1
        have hord := (Finset.mem_filter.mp hπ).2
        have hp1_pos' : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have h1 := π.apply_symm_apply ⟨1, by omega⟩
          rw [he, hπ0] at h1
          simp at h1
        have hstep_x : ∀ i : Fin N,
            (s.steps (π i)).1 =
              (if i.val = 0 then d0.1 else 0) +
              (if i.val = (π.symm ⟨1, by omega⟩).val then d1.1 else 0) +
              (if i.val = (π.symm ⟨2, by omega⟩).val then d2.1 else 0) := fun i => by
          by_cases h0 : i.val = 0
          · have h1 : i.val ≠ (π.symm ⟨1, by omega⟩).val := by omega
            have h2 : i.val ≠ (π.symm ⟨2, by omega⟩).val := by omega
            rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
            have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hπ0]
          · by_cases h1 : i.val = (π.symm ⟨1, by omega⟩).val
            · have h2 : i.val ≠ (π.symm ⟨2, by omega⟩).val := by omega
              rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, zero_add, add_zero]
              have : i = π.symm ⟨1, by omega⟩ := Fin.ext h1; rw [this, π.apply_symm_apply]
            · by_cases h2 : i.val = (π.symm ⟨2, by omega⟩).val
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, zero_add, zero_add]
                have : i = π.symm ⟨2, by omega⟩ := Fin.ext h2; rw [this, π.apply_symm_apply]
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
                exact hUx' _ (hU_pos π hπ i h0 h1 h2)
        have hwp_sum : ∀ k : ℕ, k ≤ N →
            (s.waypoint π k).1 =
              (if 0 < k then d0.1 else 0) +
              (if (π.symm ⟨1, by omega⟩).val < k then d1.1 else 0) +
              (if (π.symm ⟨2, by omega⟩).val < k then d2.1 else 0) := by
          intro k hk
          have hstep_ind : ∀ (c : ℕ) (v : ℝ),
              (if c < k then v else 0) =
                ∑ i : Fin N with i.val < k, if i.val = c then v else 0 := fun c v => by
            by_cases hck : c < k
            · rw [ite_eq_left hck, Finset.sum_eq_single (⟨c, by omega⟩ : Fin N)]
              · simp
              · intro j _ hj; rw [ite_eq_right]; intro heq; exact hj (Fin.ext heq)
              · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))
            · rw [ite_eq_right hck, Finset.sum_eq_zero]
              intro j hj; rw [ite_eq_right]; have := (Finset.mem_filter.mp hj).2; omega
          rw [StepList.waypoint, Prod.fst_sum]
          calc ∑ i : Fin N with i.val < k, (s.steps (π i)).1
              = ∑ i : Fin N with i.val < k,
                  ((if i.val = 0 then d0.1 else 0) +
                   (if i.val = (π.symm ⟨1, by omega⟩).val then d1.1 else 0) +
                   (if i.val = (π.symm ⟨2, by omega⟩).val then d2.1 else 0)) :=
                Finset.sum_congr rfl fun i _ => hstep_x i
            _ = (∑ i : Fin N with i.val < k, if i.val = 0 then d0.1 else 0) +
                (∑ i : Fin N with i.val < k,
                  if i.val = (π.symm ⟨1, by omega⟩).val then d1.1 else 0) +
                (∑ i : Fin N with i.val < k,
                  if i.val = (π.symm ⟨2, by omega⟩).val then d2.1 else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = _ := by rw [← hstep_ind, ← hstep_ind, ← hstep_ind]
        refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · rw [hwp_sum k (by have := (π.symm ⟨2, by omega⟩).isLt; omega)]
          have h1 : 0 < k := by omega
          have h2 : ¬ (π.symm ⟨1, by omega⟩).val < k := by omega
          have h3 : ¬ (π.symm ⟨2, by omega⟩).val < k := by omega
          simp only [h1, h2, h3, ↓reduceIte, add_zero]; rfl
        · rw [hwp_sum k (by have := (π.symm ⟨2, by omega⟩).isLt; omega)]
          have h1 : 0 < k := by omega
          have h2 : (π.symm ⟨1, by omega⟩).val < k := by omega
          have h3 : ¬ (π.symm ⟨2, by omega⟩).val < k := by omega
          simp only [h1, h2, h3, ↓reduceIte, add_zero]; rfl
        · rw [hwp_sum k hk2]
          have h1 : 0 < k := by omega
          have h2 : (π.symm ⟨1, by omega⟩).val < k := by omega
          have h3 : (π.symm ⟨2, by omega⟩).val < k := by omega
          simp only [h1, h2, h3, ↓reduceIte]; exact hsum_x
      -- Sublemma 2a: For every `π ∈ R1`, either `b = 0` (`p₂ = p₁ + 1`) or `c = 0` (`p₂ = m + 2`)
      have hbc_zero : ∀ π ∈ R1,
          (π.symm ⟨2, by omega⟩).val = (π.symm ⟨1, by omega⟩).val + 1 ∨
          (π.symm ⟨2, by omega⟩).val = m + 2 := by
        intro π hπ
        by_contra hboth; push Not at hboth
        have hS := (Finset.mem_filter.mp hπ).1
        have hπ0 := (Finset.mem_filter.mp hS).2.1
        have hsimp := (Finset.mem_filter.mp hS).2.2
        have hord := (Finset.mem_filter.mp hπ).2
        let p1 := (π.symm ⟨1, by omega⟩).val
        let p2 := (π.symm ⟨2, by omega⟩).val
        have hp1_pos : 1 ≤ p1 := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change p1 = 0; omega)
          have h1 := π.apply_symm_apply ⟨1, by omega⟩
          rw [he, hπ0] at h1
          simp at h1
        have hb_pos : p1 + 1 < p2 := by omega
        have hc_pos : p2 + 1 < N := by have := (π.symm ⟨2, by omega⟩).isLt; omega
        have ⟨hwpA, hwpB, hwpC⟩ := hwp_coords π hπ
        -- `Y(B) > 0` and `Y(C) > 0`
        have hYB_pos : (s.waypoint π (p1 + 1)).2 < (s.waypoint π p2).2 := by
          have hdiff : (s.waypoint π p2).2 - (s.waypoint π (p1 + 1)).2 =
              ∑ i : Fin N with p1 + 1 ≤ i.val ∧ i.val < p2, (s.steps (π i)).2 := by
            unfold StepList.waypoint
            rw [Prod.snd_sum, Prod.snd_sum]
            have hsub : (Finset.univ.filter fun i : Fin N => i.val < p2) =
                (Finset.univ.filter fun i : Fin N => i.val < p1 + 1) ∪
                (Finset.univ.filter fun i : Fin N => p1 + 1 ≤ i.val ∧ i.val < p2) := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [hsub, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega)]
            ring
          have hpos : 0 < ∑ i : Fin N with p1 + 1 ≤ i.val ∧ i.val < p2, (s.steps (π i)).2 := by
            refine Finset.sum_pos (fun i hi => ?_)
              ⟨⟨p1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
            exact hUy' _ (hU_pos π hπ i (by omega) (by omega) (by omega))
          linarith
        have hYC_pos : (s.waypoint π (p2 + 1)).2 < 0 := by
          have hdiff : 0 - (s.waypoint π (p2 + 1)).2 =
              ∑ i : Fin N with p2 + 1 ≤ i.val, (s.steps (π i)).2 := by
            have hN0 : (s.waypoint π N).2 = 0 := by rw [s.waypoint_self]; rfl
            rw [← hN0]; unfold StepList.waypoint
            rw [Prod.snd_sum, Prod.snd_sum]
            have hsub : (Finset.univ.filter fun i : Fin N => i.val < N) =
                (Finset.univ.filter fun i : Fin N => i.val < p2 + 1) ∪
                (Finset.univ.filter fun i : Fin N => p2 + 1 ≤ i.val) := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              have := i.isLt; omega
            rw [hsub, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
            ring
          have hpos : 0 < ∑ i : Fin N with p2 + 1 ≤ i.val, (s.steps (π i)).2 := by
            refine Finset.sum_pos (fun i hi => ?_)
              ⟨⟨p2 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            have hi1 := (Finset.mem_filter.mp hi).2
            exact hUy' _ (hU_pos π hπ i (by omega) (by omega) (by omega))
          linarith
        -- Define `g(u) = (walk π u).2 - y_d3((walk π u).1)` on `[0, p1 + 1]`
        let yS := (s.waypoint π p2).2
        let yE := (s.waypoint π (p2 + 1)).2
        let yD3 : ℝ → ℝ := fun x => (1 - x / xB) * yE + (x / xB) * yS
        let g : ℝ → ℝ := fun u => (s.walk π u).2 - yD3 (s.walk π u).1
        have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) ((p1 + 1 : ℕ) : ℝ)) := by
          have hc1 := continuous_fst.comp (s.continuous_walk π)
          have hc2 := continuous_snd.comp (s.continuous_walk π)
          exact (hc2.sub (((continuous_const.sub (hc1.div_const xB)).mul continuous_const).add
            ((hc1.div_const xB).mul continuous_const))).continuousOn
        have hg0 : 0 < g 0 := by
          simp only [g, yD3, s.walk_zero π, Prod.fst_zero, Prod.snd_zero, zero_div, sub_zero,
            one_mul, zero_mul, add_zero]
          linarith
        have hgp1 : g ((p1 + 1 : ℕ) : ℝ) < 0 := by
          have hwp_p1 : s.walk π ((p1 + 1 : ℕ) : ℝ) = s.waypoint π (p1 + 1) :=
            s.walk_nat π (by omega)
          have hx_p1 : (s.waypoint π (p1 + 1)).1 = xB := hwpB (p1 + 1) le_rfl (by omega)
          simp only [g, yD3, hwp_p1, hx_p1, div_self (ne_of_gt hxB_pos), sub_self, zero_mul,
            one_mul, zero_add]
          linarith
        have h0_mem : (0 : ℝ) ∈ Set.Icc (g ((p1 + 1 : ℕ) : ℝ)) (g 0) :=
          ⟨le_of_lt hgp1, le_of_lt hg0⟩
        obtain ⟨u₀, hu₀, hgu₀⟩ :=
          intermediate_value_Icc' (Nat.cast_nonneg (p1 + 1)) hg_cont h0_mem
        have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 (fun h => by rw [← h] at hgu₀; linarith)
        have hu₀_lt : u₀ < ((p1 + 1 : ℕ) : ℝ) :=
          lt_of_le_of_ne hu₀.2 (fun h => by rw [h] at hgu₀; linarith)
        -- Show `(s.walk π u₀).1 ∈ [0, xB]` (since `x` is in `[0, xB]` throughout `[0, p1 + 1]`)
        have hx₀_mem : (s.walk π u₀).1 ∈ Set.Icc (0 : ℝ) xB := by
          set k : ℕ := Nat.floor u₀
          have hk_lt : k < p1 + 1 := by exact_mod_cast (Nat.floor_lt hu₀.1).mpr hu₀_lt
          have hu_k : u₀ ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
            ⟨Nat.floor_le hu₀.1, le_of_lt (Nat.lt_floor_add_one u₀)⟩
          rw [s.walk_eq_on_Icc π ⟨k, by omega⟩ hu_k, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have hfrac_nn : 0 ≤ u₀ - (k : ℝ) := sub_nonneg.mpr hu_k.1
          have hfrac_le : u₀ - (k : ℝ) ≤ 1 := by linarith [hu_k.2]
          by_cases hk0 : k = 0
          · have hk0' : (⟨k, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk0']; simp only [s.waypoint_zero, Prod.fst_zero, zero_add, hπ0]
            rw [hk0] at hfrac_nn hfrac_le
            have h0x : (s.steps ⟨0, by omega⟩).1 = d0.1 := rfl
            rw [h0x]; exact ⟨mul_nonneg hfrac_nn hd0x, by dsimp [xB]; nlinarith⟩
          · by_cases hkp1 : k = p1
            · have hwk : (s.waypoint π k).1 = xA := by rw [hkp1]; exact hwpA p1 hp1_pos le_rfl
              have hπk : π ⟨k, by omega⟩ = ⟨1, by omega⟩ := by
                have : (⟨k, by omega⟩ : Fin N) = π.symm ⟨1, by omega⟩ := Fin.ext hkp1
                rw [this, π.apply_symm_apply]
              have h1x : (s.steps ⟨1, by omega⟩).1 = d1.1 := rfl
              rw [hwk, hπk, h1x]; dsimp [xA, xB]; exact ⟨by nlinarith, by nlinarith⟩
            · have hwk : (s.waypoint π k).1 = xA := hwpA k (by omega) (by omega)
              have h3 := hU_pos π hπ ⟨k, by omega⟩ (by change k ≠ 0; omega)
                (by change k ≠ p1; omega) (by change k ≠ p2; omega)
              rw [hwk, hUx' _ h3, mul_zero, add_zero]
              dsimp [xA, xB]; exact ⟨hd0x, by linarith⟩
        -- Point on `d₃` at time `v₀ = p2 + (1 - (walk π u₀).1 / xB) ∈ [p2, p2 + 1]`
        let r₀ : ℝ := 1 - (s.walk π u₀).1 / xB
        have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · dsimp [r₀]; rw [sub_nonneg, div_le_one hxB_pos]; exact hx₀_mem.2
          · dsimp [r₀]; have : 0 ≤ (s.walk π u₀).1 / xB := div_nonneg hx₀_mem.1 (le_of_lt hxB_pos)
            linarith
        let v₀ : ℝ := (p2 : ℝ) + r₀
        have hv₀_mem : v₀ ∈ Set.Icc (p2 : ℝ) ((p2 : ℝ) + 1) :=
          ⟨by dsimp [v₀]; linarith [hr₀_mem.1], by dsimp [v₀]; linarith [hr₀_mem.2]⟩
        have hwalk_v₀ : s.walk π v₀ = s.walk π u₀ := by
          rw [s.walk_eq_on_Icc π ⟨p2, by omega⟩ hv₀_mem]
          have hπp2 : π ⟨p2, by omega⟩ = ⟨2, by omega⟩ := by
            have : (⟨p2, by omega⟩ : Fin N) = π.symm ⟨2, by omega⟩ := Fin.ext rfl
            rw [this, π.apply_symm_apply]
          have hwp_p2x : (s.waypoint π p2).1 = xB := hwpB p2 (by omega) le_rfl
          have hd2y_eq : d2.2 = yE - yS := by
            have := s.waypoint_succ π ⟨p2, by omega⟩
            rw [hπp2] at this
            have := congrArg Prod.snd this
            simp only [Prod.snd_add] at this
            dsimp [yE, yS, d2]; linarith
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hwp_p2x, hπp2, v₀, r₀]
            have hd2x_eq : d2.1 = -xB := by dsimp [xB]; linarith
            change xB + ((p2 : ℝ) + (1 - (s.walk π u₀).1 / xB) - (p2 : ℝ)) * d2.1 = (s.walk π u₀).1
            rw [hd2x_eq]; field_simp [ne_of_gt hxB_pos]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hπp2, v₀, r₀]
            change yS + ((p2 : ℝ) + (1 - (s.walk π u₀).1 / xB) - (p2 : ℝ)) * d2.2 = (s.walk π u₀).2
            rw [hd2y_eq]
            have hg0' : (s.walk π u₀).2 = (1 - (s.walk π u₀).1 / xB) * yE +
                ((s.walk π u₀).1 / xB) * yS := sub_eq_zero.mp hgu₀
            rw [hg0']; ring
        have hu₀_lt_N : u₀ < (N : ℝ) :=
          lt_of_lt_of_le hu₀_lt (by exact_mod_cast (by omega : p1 + 1 ≤ N))
        have hv₀_le_N : v₀ ≤ (N : ℝ) :=
          le_trans hv₀_mem.2 (by exact_mod_cast (by omega : p2 + 1 ≤ N))
        have hu₀_ne_v₀ : u₀ ≠ v₀ := ne_of_lt (lt_of_lt_of_le hu₀_lt
          (le_trans (by exact_mod_cast (by omega : p1 + 1 ≤ p2)) hv₀_mem.1))
        exact not_isSimpleWalk_of_eq_walk s π hsimp ⟨hu₀.1, le_of_lt hu₀_lt_N⟩
          ⟨le_trans (Nat.cast_nonneg p2) hv₀_mem.1, hv₀_le_N⟩ hu₀_pos hu₀_lt_N hu₀_ne_v₀
          hwalk_v₀.symm
      -- Sublemma 2b & 2c: Thresholds for `b = 0` (`Y(A) < Θb`) and `c = 0` (`Y(A) < Θc`)
      -- Note: for any `π ∈ R1`, `Y(A) := (s.waypoint π p1).2 - d0.2`
      have hA_cover : ∀ (π : Equiv.Perm (Fin N)) (hπ : π ∈ R1) (yval : ℝ),
          d0.2 ≤ yval → yval ≤ (s.waypoint π (π.symm ⟨1, by omega⟩).val).2 →
          ∃ u ∈ Set.Icc (1 : ℝ) (((π.symm ⟨1, by omega⟩).val : ℕ) : ℝ),
            s.walk π u = (xA, yval) := by
        intro π hπ yval hlo hhi
        have hπ0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2.1
        have hord := (Finset.mem_filter.mp hπ).2
        let p1 := (π.symm ⟨1, by omega⟩).val
        have hp1_pos : 1 ≤ p1 := by
          by_contra h0; push Not at h0
          have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change p1 = 0; omega)
          have h1 := π.apply_symm_apply ⟨1, by omega⟩
          rw [he, hπ0] at h1
          simp at h1
        have hp1_le : p1 ≤ N := by have := (π.symm ⟨1, by omega⟩).isLt; omega
        have hcont : ContinuousOn (fun u => (s.walk π u).2) (Set.Icc (1 : ℝ) (p1 : ℝ)) :=
          (continuous_snd.comp (s.continuous_walk π)).continuousOn
        have h1_val : (s.walk π 1).2 = d0.2 := by
          have : s.walk π ((1 : ℕ) : ℝ) = s.waypoint π 1 := s.walk_nat π (by omega)
          have hwp1 : s.waypoint π 1 = d0 := by
            have := s.waypoint_succ π ⟨0, by omega⟩
            simp only [s.waypoint_zero, zero_add, hπ0] at this; exact this
          simpa [hwp1] using congrArg Prod.snd this
        have hp1_val : (s.walk π (p1 : ℝ)).2 = (s.waypoint π p1).2 := by
          rw [s.walk_nat π hp1_le]
        have hmem : yval ∈ Set.Icc (s.walk π 1).2 (s.walk π (p1 : ℝ)).2 := by
          rw [h1_val, hp1_val]; exact ⟨hlo, hhi⟩
        obtain ⟨u, hu, huy⟩ := intermediate_value_Icc (by exact_mod_cast hp1_pos) hcont hmem
        have ⟨hwpA, _, _⟩ := hwp_coords π hπ
        have hux : (s.walk π u).1 = xA := by
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · rw [s.walk_nat π hp1_le]; exact hwpA p1 hp1_pos le_rfl
          · set k : ℕ := Nat.floor u
            have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hu.1)
            have hk_lt : k < p1 := by
              exact_mod_cast (Nat.floor_lt (le_trans zero_le_one hu.1)).mpr hlt
            have hu_k : u ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
              ⟨Nat.floor_le (le_trans zero_le_one hu.1), le_of_lt (Nat.lt_floor_add_one u)⟩
            rw [s.walk_eq_on_Icc π ⟨k, by omega⟩ hu_k, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
              hwpA k hk_ge1 (le_of_lt hk_lt)]
            have h3 := hU_pos π hπ ⟨k, by omega⟩ (by change k ≠ 0; omega)
              (by change k ≠ p1; omega) (by change k ≠ _; omega)
            rw [hUx' _ h3, mul_zero, add_zero]
        exact ⟨u, hu, Prod.ext hux huy⟩
      -- Evaluate `walk π (p2 + (1 - t))` (strict interior point of `d₃` at `x = xA`)
      have hd3_at_xA : ∀ (π : Equiv.Perm (Fin N)) (hπ : π ∈ R1),
          let p2 := (π.symm ⟨2, by omega⟩).val
          s.walk π ((p2 : ℝ) + (1 - t)) =
            (xA, (s.waypoint π p2).2 + (1 - t) * d2.2) := by
        intro π hπ
        have hord := (Finset.mem_filter.mp hπ).2
        let p2 := (π.symm ⟨2, by omega⟩).val
        have hp2_lt : p2 < N := (π.symm ⟨2, by omega⟩).isLt
        have hv_mem : (p2 : ℝ) + (1 - t) ∈ Set.Icc (p2 : ℝ) ((p2 : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        dsimp only
        rw [s.walk_eq_on_Icc π ⟨p2, hp2_lt⟩ hv_mem]
        have hπp2 : π ⟨p2, hp2_lt⟩ = ⟨2, by omega⟩ := by
          have : (⟨p2, hp2_lt⟩ : Fin N) = π.symm ⟨2, by omega⟩ := Fin.ext rfl
          rw [this, π.apply_symm_apply]
        have ⟨_, hwpB, _⟩ := hwp_coords π hπ
        have hxB_eq : (s.waypoint π p2).1 = xB := hwpB p2 (by omega) le_rfl
        have hd2x_eq : d2.1 = -xB := by dsimp [xB]; linarith
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hxB_eq, hπp2]
          change xB + ((p2 : ℝ) + (1 - t) - (p2 : ℝ)) * d2.1 = xA
          rw [hd2x_eq]; dsimp [t]; field_simp [ne_of_gt hxB_pos]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hπp2]
          change (s.waypoint π p2).2 + ((p2 : ℝ) + (1 - t) - (p2 : ℝ)) * d2.2 =
            (s.waypoint π p2).2 + (1 - t) * d2.2
          ring
      have hthresh_b : ∀ π ∈ R1,
          (π.symm ⟨2, by omega⟩).val = (π.symm ⟨1, by omega⟩).val + 1 →
          (s.waypoint π (π.symm ⟨1, by omega⟩).val).2 - d0.2 < Θb := by
        intro π hπ hb0
        have hsimp := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2.2
        let p1 := (π.symm ⟨1, by omega⟩).val
        let p2 := (π.symm ⟨2, by omega⟩).val
        have hwp_p2 : (s.waypoint π p2).2 = (s.waypoint π p1).2 + d1.2 := by
          have hp1_lt : p1 < N := (π.symm ⟨1, by omega⟩).isLt
          have hπp1 : π ⟨p1, hp1_lt⟩ = ⟨1, by omega⟩ := by
            have : (⟨p1, hp1_lt⟩ : Fin N) = π.symm ⟨1, by omega⟩ := Fin.ext rfl
            rw [this, π.apply_symm_apply]
          have := congrArg Prod.snd (s.waypoint_succ π ⟨p1, hp1_lt⟩)
          rw [hπp1] at this; dsimp [p2]; rw [hb0]; exact this
        let y3 := (s.waypoint π p2).2 + (1 - t) * d2.2
        have hy3_hi : y3 ≤ (s.waypoint π p1).2 := by
          dsimp [y3]; rw [hwp_p2]; nlinarith
        by_contra hge; push Not at hge
        have hy3_lo : d0.2 ≤ y3 := by
          change (1 - t) * H + (1 - t) * d0.2 - t * d1.2 ≤ (s.waypoint π p1).2 - d0.2 at hge
          dsimp [y3]; rw [hwp_p2]
          have : (1 - t) * (d0.2 + d1.2 + d2.2 + H) = 0 := by rw [hsum_y, mul_zero]
          linarith
        obtain ⟨u, hu, hwalku⟩ := hA_cover π hπ y3 hy3_lo hy3_hi
        have hwalkv := hd3_at_xA π hπ
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hp1_lt : p1 < N := (π.symm ⟨1, by omega⟩).isLt
        have hu_lt : u < (N : ℝ) := lt_of_le_of_lt hu.2 (by exact_mod_cast hp1_lt)
        have hv_mem : (p2 : ℝ) + (1 - t) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
          ⟨by have h0p2 : (0 : ℝ) ≤ (p2 : ℝ) := Nat.cast_nonneg p2; linarith,
           by have : ((p2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (by have := (π.symm ⟨2, by omega⟩).isLt; omega : p2 + 1 ≤ N)
              push_cast at this; linarith⟩
        have hu_ne_v : u ≠ (p2 : ℝ) + (1 - t) := by
          have : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast (by omega : p1 < p2)
          linarith [hu.2]
        exact not_isSimpleWalk_of_eq_walk s π hsimp ⟨le_of_lt hu_pos, le_of_lt hu_lt⟩ hv_mem
          hu_pos hu_lt hu_ne_v (hwalku.trans hwalkv.symm)
      have hthresh_c : ∀ π ∈ R1,
          (π.symm ⟨2, by omega⟩).val = m + 2 →
          (s.waypoint π (π.symm ⟨1, by omega⟩).val).2 - d0.2 < Θc := by
        intro π hπ hc0
        have hsimp := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2.2
        let p1 := (π.symm ⟨1, by omega⟩).val
        let p2 := (π.symm ⟨2, by omega⟩).val
        have hwp_p2 : (s.waypoint π p2).2 = -d2.2 := by
          have hp2_lt : p2 < N := (π.symm ⟨2, by omega⟩).isLt
          have hπp2 : π ⟨p2, hp2_lt⟩ = ⟨2, by omega⟩ := by
            have : (⟨p2, hp2_lt⟩ : Fin N) = π.symm ⟨2, by omega⟩ := Fin.ext rfl
            rw [this, π.apply_symm_apply]
          have := congrArg Prod.snd (s.waypoint_succ π ⟨p2, hp2_lt⟩)
          have hsucc : p2 + 1 = N := by dsimp [p2, N]; omega
          rw [hsucc, s.waypoint_self, Prod.snd_zero, Prod.snd_add, hπp2] at this
          change (s.waypoint π p2).2 = -(s.steps ⟨2, by omega⟩).2; linarith
        let y3 := (s.waypoint π p2).2 + (1 - t) * d2.2
        have hy3_eq : y3 = -t * d2.2 := by dsimp [y3]; rw [hwp_p2]; ring
        have hy3_lo : d0.2 ≤ y3 := by rw [hy3_eq]; nlinarith
        by_contra hge; push Not at hge
        have hy3_hi : y3 ≤ (s.waypoint π p1).2 := by
          change -t * d2.2 - d0.2 ≤ (s.waypoint π p1).2 - d0.2 at hge
          rw [hy3_eq]; linarith
        obtain ⟨u, hu, hwalku⟩ := hA_cover π hπ y3 hy3_lo hy3_hi
        have hwalkv := hd3_at_xA π hπ
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hp1_lt : p1 < N := (π.symm ⟨1, by omega⟩).isLt
        have hu_lt : u < (N : ℝ) := lt_of_le_of_lt hu.2 (by exact_mod_cast hp1_lt)
        have hv_mem : (p2 : ℝ) + (1 - t) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
          ⟨by have h0p2 : (0 : ℝ) ≤ (p2 : ℝ) := Nat.cast_nonneg p2; linarith,
           by have : ((p2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (by have := (π.symm ⟨2, by omega⟩).isLt; omega : p2 + 1 ≤ N)
              push_cast at this; linarith⟩
        have hu_ne_v : u ≠ (p2 : ℝ) + (1 - t) := by
          have hord := (Finset.mem_filter.mp hπ).2
          have : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast hord
          linarith [hu.2]
        exact not_isSimpleWalk_of_eq_walk s π hsimp ⟨le_of_lt hu_pos, le_of_lt hu_lt⟩ hv_mem
          hu_pos hu_lt hu_ne_v (hwalku.trans hwalkv.symm)
      -- Split `R1 = R_b ∪ R_c` and inject into `{prefSum < Θb}` and `{prefSum < Θc}`
      let Rb := R1.filter fun π => (π.symm ⟨2, by omega⟩).val = (π.symm ⟨1, by omega⟩).val + 1
      let Rc := R1.filter fun π => (π.symm ⟨2, by omega⟩).val = m + 2
      have hR1_sub : R1 ⊆ Rb ∪ Rc := fun π hπ => by
        rw [Finset.mem_union]
        rcases hbc_zero π hπ with hb | hc
        · exact Or.inl (Finset.mem_filter.mpr ⟨hπ, hb⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hπ, hc⟩)
      -- Helper: extract `(a, σ)` from any `π ∈ R1` with `b = 0` or `c = 0`
      have hRb_le : Rb.card ≤ (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
          prefSum y p.2 p.1.val < Θb).card := by
        have hmk : ∀ π ∈ Rb, ∃ (a : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
            a.val = (π.symm ⟨1, by omega⟩).val - 1 ∧
            (∀ i : Fin m, (σ i).val =
              if i.val < a.val then (π ⟨i.val + 1, by omega⟩).val - 3
              else (π ⟨i.val + 3, by omega⟩).val - 3) ∧
            prefSum y σ a.val < Θb := by
          intro π hπ
          have ⟨hπR1, hb0⟩ := Finset.mem_filter.mp hπ
          have hπ0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπR1).1).2.1
          let p1 := (π.symm ⟨1, by omega⟩).val
          have hp1_pos : 1 ≤ p1 := by
            by_contra h0; push Not at h0
            have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change p1 = 0; omega)
            have h1 := π.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ0] at h1; simp at h1
          have hp1_le : p1 - 1 ≤ m := by have := (π.symm ⟨2, by omega⟩).isLt; omega
          let a : Fin (m + 1) := ⟨p1 - 1, by omega⟩
          let slot : Fin m → Fin N := fun i =>
            if i.val < a.val then ⟨i.val + 1, by omega⟩ else ⟨i.val + 3, by omega⟩
          have ha_val : a.val = p1 - 1 := rfl
          have hslot_inj : Function.Injective slot := fun i₁ i₂ h => by
            have hv := congrArg Fin.val h; dsimp only [slot] at hv
            by_cases h1 : i₁.val < a.val <;> by_cases h2 : i₂.val < a.val <;>
              simp only [h1, h2, ↓reduceIte] at hv <;> exact Fin.ext (by omega)
          have hslot_U : ∀ i : Fin m, 3 ≤ (π (slot i)).val := fun i => by
            have hs_ne : (slot i).val ≠ 0 ∧ (slot i).val ≠ p1 ∧
                (slot i).val ≠ (π.symm ⟨2, by omega⟩).val := by
              dsimp only [slot]
              by_cases h1 : i.val < a.val <;> simp only [h1, ↓reduceIte] <;> omega
            exact hU_pos π hπR1 (slot i) hs_ne.1 hs_ne.2.1 hs_ne.2.2
          let f : Fin m → Fin m := fun i =>
            ⟨(π (slot i)).val - 3, by have := (π (slot i)).isLt; omega⟩
          have hf_inj : Function.Injective f := fun i₁ i₂ h => by
            have hv := congrArg Fin.val h; dsimp [f] at hv
            have hg1 := hslot_U i₁; have hg2 := hslot_U i₂
            exact hslot_inj (π.injective (Fin.ext (by omega)))
          let σ : Equiv.Perm (Fin m) :=
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          have hpref_eq : prefSum y σ a.val = (s.waypoint π p1).2 - d0.2 := by
            unfold prefSum StepList.waypoint
            rw [Prod.snd_sum]
            have hsplit : (Finset.univ.filter fun j : Fin N => j.val < p1) =
                insert ⟨0, by omega⟩
                  (Finset.univ.filter fun j : Fin N => 1 ≤ j.val ∧ j.val < p1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hsplit, Finset.sum_insert (by simp), hπ0]
            have hbij : ∑ i : Fin m with i.val < a.val, y (σ i) =
                ∑ j : Fin N with 1 ≤ j.val ∧ j.val < p1, (s.steps (π j)).2 := by
              refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
              · intro i hi
                have hilt := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a] at hilt ⊢; omega⟩
              · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a]; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have hilt := (Finset.mem_filter.mp hi).2
                have h3 := hslot_U i
                have hσ_val : (σ i).val = (π ⟨i.val + 1, by omega⟩).val - 3 := by
                  change (π (slot i)).val - 3 = _; dsimp [slot]; simp [hilt]
                have hidx : (⟨3 + (σ i).val, by omega⟩ : Fin N) = π ⟨i.val + 1, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [hσ_val]
                  have hslot_eq : slot i = ⟨i.val + 1, by omega⟩ := by dsimp [slot]; simp [hilt]
                  rw [hslot_eq] at h3; omega
                dsimp [y]; rw [hidx]
            rw [hbij]; dsimp [d0]; ring
          refine ⟨a, σ, rfl, fun i => ?_, hpref_eq.symm ▸ hthresh_b π hπR1 hb0⟩
          change (π (slot i)).val - 3 = _
          dsimp [slot]; split_ifs <;> rfl
        choose aOf σOf haOf hσOf hltOf using hmk
        refine Finset.card_le_card_of_injOn
          (fun π => if h : π ∈ Rb then (aOf π h, σOf π h) else (0, 1)) ?_ ?_
        · intro π hπ
          have hπ' : π ∈ Rb := Finset.mem_coe.mp hπ
          rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hπ']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltOf π hπ'⟩
        · intro π₁ h₁ π₂ h₂ heq
          have h₁' : π₁ ∈ Rb := Finset.mem_coe.mp h₁
          have h₂' : π₂ ∈ Rb := Finset.mem_coe.mp h₂
          simp only [dite_eq_left h₁', dite_eq_left h₂', Prod.mk.injEq] at heq
          obtain ⟨heqa, heqσ⟩ := heq
          have ⟨hR₁, hb₁⟩ := Finset.mem_filter.mp h₁'
          have ⟨hR₂, hb₂⟩ := Finset.mem_filter.mp h₂'
          have hπ₁0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁).1).2.1
          have hπ₂0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂).1).2.1
          have hp1₁_pos : 1 ≤ (π₁.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π₁.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π₁.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ₁0] at h1
            simp at h1
          have hp1₂_pos : 1 ≤ (π₂.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π₂.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π₂.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ₂0] at h1
            simp at h1
          have hp1_eq : (π₁.symm ⟨1, by omega⟩).val = (π₂.symm ⟨1, by omega⟩).val := by
            have := congrArg Fin.val heqa; rw [haOf π₁ h₁', haOf π₂ h₂'] at this; omega
          have hp2_eq : (π₁.symm ⟨2, by omega⟩).val = (π₂.symm ⟨2, by omega⟩).val := by omega
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj, hπ₁0, hπ₂0]
          · by_cases hj1 : j.val = (π₁.symm ⟨1, by omega⟩).val
            · have hj1' : π₁ j = ⟨1, by omega⟩ := by
                have h' : j = π₁.symm ⟨1, by omega⟩ := Fin.ext hj1
                rw [h', π₁.apply_symm_apply]
              have hj2' : π₂ j = ⟨1, by omega⟩ := by
                have h' : j = π₂.symm ⟨1, by omega⟩ := Fin.ext (by omega)
                rw [h', π₂.apply_symm_apply]
              rw [hj1', hj2']
            · by_cases hj2 : j.val = (π₁.symm ⟨2, by omega⟩).val
              · have hj1' : π₁ j = ⟨2, by omega⟩ :=
                  (congrArg π₁ (Fin.ext hj2 : j = π₁.symm ⟨2, by omega⟩)).trans
                    (π₁.apply_symm_apply _)
                have hj2' : π₂ j = ⟨2, by omega⟩ :=
                  (congrArg π₂ (Fin.ext (by omega) : j = π₂.symm ⟨2, by omega⟩)).trans
                    (π₂.apply_symm_apply _)
                rw [hj1', hj2']
              · by_cases hlt : j.val < (π₁.symm ⟨1, by omega⟩).val
                · let i : Fin m :=
                    ⟨j.val - 1,
                      by have := (π₁.symm ⟨2, by omega⟩).isLt
                         have := (Finset.mem_filter.mp hR₁).2; omega⟩
                  have hv1 := hσOf π₁ h₁' i
                  have hv2 := hσOf π₂ h₂' i
                  have hi_v : i.val = j.val - 1 := rfl
                  have hi1 : i.val < (aOf π₁ h₁').val := by rw [haOf]; omega
                  have hi2 : i.val < (aOf π₂ h₂').val := by rw [haOf]; omega
                  simp only [hi1, hi2, ↓reduceIte] at hv1 hv2
                  rw [heqσ] at hv1
                  have hji : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
                  rw [hji] at hv1 hv2
                  have hg1 := hU_pos π₁ hR₁ j hj0 hj1 hj2
                  have hg2 := hU_pos π₂ hR₂ j hj0 (by omega) (by omega)
                  omega
                · let i : Fin m := ⟨j.val - 3, by have := j.isLt; omega⟩
                  have hv1 := hσOf π₁ h₁' i
                  have hv2 := hσOf π₂ h₂' i
                  have hi_v : i.val = j.val - 3 := rfl
                  have hi1 : ¬ i.val < (aOf π₁ h₁').val := by rw [haOf]; omega
                  have hi2 : ¬ i.val < (aOf π₂ h₂').val := by rw [haOf]; omega
                  simp only [hi1, hi2, ↓reduceIte] at hv1 hv2
                  rw [heqσ] at hv1
                  have hji : (⟨i.val + 3, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
                  rw [hji] at hv1 hv2
                  have hg1 := hU_pos π₁ hR₁ j hj0 hj1 hj2
                  have hg2 := hU_pos π₂ hR₂ j hj0 (by omega) (by omega)
                  omega
      have hRc_le : Rc.card ≤ (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) =>
          prefSum y p.2 p.1.val < Θc).card := by
        have hmk : ∀ π ∈ Rc, ∃ (a : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
            a.val = (π.symm ⟨1, by omega⟩).val - 1 ∧
            (∀ i : Fin m, (σ i).val =
              if i.val < a.val then (π ⟨i.val + 1, by omega⟩).val - 3
              else (π ⟨i.val + 2, by omega⟩).val - 3) ∧
            prefSum y σ a.val < Θc := by
          intro π hπ
          have ⟨hπR1, hc0⟩ := Finset.mem_filter.mp hπ
          have hπ0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπR1).1).2.1
          have hord := (Finset.mem_filter.mp hπR1).2
          let p1 := (π.symm ⟨1, by omega⟩).val
          have hp1_pos : 1 ≤ p1 := by
            by_contra h0; push Not at h0
            have he : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change p1 = 0; omega)
            have h1 := π.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ0] at h1; simp at h1
          let a : Fin (m + 1) := ⟨p1 - 1, by omega⟩
          let slot : Fin m → Fin N := fun i =>
            if i.val < a.val then ⟨i.val + 1, by omega⟩ else ⟨i.val + 2, by omega⟩
          have ha_val : a.val = p1 - 1 := rfl
          have hslot_inj : Function.Injective slot := fun i₁ i₂ h => by
            have hv := congrArg Fin.val h; dsimp only [slot] at hv
            by_cases h1 : i₁.val < a.val <;> by_cases h2 : i₂.val < a.val <;>
              simp only [h1, h2, ↓reduceIte] at hv <;> exact Fin.ext (by omega)
          have hslot_U : ∀ i : Fin m, 3 ≤ (π (slot i)).val := fun i => by
            have hs_ne : (slot i).val ≠ 0 ∧ (slot i).val ≠ p1 ∧
                (slot i).val ≠ (π.symm ⟨2, by omega⟩).val := by
              dsimp only [slot]
              by_cases h1 : i.val < a.val <;> simp only [h1, ↓reduceIte] <;> omega
            exact hU_pos π hπR1 (slot i) hs_ne.1 hs_ne.2.1 hs_ne.2.2
          let f : Fin m → Fin m := fun i =>
            ⟨(π (slot i)).val - 3, by have := (π (slot i)).isLt; omega⟩
          have hf_inj : Function.Injective f := fun i₁ i₂ h => by
            have hv := congrArg Fin.val h; dsimp [f] at hv
            have hg1 := hslot_U i₁; have hg2 := hslot_U i₂
            exact hslot_inj (π.injective (Fin.ext (by omega)))
          let σ : Equiv.Perm (Fin m) :=
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          have hpref_eq : prefSum y σ a.val = (s.waypoint π p1).2 - d0.2 := by
            unfold prefSum StepList.waypoint
            rw [Prod.snd_sum]
            have hsplit : (Finset.univ.filter fun j : Fin N => j.val < p1) =
                insert ⟨0, by omega⟩
                  (Finset.univ.filter fun j : Fin N => 1 ≤ j.val ∧ j.val < p1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hsplit, Finset.sum_insert (by simp), hπ0]
            have hbij : ∑ i : Fin m with i.val < a.val, y (σ i) =
                ∑ j : Fin N with 1 ≤ j.val ∧ j.val < p1, (s.steps (π j)).2 := by
              refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
              · intro i hi
                have hilt := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a] at hilt ⊢; omega⟩
              · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a]; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have hilt := (Finset.mem_filter.mp hi).2
                have h3 := hslot_U i
                have hσ_val : (σ i).val = (π ⟨i.val + 1, by omega⟩).val - 3 := by
                  change (π (slot i)).val - 3 = _; dsimp [slot]; simp [hilt]
                have hidx : (⟨3 + (σ i).val, by omega⟩ : Fin N) = π ⟨i.val + 1, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [hσ_val]
                  have hslot_eq : slot i = ⟨i.val + 1, by omega⟩ := by dsimp [slot]; simp [hilt]
                  rw [hslot_eq] at h3; omega
                dsimp [y]; rw [hidx]
            rw [hbij]; dsimp [d0]; ring
          refine ⟨a, σ, rfl, fun i => ?_, hpref_eq.symm ▸ hthresh_c π hπR1 hc0⟩
          change (π (slot i)).val - 3 = _
          dsimp [slot]; split_ifs <;> rfl
        choose aOf σOf haOf hσOf hltOf using hmk
        refine Finset.card_le_card_of_injOn
          (fun π => if h : π ∈ Rc then (aOf π h, σOf π h) else (0, 1)) ?_ ?_
        · intro π hπ
          have hπ' : π ∈ Rc := Finset.mem_coe.mp hπ
          rw [Finset.mem_coe]; dsimp only; rw [dite_eq_left hπ']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltOf π hπ'⟩
        · intro π₁ h₁ π₂ h₂ heq
          have h₁' : π₁ ∈ Rc := Finset.mem_coe.mp h₁
          have h₂' : π₂ ∈ Rc := Finset.mem_coe.mp h₂
          simp only [dite_eq_left h₁', dite_eq_left h₂', Prod.mk.injEq] at heq
          obtain ⟨heqa, heqσ⟩ := heq
          have ⟨hR₁, hc₁⟩ := Finset.mem_filter.mp h₁'
          have ⟨hR₂, hc₂⟩ := Finset.mem_filter.mp h₂'
          have hπ₁0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁).1).2.1
          have hπ₂0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂).1).2.1
          have hp1₁_pos : 1 ≤ (π₁.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π₁.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π₁.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ₁0] at h1
            simp at h1
          have hp1₂_pos : 1 ≤ (π₂.symm ⟨1, by omega⟩).val := by
            by_contra h0; push Not at h0
            have he : π₂.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have h1 := π₂.apply_symm_apply ⟨1, by omega⟩
            rw [he, hπ₂0] at h1
            simp at h1
          have hp1_eq : (π₁.symm ⟨1, by omega⟩).val = (π₂.symm ⟨1, by omega⟩).val := by
            have := congrArg Fin.val heqa; rw [haOf π₁ h₁', haOf π₂ h₂'] at this; omega
          have hp2_eq : (π₁.symm ⟨2, by omega⟩).val = (π₂.symm ⟨2, by omega⟩).val := by omega
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj, hπ₁0, hπ₂0]
          · by_cases hj1 : j.val = (π₁.symm ⟨1, by omega⟩).val
            · have hj1' : π₁ j = ⟨1, by omega⟩ := by
                have h' : j = π₁.symm ⟨1, by omega⟩ := Fin.ext hj1
                rw [h', π₁.apply_symm_apply]
              have hj2' : π₂ j = ⟨1, by omega⟩ := by
                have h' : j = π₂.symm ⟨1, by omega⟩ := Fin.ext (by omega)
                rw [h', π₂.apply_symm_apply]
              rw [hj1', hj2']
            · by_cases hj2 : j.val = (π₁.symm ⟨2, by omega⟩).val
              · have hj1' : π₁ j = ⟨2, by omega⟩ :=
                  (congrArg π₁ (Fin.ext hj2 : j = π₁.symm ⟨2, by omega⟩)).trans
                    (π₁.apply_symm_apply _)
                have hj2' : π₂ j = ⟨2, by omega⟩ :=
                  (congrArg π₂ (Fin.ext (by omega) : j = π₂.symm ⟨2, by omega⟩)).trans
                    (π₂.apply_symm_apply _)
                rw [hj1', hj2']
              · by_cases hlt : j.val < (π₁.symm ⟨1, by omega⟩).val
                · let i : Fin m :=
                    ⟨j.val - 1,
                      by have := (π₁.symm ⟨2, by omega⟩).isLt
                         have := (Finset.mem_filter.mp hR₁).2; omega⟩
                  have hv1 := hσOf π₁ h₁' i
                  have hv2 := hσOf π₂ h₂' i
                  have hi_v : i.val = j.val - 1 := rfl
                  have hi1 : i.val < (aOf π₁ h₁').val := by rw [haOf]; omega
                  have hi2 : i.val < (aOf π₂ h₂').val := by rw [haOf]; omega
                  simp only [hi1, hi2, ↓reduceIte] at hv1 hv2
                  rw [heqσ] at hv1
                  have hji : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
                  rw [hji] at hv1 hv2
                  have hg1 := hU_pos π₁ hR₁ j hj0 hj1 hj2
                  have hg2 := hU_pos π₂ hR₂ j hj0 (by omega) (by omega)
                  omega
                · let i : Fin m := ⟨j.val - 2, by have := j.isLt; omega⟩
                  have hv1 := hσOf π₁ h₁' i
                  have hv2 := hσOf π₂ h₂' i
                  have hi_v : i.val = j.val - 2 := rfl
                  have hi1 : ¬ i.val < (aOf π₁ h₁').val := by rw [haOf]; omega
                  have hi2 : ¬ i.val < (aOf π₂ h₂').val := by rw [haOf]; omega
                  simp only [hi1, hi2, ↓reduceIte] at hv1 hv2
                  rw [heqσ] at hv1
                  have hji : (⟨i.val + 2, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
                  rw [hji] at hv1 hv2
                  have hg1 := hU_pos π₁ hR₁ j hj0 hj1 hj2
                  have hg2 := hU_pos π₂ hR₂ j hj0 (by omega) (by omega)
                  omega
      calc R1.card ≤ (Rb ∪ Rc).card := Finset.card_le_card hR1_sub
        _ ≤ Rb.card + Rc.card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add hRb_le hRc_le
        _ ≤ (m + 1) * m.factorial := card_prefSum_lt_add_le y Θb Θc hΘ_sum
  -- Step 3: Assemble `Sall.card = N * Sroot.card ≤ 2 * N * (m + 1) * m!`
  let Sall := Finset.univ.filter fun π : Equiv.Perm (Fin N) => s.IsSimpleWalk π
  have hSall_eq : Sall.card = N * Sroot.card := by
    have hbij : Sall.card = ((Finset.univ : Finset (Fin N)) ×ˢ Sroot).card := by
      refine Finset.card_bij
        (fun π _ => (π.symm ⟨0, by omega⟩, π * (cyclicShift N) ^ (π.symm ⟨0, by omega⟩).val))
        ?_ ?_ ?_
      · intro π hπ
        have hsimp := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            (s.isSimpleWalk_comp_dihedral π
              (pow_mem (cyclicShift_mem_dihedralSubgroup N) _)).mpr hsimp⟩⟩
        rw [Equiv.Perm.mul_apply]
        have heq : ((cyclicShift N) ^ (π.symm ⟨0, by omega⟩).val) ⟨0, by omega⟩ =
            π.symm ⟨0, by omega⟩ := by
          apply Fin.ext
          rw [cyclicShift_pow_val_d3]
          change (0 + (π.symm ⟨0, by omega⟩).val) % N = (π.symm ⟨0, by omega⟩).val
          rw [zero_add, Nat.mod_eq_of_lt (π.symm ⟨0, by omega⟩).isLt]
        rw [heq, π.apply_symm_apply]
      · intro π₁ _ π₂ _ heq
        have hk : π₁.symm ⟨0, by omega⟩ = π₂.symm ⟨0, by omega⟩ := congrArg Prod.fst heq
        have h2 : π₁ * (cyclicShift N) ^ (π₁.symm ⟨0, by omega⟩).val =
            π₂ * (cyclicShift N) ^ (π₂.symm ⟨0, by omega⟩).val := congrArg Prod.snd heq
        rw [hk] at h2
        exact mul_right_cancel h2
      · rintro ⟨k, τ⟩ h
        have ⟨hτ0, hsimp⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
        let π := τ * ((cyclicShift N) ^ k.val)⁻¹
        have hk_eq : π.symm ⟨0, by omega⟩ = k := by
          change (τ * ((cyclicShift N) ^ k.val)⁻¹)⁻¹ ⟨0, by omega⟩ = k
          rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
          have hτinv : τ⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            apply τ.injective; change τ (τ.symm ⟨0, by omega⟩) = _; rw [τ.apply_symm_apply, hτ0]
          rw [hτinv]; exact Fin.ext (by rw [cyclicShift_pow_val_d3]; simp [Nat.mod_eq_of_lt k.isLt])
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (s.isSimpleWalk_comp_dihedral τ
            (inv_mem (pow_mem (cyclicShift_mem_dihedralSubgroup N) _))).mpr hsimp⟩,
          Prod.ext hk_eq (by rw [hk_eq]; exact inv_mul_cancel_right τ _)⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hSroot_le : Sroot.card ≤ 2 * ((m + 1) * m.factorial) := by
    calc Sroot.card ≤ (R1 ∪ R2).card := Finset.card_le_card hSroot_sub
      _ ≤ R1.card + R2.card := Finset.card_union_le _ _
      _ = 2 * R1.card := by rw [hR2_eq_R1]; ring
      _ ≤ 2 * ((m + 1) * m.factorial) := Nat.mul_le_mul_left 2 hR1_le
  have hfac_eq : (N.factorial : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    have h1 : N.factorial = N * ((m + 2) * ((m + 1) * m.factorial)) := by
      have ha := Nat.factorial_succ (m + 2)
      have hb := Nat.factorial_succ (m + 1)
      have hc := Nat.factorial_succ m
      dsimp [N]; rw [ha, hb, hc]
    have hcast : ((m + 2 : ℕ) : ℝ) = (N : ℝ) - 1 := by dsimp [N]; push_cast; ring
    calc (N.factorial : ℝ) = ((N * ((m + 2) * ((m + 1) * m.factorial)) : ℕ) : ℝ) := by rw [h1]
      _ = (N : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by push_cast; ring
      _ = (N : ℝ) * ((N : ℝ) - 1) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by rw [hcast]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by dsimp [N]; push_cast; linarith
  rw [StepList.treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Sall.card : ℝ) / (N.factorial : ℝ) ≤ 2 / ((N : ℝ) - 1)
  rw [div_le_div_iff₀ hfac_pos hNm1_pos, hfac_eq]
  have hnat : Sall.card ≤ 2 * N * (m + 1) * m.factorial := by
    rw [hSall_eq]
    calc N * Sroot.card ≤ N * (2 * ((m + 1) * m.factorial)) := Nat.mul_le_mul_left _ hSroot_le
      _ = 2 * N * (m + 1) * m.factorial := by ring
  have hreal : (Sall.card : ℝ) ≤ 2 * (N : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast hnat
  nlinarith

/-! ### Section 4: Unconditional Parallel-`U` Depth-3 Exact `2 / (n - 1)` Theorem -/

/-- **Exact `2 / (n - 1)` Theorem for Parallel-`U` Depth-3 Step Lists (All `n ≥ 4`)**:
For EVERY `m ≥ 1` (`n = m + 3 ≥ 4`) and EVERY zero-sum planar step list `s : StepList (m + 3)`
with `3` arbitrary steps `s.steps 0, s.steps 1, s.steps 2` having `y ≤ 0` and `m` parallel upward
steps `(0, y_j)` (`y_j > 0`),
$$s.\mathrm{treatProb} \le \frac{2}{(m + 3 : ℝ) - 1}.$$ -/
theorem treatProb_le_of_parallelU_depth3 {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 3))
    (hd0y : (s.steps ⟨0, by omega⟩).2 ≤ 0)
    (hd1y : (s.steps ⟨1, by omega⟩).2 ≤ 0)
    (hd2y : (s.steps ⟨2, by omega⟩).2 ≤ 0)
    (hUx : ∀ j : Fin m, (s.steps ⟨3 + j.val, by omega⟩).1 = 0)
    (hUy : ∀ j : Fin m, 0 < (s.steps ⟨3 + j.val, by omega⟩).2) :
    s.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
  have htwo_nonneg : ∀ (t : StepList (m + 3)),
      (t.steps ⟨0, by omega⟩).2 ≤ 0 → (t.steps ⟨1, by omega⟩).2 ≤ 0 →
      (t.steps ⟨2, by omega⟩).2 ≤ 0 →
      (∀ j : Fin m, (t.steps ⟨3 + j.val, by omega⟩).1 = 0) →
      (∀ j : Fin m, 0 < (t.steps ⟨3 + j.val, by omega⟩).2) →
      ((0 ≤ (t.steps ⟨0, by omega⟩).1 ∧ 0 ≤ (t.steps ⟨1, by omega⟩).1) ∨
       (0 ≤ (t.steps ⟨0, by omega⟩).1 ∧ 0 ≤ (t.steps ⟨2, by omega⟩).1) ∨
       (0 ≤ (t.steps ⟨1, by omega⟩).1 ∧ 0 ≤ (t.steps ⟨2, by omega⟩).1)) →
      t.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
    intro t ht0y ht1y ht2y htUx htUy h2
    rcases h2 with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact treatProb_le_of_nonneg_x hm t ht0y ht1y ht2y h0 h1 htUx htUy
    · let sw : Equiv.Perm (Fin (m + 3)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
      rw [← t.treatProb_relabel sw]
      refine treatProb_le_of_nonneg_x hm (t.relabel sw) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change (t.steps (sw ⟨0, by omega⟩)).2 ≤ 0
        rw [Equiv.swap_apply_of_ne_of_ne
          (by simp)
          (by simp)]
        exact ht0y
      · change (t.steps (sw ⟨1, by omega⟩)).2 ≤ 0; rw [Equiv.swap_apply_left]; exact ht2y
      · change (t.steps (sw ⟨2, by omega⟩)).2 ≤ 0; rw [Equiv.swap_apply_right]; exact ht1y
      · change 0 ≤ (t.steps (sw ⟨0, by omega⟩)).1
        rw [Equiv.swap_apply_of_ne_of_ne
          (by simp)
          (by simp)]
        exact h0
      · change 0 ≤ (t.steps (sw ⟨1, by omega⟩)).1; rw [Equiv.swap_apply_left]; exact h2
      · intro j; change (t.steps (sw ⟨3 + j.val, by omega⟩)).1 = 0
        rw [Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 1 at this; omega)
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 2 at this; omega)]
        exact htUx j
      · intro j; change 0 < (t.steps (sw ⟨3 + j.val, by omega⟩)).2
        rw [Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 1 at this; omega)
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 2 at this; omega)]
        exact htUy j
    · let sw : Equiv.Perm (Fin (m + 3)) := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
      rw [← t.treatProb_relabel sw]
      refine treatProb_le_of_nonneg_x hm (t.relabel sw) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change (t.steps (sw ⟨0, by omega⟩)).2 ≤ 0; rw [Equiv.swap_apply_left]; exact ht2y
      · change (t.steps (sw ⟨1, by omega⟩)).2 ≤ 0
        rw [Equiv.swap_apply_of_ne_of_ne
          (by simp)
          (by simp)]
        exact ht1y
      · change (t.steps (sw ⟨2, by omega⟩)).2 ≤ 0; rw [Equiv.swap_apply_right]; exact ht0y
      · change 0 ≤ (t.steps (sw ⟨0, by omega⟩)).1; rw [Equiv.swap_apply_left]; exact h2
      · change 0 ≤ (t.steps (sw ⟨1, by omega⟩)).1
        rw [Equiv.swap_apply_of_ne_of_ne
          (by simp)
          (by simp)]
        exact h1
      · intro j; change (t.steps (sw ⟨3 + j.val, by omega⟩)).1 = 0
        rw [Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 0 at this; omega)
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 2 at this; omega)]
        exact htUx j
      · intro j; change 0 < (t.steps (sw ⟨3 + j.val, by omega⟩)).2
        rw [Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 0 at this; omega)
          (by intro h; have := congrArg Fin.val h; change 3 + j.val = 2 at this; omega)]
        exact htUy j
  by_cases h0 : 0 ≤ (s.steps ⟨0, by omega⟩).1 <;>
    by_cases h1 : 0 ≤ (s.steps ⟨1, by omega⟩).1 <;>
    by_cases h2 : 0 ≤ (s.steps ⟨2, by omega⟩).1
  · exact htwo_nonneg s hd0y hd1y hd2y hUx hUy (Or.inl ⟨h0, h1⟩)
  · exact htwo_nonneg s hd0y hd1y hd2y hUx hUy (Or.inl ⟨h0, h1⟩)
  · exact htwo_nonneg s hd0y hd1y hd2y hUx hUy (Or.inr (Or.inl ⟨h0, h2⟩))
  · rw [← s.treatProb_mapLinear reflectXLinear]
    exact htwo_nonneg (s.mapLinear reflectXLinear) hd0y hd1y hd2y
      (fun j => by change -(s.steps ⟨3 + j.val, by omega⟩).1 = 0; rw [hUx j, neg_zero])
      hUy (Or.inr (Or.inr ⟨by change 0 ≤ -(s.steps ⟨1, by omega⟩).1; linarith,
        by change 0 ≤ -(s.steps ⟨2, by omega⟩).1; linarith⟩))
  · exact htwo_nonneg s hd0y hd1y hd2y hUx hUy (Or.inr (Or.inr ⟨h1, h2⟩))
  · rw [← s.treatProb_mapLinear reflectXLinear]
    exact htwo_nonneg (s.mapLinear reflectXLinear) hd0y hd1y hd2y
      (fun j => by change -(s.steps ⟨3 + j.val, by omega⟩).1 = 0; rw [hUx j, neg_zero])
      hUy (Or.inr (Or.inl ⟨by change 0 ≤ -(s.steps ⟨0, by omega⟩).1; linarith,
        by change 0 ≤ -(s.steps ⟨2, by omega⟩).1; linarith⟩))
  · rw [← s.treatProb_mapLinear reflectXLinear]
    exact htwo_nonneg (s.mapLinear reflectXLinear) hd0y hd1y hd2y
      (fun j => by change -(s.steps ⟨3 + j.val, by omega⟩).1 = 0; rw [hUx j, neg_zero])
      hUy (Or.inl ⟨by change 0 ≤ -(s.steps ⟨0, by omega⟩).1; linarith,
        by change 0 ≤ -(s.steps ⟨1, by omega⟩).1; linarith⟩)
  · rw [← s.treatProb_mapLinear reflectXLinear]
    exact htwo_nonneg (s.mapLinear reflectXLinear) hd0y hd1y hd2y
      (fun j => by change -(s.steps ⟨3 + j.val, by omega⟩).1 = 0; rw [hUx j, neg_zero])
      hUy (Or.inl ⟨by change 0 ≤ -(s.steps ⟨0, by omega⟩).1; linarith,
        by change 0 ≤ -(s.steps ⟨1, by omega⟩).1; linarith⟩)

end Depth3ParallelU

end Rwd
