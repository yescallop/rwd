/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic

/-!
# Zero-Sum Cyclic Roots, Finite Bohnenblust–Spitzer Identity, and Uniform Cycle-Sum Barrier

This module establishes the 1D permutation-statistics engine behind our sharp low-Tukey-depth
bound and unconditional uniform vanishing theorem `p*(n) → 0`:

1. **Zero-sum cyclic root uniqueness** (`card_negative_cyclic_roots_le_one`,
   `card_negative_cyclic_roots_eq_one`, `two_arc_negative_root_fraction_le`): a zero-sum cyclic
   word has at most one cyclic rotation whose proper prefix sums are all strictly negative (and
   exactly one when cyclic vertex heights are distinct).
2. **Finite Bohnenblust–Spitzer identity** (`exists_equiv_prefixMax_eq_cyclePosSum`,
   `card_prefixMax_le_eq_card_cyclePosSum_le`): for every finite real list `x : Fin m → ℝ`,
   the prefix maximum `max_{0 ≤ j ≤ m} ∑_{i < j} x (σ i)` and the sum of positive parts of
   disjoint cycle sums `∑_{C ∈ cycles(σ)} max (∑_{i ∈ C} x i) 0` are equidistributed over `S_m`
   (in fact linked by an exact bijection `Φ : S_m ≃ S_m`).
3. **Elementary binomial atom bound** (`binomial_atom_le`): for all `1 ≤ L`, `b ≤ L`, and
   `t ∈ (0, 1)`, `C(L, b) t^b (1 - t)^(L - b) ≤ 1 / √(L t (1 - t))`, proved purely by real
   algebra and Stirling bounds without Fourier analysis.
4. **Uniform cycle-sum exposure barrier** (`cycleBarrierProb_le`, `prefixMax_barrier_le`):
   using pivot-cycle Beta-Binomial exposure and three iterations of the uniform decay recursion,
   every list with `h` designated same-sign entries of magnitude `≥ A > 0` satisfies
   `Pr[all cycle sums ∈ [-3A, 3A]] ≤ 2 × 10^7 / (1 + h)`, and consequently every list with
   total `|T| ≤ 2A` and `r` entries of magnitude `≥ A` satisfies
   `Pr[prefixMax ≤ A] ≤ 4 × 10^7 / (1 + r)`.
-/

@[expose] public section

namespace Rwd

/-! ### Prefix sums and zero-sum cyclic root uniqueness -/

/-- Partial sum `∑_{i < j} z (τ i)` for a permutation `τ : Equiv.Perm (Fin m)`. -/
def prefixSum {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (j : ℕ) : ℝ :=
  ∑ i : Fin m with i.val < j, z (τ i)

lemma prefixSum_zero {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_self {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ m = ∑ i : Fin m, z (τ i) := by
  unfold prefixSum
  congr 1
  ext i
  simp

lemma prefixSum_succ {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
    {j : ℕ} (hj : j < m) :
    prefixSum z τ (j + 1) = prefixSum z τ j + z (τ ⟨j, hj⟩) := by
  unfold prefixSum
  have hset : (Finset.univ.filter fun i : Fin m => i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin m => i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < j) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Cyclic-shift formula for `prefixSum`: shifting `τ` by `Equiv.addRight r` shifts prefix sums
modulo `m` (picking up the total sum `∑ i, z (τ i)` when wrapping past `m`). -/
lemma prefixSum_shift {m : ℕ} [NeZero m] (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
    (r : Fin m) :
    ∀ j : ℕ, j ≤ m →
      prefixSum z (τ * Equiv.addRight r) j =
        if r.val + j ≤ m then
          prefixSum z τ (r.val + j) - prefixSum z τ r.val
        else
          (∑ i : Fin m, z (τ i)) + prefixSum z τ (r.val + j - m) - prefixSum z τ r.val := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [prefixSum_zero, r.isLt.le]
  | succ j ih =>
    intro hj
    have hjlt : j < m := by omega
    rw [prefixSum_succ z (τ * Equiv.addRight r) hjlt, ih (by omega)]
    change (if r.val + j ≤ m then prefixSum z τ (r.val + j) - prefixSum z τ r.val
      else (∑ i : Fin m, z (τ i)) + prefixSum z τ (r.val + j - m) - prefixSum z τ r.val) +
      z (τ (⟨j, hjlt⟩ + r)) = _
    by_cases h1 : r.val + (j + 1) ≤ m
    · have h0 : r.val + j ≤ m := by omega
      have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨r.val + j, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [h0, h1, ↓reduceIte, hadd]
      have hps := prefixSum_succ z τ (show r.val + j < m by omega)
      rw [show r.val + (j + 1) = r.val + j + 1 by omega, hps]
      ring
    · by_cases h0 : r.val + j ≤ m
      · have heq : r.val + j = m := by omega
        have hsub : r.val + (j + 1) - m = 1 := by omega
        have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨0, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [show j + r.val = m by omega, Nat.mod_self]
        simp only [h1, ↓reduceIte, heq, hsub, hadd, prefixSum_self,
          prefixSum_succ z τ (show 0 < m by omega), prefixSum_zero, le_rfl]
        ring
      · have hsub : r.val + (j + 1) - m = (r.val + j - m) + 1 := by omega
        have hlt : r.val + j - m < m := by omega
        have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨r.val + j - m, hlt⟩ := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [h0, h1, ↓reduceIte, hsub, hadd, prefixSum_succ z τ hlt]
        ring

/-- In a zero-sum cycle, any shifted prefix height is the difference of two cyclic heights. -/
lemma prefixSum_shift_zero {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (r j : Fin m) :
    prefixSum z (τ * Equiv.addRight r) j.val =
      prefixSum z τ (j + r).val - prefixSum z τ r.val := by
  have hT : ∑ i : Fin m, z (τ i) = 0 := (Equiv.sum_comp τ z).trans hz
  have h := prefixSum_shift z τ r j.val j.isLt.le
  rw [hT, zero_add] at h
  rw [h]
  split_ifs with hle
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have hv : (j + r).val = r.val + j.val := by
        rw [Fin.val_add, Nat.add_comm, Nat.mod_eq_of_lt hlt]
      rw [hv]
    · have hv : (j + r).val = 0 := by
        rw [Fin.val_add, Nat.add_comm, heq, Nat.mod_self]
      rw [hv, heq, prefixSum_self, hT, prefixSum_zero]
  · have hv : (j + r).val = r.val + j.val - m := by
      rw [Fin.val_add, Nat.add_comm, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hv]

/-- A negative cyclic root is exactly the unique maximum among the cyclic vertices. -/
lemma negative_root_iff_strict_max {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    (∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight r) j < 0) ↔
      (∀ a : Fin m, a ≠ r → prefixSum z τ a.val < prefixSum z τ r.val) := by
  constructor
  · intro h a har
    let j : Fin m := a - r
    have hjne : j ≠ 0 := by
      intro heq
      exact har (sub_eq_zero.mp heq)
    have hjpos : 0 < j.val := by
      have : j.val ≠ 0 := fun heq ↦ hjne (Fin.ext heq)
      omega
    have hlt := h j.val hjpos j.isLt
    rw [prefixSum_shift_zero z hz τ r j, sub_add_cancel] at hlt
    linarith
  · intro h j hj0 hjm
    let a : Fin m := ⟨j, hjm⟩ + r
    have har : a ≠ r := by
      intro heq
      have hadd : (⟨j, hjm⟩ : Fin m) + r = 0 + r := by simpa only [a, zero_add] using heq
      have hzero : (⟨j, hjm⟩ : Fin m) = 0 := add_right_cancel hadd
      have hv := congrArg Fin.val hzero
      simp only [Fin.val_zero] at hv
      omega
    have hlt := h a har
    have hshift := prefixSum_shift_zero z hz τ r ⟨j, hjm⟩
    dsimp only at hshift
    rw [hshift]
    linarith

/-- Two negative roots of the same zero-sum cycle are equal. -/
lemma negative_cyclic_root_unique {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (a b : Fin m)
    (ha : ∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight a) j < 0)
    (hb : ∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight b) j < 0) : a = b := by
  by_contra hab
  have hA := (negative_root_iff_strict_max z hz τ a).mp ha
  have hB := (negative_root_iff_strict_max z hz τ b).mp hb
  have h₁ := hA b (Ne.symm hab)
  have h₂ := hB a hab
  linarith

open Classical in
/-- A zero-sum cyclic word has at most one root with all proper heights strictly negative. -/
theorem card_negative_cyclic_roots_le_one {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun r : Fin m ↦ ∀ j : ℕ, 0 < j → j < m →
      prefixSum z (τ * Equiv.addRight r) j < 0).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  exact negative_cyclic_root_unique z hz τ a b
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

open Classical in
/-- Distinct cyclic vertex heights give exactly one negative root. -/
theorem card_negative_cyclic_roots_eq_one {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m))
    (hdist : Function.Injective (fun a : Fin m ↦ prefixSum z τ a.val)) :
    (Finset.univ.filter fun r : Fin m ↦ ∀ j : ℕ, 0 < j → j < m →
      prefixSum z (τ * Equiv.addRight r) j < 0).card = 1 := by
  classical
  apply Nat.le_antisymm (card_negative_cyclic_roots_le_one z hz τ)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a : Fin m ↦ prefixSum z τ a.val) hne
  apply Finset.one_le_card.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩⟩
  apply (negative_root_iff_strict_max z hz τ r).mpr
  intro a har
  exact lt_of_le_of_ne (hmax a (Finset.mem_univ _)) (fun heq ↦ har (hdist heq))

open Classical in
/-- Two fixed zero-sum cycles admit at most one ordered pair of strictly negative roots. -/
theorem card_two_arc_negative_roots_le_one {k l : ℕ} [NeZero k] [NeZero l]
    (z : Fin k → ℝ) (u : Fin l → ℝ) (hz : ∑ i : Fin k, z i = 0)
    (hu : ∑ i : Fin l, u i = 0) (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin l)) :
    (Finset.univ.filter fun r : Fin k × Fin l ↦
      (∀ j : ℕ, 0 < j → j < k → prefixSum z (τ * Equiv.addRight r.1) j < 0) ∧
      (∀ j : ℕ, 0 < j → j < l → prefixSum u (σ * Equiv.addRight r.2) j < 0)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact Prod.ext (negative_cyclic_root_unique z hz τ a.1 b.1 ha₁ hb₁)
    (negative_cyclic_root_unique u hu σ a.2 b.2 ha₂ hb₂)

/-! ### Cycle-sum confinement -/

/-- A bound on total positive parts and a lower bound on the total confine every summand to
`[-3A, 3A]`. -/
lemma abs_le_three_mul_of_positive_parts {ι : Type*}
    (t : Finset ι) (z : ι → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hpos : ∑ j ∈ t, max (z j) 0 ≤ A) (htotal : -2 * A ≤ ∑ j ∈ t, z j)
    (i : ι) (hi : i ∈ t) : |z i| ≤ 3 * A := by
  have hp : max (z i) 0 ≤ ∑ j ∈ t, max (z j) 0 :=
    Finset.single_le_sum (fun j _ ↦ le_max_right (z j) 0) hi
  have hn : max (-z i) 0 ≤ ∑ j ∈ t, max (-z j) 0 :=
    Finset.single_le_sum (fun j _ ↦ le_max_right (-z j) 0) hi
  have hpoint (x : ℝ) : max (-x) 0 = max x 0 - x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  have hid : (∑ j ∈ t, max (-z j) 0) = (∑ j ∈ t, max (z j) 0) - ∑ j ∈ t, z j := by
    simp only [hpoint, Finset.sum_sub_distrib]
  rw [abs_le]
  constructor
  · have hneg := le_max_left (-z i) 0
    linarith
  · have hle := le_max_left (z i) 0
    linarith

/-! ### Disjoint cycles (including fixed points) -/

open Classical in
/-- The cycle (orbit) of `i` under a permutation `σ`, as a `Finset`. -/
noncomputable def cycleOf {α : Type*} [Fintype α] (σ : Equiv.Perm α) (i : α) : Finset α :=
  Finset.univ.filter fun j ↦ σ.SameCycle i j

open Classical in
/-- The set of all disjoint cycles of `σ`, including fixed points (`1`-cycles). -/
noncomputable def allCycles {α : Type*} [Fintype α] (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (cycleOf σ)

lemma mem_allCycles_iff {α : Type*} [Fintype α] {σ : Equiv.Perm α} {c : Finset α} :
    c ∈ allCycles σ ↔ ∃ i : α, cycleOf σ i = c := by
  classical
  simp [allCycles]

lemma mem_cycleOf_iff {α : Type*} [Fintype α] {σ : Equiv.Perm α} {i j : α} :
    j ∈ cycleOf σ i ↔ σ.SameCycle i j := by
  classical
  simp [cycleOf]

lemma mem_cycleOf_self {α : Type*} [Fintype α] (σ : Equiv.Perm α) (i : α) :
    i ∈ cycleOf σ i :=
  mem_cycleOf_iff.mpr (Equiv.Perm.SameCycle.refl σ i)

lemma cycleOf_eq_of_mem {α : Type*} [Fintype α] {σ : Equiv.Perm α} {i j : α}
    (h : j ∈ cycleOf σ i) : cycleOf σ j = cycleOf σ i := by
  ext k
  rw [mem_cycleOf_iff, mem_cycleOf_iff]
  have hij : σ.SameCycle i j := mem_cycleOf_iff.mp h
  exact ⟨fun hjk ↦ hij.trans hjk, fun hik ↦ hij.symm.trans hik⟩

lemma cycleOf_disjoint_or_eq {α : Type*} [Fintype α] (σ : Equiv.Perm α) (i j : α) :
    Disjoint (cycleOf σ i) (cycleOf σ j) ∨ cycleOf σ i = cycleOf σ j := by
  by_cases h : Disjoint (cycleOf σ i) (cycleOf σ j)
  · exact Or.inl h
  · right
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨k, hki, hkj⟩ := h
    rw [← cycleOf_eq_of_mem hki, cycleOf_eq_of_mem hkj]

lemma allCycles_pairwiseDisjoint {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    (allCycles σ : Set (Finset α)).PairwiseDisjoint id := by
  intro c₁ hc₁ c₂ hc₂ hne
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc₂
  rcases cycleOf_disjoint_or_eq σ i j with h | h
  · exact h
  · exact absurd h hne

lemma allCycles_nonempty {α : Type*} [Fintype α] {σ : Equiv.Perm α} {c : Finset α}
    (hc : c ∈ allCycles σ) : c.Nonempty := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨i, mem_cycleOf_self σ i⟩

open Classical in
lemma allCycles_biUnion {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    (allCycles σ).biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨cycleOf σ i, Finset.mem_image_of_mem _ (Finset.mem_univ i), mem_cycleOf_self σ i⟩

lemma sum_allCycles {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α → ℝ) :
    ∑ c ∈ allCycles σ, ∑ i ∈ c, x i = ∑ i : α, x i := by
  classical
  have h := Finset.sum_biUnion (s := allCycles σ) (t := id) (f := x)
    (allCycles_pairwiseDisjoint σ)
  simpa only [allCycles_biUnion, id_eq] using h.symm

/-- Sum of positive parts of disjoint cycle sums of `σ`. -/
noncomputable def cyclePosSum {α : Type*} [Fintype α] (x : α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  ∑ c ∈ allCycles σ, max (∑ i ∈ c, x i) 0

/-- Maximum prefix sum of `x ∘ σ` over `0 ≤ j ≤ m`. -/
noncomputable def prefixMax {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
    (fun j : Fin (m + 1) ↦ prefixSum x σ j.val)

lemma prefixSum_le_prefixMax {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    {j : ℕ} (hj : j ≤ m) : prefixSum x σ j ≤ prefixMax x σ := by
  exact Finset.le_sup' (f := fun k : Fin (m + 1) ↦ prefixSum x σ k.val)
    (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))

lemma prefixMax_nonneg {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    0 ≤ prefixMax x σ := by
  simpa [prefixSum_zero] using prefixSum_le_prefixMax x σ (Nat.zero_le m)

lemma prefixMax_le_iff {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (A : ℝ) :
    prefixMax x σ ≤ A ↔ ∀ j : ℕ, j ≤ m → prefixSum x σ j ≤ A := by
  unfold prefixMax
  rw [Finset.sup'_le_iff]
  constructor
  · intro h j hj
    exact h ⟨j, Nat.lt_succ_of_le hj⟩ (Finset.mem_univ _)
  · intro h j _
    exact h j.val (Nat.le_of_lt_succ j.isLt)

/-- Every cycle sum of `σ` lies in `[-3A, 3A]`. -/
def AllCycleSumsBounded {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ) (σ : Equiv.Perm α) : Prop :=
  ∀ c ∈ allCycles σ, |∑ i ∈ c, x i| ≤ 3 * A

lemma allCycleSumsBounded_of_cyclePosSum_le {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (σ : Equiv.Perm α) (hpos : cyclePosSum x σ ≤ A)
    (htotal : -2 * A ≤ ∑ i : α, x i) : AllCycleSumsBounded x A σ := by
  intro c hc
  apply abs_le_three_mul_of_positive_parts (allCycles σ) (fun d ↦ ∑ i ∈ d, x i) A hA hpos _ c hc
  rwa [sum_allCycles]

/-! ### Finite Bohnenblust–Spitzer identity -/

/-- Mean of `x` on a nonempty finite subset `S`. -/
private noncomputable def subsetMean {m : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, x i) / (S.card : ℝ)

/-- Distinct nonempty subsets have distinct means. -/
private def HasDistinctMeans {m : ℕ} (x : Fin m → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), S.Nonempty → T.Nonempty → S ≠ T →
    subsetMean x S ≠ subsetMean x T

/-- Orbit enumeration of a permutation cycle: for any `r : α`, `j ↦ (σ ^ j) r` bijects
`Fin (cycleOf σ r).card` onto `cycleOf σ r`, and `(σ ^ (cycleOf σ r).card) r = r`. -/
private lemma cycleOf_orbit_spec {α : Type*} [Fintype α] (σ : Equiv.Perm α) (r : α) :
    let l := (cycleOf σ r).card
    0 < l ∧
    (σ ^ l) r = r ∧
    (∀ a b : ℕ, a < l → b < l → (σ ^ a) r = (σ ^ b) r → a = b) ∧
    (∀ j : ℕ, (σ ^ j) r ∈ cycleOf σ r) ∧
    (∀ x ∈ cycleOf σ r, ∃ j < l, (σ ^ j) r = x) := by
  classical
  have hex_pos : ∃ k : ℕ, 0 < k ∧ (σ ^ k) r = r := by
    have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ (σ ^ n) r) := by
      intro hinj
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨b - a, by omega, ?_⟩
      apply (σ ^ a).injective
      change ((σ ^ a) * (σ ^ (b - a))) r = (σ ^ a) r
      rw [← pow_add, show a + (b - a) = b by omega]
      exact hab.symm
    · refine ⟨a - b, by omega, ?_⟩
      apply (σ ^ b).injective
      change ((σ ^ b) * (σ ^ (a - b))) r = (σ ^ b) r
      rw [← pow_add, show b + (a - b) = a by omega]
      exact hab
  let k := Nat.find hex_pos
  have hk_pos : 0 < k := (Nat.find_spec hex_pos).1
  have hk_fix : (σ ^ k) r = r := (Nat.find_spec hex_pos).2
  have hk_inj : ∀ a b : ℕ, a < k → b < k → (σ ^ a) r = (σ ^ b) r → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hfix : (σ ^ (b - a)) r = r := by
        apply (σ ^ a).injective
        change ((σ ^ a) * (σ ^ (b - a))) r = (σ ^ a) r
        rw [← pow_add, show a + (b - a) = b by omega]
        exact hab.symm
      exact Nat.find_min hex_pos (show b - a < k by omega) ⟨by omega, hfix⟩
    · have hfix : (σ ^ (a - b)) r = r := by
        apply (σ ^ b).injective
        change ((σ ^ b) * (σ ^ (a - b))) r = (σ ^ b) r
        rw [← pow_add, show b + (a - b) = a by omega]
        exact hab
      exact Nat.find_min hex_pos (show a - b < k by omega) ⟨by omega, hfix⟩
  have hmod_zpow : ∀ n : ℤ, (σ ^ n) r = (σ ^ (n % (k : ℤ)).toNat) r := by
    intro n
    have hdiv : n = (k : ℤ) * (n / (k : ℤ)) + n % (k : ℤ) := (Int.mul_ediv_add_emod n k).symm
    have hmod_nn : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (by omega)
    have hfix_z : ∀ q : ℤ, (σ ^ ((k : ℤ) * q)) r = r := by
      intro q
      rw [zpow_mul]
      have h1 : (σ ^ (k : ℤ)) r = r := by simpa using hk_fix
      have h1inv : ((σ ^ (k : ℤ))⁻¹) r = r := by
        apply (σ ^ (k : ℤ)).injective
        change ((σ ^ (k : ℤ)) * (σ ^ (k : ℤ))⁻¹) r = (σ ^ (k : ℤ)) r
        rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq, h1]
      induction q using Int.induction_on with
      | zero => simp
      | succ q ih =>
        rw [zpow_add, zpow_one]
        change ((σ ^ (k : ℤ)) ^ (q : ℤ)) ((σ ^ (k : ℤ)) r) = r
        rw [h1, ih]
      | pred q ih =>
        rw [zpow_sub, zpow_one]
        change ((σ ^ (k : ℤ)) ^ (-(q : ℤ))) (((σ ^ (k : ℤ))⁻¹) r) = r
        rw [h1inv, ih]
    conv_lhs =>
      rw [hdiv, add_comm, zpow_add,
        show n % (k : ℤ) = ((n % (k : ℤ)).toNat : ℤ) by omega, zpow_natCast]
    change (σ ^ (n % (k : ℤ)).toNat) ((σ ^ ((k : ℤ) * (n / (k : ℤ)))) r) = _
    rw [hfix_z]
  have hmem_pow : ∀ j : ℕ, (σ ^ j) r ∈ cycleOf σ r := by
    intro j
    rw [mem_cycleOf_iff]
    exact ⟨(j : ℤ), by simp⟩
  have hmem_iff : ∀ x, x ∈ cycleOf σ r ↔ ∃ j < k, (σ ^ j) r = x := by
    intro x
    rw [mem_cycleOf_iff]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨(n % (k : ℤ)).toNat, ?_, (hmod_zpow n).symm⟩
      have hlt : n % (k : ℤ) < k := Int.emod_lt_of_pos n (by omega)
      omega
    · rintro ⟨j, _, rfl⟩
      exact ⟨(j : ℤ), by simp⟩
  have hcard : (cycleOf σ r).card = k := by
    have himg : cycleOf σ r = (Finset.univ : Finset (Fin k)).image (fun j ↦ (σ ^ j.val) r) := by
      ext x
      rw [hmem_iff, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · rintro ⟨j, _, rfl⟩
        exact ⟨j.val, j.isLt, rfl⟩
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (hk_inj a.val b.val a.isLt b.isLt hab)
  dsimp only
  rw [hcard]
  exact ⟨hk_pos, hk_fix, hk_inj, hmem_pow, fun x hx ↦ (hmem_iff x).mp hx⟩

/-- List sum of `x` over a list `L : List (Fin m)`. -/
private def listSum {m : ℕ} (x : Fin m → ℝ) (L : List (Fin m)) : ℝ :=
  (L.map x).sum

private lemma listSum_nil {m : ℕ} (x : Fin m → ℝ) : listSum x [] = 0 := rfl

private lemma listSum_append {m : ℕ} (x : Fin m → ℝ) (L₁ L₂ : List (Fin m)) :
    listSum x (L₁ ++ L₂) = listSum x L₁ + listSum x L₂ := by
  simp [listSum]

private lemma listSum_eq_finset_sum {m : ℕ} (x : Fin m → ℝ) {L : List (Fin m)} (hnd : L.Nodup) :
    listSum x L = ∑ i ∈ L.toFinset, x i := by
  induction L with
  | nil => simp [listSum]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hnot : a ∉ t.toFinset := by simpa using hnd.1
    simp only [listSum, List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert hnot]
    rw [← ih hnd.2, listSum]

/-- A list `L` is strictly below its chord if every nonempty proper prefix has strictly smaller
mean than `L`. -/
private def BelowChord {m : ℕ} (x : Fin m → ℝ) (L : List (Fin m)) : Prop :=
  0 < L.length ∧
  ∀ j : ℕ, 0 < j → j < L.length →
    listSum x (L.take j) / (j : ℝ) < listSum x L / (L.length : ℝ)

/-- Every cycle of `σ` under `HasDistinctMeans x` admits a rotation `L` that is `BelowChord`. -/
private lemma exists_belowChord_cycle {m : ℕ} (x : Fin m → ℝ) (hx : HasDistinctMeans x)
    (σ : Equiv.Perm (Fin m)) (c : Finset (Fin m)) (hc : c ∈ allCycles σ) :
    ∃ r ∈ c,
      let L := List.ofFn (fun j : Fin c.card ↦ (σ ^ j.val) r)
      L.Nodup ∧ L.toFinset = c ∧ BelowChord x L := by
  classical
  obtain ⟨i₀, hi₀⟩ := allCycles_nonempty hc
  have hce : cycleOf σ i₀ = c := by
    obtain ⟨j, _, rfl⟩ := by simpa [allCycles] using hc
    exact cycleOf_eq_of_mem hi₀
  have horb := cycleOf_orbit_spec σ i₀
  rw [hce] at horb
  obtain ⟨hl_pos, hfix, hinj, hmem_pow, hsurj⟩ := horb
  let l := c.card
  have : NeZero l := ⟨Nat.ne_of_gt hl_pos⟩
  let μ := subsetMean x c
  let z : Fin l → ℝ := fun j ↦ x ((σ ^ j.val) i₀) - μ
  have heq_sum : ∑ j : Fin l, x ((σ ^ j.val) i₀) = ∑ i ∈ c, x i := by
    have himg : (Finset.univ : Finset (Fin l)).image (fun j ↦ (σ ^ j.val) i₀) = c := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact hmem_pow j.val
      · intro hy; obtain ⟨j, hj, rfl⟩ := hsurj y hy; exact ⟨⟨j, hj⟩, rfl⟩
    rw [← himg, Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
  have hz_sum : ∑ j : Fin l, z j = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, heq_sum, μ, subsetMean]
    have hl_ne : (l : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hdist : Function.Injective (fun a : Fin l ↦ prefixSum z 1 a.val) := by
    intro a b hab
    by_contra hne
    wlog hlt : a.val < b.val generalizing a b
    · have hgt : b.val < a.val := by
        have : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
        omega
      exact this hab.symm (Ne.symm hne) hgt
    let S : Finset (Fin m) :=
      ((Finset.univ : Finset (Fin l)).filter fun j ↦ a.val ≤ j.val ∧ j.val < b.val).image
        (fun j ↦ (σ ^ j.val) i₀)
    have hS_ne : S.Nonempty := by
      refine ⟨(σ ^ a.val) i₀, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩
    have hS_card : S.card = b.val - a.val := by
      rw [Finset.card_image_of_injective]
      · have hflt : ((Finset.univ : Finset (Fin l)).filter fun j ↦ a.val ≤ j.val ∧ j.val < b.val) =
            (Finset.Ico a.val b.val).attach.image (fun j ↦ ⟨j.val, by
              have := (Finset.mem_Ico.mp j.property).2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
          constructor
          · intro hj; exact ⟨j.val, hj, rfl⟩
          · rintro ⟨k, hk, hk'⟩; omega
        rw [hflt, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ico]
        · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
      · intro u v huv; exact Fin.ext (hinj u.val v.val u.isLt v.isLt huv)
    have hS_neq : S ≠ c := by
      intro heq
      have hcard_eq := congrArg Finset.card heq
      rw [hS_card] at hcard_eq
      have hb_lt := b.isLt
      omega
    have hdiff_zero : ∑ j : Fin l with a.val ≤ j.val ∧ j.val < b.val, z j = 0 := by
      have hsplit : (Finset.univ.filter fun j : Fin l ↦ j.val < b.val) =
          (Finset.univ.filter fun j : Fin l ↦ j.val < a.val) ∪
          (Finset.univ.filter fun j : Fin l ↦ a.val ≤ j.val ∧ j.val < b.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin l ↦ j.val < a.val)
          (Finset.univ.filter fun j : Fin l ↦ a.val ≤ j.val ∧ j.val < b.val) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hsum_b : prefixSum z 1 b.val = prefixSum z 1 a.val +
          ∑ j : Fin l with a.val ≤ j.val ∧ j.val < b.val, z j := by
        unfold prefixSum
        simp only [Equiv.Perm.coe_one, id_eq]
        rw [hsplit, Finset.sum_union hdisj]
      linarith
    have hS_sum : ∑ i ∈ S, x i = (S.card : ℝ) * μ := by
      have himg_sum : ∑ i ∈ S, x i =
          ∑ j : Fin l with a.val ≤ j.val ∧ j.val < b.val, x ((σ ^ j.val) i₀) := by
        apply Finset.sum_image
        intro u _ v _ huv
        exact Fin.ext (hinj u.val v.val u.isLt v.isLt huv)
      have hcard_flt : (Finset.univ.filter fun j : Fin l ↦ a.val ≤ j.val ∧ j.val < b.val).card =
          S.card := by
        symm
        apply Finset.card_image_of_injective
        intro u v huv; exact Fin.ext (hinj u.val v.val u.isLt v.isLt huv)
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_flt] at hdiff_zero
      linarith
    have hmean_eq : subsetMean x S = subsetMean x c := by
      change (∑ i ∈ S, x i) / (S.card : ℝ) = μ
      have hpos : (0 : ℝ) < (S.card : ℝ) := by
        have := Finset.card_pos.mpr hS_ne; exact_mod_cast this
      rw [hS_sum, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    exact hx S c hS_ne ⟨i₀, hi₀⟩ hS_neq hmean_eq
  have hcard1 := card_negative_cyclic_roots_eq_one z hz_sum 1 hdist
  have hpos_card : 0 < (Finset.univ.filter fun r : Fin l ↦ ∀ j : ℕ, 0 < j → j < l →
      prefixSum z (1 * Equiv.addRight r) j < 0).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos_card
  have ht_neg := (Finset.mem_filter.mp ht).2
  let r := (σ ^ t.val) i₀
  have hr_mem : r ∈ c := hmem_pow t.val
  have hpow_shift : ∀ j : ℕ, (σ ^ j) r = (σ ^ ((j + t.val) % l)) i₀ := by
    intro j
    change (σ ^ j) ((σ ^ t.val) i₀) = _
    have h1 : (σ ^ j) ((σ ^ t.val) i₀) = (σ ^ (j + t.val)) i₀ := by
      change ((σ ^ j) * (σ ^ t.val)) i₀ = _; rw [← pow_add]
    rw [h1]
    have hdiv : j + t.val = l * ((j + t.val) / l) + (j + t.val) % l :=
      (Nat.div_add_mod (j + t.val) l).symm
    have hfix_mul : ∀ q : ℕ, (σ ^ (l * q)) i₀ = i₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add]
        change (σ ^ (l * q)) ((σ ^ l) i₀) = i₀
        rw [hfix, ih]
    conv_lhs => rw [hdiv, add_comm, pow_add]
    change (σ ^ ((j + t.val) % l)) ((σ ^ (l * ((j + t.val) / l))) i₀) = _
    rw [hfix_mul]
  let L := List.ofFn (fun j : Fin l ↦ (σ ^ j.val) r)
  have hL_nodup : L.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    dsimp only at hab
    rw [hpow_shift, hpow_shift] at hab
    have hmod_eq := hinj _ _ (Nat.mod_lt _ hl_pos) (Nat.mod_lt _ hl_pos) hab
    have hfin : a + t = b + t := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add]
      exact hmod_eq
    exact add_right_cancel hfin
  have hL_finset : L.toFinset = c := by
    ext y
    simp only [L, List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hpow_shift]
      exact hmem_pow _
    · intro hy
      obtain ⟨k, hk, rfl⟩ := hsurj y hy
      let j : Fin l := ⟨k, hk⟩ - t
      refine ⟨j, ?_⟩
      rw [hpow_shift]
      have hjt : (j.val + t.val) % l = k := by
        have : (j + t).val = k := by simp [j]
        rwa [Fin.val_add] at this
      rw [hjt]
  have hL_sum : listSum x L = ∑ i ∈ c, x i := by
    rw [listSum_eq_finset_sum x hL_nodup, hL_finset]
  refine ⟨r, hr_mem, hL_nodup, hL_finset, ?_⟩
  refine ⟨by simpa [L] using hl_pos, ?_⟩
  intro j hj0 hjl
  have hjl' : j < l := by simpa [L] using hjl
  have htake : listSum x (L.take j) =
      ∑ u : Fin l with u.val < j, x ((σ ^ u.val) r) := by
    have hmap : (L.take j).map x =
        List.ofFn (fun u : Fin j ↦ x ((σ ^ u.val) r)) := by
      apply List.ext_getElem
      · simp [L, hjl'.le]
      · intro i hi₁ hi₂
        simp [L]
    rw [listSum, hmap, List.sum_ofFn]
    apply Finset.sum_nbij (fun u : Fin j ↦ (⟨u.val, by omega⟩ : Fin l))
    · intro u _; simp
    · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) h)
    · intro v hv
      have hvlt : v.val < j := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val, hvlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro u _; rfl
  have hneg := ht_neg j hj0 hjl'
  have hps : prefixSum z (1 * Equiv.addRight t) j =
      (∑ u : Fin l with u.val < j, x ((σ ^ u.val) r)) - (j : ℝ) * μ := by
    unfold prefixSum
    have hcard_j : (Finset.univ.filter fun u : Fin l ↦ u.val < j).card = j := by
      have heq : (Finset.univ.filter fun u : Fin l ↦ u.val < j) =
          (Finset.univ : Finset (Fin j)).image (fun u ↦ ⟨u.val, by omega⟩) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨⟨u.val, h⟩, rfl⟩, fun ⟨v, hv⟩ ↦ by omega⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro u v huv; exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) huv)
    have hterm : ∀ u : Fin l, z ((1 * Equiv.addRight t) u) = x ((σ ^ u.val) r) - μ := by
      intro u
      change x ((σ ^ (u + t).val) i₀) - μ = x ((σ ^ u.val) r) - μ
      rw [hpow_shift, Fin.val_add]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_j, nsmul_eq_mul]
  rw [hps, ← htake] at hneg
  have hL_len : (L.length : ℝ) = (l : ℝ) := by simp [L]
  rw [hL_len, hL_sum]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
  rw [div_lt_iff₀ hj_pos]
  simpa [μ, subsetMean, mul_comm] using sub_neg.mp hneg

/-- Sort a finite set of nonempty subsets with pairwise distinct means in strictly decreasing
order of `subsetMean x`. -/
private lemma exists_sorted_cycles {m : ℕ} (x : Fin m → ℝ) (hx : HasDistinctMeans x)
    (S : Finset (Finset (Fin m))) (hne : ∀ c ∈ S, c.Nonempty) :
    ∃ L : List (Finset (Fin m)), L.Nodup ∧ (∀ c, c ∈ L ↔ c ∈ S) ∧
      L.Pairwise (fun c₁ c₂ ↦ subsetMean x c₂ < subsetMean x c₁) := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image S (subsetMean x) hSne
    have hcard' : (S.erase c₀).card = k := by
      rw [Finset.card_erase_of_mem hc₀, hcard]; omega
    obtain ⟨L', hnd', hmem', hpw'⟩ :=
      ih (S.erase c₀) (fun c hc ↦ hne c (Finset.mem_of_mem_erase hc)) hcard'
    refine ⟨c₀ :: L', ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h ↦ (Finset.notMem_erase c₀ S) ((hmem' c₀).mp h), hnd'⟩
    · intro c
      rw [List.mem_cons, hmem', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hcS⟩)
        · exact hc₀
        · exact hcS
      · intro hcS
        by_cases h : c = c₀
        · exact Or.inl h
        · exact Or.inr ⟨h, hcS⟩
    · rw [List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, hpw'⟩
      have hc' := (hmem' c).mp hc
      have hne_c : c ≠ c₀ := (Finset.mem_erase.mp hc').1
      have hcS : c ∈ S := Finset.mem_of_mem_erase hc'
      exact lt_of_le_of_ne (hmax c hcS) (hx c c₀ (hne c hcS) (hne c₀ hc₀) hne_c)

/-- Mean of a nonempty list. -/
private noncomputable def listMean {m : ℕ} (x : Fin m → ℝ) (L : List (Fin m)) : ℝ :=
  listSum x L / (L.length : ℝ)

/-- Key uniqueness lemma for the upper convex hull / Bohnenblust–Spitzer decomposition:
if `blocks` is a nonempty list of nonempty lists, each `BelowChord`, with strictly decreasing
means, then `blocks.head.length` is the unique prefix length maximizing the prefix mean of
`blocks.flatten`. -/
private lemma prefix_mean_lt_head_of_ne {m : ℕ} (x : Fin m → ℝ)
    (blocks : List (List (Fin m))) (hbc : ∀ B ∈ blocks, BelowChord x B)
    (hpw : blocks.Pairwise (fun B₁ B₂ ↦ listMean x B₂ < listMean x B₁)) :
    ∀ B₀ rest, blocks = B₀ :: rest →
      ∀ j : ℕ, 0 < j → j ≤ blocks.flatten.length → j ≠ B₀.length →
        listSum x (blocks.flatten.take j) / (j : ℝ) < listMean x B₀ := by
  intro B₀ rest hblocks
  subst hblocks
  have hB₀ : BelowChord x B₀ := hbc B₀ (by simp)
  have hlt_all : ∀ B ∈ rest, listMean x B < listMean x B₀ :=
    (List.pairwise_cons.mp hpw).1
  have hbc_rest : ∀ B ∈ rest, BelowChord x B := fun B hB ↦ hbc B (by simp [hB])
  have hrest_bound : ∀ (bs : List (List (Fin m))),
      (∀ B ∈ bs, BelowChord x B) →
      (∀ B ∈ bs, listMean x B < listMean x B₀) →
      ∀ k : ℕ, 0 < k → k ≤ bs.flatten.length →
        listSum x (bs.flatten.take k) < (k : ℝ) * listMean x B₀ := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ k hk0 hklen
      simp at hklen; omega
    | cons B tail ih =>
      intro hbc' hlt' k hk0 hklen
      have hB := hbc' B (by simp)
      have hBlt := hlt' B (by simp)
      simp only [List.flatten_cons] at hklen ⊢
      by_cases hkB : k ≤ B.length
      · rw [List.take_append_of_le_length hkB]
        rcases lt_or_eq_of_le hkB with hklt | rfl
        · have h1 := hB.2 k hk0 hklt
          have h2 : listSum x (B.take k) / (k : ℝ) < listMean x B₀ := lt_trans h1 hBlt
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
          linarith [(div_lt_iff₀ hkpos).mp h2]
        · rw [List.take_length]
          have hBpos : (0 : ℝ) < (B.length : ℝ) := by exact_mod_cast hB.1
          linarith [(div_lt_iff₀ hBpos).mp hBlt]
      · push Not at hkB
        rw [List.take_append, List.take_of_length_le hkB.le, listSum_append]
        have h1 : listSum x B < (B.length : ℝ) * listMean x B₀ := by
          have hBpos : (0 : ℝ) < (B.length : ℝ) := by exact_mod_cast hB.1
          linarith [(div_lt_iff₀ hBpos).mp hBlt]
        have hlen_tail : k - B.length ≤ tail.flatten.length := by
          simp only [List.length_append] at hklen; omega
        have h2 := ih (fun C hC ↦ hbc' C (by simp [hC])) (fun C hC ↦ hlt' C (by simp [hC]))
          (k - B.length) (by omega) hlen_tail
        have hcast : ((k - B.length : ℕ) : ℝ) = (k : ℝ) - (B.length : ℝ) :=
          Nat.cast_sub hkB.le
        rw [hcast] at h2
        linarith
  intro j hj0 hjlen hjne
  simp only [List.flatten_cons] at hjlen ⊢
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
  rcases lt_or_gt_of_ne hjne with hjlt | hjgt
  · rw [List.take_append_of_le_length hjlt.le]
    exact hB₀.2 j hj0 hjlt
  · rw [List.take_append, List.take_of_length_le hjgt.le, listSum_append]
    have hB₀_sum : listSum x B₀ = (B₀.length : ℝ) * listMean x B₀ := by
      unfold listMean
      have hpos : (0 : ℝ) < (B₀.length : ℝ) := by exact_mod_cast hB₀.1
      field_simp
    have htail := hrest_bound rest hbc_rest hlt_all (j - B₀.length) (by omega) (by
      simp only [List.length_append] at hjlen; omega)
    have hcast : ((j - B₀.length : ℕ) : ℝ) = (j : ℝ) - (B₀.length : ℝ) :=
      Nat.cast_sub hjgt.le
    rw [hcast] at htail
    rw [div_lt_iff₀ hjpos]
    linarith

/-- Two decreasing-mean `BelowChord` block decompositions with the same flattened word must
be identical block by block. -/
private lemma blocks_eq_of_flatten_eq {m : ℕ} (x : Fin m → ℝ)
    (b₁ b₂ : List (List (Fin m)))
    (hbc₁ : ∀ B ∈ b₁, BelowChord x B) (hbc₂ : ∀ B ∈ b₂, BelowChord x B)
    (hpw₁ : b₁.Pairwise (fun B₁ B₂ ↦ listMean x B₂ < listMean x B₁))
    (hpw₂ : b₂.Pairwise (fun B₁ B₂ ↦ listMean x B₂ < listMean x B₁))
    (hflat : b₁.flatten = b₂.flatten) : b₁ = b₂ := by
  induction b₁ generalizing b₂ with
  | nil =>
    cases b₂ with
    | nil => rfl
    | cons B₂ r₂ =>
      exfalso
      have hpos := (hbc₂ B₂ (by simp)).1
      have hlen := congrArg List.length hflat
      simp at hlen
      omega
  | cons B₁ r₁ ih =>
    cases b₂ with
    | nil =>
      exfalso
      have hpos := (hbc₁ B₁ (by simp)).1
      have hlen := congrArg List.length hflat
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at hlen
      omega
    | cons B₂ r₂ =>
      have hlen_eq : B₁.length = B₂.length := by
        by_contra hne
        have h1 := prefix_mean_lt_head_of_ne x (B₁ :: r₁) hbc₁ hpw₁ B₁ r₁ rfl
          B₂.length (hbc₂ B₂ (by simp)).1 (by
            rw [hflat]; simp only [List.flatten_cons, List.length_append]; omega)
          (Ne.symm hne)
        have h2 := prefix_mean_lt_head_of_ne x (B₂ :: r₂) hbc₂ hpw₂ B₂ r₂ rfl
          B₁.length (hbc₁ B₁ (by simp)).1 (by
            rw [← hflat]; simp only [List.flatten_cons, List.length_append]; omega)
          hne
        have heq1 : (B₁ :: r₁).flatten.take B₂.length = B₂ := by
          rw [hflat, List.flatten_cons, List.take_left]
        have heq2 : (B₂ :: r₂).flatten.take B₁.length = B₁ := by
          rw [← hflat, List.flatten_cons, List.take_left]
        rw [heq1] at h1
        rw [heq2] at h2
        unfold listMean at h1 h2
        linarith
      have hB_eq : B₁ = B₂ := by
        have ht := congrArg (List.take B₁.length) hflat
        simp only [List.flatten_cons, List.take_left] at ht
        rw [hlen_eq, List.take_left] at ht
        exact ht
      subst hB_eq
      have hr_flat : r₁.flatten = r₂.flatten := by
        simp only [List.flatten_cons] at hflat
        exact List.append_cancel_left hflat
      congr 1
      exact ih r₂
        (fun B hB ↦ hbc₁ B (by simp [hB])) (fun B hB ↦ hbc₂ B (by simp [hB]))
        (List.pairwise_cons.mp hpw₁).2 (List.pairwise_cons.mp hpw₂).2 hr_flat

/-- Prefix maximum of a decreasing-mean `BelowChord` block concatenation equals the sum of
positive parts of the block sums. -/
private lemma prefixMax_flatten_eq {m : ℕ} (x : Fin m → ℝ)
    (blocks : List (List (Fin m))) (hbc : ∀ B ∈ blocks, BelowChord x B)
    (hpw : blocks.Pairwise (fun B₁ B₂ ↦ listMean x B₂ < listMean x B₁)) :
    (∀ j : ℕ, j ≤ blocks.flatten.length →
      listSum x (blocks.flatten.take j) ≤ (blocks.map fun B ↦ max (listSum x B) 0).sum) ∧
    (∃ j : ℕ, j ≤ blocks.flatten.length ∧
      listSum x (blocks.flatten.take j) = (blocks.map fun B ↦ max (listSum x B) 0).sum) := by
  induction blocks with
  | nil =>
    exact ⟨fun j hj ↦ by simp [listSum], ⟨0, le_rfl, by simp [listSum]⟩⟩
  | cons B rest ih =>
    have hB := hbc B (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    obtain ⟨ih_le, ⟨j₀, hj₀_le, hj₀_eq⟩⟩ := ih (fun C hC ↦ hbc C (by simp [hC])) hpw_cons.2
    have hBpos : (0 : ℝ) < (B.length : ℝ) := by exact_mod_cast hB.1
    constructor
    · intro j hj
      simp only [List.flatten_cons, List.map_cons, List.sum_cons] at hj ⊢
      have hrest_nn : 0 ≤ (rest.map fun C ↦ max (listSum x C) 0).sum := by
        apply List.sum_nonneg
        intro r hr
        obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
        exact le_max_right _ _
      by_cases hjB : j ≤ B.length
      · rw [List.take_append_of_le_length hjB]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.take_zero, listSum_nil]
          linarith [le_max_right (listSum x B) 0]
        · rcases lt_or_eq_of_le hjB with hjlt | rfl
          · have hlt := hB.2 j (by omega) hjlt
            have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
            have h1 : listSum x (B.take j) < (j : ℝ) * (listSum x B / (B.length : ℝ)) := by
              linarith [(div_lt_iff₀ hj_pos).mp hlt]
            have hj_le_B : (j : ℝ) ≤ (B.length : ℝ) := by exact_mod_cast hjlt.le
            have hstep : (j : ℝ) * (listSum x B / (B.length : ℝ)) ≤ max (listSum x B) 0 := by
              rcases le_total (listSum x B) 0 with hneg | hnn
              · have hnonpos : (j : ℝ) * (listSum x B / (B.length : ℝ)) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hj_pos.le
                    (div_nonpos_of_nonpos_of_nonneg hneg hBpos.le)
                linarith [le_max_right (listSum x B) 0]
              · calc (j : ℝ) * (listSum x B / (B.length : ℝ))
                    ≤ (B.length : ℝ) * (listSum x B / (B.length : ℝ)) :=
                      mul_le_mul_of_nonneg_right hj_le_B (div_nonneg hnn hBpos.le)
                  _ = listSum x B := mul_div_cancel₀ _ (ne_of_gt hBpos)
                  _ ≤ max (listSum x B) 0 := le_max_left _ _
            linarith
          · rw [List.take_length]
            linarith [le_max_left (listSum x B) 0]
      · push Not at hjB
        rw [List.take_append, List.take_of_length_le hjB.le, listSum_append]
        have htail := ih_le (j - B.length) (by simp only [List.length_append] at hj; omega)
        linarith [le_max_left (listSum x B) 0]
    · by_cases hB_pos_sum : 0 < listSum x B
      · refine ⟨B.length + j₀, ?_, ?_⟩
        · simp only [List.flatten_cons, List.length_append]; omega
        · simp only [List.flatten_cons, List.map_cons, List.sum_cons]
          rw [List.take_append, List.take_of_length_le (by omega),
            Nat.add_sub_cancel_left, listSum_append, hj₀_eq, max_eq_left hB_pos_sum.le]
      · push Not at hB_pos_sum
        have hB_mean_nonpos : listMean x B ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hB_pos_sum hBpos.le
        have hrest_zero : (rest.map fun C ↦ max (listSum x C) 0).sum = 0 := by
          apply List.sum_eq_zero
          intro r hr
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
          have hClt : listMean x C < listMean x B := hpw_cons.1 C hC
          have hCpos : (0 : ℝ) < (C.length : ℝ) := by exact_mod_cast (hbc C (by simp [hC])).1
          have hCneg : listSum x C ≤ 0 := by
            have : listSum x C / (C.length : ℝ) ≤ 0 := le_trans hClt.le hB_mean_nonpos
            nlinarith [div_mul_cancel₀ (listSum x C) (ne_of_gt hCpos)]
          exact max_eq_right hCneg
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [List.take_zero, listSum_nil, List.map_cons, List.sum_cons,
          max_eq_right hB_pos_sum, hrest_zero, add_zero]

/-- Finite Bohnenblust–Spitzer bijection under `HasDistinctMeans x`. -/
private lemma exists_equiv_prefixMax_eq_cyclePosSum_of_distinct {m : ℕ} (x : Fin m → ℝ)
    (hx : HasDistinctMeans x) :
    ∃ Φ : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m),
      ∀ σ : Equiv.Perm (Fin m), prefixMax x (Φ σ) = cyclePosSum x σ := by
  classical
  have hblocks : ∀ σ : Equiv.Perm (Fin m),
      ∃ bs : List (List (Fin m)),
        (∀ B ∈ bs, BelowChord x B) ∧
        bs.Pairwise (fun B₁ B₂ ↦ listMean x B₂ < listMean x B₁) ∧
        bs.flatten.Nodup ∧
        bs.flatten.length = m ∧
        (bs.map fun B ↦ max (listSum x B) 0).sum = cyclePosSum x σ ∧
        (∀ B ∈ bs, ∀ i : Fin B.length,
          σ (B.get i) = B.get ⟨(i.val + 1) % B.length,
            Nat.mod_lt _ (by have := i.isLt; omega)⟩) := by
    intro σ
    obtain ⟨cs, hcs_nd, hcs_mem, hcs_pw⟩ :=
      exists_sorted_cycles x hx (allCycles σ) (fun c hc ↦ allCycles_nonempty hc)
    let rot : Finset (Fin m) → List (Fin m) := fun c ↦
      if hc : c ∈ allCycles σ then
        let r := (exists_belowChord_cycle x hx σ c hc).choose
        List.ofFn (fun j : Fin c.card ↦ (σ ^ j.val) r)
      else []
    have hrot_spec : ∀ c (hc : c ∈ allCycles σ),
        (rot c).Nodup ∧ (rot c).toFinset = c ∧ BelowChord x (rot c) ∧
        (rot c).length = c.card ∧
        (∀ i : Fin (rot c).length,
          σ ((rot c).get i) = (rot c).get ⟨(i.val + 1) % (rot c).length,
            Nat.mod_lt _ (by have := i.isLt; omega)⟩) := by
      intro c hc
      have hspec := (exists_belowChord_cycle x hx σ c hc).choose_spec
      let r := (exists_belowChord_cycle x hx σ c hc).choose
      have hr_mem : r ∈ c := hspec.1
      have hnd : (List.ofFn (fun j : Fin c.card ↦ (σ ^ j.val) r)).Nodup := hspec.2.1
      have hfs : (List.ofFn (fun j : Fin c.card ↦ (σ ^ j.val) r)).toFinset = c := hspec.2.2.1
      have hbc : BelowChord x (List.ofFn (fun j : Fin c.card ↦ (σ ^ j.val) r)) := hspec.2.2.2
      have hce : cycleOf σ r = c := by
        obtain ⟨j, _, rfl⟩ := by simpa [allCycles] using hc
        exact cycleOf_eq_of_mem hr_mem
      have horb := cycleOf_orbit_spec σ r
      rw [hce] at horb
      have hfix : (σ ^ c.card) r = r := horb.2.1
      refine ⟨by simpa [rot, hc] using hnd, by simpa [rot, hc] using hfs,
        by simpa [rot, hc] using hbc, by simp [rot, hc], ?_⟩
      intro i
      simp only [rot, hc, ↓reduceDIte, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
      have hstep : σ ((σ ^ i.val) r) = (σ ^ (i.val + 1)) r := by
        rw [pow_succ']
        rfl
      rw [hstep]
      have hilt : i.val < c.card := by simpa [rot, hc] using i.isLt
      by_cases hlast : i.val + 1 < c.card
      · rw [Nat.mod_eq_of_lt hlast]
      · have heq : i.val + 1 = c.card := by omega
        rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, hfix]
    let bs := cs.map rot
    refine ⟨bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact (hrot_spec c ((hcs_mem c).mp hc)).2.2.1
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hcs_pw
      intro c₁ c₂ hc₁ hc₂ hlt
      have h1 := hrot_spec c₁ ((hcs_mem c₁).mp hc₁)
      have h2 := hrot_spec c₂ ((hcs_mem c₂).mp hc₂)
      have hm1 : listMean x (rot c₁) = subsetMean x c₁ := by
        unfold listMean subsetMean
        rw [listSum_eq_finset_sum x h1.1, h1.2.1, h1.2.2.2.1]
      have hm2 : listMean x (rot c₂) = subsetMean x c₂ := by
        unfold listMean subsetMean
        rw [listSum_eq_finset_sum x h2.1, h2.2.1, h2.2.2.2.1]
      rwa [hm1, hm2]
    · rw [List.nodup_flatten]
      refine ⟨fun B hB ↦ ?_, ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
        exact (hrot_spec c ((hcs_mem c).mp hc)).1
      · rw [List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ hcs_nd
        intro c₁ c₂ hc₁ hc₂ hne
        have h1 := (hrot_spec c₁ ((hcs_mem c₁).mp hc₁)).2.1
        have h2 := (hrot_spec c₂ ((hcs_mem c₂).mp hc₂)).2.1
        have hdisj := allCycles_pairwiseDisjoint σ
          ((hcs_mem c₁).mp hc₁) ((hcs_mem c₂).mp hc₂) hne
        intro a ha₁ ha₂
        have ha1' : a ∈ c₁ := by rw [← h1]; exact List.mem_toFinset.mpr ha₁
        have ha2' : a ∈ c₂ := by rw [← h2]; exact List.mem_toFinset.mpr ha₂
        exact Finset.disjoint_left.mp hdisj ha1' ha2'
    · have hlen : bs.flatten.length = (cs.map Finset.card).sum := by
        rw [List.length_flatten, List.map_map]
        congr 1
        apply List.map_congr_left
        intro c hc
        exact (hrot_spec c ((hcs_mem c).mp hc)).2.2.2.1
      rw [hlen]
      have hsum_card : (cs.map Finset.card).sum = ∑ c ∈ allCycles σ, c.card := by
        rw [← List.sum_toFinset _ hcs_nd]
        congr 1
        ext c
        simp [hcs_mem]
      rw [hsum_card]
      have hreal : ((∑ c ∈ allCycles σ, c.card : ℕ) : ℝ) = (m : ℝ) := by
        have h1 := sum_allCycles σ (fun _ : Fin m ↦ (1 : ℝ))
        simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum] using h1
      exact_mod_cast hreal
    · unfold cyclePosSum
      rw [List.map_map]
      have hcongr : (cs.map ((fun B ↦ max (listSum x B) 0) ∘ rot)) =
          cs.map (fun c ↦ max (∑ i ∈ c, x i) 0) := by
        apply List.map_congr_left
        intro c hc
        have h1 := hrot_spec c ((hcs_mem c).mp hc)
        simp only [Function.comp_apply, listSum_eq_finset_sum x h1.1, h1.2.1]
      rw [hcongr, ← List.sum_toFinset _ hcs_nd]
      congr 1
      ext c
      simp [hcs_mem]
    · intro B hB i
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      exact (hrot_spec c ((hcs_mem c).mp hc)).2.2.2.2 i
  let bsOf : Equiv.Perm (Fin m) → List (List (Fin m)) := fun σ ↦ (hblocks σ).choose
  let fwd : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun σ ↦
    let w := (bsOf σ).flatten
    have hnd : w.Nodup := (hblocks σ).choose_spec.2.2.1
    have hlen : w.length = m := (hblocks σ).choose_spec.2.2.2.1
    Equiv.ofBijective (fun i : Fin m ↦ w[i.val]'(by omega))
      ((Finite.injective_iff_bijective).mp fun i j hij ↦ by
        have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, by omega⟩)
          (a₂ := ⟨j.val, by omega⟩) hij
        exact Fin.ext (congrArg (Fin.val : Fin w.length → ℕ) h))
  have hfwd_flat : ∀ σ₁ σ₂, fwd σ₁ = fwd σ₂ → (bsOf σ₁).flatten = (bsOf σ₂).flatten := by
    intro σ₁ σ₂ heq
    have hl₁ : (bsOf σ₁).flatten.length = m := (hblocks σ₁).choose_spec.2.2.2.1
    have hl₂ : (bsOf σ₂).flatten.length = m := (hblocks σ₂).choose_spec.2.2.2.1
    apply List.ext_getElem (by omega)
    intro i hi₁ hi₂
    have h := Equiv.Perm.congr_fun heq ⟨i, by omega⟩
    simpa [fwd] using h
  have hfwd_inj : Function.Injective fwd := by
    intro σ₁ σ₂ heq
    have hflat := hfwd_flat σ₁ σ₂ heq
    have hbs_eq : bsOf σ₁ = bsOf σ₂ :=
      blocks_eq_of_flatten_eq x (bsOf σ₁) (bsOf σ₂)
        (hblocks σ₁).choose_spec.1 (hblocks σ₂).choose_spec.1
        (hblocks σ₁).choose_spec.2.1 (hblocks σ₂).choose_spec.2.1 hflat
    ext a
    have ha_mem : a ∈ (bsOf σ₁).flatten := by
      have hnd := (hblocks σ₁).choose_spec.2.2.1
      have hlen := (hblocks σ₁).choose_spec.2.2.2.1
      have hfs : (bsOf σ₁).flatten.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
      exact List.mem_toFinset.mp (by rw [hfs]; exact Finset.mem_univ a)
    obtain ⟨B, hB₁, haB⟩ := List.mem_flatten.mp ha_mem
    have hB₂ : B ∈ bsOf σ₂ := hbs_eq ▸ hB₁
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp haB
    rw [(hblocks σ₁).choose_spec.2.2.2.2.2 B hB₁ i,
      (hblocks σ₂).choose_spec.2.2.2.2.2 B hB₂ i]
  refine ⟨Equiv.ofBijective fwd ((Finite.injective_iff_bijective).mp hfwd_inj), ?_⟩
  intro σ
  have hspec := (hblocks σ).choose_spec
  have hlen : (bsOf σ).flatten.length = m := hspec.2.2.2.1
  have hps_eq : ∀ j : ℕ, j ≤ m →
      prefixSum x (fwd σ) j = listSum x ((bsOf σ).flatten.take j) := by
    intro j hj
    unfold prefixSum listSum
    have hmap : ((bsOf σ).flatten.take j).map x =
        List.ofFn (fun u : Fin j ↦ x (fwd σ ⟨u.val, by omega⟩)) := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_take, hlen, List.length_ofFn, Nat.min_eq_left hj]
      · intro i hi₁ hi₂
        rw [List.getElem_map, List.getElem_take, List.getElem_ofFn]
        rfl
    rw [hmap, List.sum_ofFn]
    symm
    apply Finset.sum_nbij (fun u : Fin j ↦ (⟨u.val, by omega⟩ : Fin m))
    · intro u _; simp
    · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro v hv
      have hvlt : v.val < j := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v.val, hvlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro u _; rfl
  obtain ⟨hle, ⟨j₀, hj₀_le, hj₀_eq⟩⟩ := prefixMax_flatten_eq x (bsOf σ) hspec.1 hspec.2.1
  rw [hspec.2.2.2.2.1] at hle hj₀_eq
  rw [hlen] at hle hj₀_le
  change prefixMax x (fwd σ) = cyclePosSum x σ
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro j hj
    rw [hps_eq j hj]
    exact hle j hj
  · rw [← hj₀_eq, ← hps_eq j₀ hj₀_le]
    exact prefixSum_le_prefixMax x (fwd σ) hj₀_le

/-- Base-`(m + 1)` digit uniqueness: if `0 ≤ c i ≤ m` and `0 ≤ d i ≤ m` with equal weighted
sums `∑ c i * (m + 1)^i = ∑ d i * (m + 1)^i`, then `c = d`. -/
private lemma base_pow_digits_eq {m : ℕ} :
    ∀ (k : ℕ) (c d : ℕ → ℕ),
      (∀ i < k, c i ≤ m) → (∀ i < k, d i ≤ m) →
      ∑ i ∈ Finset.range k, c i * (m + 1) ^ i = ∑ i ∈ Finset.range k, d i * (m + 1) ^ i →
      ∀ i < k, c i = d i := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ k ih =>
    intro c d hc hd hsum
    have hsplit (f : ℕ → ℕ) :
        ∑ i ∈ Finset.range (k + 1), f i * (m + 1) ^ i =
          f 0 + (m + 1) * ∑ i ∈ Finset.range k, f (i + 1) * (m + 1) ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
      ring
    rw [hsplit c, hsplit d] at hsum
    have hc0 : c 0 < m + 1 := Nat.lt_succ_of_le (hc 0 (by omega))
    have hd0 : d 0 < m + 1 := Nat.lt_succ_of_le (hd 0 (by omega))
    have hmod := congrArg (· % (m + 1)) hsum
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hd0] at hmod
    have htail : ∑ i ∈ Finset.range k, c (i + 1) * (m + 1) ^ i =
        ∑ i ∈ Finset.range k, d (i + 1) * (m + 1) ^ i := by
      have hm1 : 0 < m + 1 := Nat.succ_pos m
      nlinarith
    have hrest := ih (fun i ↦ c (i + 1)) (fun i ↦ d (i + 1))
      (fun i hi ↦ hc (i + 1) (by omega)) (fun i hi ↦ hd (i + 1) (by omega)) htail
    intro i hi
    cases i with
    | zero => exact hmod
    | succ i => exact hrest i (by omega)

/-- The geometric moment vector `a i = (m + 1)^i` has distinct subset means. -/
private lemma hasDistinctMeans_base_pow (m : ℕ) :
    HasDistinctMeans (fun i : Fin m ↦ ((m + 1 : ℕ) : ℝ) ^ i.val) := by
  intro S T hSne hTne hST hmean
  unfold subsetMean at hmean
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTne.card_pos
  have hcross : (T.card : ℝ) * ∑ i ∈ S, ((m + 1 : ℕ) : ℝ) ^ i.val =
      (S.card : ℝ) * ∑ i ∈ T, ((m + 1 : ℕ) : ℝ) ^ i.val := by
    field_simp at hmean
    linarith
  have hnat_eq : ∑ i ∈ Finset.range m,
      (if h : i < m then if ⟨i, h⟩ ∈ S then T.card else 0 else 0) * (m + 1) ^ i =
      ∑ i ∈ Finset.range m,
      (if h : i < m then if ⟨i, h⟩ ∈ T then S.card else 0 else 0) * (m + 1) ^ i := by
    have hcast : ((∑ i ∈ Finset.range m,
        (if h : i < m then if ⟨i, h⟩ ∈ S then T.card else 0 else 0) * (m + 1) ^ i : ℕ) : ℝ) =
        ((∑ i ∈ Finset.range m,
        (if h : i < m then if ⟨i, h⟩ ∈ T then S.card else 0 else 0) * (m + 1) ^ i : ℕ) : ℝ) := by
      have hconv (U : Finset (Fin m)) (w : ℕ) :
          ((∑ i ∈ Finset.range m,
            (if h : i < m then if ⟨i, h⟩ ∈ U then w else 0 else 0) * (m + 1) ^ i : ℕ) : ℝ) =
          (w : ℝ) * ∑ i ∈ U, ((m + 1 : ℕ) : ℝ) ^ i.val := by
        rw [Finset.mul_sum, Nat.cast_sum]
        have hrange : ∑ i ∈ Finset.range m,
            (((if h : i < m then if ⟨i, h⟩ ∈ U then w else 0 else 0) * (m + 1) ^ i : ℕ) : ℝ) =
            ∑ i : Fin m, if i ∈ U then (w : ℝ) * ((m + 1 : ℕ) : ℝ) ^ i.val else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ U
          · simp [i.isLt, hi]
          · simp [i.isLt, hi]
        rw [hrange, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hconv S T.card, hconv T S.card, hcross]
    exact_mod_cast hcast
  have hS_le : S.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hT_le : T.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ T
  have hdigits := base_pow_digits_eq (m := m) m
    (fun i ↦ if h : i < m then if ⟨i, h⟩ ∈ S then T.card else 0 else 0)
    (fun i ↦ if h : i < m then if ⟨i, h⟩ ∈ T then S.card else 0 else 0)
    (fun i _ ↦ by split_ifs <;> omega) (fun i _ ↦ by split_ifs <;> omega) hnat_eq
  apply hST
  ext i
  have hd := hdigits i.val i.isLt
  have hTpos' : 0 < T.card := hTne.card_pos
  have hSpos' : 0 < S.card := hSne.card_pos
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T
  · simp [h1, h2]
  · simp only [i.isLt, ↓reduceDIte, h1, h2, ↓reduceIte] at hd; omega
  · simp only [i.isLt, ↓reduceDIte, h1, h2, ↓reduceIte] at hd; omega
  · simp [h1, h2]

/-- **Finite Bohnenblust–Spitzer Identity (Exact Bijection Form)**: for every finite real list
`x : Fin m → ℝ` (with arbitrary ties), there exists a bijection `Φ : S_m ≃ S_m` such that
`prefixMax x (Φ σ) = cyclePosSum x σ` for every permutation `σ ∈ S_m`. -/
theorem exists_equiv_prefixMax_eq_cyclePosSum {m : ℕ} (x : Fin m → ℝ) :
    ∃ Φ : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m),
      ∀ σ : Equiv.Perm (Fin m), prefixMax x (Φ σ) = cyclePosSum x σ := by
  classical
  let a : Fin m → ℝ := fun i ↦ ((m + 1 : ℕ) : ℝ) ^ i.val
  have ha := hasDistinctMeans_base_pow m
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2
  let badRoot : Finset (Fin m) × Finset (Fin m) → ℝ := fun p ↦
    -(subsetMean x p.1 - subsetMean x p.2) / (subsetMean a p.1 - subsetMean a p.2)
  let badSet : Finset ℝ := pairs.image badRoot
  have hgood : ∀ t : ℝ, t ∉ badSet → HasDistinctMeans (fun i ↦ x i + t * a i) := by
    intro t ht S T hSne hTne hST hmean
    have hda : subsetMean a S - subsetMean a T ≠ 0 := sub_ne_zero.mpr (ha S T hSne hTne hST)
    have hlin : subsetMean (fun i ↦ x i + t * a i) S = subsetMean x S + t * subsetMean a S := by
      unfold subsetMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    have hlinT : subsetMean (fun i ↦ x i + t * a i) T = subsetMean x T + t * subsetMean a T := by
      unfold subsetMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    rw [hlin, hlinT] at hmean
    have ht_eq : t = badRoot (S, T) := by
      unfold badRoot
      field_simp [hda]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image_of_mem badRoot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hSne, hTne, hST⟩)
  let posBad := badSet.filter (0 < ·)
  let δ : ℝ := if h : posBad.Nonempty then (posBad.min' h) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact half_pos (Finset.mem_filter.mp (posBad.min'_mem h)).2
    · exact one_pos
  have hseq_good : ∀ k : ℕ, HasDistinctMeans (fun i ↦ x i + (δ / ((k : ℝ) + 1)) * a i) := by
    intro k
    apply hgood
    intro hmem
    have htk_pos : 0 < δ / ((k : ℝ) + 1) := by positivity
    have htk_in : δ / ((k : ℝ) + 1) ∈ posBad := Finset.mem_filter.mpr ⟨hmem, htk_pos⟩
    have hne : posBad.Nonempty := ⟨_, htk_in⟩
    have hmin_le : posBad.min' hne ≤ δ / ((k : ℝ) + 1) := Finset.min'_le _ _ htk_in
    have hδ_eq : δ = posBad.min' hne / 2 := dite_eq_left hne
    have hmin_pos : 0 < posBad.min' hne := (Finset.mem_filter.mp (posBad.min'_mem hne)).2
    have hle1 : δ / ((k : ℝ) + 1) ≤ δ := div_le_self hδ_pos.le (by linarith)
    linarith
  let Φseq : ℕ → (Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m)) := fun k ↦
    (exists_equiv_prefixMax_eq_cyclePosSum_of_distinct _ (hseq_good k)).choose
  have hΦseq : ∀ (k : ℕ) σ,
      prefixMax (fun i ↦ x i + (δ / ((k : ℝ) + 1)) * a i) (Φseq k σ) =
      cyclePosSum (fun i ↦ x i + (δ / ((k : ℝ) + 1)) * a i) σ :=
    fun k ↦ (exists_equiv_prefixMax_eq_cyclePosSum_of_distinct _ (hseq_good k)).choose_spec
  obtain ⟨Φ, hΦ_inf⟩ := Finite.exists_infinite_fiber Φseq
  refine ⟨Φ, fun σ ↦ ?_⟩
  have hcont_lhs : Continuous (fun t : ℝ ↦ prefixMax (fun i ↦ x i + t * a i) (Φ σ)) := by
    unfold prefixMax
    have hsup : ∀ (s : Finset (Fin (m + 1))) (hs : s.Nonempty)
        (f : Fin (m + 1) → ℝ → ℝ), (∀ j ∈ s, Continuous (f j)) →
        Continuous (fun t ↦ s.sup' hs (fun j ↦ f j t)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro hs; simp at hs
      | cons j s hj ih =>
        intro hjs f hf
        by_cases hs : s.Nonempty
        · have heq : (fun t ↦ (Finset.cons j s hj).sup' hjs (fun k ↦ f k t)) =
              (fun t ↦ max (f j t) (s.sup' hs (fun k ↦ f k t))) := by
            ext t; exact Finset.sup'_cons hs _
          rw [heq]
          exact (hf j (by simp)).max (ih hs f (fun k hk ↦ hf k (by simp [hk])))
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          simpa using hf j (by simp)
    apply hsup _ _ (fun j t ↦ prefixSum (fun i ↦ x i + t * a i) (Φ σ) j.val)
    intro j _
    unfold prefixSum
    fun_prop
  have hcont_rhs : Continuous (fun t : ℝ ↦ cyclePosSum (fun i ↦ x i + t * a i) σ) := by
    unfold cyclePosSum
    fun_prop
  have hdiff_zero : prefixMax x (Φ σ) - cyclePosSum x σ = 0 := by
    by_contra hne
    have hε : 0 < |prefixMax x (Φ σ) - cyclePosSum x σ| := abs_pos.mpr hne
    have hcont_diff : Continuous (fun t : ℝ ↦
        prefixMax (fun i ↦ x i + t * a i) (Φ σ) - cyclePosSum (fun i ↦ x i + t * a i) σ) :=
      hcont_lhs.sub hcont_rhs
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_diff.continuousAt _ hε
    obtain ⟨N, hN⟩ := exists_nat_gt (δ / η)
    obtain ⟨k, hk_fib, hk_ge⟩ :=
      (Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hΦ_inf)) N
    have hk_eq : Φseq k = Φ := Set.mem_singleton_iff.mp hk_fib
    have htk_lt : δ / ((k : ℝ) + 1) < η := by
      have hk1 : δ / η < (k : ℝ) + 1 := by
        have hNk : (N : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hη_pos).mp hk1
      linarith
    have hdist : dist (δ / ((k : ℝ) + 1)) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact htk_lt
    have hval := hη hdist
    have hzero_k : prefixMax (fun i ↦ x i + (δ / ((k : ℝ) + 1)) * a i) (Φ σ) -
        cyclePosSum (fun i ↦ x i + (δ / ((k : ℝ) + 1)) * a i) σ = 0 := by
      rw [← hk_eq, hΦseq k σ, sub_self]
    simp only [hzero_k, zero_mul, add_zero, Real.dist_eq, zero_sub, abs_neg] at hval
    exact lt_irrefl _ hval
  linarith

open Classical in
/-- Corollary of Bohnenblust–Spitzer: for every threshold `A`, `prefixMax` and `cyclePosSum` have
the exact same count of permutations `≤ A`. -/
theorem card_prefixMax_le_eq_card_cyclePosSum_le {m : ℕ} (x : Fin m → ℝ) (A : ℝ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ prefixMax x σ ≤ A).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ cyclePosSum x σ ≤ A).card := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_equiv_prefixMax_eq_cyclePosSum x
  symm
  apply Finset.card_bij (fun σ _ ↦ Φ σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [hΦ σ]
  · intro σ₁ _ σ₂ _ h; exact Φ.injective h
  · intro τ hτ
    refine ⟨Φ.symm τ, ?_, Φ.apply_symm_apply τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    have h := hΦ (Φ.symm τ)
    rw [Φ.apply_symm_apply] at h
    rwa [← h]

/-! ### Elementary binomial atom bound and Beta integral -/

/-- Upper Stirling bound: `n! ≤ e · √n · (n / e)^n` for all `n ≥ 1`. -/
private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hle := (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  rw [hsqrt] at hle
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  calc (n.factorial : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) := hle
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by field_simp [hsq2_ne]

/-- **Elementary Binomial Atom Bound** (real-algebraic proof, no Fourier analysis):
for all `1 ≤ L`, `b ≤ L`, and `t ∈ (0, 1)`,
`C(L, b) · t^b · (1 - t)^(L - b) ≤ 1 / √(L · t · (1 - t))`. -/
lemma binomial_atom_le {L b : ℕ} (hL : 1 ≤ L) (hb : b ≤ L) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) ≤
      1 / Real.sqrt ((L : ℝ) * t * (1 - t)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq_pos : 0 < Real.sqrt ((L : ℝ) * t * (1 - t)) := by positivity
  rw [le_div_iff₀ hsq_pos]
  -- Boundary case `b = 0`.
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
    have hsq_le : Real.sqrt ((L : ℝ) * t * (1 - t)) ≤ Real.sqrt ((L : ℝ) * t) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hpow : (1 - t) ^ L ≤ Real.exp (-(L : ℝ) * t) := by
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      calc (1 - t) ^ L ≤ (Real.exp (-t)) ^ L := pow_le_pow_left₀ h1t.le h1 L
        _ = Real.exp (-(L : ℝ) * t) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hprod_sq : ((L : ℝ) * t) * (Real.exp (-(L : ℝ) * t)) ^ 2 ≤ 1 := by
      have hexp2 : (Real.exp (-(L : ℝ) * t)) ^ 2 = Real.exp (-(2 * (L : ℝ) * t)) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      rw [hexp2, Real.exp_neg]
      have hge : (L : ℝ) * t ≤ Real.exp (2 * (L : ℝ) * t) := by
        have := Real.add_one_le_exp (2 * (L : ℝ) * t)
        nlinarith
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    have hprod : Real.sqrt ((L : ℝ) * t) * Real.exp (-(L : ℝ) * t) ≤ 1 := by
      have hsq : (Real.sqrt ((L : ℝ) * t) * Real.exp (-(L : ℝ) * t)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
        exact hprod_sq
      nlinarith [show 0 ≤ Real.sqrt ((L : ℝ) * t) * Real.exp (-(L : ℝ) * t) by positivity]
    calc (1 - t) ^ L * Real.sqrt ((L : ℝ) * t * (1 - t))
        ≤ Real.exp (-(L : ℝ) * t) * Real.sqrt ((L : ℝ) * t) :=
          mul_le_mul hpow hsq_le hsq_pos.le (Real.exp_pos _).le
      _ ≤ 1 := by linarith
  -- Boundary case `b = L`.
  by_cases hbL : b = L
  · rw [hbL]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    have hsq_le : Real.sqrt ((L : ℝ) * t * (1 - t)) ≤ Real.sqrt ((L : ℝ) * (1 - t)) := by
      apply Real.sqrt_le_sqrt
      calc (L : ℝ) * t * (1 - t) = (L : ℝ) * (1 - t) * t := by ring
        _ ≤ (L : ℝ) * (1 - t) := mul_le_of_le_one_right (by positivity) ht1.le
    have hpow : t ^ L ≤ Real.exp (-(L : ℝ) * (1 - t)) := by
      have h1 : t ≤ Real.exp (-(1 - t)) := by linarith [Real.add_one_le_exp (-(1 - t))]
      calc t ^ L ≤ (Real.exp (-(1 - t))) ^ L := pow_le_pow_left₀ ht0.le h1 L
        _ = Real.exp (-(L : ℝ) * (1 - t)) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hprod_sq : ((L : ℝ) * (1 - t)) * (Real.exp (-(L : ℝ) * (1 - t))) ^ 2 ≤ 1 := by
      have hexp2 : (Real.exp (-(L : ℝ) * (1 - t))) ^ 2 = Real.exp (-(2 * (L : ℝ) * (1 - t))) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      rw [hexp2, Real.exp_neg]
      have hge : (L : ℝ) * (1 - t) ≤ Real.exp (2 * (L : ℝ) * (1 - t)) := by
        have := Real.add_one_le_exp (2 * (L : ℝ) * (1 - t))
        nlinarith
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    have hprod : Real.sqrt ((L : ℝ) * (1 - t)) * Real.exp (-(L : ℝ) * (1 - t)) ≤ 1 := by
      have hsq : (Real.sqrt ((L : ℝ) * (1 - t)) * Real.exp (-(L : ℝ) * (1 - t))) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
        exact hprod_sq
      have hnn : 0 ≤ Real.sqrt ((L : ℝ) * (1 - t)) * Real.exp (-(L : ℝ) * (1 - t)) := by positivity
      nlinarith
    calc t ^ L * Real.sqrt ((L : ℝ) * t * (1 - t))
        ≤ Real.exp (-(L : ℝ) * (1 - t)) * Real.sqrt ((L : ℝ) * (1 - t)) :=
          mul_le_mul hpow hsq_le hsq_pos.le (Real.exp_pos _).le
      _ ≤ 1 := by linarith
  -- Interior case `1 ≤ b` and `1 ≤ L - b`.
  have hb1 : 1 ≤ b := by omega
  have hlb1 : 1 ≤ L - b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hlb_pos : (0 : ℝ) < ((L - b : ℕ) : ℝ) := by exact_mod_cast hlb1
  have hsum_L : (b : ℝ) + ((L - b : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast Nat.add_sub_of_le hb
  have hch_eq : (L.choose b : ℝ) =
      (L.factorial : ℝ) / ((b.factorial : ℝ) * ((L - b).factorial : ℝ)) := by
    have hnat : L.choose b * b.factorial * (L - b).factorial = L.factorial :=
      Nat.choose_mul_factorial_mul_factorial hb
    have hcast : (L.choose b : ℝ) * (b.factorial : ℝ) * ((L - b).factorial : ℝ) =
        (L.factorial : ℝ) := by exact_mod_cast hnat
    have hden_ne : (b.factorial : ℝ) * ((L - b).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]
    linarith
  have hL_up := factorial_le_stirling_upper hL
  have hb_lo := Stirling.le_factorial_stirling b
  have hlb_lo := Stirling.le_factorial_stirling (L - b)
  have hch_bound : (L.choose b : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) *
      (Real.sqrt (L : ℝ) / Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ))) *
      ((L : ℝ) ^ L / ((b : ℝ) ^ b * ((L - b : ℕ) : ℝ) ^ (L - b))) := by
    rw [hch_eq]
    have hden_lo :
        (2 * Real.pi) * Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) *
          ((b : ℝ) / Real.exp 1) ^ b * (((L - b : ℕ) : ℝ) / Real.exp 1) ^ (L - b) ≤
        (b.factorial : ℝ) * ((L - b).factorial : ℝ) := by
      have hmul := mul_le_mul hb_lo hlb_lo (by positivity) (by positivity)
      have hsq : Real.sqrt (2 * Real.pi * (b : ℝ)) *
          Real.sqrt (2 * Real.pi * ((L - b : ℕ) : ℝ)) =
          (2 * Real.pi) * Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : 2 * Real.pi * (b : ℝ) * (2 * Real.pi * ((L - b : ℕ) : ℝ)) =
            (2 * Real.pi) ^ 2 * ((b : ℝ) * ((L - b : ℕ) : ℝ)) := by ring
        rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hrearr :
          Real.sqrt (2 * Real.pi * ↑b) * (↑b / Real.exp 1) ^ b *
            (Real.sqrt (2 * Real.pi * ↑(L - b)) * (↑(L - b) / Real.exp 1) ^ (L - b)) =
          (Real.sqrt (2 * Real.pi * ↑b) * Real.sqrt (2 * Real.pi * ↑(L - b))) *
            (↑b / Real.exp 1) ^ b * (↑(L - b) / Real.exp 1) ^ (L - b) := by ring
      rw [hsq] at hrearr
      linarith
    have hden_pos : 0 < (2 * Real.pi) * Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) *
        ((b : ℝ) / Real.exp 1) ^ b * (((L - b : ℕ) : ℝ) / Real.exp 1) ^ (L - b) := by positivity
    calc (L.factorial : ℝ) / ((b.factorial : ℝ) * ((L - b).factorial : ℝ))
        ≤ (Real.exp 1 * Real.sqrt (L : ℝ) * ((L : ℝ) / Real.exp 1) ^ L) /
          ((2 * Real.pi) * Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) *
            ((b : ℝ) / Real.exp 1) ^ b * (((L - b : ℕ) : ℝ) / Real.exp 1) ^ (L - b)) :=
          div_le_div₀ (by positivity) hL_up hden_pos hden_lo
      _ = (Real.exp 1 / (2 * Real.pi)) *
          (Real.sqrt (L : ℝ) / Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ))) *
          ((L : ℝ) ^ L / ((b : ℝ) ^ b * ((L - b : ℕ) : ℝ) ^ (L - b))) := by
          rw [div_pow, div_pow, div_pow]
          have hexp_split : (Real.exp 1) ^ b * (Real.exp 1) ^ (L - b) = (Real.exp 1) ^ L := by
            rw [← pow_add, Nat.add_sub_of_le hb]
          have hene : (Real.exp 1) ^ L ≠ 0 := by positivity
          have hene1 : (Real.exp 1) ^ b ≠ 0 := by positivity
          have hene2 : (Real.exp 1) ^ (L - b) ≠ 0 := by positivity
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hsqb : Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) ≠ 0 := by positivity
          have hb_ne : (b : ℝ) ^ b ≠ 0 := by positivity
          have hlb_ne : ((L - b : ℕ) : ℝ) ^ (L - b) ≠ 0 := by positivity
          rw [← hexp_split]
          field_simp [hene, hene1, hene2, hpi, hsqb, hb_ne, hlb_ne]
  -- Bound the product using `Real.log`.
  set X : ℝ := (Real.exp 1 / (2 * Real.pi)) *
      (Real.sqrt (L : ℝ) / Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ))) *
      ((L : ℝ) ^ L / ((b : ℝ) ^ b * ((L - b : ℕ) : ℝ) ^ (L - b))) *
      t ^ b * (1 - t) ^ (L - b) * Real.sqrt ((L : ℝ) * t * (1 - t))
  have hX_pos : 0 < X := by positivity
  have hle_X : (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
      Real.sqrt ((L : ℝ) * t * (1 - t)) ≤ X := by
    dsimp only [X]
    gcongr
  -- Show `log X ≤ 0`, hence `X ≤ 1`.
  have hlogX : Real.log X ≤ 0 := by
    have hX_eq : X = (Real.exp 1 / (2 * Real.pi)) *
        Real.sqrt (((L : ℝ) * t / (b : ℝ)) * ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ))) *
        ((L : ℝ) * t / (b : ℝ)) ^ b * ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ)) ^ (L - b) := by
      dsimp only [X]
      have hsq_eq : Real.sqrt (L : ℝ) / Real.sqrt ((b : ℝ) * ((L - b : ℕ) : ℝ)) *
          Real.sqrt ((L : ℝ) * t * (1 - t)) =
          Real.sqrt (((L : ℝ) * t / (b : ℝ)) * ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ))) := by
        rw [div_mul_eq_mul_div, ← Real.sqrt_mul hLpos.le, ← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [ne_of_gt hb_pos, ne_of_gt hlb_pos]
      have hpow_eq : (L : ℝ) ^ L = (L : ℝ) ^ b * (L : ℝ) ^ (L - b) := by
        rw [← pow_add, Nat.add_sub_of_le hb]
      rw [hpow_eq, div_pow, mul_pow, div_pow, mul_pow]
      rw [← hsq_eq]
      ring
    rw [hX_eq]
    have hlog_expand : Real.log ((Real.exp 1 / (2 * Real.pi)) *
        Real.sqrt (((L : ℝ) * t / (b : ℝ)) * ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ))) *
        ((L : ℝ) * t / (b : ℝ)) ^ b * ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ)) ^ (L - b)) =
        Real.log (Real.exp 1 / (2 * Real.pi)) +
        ((b : ℝ) + 1 / 2) * Real.log ((L : ℝ) * t / (b : ℝ)) +
        (((L - b : ℕ) : ℝ) + 1 / 2) * Real.log ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    rw [hlog_expand]
    set p : ℝ := (b : ℝ) + 1 / 2
    set q : ℝ := ((L - b : ℕ) : ℝ) + 1 / 2
    have hpq : p + q = (L : ℝ) + 1 := by dsimp [p, q]; linarith
    have hp_pos : 0 < p := by positivity
    have hq_pos : 0 < q := by positivity
    have hsplit1 : Real.log ((L : ℝ) * t / (b : ℝ)) =
        Real.log ((L : ℝ) / ((L : ℝ) + 1)) + Real.log (p / (b : ℝ)) +
        Real.log (((L : ℝ) + 1) * t / p) := by
      have heq : (L : ℝ) * t / (b : ℝ) =
          ((L : ℝ) / ((L : ℝ) + 1)) * (p / (b : ℝ)) * (((L : ℝ) + 1) * t / p) := by
        field_simp [ne_of_gt hb_pos, ne_of_gt hp_pos, show (L : ℝ) + 1 ≠ 0 by positivity]
      rw [heq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hsplit2 : Real.log ((L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ)) =
        Real.log ((L : ℝ) / ((L : ℝ) + 1)) + Real.log (q / ((L - b : ℕ) : ℝ)) +
        Real.log (((L : ℝ) + 1) * (1 - t) / q) := by
      have heq : (L : ℝ) * (1 - t) / ((L - b : ℕ) : ℝ) =
          ((L : ℝ) / ((L : ℝ) + 1)) * (q / ((L - b : ℕ) : ℝ)) *
          (((L : ℝ) + 1) * (1 - t) / q) := by
        field_simp [ne_of_gt hlb_pos, ne_of_gt hq_pos, show (L : ℝ) + 1 ≠ 0 by positivity]
      rw [heq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hterm1 : (p + q) * Real.log ((L : ℝ) / ((L : ℝ) + 1)) ≤ -1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (L : ℝ) / ((L : ℝ) + 1) by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p + q)
      rw [hpq] at hmul ⊢
      have hsimp : ((L : ℝ) + 1) * ((L : ℝ) / ((L : ℝ) + 1) - 1) = -1 := by
        field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    have hterm2 : p * Real.log (((L : ℝ) + 1) * t / p) +
        q * Real.log (((L : ℝ) + 1) * (1 - t) / q) ≤ 0 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((L : ℝ) + 1) * t / p by positivity)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < ((L : ℝ) + 1) * (1 - t) / q by positivity)
      have hm1 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hq_pos.le
      have hs1 : p * (((L : ℝ) + 1) * t / p - 1) = ((L : ℝ) + 1) * t - p := by
        field_simp [ne_of_gt hp_pos]
      have hs2 : q * (((L : ℝ) + 1) * (1 - t) / q - 1) = ((L : ℝ) + 1) * (1 - t) - q := by
        field_simp [ne_of_gt hq_pos]
      linarith
    have hterm3 : p * Real.log (p / (b : ℝ)) ≤ 1 / 2 + (1 / 2) * Real.log (3 / 2) := by
      have h1 : Real.log (p / (b : ℝ)) ≤ p / (b : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : p / (b : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
        have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        dsimp [p]; linarith
      have h3 : Real.log (p / (b : ℝ)) ≤ Real.log (3 / 2) :=
        Real.log_le_log (by positivity) h2
      have h4 : (b : ℝ) * (p / (b : ℝ) - 1) = 1 / 2 := by
        dsimp [p]; field_simp [ne_of_gt hb_pos]; ring
      have h5 : (b : ℝ) * Real.log (p / (b : ℝ)) ≤ 1 / 2 := by
        calc (b : ℝ) * Real.log (p / (b : ℝ)) ≤ (b : ℝ) * (p / (b : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left h1 hb_pos.le
          _ = 1 / 2 := h4
      have h6 : (1 / 2 : ℝ) * Real.log (p / (b : ℝ)) ≤ (1 / 2) * Real.log (3 / 2) := by linarith
      dsimp [p]; linarith
    have hterm4 : q * Real.log (q / ((L - b : ℕ) : ℝ)) ≤ 1 / 2 + (1 / 2) * Real.log (3 / 2) := by
      have h1 : Real.log (q / ((L - b : ℕ) : ℝ)) ≤ q / ((L - b : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : q / ((L - b : ℕ) : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hlb_pos (by norm_num : (0 : ℝ) < 2)]
        have hlb_ge1 : (1 : ℝ) ≤ ((L - b : ℕ) : ℝ) := by exact_mod_cast hlb1
        dsimp [q]; linarith
      have h3 : Real.log (q / ((L - b : ℕ) : ℝ)) ≤ Real.log (3 / 2) :=
        Real.log_le_log (by positivity) h2
      have h4 : ((L - b : ℕ) : ℝ) * (q / ((L - b : ℕ) : ℝ) - 1) = 1 / 2 := by
        dsimp [q]; field_simp [ne_of_gt hlb_pos]; ring
      have h5 : ((L - b : ℕ) : ℝ) * Real.log (q / ((L - b : ℕ) : ℝ)) ≤ 1 / 2 := by
        calc ((L - b : ℕ) : ℝ) * Real.log (q / ((L - b : ℕ) : ℝ))
            ≤ ((L - b : ℕ) : ℝ) * (q / ((L - b : ℕ) : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left h1 hlb_pos.le
          _ = 1 / 2 := h4
      have h6 : (1 / 2 : ℝ) * Real.log (q / ((L - b : ℕ) : ℝ)) ≤ (1 / 2) * Real.log (3 / 2) := by
        linarith
      dsimp [q]; linarith
    have hconst : Real.log (Real.exp 1 / (2 * Real.pi)) + Real.log (3 / 2) ≤ 0 := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_nonpos (by positivity)
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [show Real.exp 1 / (2 * Real.pi) * (3 / 2) = (3 * Real.exp 1) / (4 * Real.pi) by ring,
        div_le_one (by positivity)]
      linarith
    rw [hsplit1, hsplit2]
    linarith
  have hX_le1 : X ≤ 1 := by
    have := Real.exp_le_exp.mpr hlogX
    rw [Real.exp_log hX_pos, Real.exp_zero] at this
    exact this
  linarith

/-- Elementary Beta integral: `∫_0^1 t^a (1 - t)^b dt = a! b! / (a + b + 1)!`. -/
lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha, ha1]
  | succ b ih =>
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun t : ℝ ↦ (1 - t) ^ (b + 1))
      (u' := fun t : ℝ ↦ -((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
      (v := fun t : ℝ ↦ t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
      (v' := fun t : ℝ ↦ t ^ a)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 := h1.pow (b + 1)
        convert h2 using 1
        push_cast; ring)
      (fun t _ ↦ by
        have h1 := (hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ)
        convert h1 using 1
        have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        field_simp [hne])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hbdry : (1 - (1 : ℝ)) ^ (b + 1) * (1 ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) -
        (1 - (0 : ℝ)) ^ (b + 1) * (0 ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    rw [hbdry, zero_sub] at hparts
    have hlhs : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a := by
      congr 1; ext t; ring
    have hrhs : (∫ t in (0 : ℝ)..1, -((b + 1 : ℕ) : ℝ) * (1 - t) ^ b *
          (t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hlhs, hparts, hrhs, neg_mul, neg_neg, ih (a + 1)]
    have hfac1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
    have hfac2 : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
    have hsum_eq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum_eq, Nat.cast_mul, Nat.cast_mul, hfac1, hfac2]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha1]

/-! ### Uniform cycle-sum exposure recursion and prefix-maximum barrier -/

/-- Fraction of permutations `σ : Equiv.Perm α` whose every cycle sum lies in `[-3A, 3A]`. -/
noncomputable def cycleBarrierProb {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ) : ℝ :=
  (Nat.card {σ : Equiv.Perm α // AllCycleSumsBounded x A σ} : ℝ) /
    ((Fintype.card α).factorial : ℝ)

lemma cycleBarrierProb_nonneg {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ) :
    0 ≤ cycleBarrierProb x A := by
  unfold cycleBarrierProb
  positivity

lemma cycleBarrierProb_le_one {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ) :
    cycleBarrierProb x A ≤ 1 := by
  classical
  unfold cycleBarrierProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle : (Finset.univ.filter fun σ : Equiv.Perm α ↦ AllCycleSumsBounded x A σ).card ≤
      (Fintype.card α).factorial := by
    calc (Finset.univ.filter fun σ : Equiv.Perm α ↦ AllCycleSumsBounded x A σ).card
        ≤ (Finset.univ : Finset (Equiv.Perm α)).card := Finset.card_filter_le _ _
      _ = (Fintype.card α).factorial := by rw [Finset.card_univ, Fintype.card_perm]
  have hpos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hle

lemma cycleBarrierProb_neg {α : Type*} [Fintype α] (x : α → ℝ) (A : ℝ) :
    cycleBarrierProb (fun i ↦ -x i) A = cycleBarrierProb x A := by
  classical
  unfold cycleBarrierProb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  congr 3
  apply Finset.filter_congr
  intro σ _
  simp only [AllCycleSumsBounded]
  constructor <;> intro h c hc
  · simpa [Finset.sum_neg_distrib, abs_neg] using h c hc
  · simpa [Finset.sum_neg_distrib, abs_neg] using h c hc

private lemma card_fin_equiv_eq_factorial {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
    (h : Fintype.card β = n) : Fintype.card (Fin n ≃ β) = n.factorial := by
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) (Fintype.equivFinOfCardEq h)),
    Fintype.card_perm, Fintype.card_fin]

/-- Forward map of the pivot-cycle fiber bijection. -/
private noncomputable def pivotFiberTo {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S)
    (σ : Equiv.Perm α) (hS : (cycleOf σ p₀).erase p₀ = S) :
    (Fin S.card ≃ S) × Equiv.Perm {j : α // j ∈ (Finset.univ.erase p₀) \ S} := by
  classical
  let R : Finset α := (Finset.univ.erase p₀) \ S
  have hcyc : cycleOf σ p₀ = insert p₀ S := by
    rw [← hS, Finset.insert_erase (mem_cycleOf_self σ p₀)]
  have hcard : (cycleOf σ p₀).card = S.card + 1 := by
    rw [hcyc, Finset.card_insert_of_notMem hp₀]
  have horb := cycleOf_orbit_spec σ p₀
  let eFun : Fin S.card → S := fun j ↦
    ⟨(σ ^ (j.val + 1)) p₀, by
      have hm : (σ ^ (j.val + 1)) p₀ ∈ cycleOf σ p₀ := horb.2.2.2.1 (j.val + 1)
      have hne : (σ ^ (j.val + 1)) p₀ ≠ p₀ := by
        intro heq
        have h0 : (σ ^ 0) p₀ = p₀ := rfl
        have := horb.2.2.1 (j.val + 1) 0 (by omega) (by omega) (heq.trans h0.symm)
        omega
      rw [hcyc, Finset.mem_insert] at hm
      exact hm.resolve_left hne⟩
  have heInj : Function.Injective eFun := by
    intro a b hab
    have hval : (σ ^ (a.val + 1)) p₀ = (σ ^ (b.val + 1)) p₀ := congrArg Subtype.val hab
    have heq := horb.2.2.1 (a.val + 1) (b.val + 1) (by omega) (by omega) hval
    exact Fin.ext (by omega)
  have hR_inv : ∀ x : α, x ∈ R → σ x ∈ R := by
    intro x hx
    have hxnot : x ∉ cycleOf σ p₀ := by
      rw [hcyc, Finset.mem_insert]
      rintro (rfl | hxS)
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 rfl
      · exact (Finset.mem_sdiff.mp hx).2 hxS
    have hσnot : σ x ∉ cycleOf σ p₀ := by
      intro hm
      apply hxnot
      rw [mem_cycleOf_iff] at hm ⊢
      exact hm.trans ⟨(-1 : ℤ), by simp⟩
    rw [hcyc, Finset.mem_insert] at hσnot
    push Not at hσnot
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hσnot.1, Finset.mem_univ _⟩, hσnot.2⟩
  have hR_inv' : ∀ x : α, x ∈ R → σ⁻¹ x ∈ R := by
    intro x hx
    have hxnot : x ∉ cycleOf σ p₀ := by
      rw [hcyc, Finset.mem_insert]
      rintro (rfl | hxS)
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 rfl
      · exact (Finset.mem_sdiff.mp hx).2 hxS
    have hσnot : σ⁻¹ x ∉ cycleOf σ p₀ := by
      intro hm
      apply hxnot
      rw [mem_cycleOf_iff] at hm ⊢
      exact hm.trans ⟨(1 : ℤ), by simp⟩
    rw [hcyc, Finset.mem_insert] at hσnot
    push Not at hσnot
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hσnot.1, Finset.mem_univ _⟩, hσnot.2⟩
  let σR : Equiv.Perm {j : α // j ∈ R} :=
    { toFun := fun x ↦ ⟨σ x.val, hR_inv x.val x.property⟩
      invFun := fun x ↦ ⟨σ⁻¹ x.val, hR_inv' x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.val) }
  exact (Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
    ⟨heInj, by simp⟩), σR)

/-- Inverse map of the pivot-cycle fiber bijection (as a permutation on `α`). -/
private noncomputable def pivotFiberInvPerm {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S)
    (e : Fin S.card ≃ S) (σR : Equiv.Perm {j : α // j ∈ (Finset.univ.erase p₀) \ S}) :
    Equiv.Perm α := by
  let R : Finset α := (Finset.univ.erase p₀) \ S
  have hpart : ∀ x : α, x = p₀ ∨ x ∈ S ∨ x ∈ R := fun x ↦ by
    by_cases hx0 : x = p₀
    · exact Or.inl hx0
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl hxS)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hxS⟩))
  let f : α → α := fun x ↦
    if hx0 : x = p₀ then
      if hpos : 0 < S.card then (e ⟨0, hpos⟩).val else p₀
    else if hxS : x ∈ S then
      let j := e.symm ⟨x, hxS⟩
      if hlt : j.val + 1 < S.card then (e ⟨j.val + 1, hlt⟩).val else p₀
    else
      (σR ⟨x, ((hpart x).resolve_left hx0).resolve_left hxS⟩).val
  let g : α → α := fun x ↦
    if hx0 : x = p₀ then
      if hpos : 0 < S.card then (e ⟨S.card - 1, by omega⟩).val else p₀
    else if hxS : x ∈ S then
      let j := e.symm ⟨x, hxS⟩
      if hpos : 0 < j.val then (e ⟨j.val - 1, by omega⟩).val else p₀
    else
      (σR⁻¹ ⟨x, ((hpart x).resolve_left hx0).resolve_left hxS⟩).val
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    dsimp only [f, g]
    by_cases hx0 : x = p₀
    · rw [dite_eq_left hx0]
      by_cases hpos : 0 < S.card
      · rw [dite_eq_left hpos]
        have hmem : (e ⟨0, hpos⟩).val ∈ S := (e ⟨0, hpos⟩).property
        have hne : (e ⟨0, hpos⟩).val ≠ p₀ := fun h ↦ hp₀ (h ▸ hmem)
        rw [dite_eq_right hne, dite_eq_left hmem]
        have hsym : e.symm ⟨(e ⟨0, hpos⟩).val, hmem⟩ = ⟨0, hpos⟩ := e.symm_apply_apply _
        simp only [hsym, lt_self_iff_false, ↓reduceDIte]
        exact hx0.symm
      · rw [dite_eq_right hpos, dite_eq_left rfl, dite_eq_right hpos]
        exact hx0.symm
    · rw [dite_eq_right hx0]
      by_cases hxS : x ∈ S
      · rw [dite_eq_left hxS]
        set j := e.symm ⟨x, hxS⟩
        by_cases hlt : j.val + 1 < S.card
        · rw [dite_eq_left hlt]
          have hmem : (e ⟨j.val + 1, hlt⟩).val ∈ S := (e ⟨j.val + 1, hlt⟩).property
          have hne : (e ⟨j.val + 1, hlt⟩).val ≠ p₀ := fun h ↦ hp₀ (h ▸ hmem)
          rw [dite_eq_right hne, dite_eq_left hmem]
          have hsym : e.symm ⟨(e ⟨j.val + 1, hlt⟩).val, hmem⟩ = ⟨j.val + 1, hlt⟩ :=
            e.symm_apply_apply _
          simp only [hsym, Nat.add_pos_right _ Nat.zero_lt_one, ↓reduceDIte, Nat.add_sub_cancel]
          have hfin : (⟨j.val, j.isLt⟩ : Fin S.card) = j := Fin.eta j _
          rw [hfin]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
        · have hpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hjeq : j.val = S.card - 1 := by have := j.isLt; omega
          rw [dite_eq_right hlt, dite_eq_left rfl, dite_eq_left hpos]
          have hfin : (⟨S.card - 1, by omega⟩ : Fin S.card) = j := Fin.ext hjeq.symm
          rw [hfin]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      · rw [dite_eq_right hxS]
        have hxR : x ∈ R := ((hpart x).resolve_left hx0).resolve_left hxS
        have hσR_mem : (σR ⟨x, hxR⟩).val ∈ R := (σR ⟨x, hxR⟩).property
        have hne0 : (σR ⟨x, hxR⟩).val ≠ p₀ :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hσR_mem).1).1 h
        have hneS : (σR ⟨x, hxR⟩).val ∉ S := (Finset.mem_sdiff.mp hσR_mem).2
        rw [dite_eq_right hne0, dite_eq_right hneS]
        exact congrArg Subtype.val (σR.symm_apply_apply ⟨x, hxR⟩)
  · intro x
    dsimp only [f, g]
    by_cases hx0 : x = p₀
    · rw [dite_eq_left hx0]
      by_cases hpos : 0 < S.card
      · rw [dite_eq_left hpos]
        have hmem : (e ⟨S.card - 1, by omega⟩).val ∈ S := (e ⟨S.card - 1, by omega⟩).property
        have hne : (e ⟨S.card - 1, by omega⟩).val ≠ p₀ := fun h ↦ hp₀ (h ▸ hmem)
        rw [dite_eq_right hne, dite_eq_left hmem]
        have hsym : e.symm ⟨(e ⟨S.card - 1, by omega⟩).val, hmem⟩ = ⟨S.card - 1, by omega⟩ :=
          e.symm_apply_apply _
        have hnotlt : ¬ (S.card - 1 + 1 < S.card) := by omega
        simp only [hsym, hnotlt, ↓reduceDIte]
        exact hx0.symm
      · rw [dite_eq_right hpos, dite_eq_left rfl, dite_eq_right hpos]
        exact hx0.symm
    · rw [dite_eq_right hx0]
      by_cases hxS : x ∈ S
      · rw [dite_eq_left hxS]
        set j := e.symm ⟨x, hxS⟩
        by_cases hpos : 0 < j.val
        · rw [dite_eq_left hpos]
          let k : Fin S.card := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hmem : (e k).val ∈ S := (e k).property
          have hne : (e k).val ≠ p₀ := fun h ↦ hp₀ (h ▸ hmem)
          rw [dite_eq_right hne, dite_eq_left hmem]
          have hsym : e.symm ⟨(e k).val, hmem⟩ = k := e.symm_apply_apply k
          have hlt : k.val + 1 < S.card := by dsimp [k]; have := j.isLt; omega
          change (if hlt' : (e.symm ⟨(e k).val, hmem⟩).val + 1 < S.card then
            (e ⟨(e.symm ⟨(e k).val, hmem⟩).val + 1, hlt'⟩).val else p₀) = x
          simp only [hsym, hlt, ↓reduceDIte]
          have hfin : (⟨k.val + 1, hlt⟩ : Fin S.card) = j := Fin.ext (by dsimp [k]; omega)
          rw [hfin]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
        · have hj0 : j.val = 0 := by omega
          have hSpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          rw [dite_eq_right hpos, dite_eq_left rfl, dite_eq_left hSpos]
          have hfin : (⟨0, hSpos⟩ : Fin S.card) = j := Fin.ext hj0.symm
          rw [hfin]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      · rw [dite_eq_right hxS]
        have hxR : x ∈ R := ((hpart x).resolve_left hx0).resolve_left hxS
        have hσR_mem : (σR⁻¹ ⟨x, hxR⟩).val ∈ R := (σR⁻¹ ⟨x, hxR⟩).property
        have hne0 : (σR⁻¹ ⟨x, hxR⟩).val ≠ p₀ :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hσR_mem).1).1 h
        have hneS : (σR⁻¹ ⟨x, hxR⟩).val ∉ S := (Finset.mem_sdiff.mp hσR_mem).2
        rw [dite_eq_right hne0, dite_eq_right hneS]
        exact congrArg Subtype.val (σR.apply_symm_apply ⟨x, hxR⟩)

private lemma pivotFiberInvPerm_pow {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S)
    (e : Fin S.card ≃ S) (σR : Equiv.Perm {j : α // j ∈ (Finset.univ.erase p₀) \ S}) :
    ∀ k : ℕ, (hk : k < S.card) →
      ((pivotFiberInvPerm p₀ S hp₀ e σR) ^ (k + 1)) p₀ = (e ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero =>
    intro hk
    change pivotFiberInvPerm p₀ S hp₀ e σR p₀ = (e ⟨0, hk⟩).val
    simp [pivotFiberInvPerm, hk]
  | succ k ih =>
    intro hk
    rw [pow_succ']
    change pivotFiberInvPerm p₀ S hp₀ e σR
      (((pivotFiberInvPerm p₀ S hp₀ e σR) ^ (k + 1)) p₀) = _
    rw [ih (by omega)]
    have hmem : (e ⟨k, by omega⟩).val ∈ S := (e ⟨k, by omega⟩).property
    have hne : (e ⟨k, by omega⟩).val ≠ p₀ := fun h ↦ hp₀ (h ▸ hmem)
    have hsym : e.symm ⟨(e ⟨k, by omega⟩).val, hmem⟩ = ⟨k, by omega⟩ := e.symm_apply_apply _
    simp [pivotFiberInvPerm, hne, hmem, hsym, hk]

private lemma pivotFiberInvPerm_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S)
    (e : Fin S.card ≃ S) (σR : Equiv.Perm {j : α // j ∈ (Finset.univ.erase p₀) \ S}) :
    (cycleOf (pivotFiberInvPerm p₀ S hp₀ e σR) p₀).erase p₀ = S := by
  set σ := pivotFiberInvPerm p₀ S hp₀ e σR
  have hsub : insert p₀ S ⊆ cycleOf σ p₀ := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hx0 | hxS
    · rw [hx0]; exact mem_cycleOf_self σ p₀
    · rw [mem_cycleOf_iff]
      let j := e.symm ⟨x, hxS⟩
      refine ⟨((j.val + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pivotFiberInvPerm_pow p₀ S hp₀ e σR j.val j.isLt]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
  have hsup : cycleOf σ p₀ ⊆ insert p₀ S := by
    intro x hx
    have hinv : ∀ y ∈ insert p₀ S, σ y ∈ insert p₀ S := by
      intro y hy
      rw [Finset.mem_insert] at hy ⊢
      rcases hy with hy0 | hyS
      · rw [hy0]
        by_cases hpos : 0 < S.card
        · right; simp [σ, pivotFiberInvPerm, hpos]
        · left; simp [σ, pivotFiberInvPerm, hpos]
      · have hne : y ≠ p₀ := fun h ↦ hp₀ (h ▸ hyS)
        have hval : σ y =
            if hlt : (e.symm ⟨y, hyS⟩).val + 1 < S.card then
              (e ⟨(e.symm ⟨y, hyS⟩).val + 1, hlt⟩).val
            else p₀ := by
          change (if hx0 : y = p₀ then _ else if hxS : y ∈ S then _ else _) = _
          rw [dite_eq_right hne, dite_eq_left hyS]
        rw [hval]
        split_ifs
        · exact Or.inr (e _).property
        · exact Or.inl rfl
    have hinv' : ∀ y ∈ insert p₀ S, σ⁻¹ y ∈ insert p₀ S := by
      intro y hy
      rw [Finset.mem_insert] at hy ⊢
      rcases hy with hy0 | hyS
      · rw [hy0]
        by_cases hpos : 0 < S.card
        · right; simp [σ, pivotFiberInvPerm, hpos]
        · left; simp [σ, pivotFiberInvPerm, hpos]
      · have hne : y ≠ p₀ := fun h ↦ hp₀ (h ▸ hyS)
        have hval : σ⁻¹ y =
            if hpos : 0 < (e.symm ⟨y, hyS⟩).val then
              (e ⟨(e.symm ⟨y, hyS⟩).val - 1, by have := (e.symm ⟨y, hyS⟩).isLt; omega⟩).val
            else p₀ := by
          change (if hx0 : y = p₀ then _ else if hxS : y ∈ S then _ else _) = _
          rw [dite_eq_right hne, dite_eq_left hyS]
        rw [hval]
        split_ifs
        · exact Or.inr (e _).property
        · exact Or.inl rfl
    rw [mem_cycleOf_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : (σ ^ ((n : ℤ) + 1)) p₀ = σ ((σ ^ (n : ℤ)) p₀) := by
        rw [add_comm, zpow_add, zpow_one]; rfl
      rw [h1]
      exact hinv _ ih
    | pred n ih =>
      have h1 : (σ ^ (-(n : ℤ) - 1)) p₀ = σ⁻¹ ((σ ^ (-(n : ℤ))) p₀) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
      rw [h1]
      exact hinv' _ ih
  rw [Finset.Subset.antisymm hsup hsub, Finset.erase_insert hp₀]

/-- Bijection between permutations whose pivot cycle is `insert p₀ S` and pairs of a linear
ordering of `S` together with a permutation of the remaining elements `R`. -/
private noncomputable def pivotFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (p₀ : α) (S : Finset α) (hp₀ : p₀ ∉ S) :
    {σ : Equiv.Perm α // (cycleOf σ p₀).erase p₀ = S} ≃
      (Fin S.card ≃ S) × Equiv.Perm {j : α // j ∈ (Finset.univ.erase p₀) \ S} where
  toFun := fun ⟨σ, hS⟩ ↦ pivotFiberTo p₀ S hp₀ σ hS
  invFun := fun ⟨e, σR⟩ ↦
    ⟨pivotFiberInvPerm p₀ S hp₀ e σR, pivotFiberInvPerm_cycle p₀ S hp₀ e σR⟩
  left_inv := by
    rintro ⟨σ, hS⟩
    apply Subtype.ext
    ext x
    have hcyc : cycleOf σ p₀ = insert p₀ S := by
      rw [← hS, Finset.insert_erase (mem_cycleOf_self σ p₀)]
    have hcard : (cycleOf σ p₀).card = S.card + 1 := by
      rw [hcyc, Finset.card_insert_of_notMem hp₀]
    have horb := cycleOf_orbit_spec σ p₀
    set p := pivotFiberTo p₀ S hp₀ σ hS
    change pivotFiberInvPerm p₀ S hp₀ p.1 p.2 x = σ x
    by_cases hx0 : x = p₀
    · subst hx0
      by_cases hpos : 0 < S.card
      · simp [pivotFiberInvPerm, hpos, p, pivotFiberTo]
      · have hcard1 : (cycleOf σ x).card = 1 := by omega
        have hfix := horb.2.1
        rw [hcard1, pow_one] at hfix
        simp [pivotFiberInvPerm, hpos, hfix]
    · by_cases hxS : x ∈ S
      · have hpe : ∀ j : Fin S.card, (p.1 j).val = (σ ^ (j.val + 1)) p₀ := fun _ ↦ rfl
        set j := p.1.symm ⟨x, hxS⟩
        have hx_eq : (σ ^ (j.val + 1)) p₀ = x := by
          rw [← hpe j]
          exact congrArg Subtype.val (p.1.apply_symm_apply ⟨x, hxS⟩)
        dsimp only [pivotFiberInvPerm]
        change (if hx0' : x = p₀ then _ else if hxS' : x ∈ S then _ else _) = σ x
        rw [dite_eq_right hx0, dite_eq_left hxS]
        by_cases hlt : j.val + 1 < S.card
        · rw [dite_eq_left hlt, hpe ⟨j.val + 1, hlt⟩, pow_succ', ← hx_eq]; rfl
        · rw [dite_eq_right hlt]
          have hjeq : j.val + 1 + 1 = (cycleOf σ p₀).card := by have := j.isLt; omega
          have hstep : σ x = (σ ^ (cycleOf σ p₀).card) p₀ := by
            rw [← hjeq, pow_succ', ← hx_eq]; rfl
          rw [hstep, horb.2.1]
      · dsimp only [pivotFiberInvPerm]
        change (if hx0' : x = p₀ then _ else if hxS' : x ∈ S then _ else _) = σ x
        rw [dite_eq_right hx0, dite_eq_right hxS]
        rfl
  right_inv := by
    rintro ⟨e, σR⟩
    ext j
    · exact pivotFiberInvPerm_pow p₀ S hp₀ e σR j.val j.isLt
    · have hne0 : j.val ≠ p₀ :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp j.property).1).1
      have hneS : j.val ∉ S := (Finset.mem_sdiff.mp j.property).2
      change pivotFiberInvPerm p₀ S hp₀ e σR j.val = (σR j).val
      dsimp only [pivotFiberInvPerm]
      change (if hx0' : j.val = p₀ then _ else if hxS' : j.val ∈ S then _ else _) = (σR j).val
      rw [dite_eq_right hne0, dite_eq_right hneS]

/-- Exact pivot-cycle decomposition for `cycleBarrierProb`. -/
private lemma cycleBarrierProb_pivot_eq {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℝ) (A : ℝ) (p₀ : α) :
    cycleBarrierProb x A =
      ∑ S ∈ (Finset.univ.erase p₀).powerset,
        ((S.card.factorial * (Fintype.card α - 1 - S.card).factorial : ℕ) : ℝ) /
          ((Fintype.card α).factorial : ℝ) *
        if |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A then
          cycleBarrierProb (fun i : {j : α // j ∈ (Finset.univ.erase p₀) \ S} ↦ x i.val) A
        else 0 := by
  classical
  unfold cycleBarrierProb
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun σ : Equiv.Perm α ↦ AllCycleSumsBounded x A σ)
    (t := (Finset.univ.erase p₀).powerset)
    (f := fun σ : Equiv.Perm α ↦ (cycleOf σ p₀).erase p₀)
    (fun σ _ ↦ by
      dsimp only
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩)
  rw [hpart, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hp₀ : p₀ ∉ S :=
    fun h ↦ (Finset.notMem_erase p₀ Finset.univ) ((Finset.mem_powerset.mp hS) h)
  let R : Finset α := (Finset.univ.erase p₀) \ S
  have hR_card : R.card = Fintype.card α - 1 - S.card := by
    have hsub : S ⊆ Finset.univ.erase p₀ := Finset.mem_powerset.mp hS
    have htot := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ] at htot
    change R.card + S.card = Fintype.card α - 1 at htot
    omega
  have hgood_iff : ∀ (σ : Equiv.Perm α) (hσ : (cycleOf σ p₀).erase p₀ = S),
      AllCycleSumsBounded x A σ ↔
        |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A ∧
        AllCycleSumsBounded (fun i : {j : α // j ∈ R} ↦ x i.val) A
          (pivotFiberEquiv p₀ S hp₀ ⟨σ, hσ⟩).2 := by
    intro σ hσ
    have hcyc : cycleOf σ p₀ = insert p₀ S := by
      rw [← hσ, Finset.insert_erase (mem_cycleOf_self σ p₀)]
    let σR := (pivotFiberEquiv p₀ S hp₀ ⟨σ, hσ⟩).2
    have hσR_val : ∀ (u : {j : α // j ∈ R}), (σR u).val = σ u.val := fun _ ↦ rfl
    have hσR_zpow : ∀ (n : ℤ) (u : {j : α // j ∈ R}), ((σR ^ n) u).val = (σ ^ n) u.val := by
      intro n
      induction n using Int.induction_on with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        rw [zpow_add, zpow_one, zpow_add, zpow_one]
        change ((σR ^ (n : ℤ)) (σR u)).val = (σ ^ (n : ℤ)) (σ u.val)
        rw [ih, hσR_val]
      | pred n ih =>
        intro u
        rw [zpow_sub, zpow_one, zpow_sub, zpow_one]
        change ((σR ^ (-(n : ℤ))) (σR⁻¹ u)).val = (σ ^ (-(n : ℤ))) (σ⁻¹ u.val)
        rw [ih]
        rfl
    have hsame_R : ∀ (u v : {j : α // j ∈ R}),
        σR.SameCycle u v ↔ σ.SameCycle u.val v.val := by
      intro u v
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n, (hσR_zpow n u).symm⟩
      · rintro ⟨n, hn⟩; exact ⟨n, Subtype.ext ((hσR_zpow n u).trans hn)⟩
    have hcyc_R : ∀ (u : {j : α // j ∈ R}),
        (cycleOf σR u).image Subtype.val = cycleOf σ u.val := by
      intro u
      ext y
      simp only [Finset.mem_image, mem_cycleOf_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (hsame_R u v).mp hv
      · intro hy
        have hyR : y ∈ R := by
          have hnot : y ∉ cycleOf σ p₀ := by
            intro hmem
            have hu_mem : u.val ∈ cycleOf σ p₀ :=
              mem_cycleOf_iff.mpr ((mem_cycleOf_iff.mp hmem).trans hy.symm)
            rw [hcyc, Finset.mem_insert] at hu_mem
            rcases hu_mem with hu0 | huS
            · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp u.property).1).1 hu0
            · exact (Finset.mem_sdiff.mp u.property).2 huS
          rw [hcyc, Finset.mem_insert] at hnot
          push Not at hnot
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩, hnot.2⟩
        exact ⟨⟨y, hyR⟩, (hsame_R u ⟨y, hyR⟩).mpr hy, rfl⟩
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := h (cycleOf σ p₀) (mem_allCycles_iff.mpr ⟨p₀, rfl⟩)
        rwa [hcyc, Finset.sum_insert hp₀] at h0
      · intro c hc
        obtain ⟨u, rfl⟩ := mem_allCycles_iff.mp hc
        have hsum_eq : ∑ i ∈ cycleOf σR u, x i.val = ∑ i ∈ cycleOf σ u.val, x i := by
          rw [← hcyc_R u, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
        rw [hsum_eq]
        exact h (cycleOf σ u.val) (mem_allCycles_iff.mpr ⟨u.val, rfl⟩)
    · rintro ⟨hp0_ok, hR_ok⟩ c hc
      obtain ⟨y, rfl⟩ := mem_allCycles_iff.mp hc
      by_cases hy : y ∈ cycleOf σ p₀
      · rw [cycleOf_eq_of_mem hy, hcyc, Finset.sum_insert hp₀]
        exact hp0_ok
      · have hyR : y ∈ R := by
          rw [hcyc, Finset.mem_insert] at hy
          push Not at hy
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩, hy.2⟩
        have hsum_eq : ∑ i ∈ cycleOf σ y, x i = ∑ i ∈ cycleOf σR ⟨y, hyR⟩, x i.val := by
          rw [← hcyc_R ⟨y, hyR⟩, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
        rw [hsum_eq]
        exact hR_ok (cycleOf σR ⟨y, hyR⟩) (mem_allCycles_iff.mpr ⟨⟨y, hyR⟩, rfl⟩)
  have hfib_card :
      ((Finset.univ.filter fun σ : Equiv.Perm α ↦ AllCycleSumsBounded x A σ).filter
        fun σ ↦ (cycleOf σ p₀).erase p₀ = S).card =
      if |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A then
        S.card.factorial * (Finset.univ.filter fun σR : Equiv.Perm {j : α // j ∈ R} ↦
          AllCycleSumsBounded (fun i : {j : α // j ∈ R} ↦ x i.val) A σR).card
      else 0 := by
    by_cases hok : |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A
    · rw [ite_eq_left hok]
      have hcard_prod : S.card.factorial *
          (Finset.univ.filter fun σR : Equiv.Perm {j : α // j ∈ R} ↦
            AllCycleSumsBounded (fun i : {j : α // j ∈ R} ↦ x i.val) A σR).card =
          ((Finset.univ : Finset (Fin S.card ≃ S)) ×ˢ
            (Finset.univ.filter fun σR : Equiv.Perm {j : α // j ∈ R} ↦
              AllCycleSumsBounded (fun i : {j : α // j ∈ R} ↦ x i.val) A σR)).card := by
        rw [Finset.card_product, Finset.card_univ, card_fin_equiv_eq_factorial (Fintype.card_coe S)]
      rw [hcard_prod]
      apply Finset.card_bij
        (fun σ hσ ↦ pivotFiberEquiv p₀ S hp₀ ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      · intro σ hσ
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        have h2 := (Finset.mem_filter.mp hσ).2
        rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ((hgood_iff σ h2).mp h1).2⟩⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        exact congrArg Subtype.val ((pivotFiberEquiv p₀ S hp₀).injective heq)
      · intro p hp
        let σsub := (pivotFiberEquiv p₀ S hp₀).symm p
        refine ⟨σsub.val, ?_, (pivotFiberEquiv p₀ S hp₀).apply_symm_apply p⟩
        have hgood_R : AllCycleSumsBounded (fun i : {j : α // j ∈ R} ↦ x i.val) A p.2 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        have hgood_σ : AllCycleSumsBounded x A σsub.val := by
          rw [hgood_iff σsub.val σsub.property]
          refine ⟨hok, ?_⟩
          simpa [σsub] using hgood_R
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_σ⟩, σsub.property⟩
    · rw [ite_eq_right hok]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ heq
      exact hok ((hgood_iff σ heq).mp (Finset.mem_filter.mp hσ).2).1
  rw [hfib_card]
  split_ifs with hok
  · rw [Nat.cast_mul, Nat.cast_mul]
    have hRflt : (Finset.univ.filter fun j : α ↦ j ∈ Finset.univ.erase p₀ \ S).card =
        Fintype.card α - 1 - S.card := by
      have : (Finset.univ.filter fun j : α ↦ j ∈ Finset.univ.erase p₀ \ S) = R := by
        ext j; simp [R]
      rw [this, hR_card]
    rw [hRflt]
    have hRne : ((Fintype.card α - 1 - S.card).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hRne]
    congr 2
    ext σR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert Iff.rfl
  · simp

/-- Average over all `L!` orderings of `D'` turns a `t`-weighted subset sum into a Binomial sum
over prefixes of a fixed ordering. -/
private lemma sum_powerset_bern_eq_perm_avg {α : Type*} [DecidableEq α]
    (D' : Finset α) (t : ℝ) (g : Finset α → ℝ) :
    ∑ S ∈ D'.powerset, t ^ S.card * (1 - t) ^ (D'.card - S.card) * g S =
      (1 / (D'.card.factorial : ℝ)) *
        ∑ e : Fin D'.card ≃ D',
          ∑ b ∈ Finset.range (D'.card + 1),
            (D'.card.choose b : ℝ) * t ^ b * (1 - t) ^ (D'.card - b) *
              g ((Finset.univ.filter fun j : Fin D'.card ↦ j.val < b).image fun j ↦ (e j).val) := by
  classical
  set L := D'.card
  -- For each `S ⊆ D'` of size `b`, the number of `e : Fin L ≃ D'` whose `b`-prefix is `S`
  -- equals `b! * (L - b)!`.
  have hcount : ∀ S ∈ D'.powerset,
      (Finset.univ.filter fun e : Fin L ≃ D' ↦
        ((Finset.univ.filter fun j : Fin L ↦ j.val < S.card).image fun j ↦ (e j).val) = S).card =
      S.card.factorial * (L - S.card).factorial := by
    intro S hS
    have hS_sub : S ⊆ D' := Finset.mem_powerset.mp hS
    have hS_le : S.card ≤ L := Finset.card_le_card hS_sub
    let b := S.card
    let T : Finset α := D' \ S
    have hT_card : T.card = L - b := by
      have htot := Finset.card_sdiff_add_card_eq_card hS_sub
      change T.card + b = L at htot
      omega
    have hcard_prod : b.factorial * (L - b).factorial =
        Fintype.card ((Fin b ≃ S) × (Fin (L - b) ≃ T)) := by
      rw [Fintype.card_prod, card_fin_equiv_eq_factorial (Fintype.card_coe S),
        card_fin_equiv_eq_factorial (by rw [Fintype.card_coe, hT_card])]
    rw [hcard_prod, ← Finset.card_univ]
    symm
    let mkE : (Fin b ≃ S) × (Fin (L - b) ≃ T) → (Fin L ≃ D') := fun ⟨e₁, e₂⟩ ↦
      let f : Fin L → D' := fun j ↦
        if hj : j.val < b then
          ⟨(e₁ ⟨j.val, hj⟩).val, hS_sub (e₁ ⟨j.val, hj⟩).property⟩
        else
          ⟨(e₂ ⟨j.val - b, by omega⟩).val,
            (Finset.mem_sdiff.mp (e₂ ⟨j.val - b, by omega⟩).property).1⟩
      have hf : Function.Injective f := by
        intro i j hij
        have hval : (f i).val = (f j).val := congrArg Subtype.val hij
        dsimp only [f] at hval
        by_cases hi : i.val < b <;> by_cases hj : j.val < b
        · simp only [hi, hj, ↓reduceDIte] at hval
          have h1 := e₁.injective (Subtype.ext hval)
          exact Fin.ext (congrArg (Fin.val : Fin b → ℕ) h1)
        · simp only [hi, hj, ↓reduceDIte] at hval
          have h1 : (e₁ ⟨i.val, hi⟩).val ∈ S := (e₁ ⟨i.val, hi⟩).property
          have h2 : (e₂ ⟨j.val - b, by omega⟩).val ∉ S :=
            (Finset.mem_sdiff.mp (e₂ ⟨j.val - b, by omega⟩).property).2
          exact absurd (hval ▸ h1) h2
        · simp only [hi, hj, ↓reduceDIte] at hval
          have h1 : (e₁ ⟨j.val, hj⟩).val ∈ S := (e₁ ⟨j.val, hj⟩).property
          have h2 : (e₂ ⟨i.val - b, by omega⟩).val ∉ S :=
            (Finset.mem_sdiff.mp (e₂ ⟨i.val - b, by omega⟩).property).2
          exact absurd (hval.symm ▸ h1) h2
        · simp only [hi, hj, ↓reduceDIte] at hval
          have h2 := e₂.injective (Subtype.ext hval)
          have hsub : i.val - b = j.val - b := congrArg (Fin.val : Fin (L - b) → ℕ) h2
          exact Fin.ext (by omega)
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf, by simp [L]⟩)
    apply Finset.card_bij (fun p _ ↦ mkE p)
    · rintro ⟨e₁, e₂⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        change (if h : j.val < b then _ else _ : D').val ∈ S
        rw [dite_eq_left hj]
        exact (e₁ ⟨j.val, hj⟩).property
      · intro hy
        let k := e₁.symm ⟨y, hy⟩
        refine ⟨⟨k.val, by omega⟩, k.isLt, ?_⟩
        change (if h : k.val < b then _ else _ : D').val = y
        rw [dite_eq_left k.isLt]
        exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    · rintro ⟨e₁, e₂⟩ _ ⟨e₁', e₂'⟩ _ heq
      ext i
      · have h := congrArg (fun e : Fin L ≃ D' ↦ (e ⟨i.val, by omega⟩).val) heq
        simpa [mkE, i.isLt] using h
      · have h := congrArg (fun e : Fin L ≃ D' ↦ (e ⟨b + i.val, by omega⟩).val) heq
        have hnot : ¬ (b + i.val < b) := by omega
        simpa [mkE, hnot, Nat.add_sub_cancel_left] using h
    · intro e he
      have himg : ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val) = S :=
        (Finset.mem_filter.mp he).2
      have hmem_S : ∀ u : Fin L, u.val < b → (e u).val ∈ S := fun u hu ↦ by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      have hnotmem_S : ∀ u : Fin L, ¬ (u.val < b) → (e u).val ∉ S := fun u hu hm ↦ by
        rw [← himg] at hm
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hm
        have hklt : k.val < b := (Finset.mem_filter.mp hk).2
        have := e.injective (Subtype.ext hkeq)
        have hval := congrArg (Fin.val : Fin L → ℕ) this
        omega
      let e₁Fun : Fin b → S := fun j ↦ ⟨(e ⟨j.val, by omega⟩).val, hmem_S ⟨j.val, by omega⟩ j.isLt⟩
      let e₂Fun : Fin (L - b) → T := fun j ↦
        ⟨(e ⟨b + j.val, by omega⟩).val, Finset.mem_sdiff.mpr
          ⟨(e ⟨b + j.val, by omega⟩).property,
            hnotmem_S ⟨b + j.val, by omega⟩ (by dsimp only; omega)⟩⟩
      have he₁Inj : Function.Injective e₁Fun := fun i j hij ↦ by
        have hval : (e ⟨i.val, by omega⟩).val = (e ⟨j.val, by omega⟩).val :=
          congrArg (Subtype.val : S → α) hij
        have := e.injective (Subtype.ext hval)
        exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) this)
      have he₂Inj : Function.Injective e₂Fun := fun i j hij ↦ by
        have hval : (e ⟨b + i.val, by omega⟩).val = (e ⟨b + j.val, by omega⟩).val :=
          congrArg (Subtype.val : T → α) hij
        have := e.injective (Subtype.ext hval)
        have hfeq := congrArg (Fin.val : Fin L → ℕ) this
        dsimp only at hfeq
        exact Fin.ext (by omega)
      refine ⟨(Equiv.ofBijective e₁Fun ((Fintype.bijective_iff_injective_and_card e₁Fun).mpr
          ⟨he₁Inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩),
        Equiv.ofBijective e₂Fun ((Fintype.bijective_iff_injective_and_card e₂Fun).mpr
          ⟨he₂Inj, by rw [Fintype.card_fin, Fintype.card_coe, hT_card]⟩)), Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j.val < b
      · change (if h : j.val < b then _ else _ : D').val = (e j).val
        rw [dite_eq_left hj]
        rfl
      · change (if h : j.val < b then _ else _ : D').val = (e j).val
        rw [dite_eq_right hj]
        change (e ⟨b + (j.val - b), by omega⟩).val = (e j).val
        have hfin : (⟨b + (j.val - b), by omega⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
        rw [hfin]
  have hfac_ne : (L.factorial : ℝ) ≠ 0 := by positivity
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hfac_ne]
  rw [Finset.sum_comm]
  have hpref_card : ∀ (e : Fin L ≃ D') (b : ℕ), b ≤ L →
      ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val).card = b := by
    intro e b hb
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ e.injective (Subtype.ext hij))]
    have heq : (Finset.univ.filter fun j : Fin L ↦ j.val < b) =
        (Finset.univ : Finset (Fin b)).image (fun u ↦ ⟨u.val, by omega⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨u.val, h⟩, rfl⟩, fun ⟨v, hv⟩ ↦ by omega⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro u v huv; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) huv)
  have hrhs_split :
      ∑ b ∈ Finset.range (L + 1), ∑ e : Fin L ≃ D',
        (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          g ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val) =
      ∑ S ∈ D'.powerset,
        (L.choose S.card : ℝ) * (S.card.factorial * (L - S.card).factorial : ℝ) *
          (t ^ S.card * (1 - t) ^ (L - S.card) * g S) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := D'.powerset) (t := Finset.range (L + 1)) (g := Finset.card)
      (fun S hS ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
    apply Finset.sum_congr rfl
    intro b hb
    have hbL : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := D'.powerset.filter fun S ↦ S.card = b)
      (g := fun e : Fin L ≃ D' ↦
        (Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun y hy ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact (e j).property), hpref_card e b hbL⟩)]
    apply Finset.sum_congr rfl
    intro S hS
    have hS_pow : S ∈ D'.powerset := (Finset.mem_filter.mp hS).1
    have hSb : S.card = b := (Finset.mem_filter.mp hS).2
    have hterm : ∀ e ∈ Finset.univ.filter (fun e : Fin L ≃ D' ↦
        ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val) = S),
        (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          g ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val) =
        (L.choose S.card : ℝ) * t ^ S.card * (1 - t) ^ (L - S.card) * g S := by
      intro e he
      rw [(Finset.mem_filter.mp he).2, hSb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcnt := hcount S hS_pow
    rw [hSb] at hcnt
    rw [hcnt, Nat.cast_mul, ← hSb]
    ring
  rw [hrhs_split, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hS_le : S.card ≤ L := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have hnat : L.choose S.card * (S.card.factorial * (L - S.card).factorial) = L.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hS_le
    linarith
  have hcast : (L.choose S.card : ℝ) * ((S.card.factorial : ℝ) * ((L - S.card).factorial : ℝ)) =
      (L.factorial : ℝ) := by exact_mod_cast hnat
  calc (L.choose S.card : ℝ) * ((S.card.factorial : ℝ) * ((L - S.card).factorial : ℝ)) *
        (t ^ S.card * (1 - t) ^ (L - S.card) * g S)
      = (L.factorial : ℝ) * (t ^ S.card * (1 - t) ^ (L - S.card) * g S) := by rw [hcast]

/-- Pointwise bound on the Binomial prefix sum for a fixed ordering `e : Fin L ≃ D'`. -/
private lemma binom_prefix_barrier_pointwise {α : Type*} [DecidableEq α]
    (D' : Finset α) (x : α → ℝ) (A c : ℝ) (hA : 0 < A) (hL : 1 ≤ D'.card)
    (hpos : ∀ i ∈ D', A ≤ x i) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (e : Fin D'.card ≃ D') :
    ∑ b ∈ Finset.range (D'.card + 1),
      (D'.card.choose b : ℝ) * t ^ b * (1 - t) ^ (D'.card - b) *
        (if |c + ∑ i ∈ (Finset.univ.filter fun j : Fin D'.card ↦ j.val < b).image
              (fun j ↦ (e j).val), x i| ≤ 3 * A
          then min 1 (K * (1 + ((D'.card - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
    Real.exp (-((D'.card : ℝ) * (1 - t)) / 8) +
      min 1 (7 / Real.sqrt ((D'.card : ℝ) * t * (1 - t))) *
        ((2 : ℝ) ^ a * K * (1 + (D'.card : ℝ) * (1 - t)) ^ (-a)) := by
  classical
  let L := D'.card
  let u := (L : ℝ) * (1 - t)
  have hu_pos : 0 < u := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  let pref : ℕ → Finset α := fun b ↦
    (Finset.univ.filter fun j : Fin L ↦ j.val < b).image fun j ↦ (e j).val
  let s : ℕ → ℝ := fun b ↦ c + ∑ i ∈ pref b, x i
  -- Step monotonicity: `b₁ ≤ b₂ ≤ L → s b₁ + (b₂ - b₁) * A ≤ s b₂`.
  have hs_mono : ∀ b₁ b₂ : ℕ, b₁ ≤ b₂ → b₂ ≤ L →
      s b₁ + ((b₂ - b₁ : ℕ) : ℝ) * A ≤ s b₂ := by
    intro b₁ b₂ h12 h2L
    have hsub : pref b₁ ⊆ pref b₂ := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h12⟩, rfl⟩
    have hcard_p : ∀ b ≤ L, (pref b).card = b := by
      intro b hb
      rw [Finset.card_image_of_injective _ (fun i j hij ↦ e.injective (Subtype.ext hij))]
      have heq : (Finset.univ.filter fun j : Fin L ↦ j.val < b) =
          (Finset.univ : Finset (Fin b)).image (fun v ↦ ⟨v.val, by omega⟩) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨⟨v.val, h⟩, rfl⟩, fun ⟨w, hw⟩ ↦ by omega⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro v w hvw; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hvw)
    have hdiff_card : (pref b₂ \ pref b₁).card = b₂ - b₁ := by
      have htot := Finset.card_sdiff_add_card_eq_card hsub
      rw [hcard_p b₂ h2L, hcard_p b₁ (le_trans h12 h2L)] at htot
      omega
    have hsum_diff : ((b₂ - b₁ : ℕ) : ℝ) * A ≤ ∑ i ∈ pref b₂ \ pref b₁, x i := by
      calc ((b₂ - b₁ : ℕ) : ℝ) * A
          = ∑ _i ∈ pref b₂ \ pref b₁, A := by
            rw [Finset.sum_const, hdiff_card, nsmul_eq_mul]
        _ ≤ ∑ i ∈ pref b₂ \ pref b₁, x i := Finset.sum_le_sum fun i hi ↦ by
            have hi2 := (Finset.mem_sdiff.mp hi).1
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi2
            exact hpos _ (e j).property
    have hsplit : ∑ i ∈ pref b₂, x i = (∑ i ∈ pref b₁, x i) + ∑ i ∈ pref b₂ \ pref b₁, x i := by
      rw [add_comm, Finset.sum_sdiff hsub]
    dsimp only [s]
    linarith
  -- At most 7 values of `b ∈ range (L + 1)` hit `|s b| ≤ 3 * A`.
  let J := (Finset.range (L + 1)).filter fun b ↦ |s b| ≤ 3 * A
  have hJ_card : J.card ≤ 7 := by
    by_cases hJne : J.Nonempty
    · let bmin := J.min' hJne
      let bmax := J.max' hJne
      have hbmin_mem : bmin ∈ J := J.min'_mem hJne
      have hbmax_mem : bmax ∈ J := J.max'_mem hJne
      have hle_mm : bmin ≤ bmax := J.min'_le bmax hbmax_mem
      have hbmax_le : bmax ≤ L :=
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hbmax_mem).1)
      have h1 : |s bmin| ≤ 3 * A := (Finset.mem_filter.mp hbmin_mem).2
      have h2 : |s bmax| ≤ 3 * A := (Finset.mem_filter.mp hbmax_mem).2
      have hgap := hs_mono bmin bmax hle_mm hbmax_le
      have hgap6 : ((bmax - bmin : ℕ) : ℝ) * A ≤ 6 * A := by
        have := abs_le.mp h1
        have := abs_le.mp h2
        linarith
      have hgap_nat : bmax - bmin ≤ 6 := by
        have : ((bmax - bmin : ℕ) : ℝ) ≤ 6 := by nlinarith
        exact_mod_cast this
      have hJ_sub : J ⊆ Finset.Icc bmin (bmin + 6) := by
        intro b hb
        rw [Finset.mem_Icc]
        have hlo : bmin ≤ b := J.min'_le b hb
        have hhi : b ≤ bmax := J.le_max' b hb
        omega
      calc J.card ≤ (Finset.Icc bmin (bmin + 6)).card := Finset.card_le_card hJ_sub
        _ = 7 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      simp [hJne]
  -- Split the sum into `L - b < u / 2` (tail) and `u / 2 ≤ L - b` (main).
  let Bbad := (Finset.range (L + 1)).filter fun b ↦ ((L - b : ℕ) : ℝ) < u / 2
  let Bgood := (Finset.range (L + 1)).filter fun b ↦ ¬ (((L - b : ℕ) : ℝ) < u / 2)
  have hsplit_sum :
      ∑ b ∈ Finset.range (L + 1),
        (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) =
      (∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
        (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0)) +
      (∑ b ∈ Bgood, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
        (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0)) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1))
      (fun b ↦ ((L - b : ℕ) : ℝ) < u / 2) _).symm
  rw [hsplit_sum]
  -- Bound Part 1 (`Bbad`): Chernoff bound via `2 ^ (u/2) * (t + (1-t)/2)^L ≤ exp(-u/8)`.
  have hbad_le :
      ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
        (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
      Real.exp (-u / 8) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hle1 :
        ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
        ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) := by
      apply Finset.sum_le_sum
      intro b _
      have hcoeff_nn : 0 ≤ (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) := by positivity
      have hind_le :
          (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤ 1 := by
        split_ifs
        · exact min_le_left _ _
        · norm_num
      nlinarith
    have hmarkov :
        ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) ≤
        Real.exp (Real.log 2 * (u / 2)) *
          ∑ b ∈ Finset.range (L + 1), (L.choose b : ℝ) * t ^ b * ((1 - t) / 2) ^ (L - b) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)
          ≤ ∑ b ∈ Bbad, Real.exp (Real.log 2 * (u / 2)) *
              ((L.choose b : ℝ) * t ^ b * ((1 - t) / 2) ^ (L - b)) := by
            apply Finset.sum_le_sum
            intro b hb
            have hlt_u : ((L - b : ℕ) : ℝ) < u / 2 := (Finset.mem_filter.mp hb).2
            have hpow2 : (2 : ℝ) ^ (L - b) ≤ Real.exp (Real.log 2 * (u / 2)) := by
              have h2eq : (2 : ℝ) ^ (L - b) = Real.exp (Real.log 2 * ((L - b : ℕ) : ℝ)) := by
                rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
              rw [h2eq]
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hlt_u.le (Real.log_nonneg (by norm_num)))
            have hdiv : ((1 - t) / 2) ^ (L - b) = (1 - t) ^ (L - b) / (2 : ℝ) ^ (L - b) :=
              div_pow (1 - t) 2 (L - b)
            rw [hdiv]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L - b) := by positivity
            have hcoef : 0 ≤ (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) := by positivity
            calc (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)
                = ((2 : ℝ) ^ (L - b) / (2 : ℝ) ^ (L - b)) *
                    ((L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)) := by
                  rw [div_self (ne_of_gt h2pos), one_mul]
              _ ≤ (Real.exp (Real.log 2 * (u / 2)) / (2 : ℝ) ^ (L - b)) *
                    ((L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)) := by
                  gcongr
              _ = Real.exp (Real.log 2 * (u / 2)) *
                    ((L.choose b : ℝ) * t ^ b * ((1 - t) ^ (L - b) / (2 : ℝ) ^ (L - b))) := by ring
        _ ≤ ∑ b ∈ Finset.range (L + 1), Real.exp (Real.log 2 * (u / 2)) *
              ((L.choose b : ℝ) * t ^ b * ((1 - t) / 2) ^ (L - b)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
    have hbinom :
        ∑ b ∈ Finset.range (L + 1), (L.choose b : ℝ) * t ^ b * ((1 - t) / 2) ^ (L - b) =
        (t + (1 - t) / 2) ^ L := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hbase : (t + (1 - t) / 2) ^ L ≤ Real.exp (-u / 2) := by
      have h1 : t + (1 - t) / 2 = 1 - (1 - t) / 2 := by ring
      have h2 : 1 - (1 - t) / 2 ≤ Real.exp (-((1 - t) / 2)) := by
        linarith [Real.add_one_le_exp (-((1 - t) / 2))]
      have hnn : 0 ≤ t + (1 - t) / 2 := by linarith
      calc (t + (1 - t) / 2) ^ L
          ≤ (Real.exp (-((1 - t) / 2))) ^ L := pow_le_pow_left₀ hnn (by linarith) L
        _ = Real.exp (-u / 2) := by
            rw [← Real.exp_natCast_mul]
            congr 1; dsimp [u]; ring
    have hexp_le : Real.exp (Real.log 2 * (u / 2)) * Real.exp (-u / 2) ≤ Real.exp (-u / 8) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith
    calc ∑ b ∈ Bbad, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0)
        ≤ Real.exp (Real.log 2 * (u / 2)) * (t + (1 - t) / 2) ^ L := by
          rw [← hbinom]; exact le_trans hle1 hmarkov
      _ ≤ Real.exp (Real.log 2 * (u / 2)) * Real.exp (-u / 2) :=
          mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
      _ ≤ Real.exp (-u / 8) := hexp_le
  -- Bound Part 2 (`Bgood`): each term has `1 + (L - b) ≥ (1 + u) / 2`, and at most 7 terms
  -- are nonzero, each bounded by `1 / √(L t (1 - t))`, while the total Binomial sum is `≤ 1`.
  have hgood_le :
      ∑ b ∈ Bgood, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
        (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
      min 1 (7 / Real.sqrt ((L : ℝ) * t * (1 - t))) *
        ((2 : ℝ) ^ a * K * (1 + u) ^ (-a)) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    set M := (2 : ℝ) ^ a * K * (1 + u) ^ (-a)
    have hM_nn : 0 ≤ M := by positivity
    have hterm_le : ∀ b ∈ Bgood,
        (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
        if |s b| ≤ 3 * A then M else 0 := by
      intro b hb
      have hge : u / 2 ≤ ((L - b : ℕ) : ℝ) := not_lt.mp (Finset.mem_filter.mp hb).2
      split_ifs
      · apply le_trans (min_le_right _ _)
        have hbase_le : (1 + u) / 2 ≤ 1 + ((L - b : ℕ) : ℝ) := by linarith
        have hrpow_le : (1 + ((L - b : ℕ) : ℝ)) ^ (-a) ≤ ((1 + u) / 2) ^ (-a) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hbase_le ha)
        have hsplit_rpow : ((1 + u) / 2) ^ (-a) = (2 : ℝ) ^ a * (1 + u) ^ (-a) := by
          rw [Real.div_rpow (by positivity) (by positivity),
            show (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ a)⁻¹ from Real.rpow_neg (by norm_num) a,
            div_inv_eq_mul, mul_comm]
        calc K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)
            ≤ K * ((1 + u) / 2) ^ (-a) := mul_le_mul_of_nonneg_left hrpow_le hK
          _ = M := by rw [hsplit_rpow]; dsimp [M]; ring
      · exact le_rfl
    have hstep1 :
        ∑ b ∈ Bgood, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
          (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0) ≤
        (∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
          (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)) * M := by
      calc ∑ b ∈ Bgood, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
            (if |s b| ≤ 3 * A then min 1 (K * (1 + ((L - b : ℕ) : ℝ)) ^ (-a)) else 0)
          ≤ ∑ b ∈ Bgood, (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
            (if |s b| ≤ 3 * A then M else 0) :=
            Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hterm_le b hb) (by positivity)
        _ = (∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
            (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)) * M := by
            symm
            rw [Finset.sum_mul, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro b _
            split_ifs <;> ring
    have hprob_le_one :
        ∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
          (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) ≤ 1 := by
      calc ∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
            (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)
          ≤ ∑ b ∈ Finset.range (L + 1), (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              (fun _ _ _ ↦ by positivity)
        _ = (t + (1 - t)) ^ L := by
            rw [add_pow]
            apply Finset.sum_congr rfl
            intro b _; ring
        _ = 1 := by simp
    have hprob_le_atom :
        ∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
          (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) ≤
        7 / Real.sqrt ((L : ℝ) * t * (1 - t)) := by
      have hsubJ : Bgood.filter (fun b ↦ |s b| ≤ 3 * A) ⊆ J := by
        intro b hb
        have h1 := Finset.mem_filter.mp hb
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨h2.1, h1.2⟩
      calc ∑ b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
            (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b)
          ≤ ∑ _b ∈ Bgood.filter (fun b ↦ |s b| ≤ 3 * A),
            1 / Real.sqrt ((L : ℝ) * t * (1 - t)) := by
            apply Finset.sum_le_sum
            intro b hb
            have hbL : b ≤ L :=
              Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hsubJ hb)).1)
            exact binomial_atom_le hL hbL ht0 ht1
        _ = ((Bgood.filter (fun b ↦ |s b| ≤ 3 * A)).card : ℝ) *
            (1 / Real.sqrt ((L : ℝ) * t * (1 - t))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (7 : ℝ) * (1 / Real.sqrt ((L : ℝ) * t * (1 - t))) := by
            have hcle : ((Bgood.filter (fun b ↦ |s b| ≤ 3 * A)).card : ℝ) ≤ 7 := by
              exact_mod_cast le_trans (Finset.card_le_card hsubJ) hJ_card
            gcongr
        _ = 7 / Real.sqrt ((L : ℝ) * t * (1 - t)) := by ring
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right (le_min hprob_le_one hprob_le_atom) hM_nn)
  linarith

/-- One-step Beta-Binomial exposure inequality: if `cycleBarrierProb y A ≤ K (1 + h)^(-a)` holds
uniformly for all finite lists with `h` designated entries `≥ A`, then for any list with
`h = L + 1 ≥ 2` designated entries `≥ A`, `cycleBarrierProb x A` obeys the exposure bound. -/
private lemma cycleBarrierProb_exposure_step {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hIH : ∀ {β : Type} [Fintype β] (y : β → ℝ) (A : ℝ) (D : Finset β),
      0 < A → (∀ i ∈ D, A ≤ y i) →
      cycleBarrierProb y A ≤ K * (1 + (D.card : ℝ)) ^ (-a))
    {α : Type} [Fintype α] (x : α → ℝ) (A : ℝ) (D : Finset α)
    (hA : 0 < A) (hD2 : 2 ≤ D.card) (hDpos : ∀ i ∈ D, A ≤ x i) :
    let L := D.card - 1
    cycleBarrierProb x A ≤
      8 / (L : ℝ) +
      14 * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2) +
      14 * (2 : ℝ) ^ a * K *
        ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-a - 1 / 2) := by
  classical
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀D⟩ := hDne
  let D' : Finset α := D.erase p₀
  let L : ℕ := D'.card
  have hL_eq : L = D.card - 1 := Finset.card_erase_of_mem hp₀D
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let U : Finset α := (Finset.univ.erase p₀) \ D'
  have hD'_sub : D' ⊆ Finset.univ.erase p₀ := fun i hi ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  have hdisj : Disjoint U D' := disjoint_sdiff_self_left
  have hunion : U ∪ D' = Finset.univ.erase p₀ := Finset.sdiff_union_of_subset hD'_sub
  have hcard_m : U.card + L = Fintype.card α - 1 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ] at this
    omega
  rw [cycleBarrierProb_pivot_eq x A p₀]
  let g : Finset α → ℝ := fun S ↦
    if |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A then
      min 1 (K * (1 + ((L - (S ∩ D').card : ℕ) : ℝ)) ^ (-a))
    else 0
  have hbound_S : ∀ S ∈ (Finset.univ.erase p₀).powerset,
      (if |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A then
        cycleBarrierProb (fun i : {j : α // j ∈ (Finset.univ.erase p₀) \ S} ↦ x i.val) A
      else 0) ≤ g S := by
    intro S hS
    dsimp only [g]
    split_ifs with hok
    · apply le_min (by convert cycleBarrierProb_le_one _ _)
      let D_R : Finset {j : α // j ∈ (Finset.univ.erase p₀) \ S} :=
        Finset.univ.filter fun j ↦ j.val ∈ D'
      have hD_R_card : D_R.card = L - (S ∩ D').card := by
        have himg : D_R.image Subtype.val = D' \ S := by
          ext y
          simp only [D_R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists, Finset.mem_sdiff]
          constructor
          · rintro ⟨z, ⟨_, hzS⟩, hzD', rfl⟩
            exact ⟨hzD', hzS⟩
          · rintro ⟨hyD', hyS⟩
            exact ⟨y, ⟨hD'_sub hyD', hyS⟩, hyD', rfl⟩
        have hc : D_R.card = (D' \ S).card := by
          rw [← himg]; exact (Finset.card_image_of_injective D_R Subtype.val_injective).symm
        have htot := Finset.card_sdiff_add_card_inter D' S
        have hinter : (D' ∩ S).card = (S ∩ D').card := by rw [Finset.inter_comm]
        omega
      have hIH_R := hIH (fun i : {j : α // j ∈ (Finset.univ.erase p₀) \ S} ↦ x i.val) A D_R hA
        (fun i hi ↦ by
          have hiD' : i.val ∈ D' := (Finset.mem_filter.mp hi).2
          exact hDpos i.val (Finset.mem_of_mem_erase hiD'))
      rw [hD_R_card] at hIH_R
      convert hIH_R
    · exact le_rfl
  let P : ℝ → ℝ := fun t ↦
    ∑ S ∈ (Finset.univ.erase p₀).powerset,
      t ^ S.card * (1 - t) ^ (Fintype.card α - 1 - S.card) * g S
  have hint_sum : ∀ (s : Finset (Finset α)) (f : Finset α → ℝ → ℝ),
      (∀ S ∈ s, Continuous (f S)) →
      IntervalIntegrable (fun t ↦ ∑ S ∈ s, f S t) MeasureTheory.volume (0 : ℝ) 1 ∧
      ∑ S ∈ s, ∫ t in (0 : ℝ)..1, f S t = ∫ t in (0 : ℝ)..1, ∑ S ∈ s, f S t := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨Continuous.intervalIntegrable continuous_const _ _, by simp⟩
    | cons S s hS ih =>
      obtain ⟨h2, heq⟩ := ih (fun T hT ↦ hf T (by simp [hT]))
      have h1 : IntervalIntegrable (f S) MeasureTheory.volume (0 : ℝ) 1 :=
        (hf S (by simp)).intervalIntegrable (0 : ℝ) 1
      refine ⟨?_, ?_⟩
      · convert h1.add h2 using 1
        ext t; exact Finset.sum_cons hS
      · rw [Finset.sum_cons, heq, ← intervalIntegral.integral_add h1 h2]
        congr 1; ext t; rw [Finset.sum_cons]
  have hle_intP :
      ∑ S ∈ (Finset.univ.erase p₀).powerset,
        ((S.card.factorial * (Fintype.card α - 1 - S.card).factorial : ℕ) : ℝ) /
          ((Fintype.card α).factorial : ℝ) *
        (if |x p₀ + ∑ i ∈ S, x i| ≤ 3 * A then
          cycleBarrierProb (fun i : {j : α // j ∈ (Finset.univ.erase p₀) \ S} ↦ x i.val) A
        else 0) ≤ ∫ t in (0 : ℝ)..1, P t := by
    calc _ ≤ ∑ S ∈ (Finset.univ.erase p₀).powerset,
            ((S.card.factorial * (Fintype.card α - 1 - S.card).factorial : ℕ) : ℝ) /
              ((Fintype.card α).factorial : ℝ) * g S :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hbound_S S hS) (by positivity)
      _ = ∑ S ∈ (Finset.univ.erase p₀).powerset,
            ∫ t in (0 : ℝ)..1, t ^ S.card * (1 - t) ^ (Fintype.card α - 1 - S.card) * g S := by
          apply Finset.sum_congr rfl
          intro S hS
          have hSle : S.card ≤ Fintype.card α - 1 := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hS)
            rwa [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ] at this
          have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨p₀⟩
          have hsum_m : S.card + (Fintype.card α - 1 - S.card) + 1 = Fintype.card α := by omega
          rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow, hsum_m]
      _ = ∫ t in (0 : ℝ)..1, P t :=
          (hint_sum _ _ (fun S _ ↦ by fun_prop)).2
  -- Pointwise bound on `P t` for every `t ∈ (0, 1)`.
  have hP_le : ∀ t : ℝ, 0 < t → t < 1 →
      P t ≤ Real.exp (-((L : ℝ) * (1 - t)) / 8) +
        min 1 (7 / Real.sqrt ((L : ℝ) * t * (1 - t))) *
          ((2 : ℝ) ^ a * K * (1 + (L : ℝ) * (1 - t)) ^ (-a)) := by
    intro t ht0 ht1
    -- Factor `S = S_U ∪ S_D`.
    have hfactor : P t =
        ∑ S_U ∈ U.powerset, t ^ S_U.card * (1 - t) ^ (U.card - S_U.card) *
          ∑ S_D ∈ D'.powerset, t ^ S_D.card * (1 - t) ^ (L - S_D.card) * g (S_U ∪ S_D) := by
      dsimp only [P]
      have hbij :
          ∑ S ∈ (Finset.univ.erase p₀).powerset,
            t ^ S.card * (1 - t) ^ (Fintype.card α - 1 - S.card) * g S =
          ∑ p ∈ U.powerset ×ˢ D'.powerset,
            t ^ (p.1 ∪ p.2).card * (1 - t) ^ (Fintype.card α - 1 - (p.1 ∪ p.2).card) *
              g (p.1 ∪ p.2) := by
        symm
        apply Finset.sum_nbij (fun p : Finset α × Finset α ↦ p.1 ∪ p.2)
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Finset.mem_powerset, ← hunion]
          exact Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2)
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨h11, h12⟩ := Finset.mem_product.mp hp₁
          obtain ⟨h21, h22⟩ := Finset.mem_product.mp hp₂
          have hp11 := Finset.mem_powerset.mp h11
          have hp12 := Finset.mem_powerset.mp h12
          have hp21 := Finset.mem_powerset.mp h21
          have hp22 := Finset.mem_powerset.mp h22
          have hfst : p₁.1 = p₂.1 := by
            have := congrArg (· ∩ U) heq
            simp only [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr hp11, Finset.inter_eq_left.mpr hp21,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp12 hdisj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp22 hdisj.symm),
              Finset.union_empty] at this
            exact this
          have hsnd : p₁.2 = p₂.2 := by
            have := congrArg (· ∩ D') heq
            simp only [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr hp12, Finset.inter_eq_left.mpr hp22,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp11 hdisj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp21 hdisj),
              Finset.empty_union] at this
            exact this
          exact Prod.ext hfst hsnd
        · intro S hS
          refine ⟨(S ∩ U, S ∩ D'), Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
             Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
          dsimp only
          rw [← Finset.inter_union_distrib_left, hunion,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro S_U hSU
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S_D hSD
      have hp1 := Finset.mem_powerset.mp hSU
      have hp2 := Finset.mem_powerset.mp hSD
      have hpd : Disjoint S_U S_D := hdisj.mono hp1 hp2
      have hcard_u : (S_U ∪ S_D).card = S_U.card + S_D.card := Finset.card_union_of_disjoint hpd
      have h1le : S_U.card ≤ U.card := Finset.card_le_card hp1
      have h2le : S_D.card ≤ L := Finset.card_le_card hp2
      have hexp : Fintype.card α - 1 - (S_U.card + S_D.card) =
          (U.card - S_U.card) + (L - S_D.card) := by omega
      dsimp only
      rw [hcard_u, hexp, pow_add, pow_add]
      ring
    rw [hfactor]
    -- Bound the inner `S_D` sum uniformly over `S_U ∈ U.powerset`.
    set B := Real.exp (-((L : ℝ) * (1 - t)) / 8) +
      min 1 (7 / Real.sqrt ((L : ℝ) * t * (1 - t))) *
        ((2 : ℝ) ^ a * K * (1 + (L : ℝ) * (1 - t)) ^ (-a))
    have hinner : ∀ S_U ∈ U.powerset,
        ∑ S_D ∈ D'.powerset, t ^ S_D.card * (1 - t) ^ (L - S_D.card) * g (S_U ∪ S_D) ≤ B := by
      intro S_U hSU
      have hSU_sub : S_U ⊆ U := Finset.mem_powerset.mp hSU
      have hrew : ∀ S_D ∈ D'.powerset,
          g (S_U ∪ S_D) =
            if |(x p₀ + ∑ i ∈ S_U, x i) + ∑ i ∈ S_D, x i| ≤ 3 * A
            then min 1 (K * (1 + ((L - S_D.card : ℕ) : ℝ)) ^ (-a)) else 0 := by
        intro S_D hSD
        have hSD_sub : S_D ⊆ D' := Finset.mem_powerset.mp hSD
        have hdisj_p : Disjoint S_U S_D := hdisj.mono hSU_sub hSD_sub
        have hsum_u : ∑ i ∈ S_U ∪ S_D, x i = (∑ i ∈ S_U, x i) + ∑ i ∈ S_D, x i :=
          Finset.sum_union hdisj_p
        have hinter : (S_U ∪ S_D) ∩ D' = S_D := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hSU_sub hdisj),
            Finset.empty_union, Finset.inter_eq_left.mpr hSD_sub]
        dsimp only [g]
        rw [hsum_u, hinter, ← add_assoc]
      rw [Finset.sum_congr rfl (fun S_D hSD ↦ by rw [hrew S_D hSD])]
      rw [sum_powerset_bern_eq_perm_avg D' t]
      have hfac_pos : (0 : ℝ) < (L.factorial : ℝ) := by positivity
      calc (1 / (L.factorial : ℝ)) * ∑ e : Fin L ≃ D',
              ∑ b ∈ Finset.range (L + 1), (L.choose b : ℝ) * t ^ b * (1 - t) ^ (L - b) *
                (if |(x p₀ + ∑ i ∈ S_U, x i) +
                      ∑ i ∈ (Finset.univ.filter fun j : Fin L ↦ j.val < b).image
                        (fun j ↦ (e j).val), x i| ≤ 3 * A
                  then min 1 (K * (1 + ((L - ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image
                      (fun j ↦ (e j).val)).card : ℕ) : ℝ)) ^ (-a)) else 0)
          ≤ (1 / (L.factorial : ℝ)) * ∑ _e : Fin L ≃ D', B := by
            gcongr with e _
            have hcard_p : ∀ b ∈ Finset.range (L + 1),
                ((Finset.univ.filter fun j : Fin L ↦ j.val < b).image
                  fun j ↦ (e j).val).card = b := by
              intro b hb
              have hbL : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
              rw [Finset.card_image_of_injective _ (fun i j hij ↦ e.injective (Subtype.ext hij))]
              have heq : (Finset.univ.filter fun j : Fin L ↦ j.val < b) =
                  (Finset.univ : Finset (Fin b)).image (fun v ↦ ⟨v.val, by omega⟩) := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Fin.ext_iff]
                exact ⟨fun h ↦ ⟨⟨v.val, h⟩, rfl⟩, fun ⟨w, hw⟩ ↦ by omega⟩
              rw [heq, Finset.card_image_of_injective]
              · simp
              · intro v w hvw; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hvw)
            rw [Finset.sum_congr rfl (fun b hb ↦ by rw [hcard_p b hb])]
            exact binom_prefix_barrier_pointwise D' x A (x p₀ + ∑ i ∈ S_U, x i) hA hL1
              (fun i hi ↦ hDpos i (Finset.mem_of_mem_erase hi)) ha hK ht0 ht1 e
        _ = B := by
            rw [Finset.sum_const, Finset.card_univ,
              card_fin_equiv_eq_factorial (Fintype.card_coe D'), nsmul_eq_mul]
            change (1 / (L.factorial : ℝ)) * ((L.factorial : ℝ) * B) = B
            field_simp [ne_of_gt hfac_pos]
    -- Average over `S_U ∈ U.powerset` using `∑ t^|S_U| (1-t)^(|U|-|S_U|) = 1`.
    have hsum_U : ∑ S_U ∈ U.powerset, t ^ S_U.card * (1 - t) ^ (U.card - S_U.card) = 1 := by
      have h1 := sum_powerset_bern_eq_perm_avg U t (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h1
      rw [h1]
      have hinner1 : ∀ _e : Fin U.card ≃ U,
          ∑ b ∈ Finset.range (U.card + 1),
            (U.card.choose b : ℝ) * t ^ b * (1 - t) ^ (U.card - b) = 1 := by
        intro _
        calc ∑ b ∈ Finset.range (U.card + 1),
              (U.card.choose b : ℝ) * t ^ b * (1 - t) ^ (U.card - b)
            = (t + (1 - t)) ^ U.card := by
              rw [add_pow]
              apply Finset.sum_congr rfl
              intro b _; ring
          _ = 1 := by rw [add_sub_cancel, one_pow]
      have hsum_eq : ∑ _e : Fin U.card ≃ U,
          ∑ b ∈ Finset.range (U.card + 1),
            (U.card.choose b : ℝ) * t ^ b * (1 - t) ^ (U.card - b) =
          (U.card.factorial : ℝ) := by
        calc ∑ _e : Fin U.card ≃ U,
              ∑ b ∈ Finset.range (U.card + 1),
                (U.card.choose b : ℝ) * t ^ b * (1 - t) ^ (U.card - b)
            = ∑ _e : Fin U.card ≃ U, (1 : ℝ) :=
              Finset.sum_congr rfl (fun e _ ↦ hinner1 e)
          _ = (U.card.factorial : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ,
                card_fin_equiv_eq_factorial (Fintype.card_coe U), nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      have hUfac : (U.card.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hUfac]
    calc ∑ S_U ∈ U.powerset, t ^ S_U.card * (1 - t) ^ (U.card - S_U.card) *
            ∑ S_D ∈ D'.powerset, t ^ S_D.card * (1 - t) ^ (L - S_D.card) * g (S_U ∪ S_D)
        ≤ ∑ S_U ∈ U.powerset, t ^ S_U.card * (1 - t) ^ (U.card - S_U.card) * B := by
          apply Finset.sum_le_sum
          intro S_U hSU
          exact mul_le_mul_of_nonneg_left (hinner S_U hSU) (by
            have : 0 < 1 - t := sub_pos.mpr ht1
            positivity)
      _ = B := by rw [← Finset.sum_mul, hsum_U, one_mul]
  -- Split `∫_0^1 P = ∫_0^(1/2) P + ∫_(1/2)^1 P` and bound each piece!
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hsplit_int : ∫ t in (0 : ℝ)..1, P t =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), P t) + (∫ t in (1 / 2 : ℝ)..1, P t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable _ _) (hP_cont.intervalIntegrable _ _)).symm
  -- Piece 1: integral of `exp(-L(1-t)/8)` on `[0, 1]` is `≤ 8 / L`.
  have hexp_int : ∫ t in (0 : ℝ)..1, Real.exp (-((L : ℝ) * (1 - t)) / 8) ≤ 8 / (L : ℝ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (8 / (L : ℝ)) * Real.exp (-((L : ℝ) * (1 - t)) / 8))
      (f' := fun t ↦ Real.exp (-((L : ℝ) * (1 - t)) / 8))
      (fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -((L : ℝ) * (1 - x)) / 8) ((L : ℝ) / 8) t := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          have h2 := ((h1.const_mul (L : ℝ)).neg).div_const (8 : ℝ)
          convert h2 using 1
          ring
        have h3 := (hlin.exp).const_mul (8 / (L : ℝ))
        convert h3 using 1
        field_simp [ne_of_gt hLpos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    simp only [sub_self, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
    have hpos_e : 0 < (8 / (L : ℝ)) * Real.exp (-(L : ℝ) / 8) := by positivity
    linarith
  -- Split `hexp_int` at `1/2` too so we can bound `P` separately on `[0, 1/2]` and `[1/2, 1]`.
  have hexp_split : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-((L : ℝ) * (1 - t)) / 8)) +
      (∫ t in (1 / 2 : ℝ)..1, Real.exp (-((L : ℝ) * (1 - t)) / 8)) =
      ∫ t in (0 : ℝ)..1, Real.exp (-((L : ℝ) * (1 - t)) / 8) :=
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  -- Piece 2: bound `P t` on `(0, 1/2)` by `exp(-L(1-t)/8) + (7 √2 · 4^a K L^(-a - 1/2)) t^(-1/2)`.
  set C_lo : ℝ := 7 * Real.sqrt 2 * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2)
  have hlo_int : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), P t ≤
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-((L : ℝ) * (1 - t)) / 8)) +
      14 * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2) := by
    have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) MeasureTheory.volume
        0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hval_rpow : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
      rw [integral_rpow (Or.inl (by norm_num))]
      rw [Real.zero_rpow (by norm_num), sub_zero]
      have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq2]
      linarith
    have hmono : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), P t ≤
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          (Real.exp (-((L : ℝ) * (1 - t)) / 8) + C_lo * t ^ (-(1 / 2 : ℝ))) := by
      apply intervalIntegral.integral_mono_ae_restrict (by norm_num)
        (hP_cont.intervalIntegrable _ _)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).add (hrpow_int.const_mul C_lo))
      have hae_pos : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (1 / 2))), 0 < t := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 :=
          MeasureTheory.ae_iff.mpr (by simp)
        filter_upwards [h0] with t ht hmem
        exact lt_of_le_of_ne hmem.1 (Ne.symm ht)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hae_pos] with t ht ht0
      have hpt := hP_le t ht0 (by linarith [ht.2])
      have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hsq_ge : Real.sqrt ((L : ℝ) * t / 2) ≤ Real.sqrt ((L : ℝ) * t * (1 - t)) := by
        apply Real.sqrt_le_sqrt
        have : 0 < (L : ℝ) * t := mul_pos hLpos ht0
        nlinarith
      have hatom : min 1 (7 / Real.sqrt ((L : ℝ) * t * (1 - t))) ≤
          7 * Real.sqrt 2 * (L : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
        apply le_trans (min_le_right _ _)
        have h1 : 7 / Real.sqrt ((L : ℝ) * t * (1 - t)) ≤ 7 / Real.sqrt ((L : ℝ) * t / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
        have h2 : 7 / Real.sqrt ((L : ℝ) * t / 2) =
            7 * Real.sqrt 2 * (L : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hLpos.le,
            Real.rpow_neg hLpos.le, Real.rpow_neg ht0.le,
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          field_simp [show Real.sqrt (L : ℝ) ≠ 0 by positivity,
            show Real.sqrt t ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity]
        linarith
      have hrem : (2 : ℝ) ^ a * K * (1 + (L : ℝ) * (1 - t)) ^ (-a) ≤
          (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a) := by
        have hgeL : (L : ℝ) / 2 ≤ 1 + (L : ℝ) * (1 - t) := by nlinarith
        have hrle : (1 + (L : ℝ) * (1 - t)) ^ (-a) ≤ ((L : ℝ) / 2) ^ (-a) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hgeL ha)
        have hsplit : ((L : ℝ) / 2) ^ (-a) = (2 : ℝ) ^ a * (L : ℝ) ^ (-a) := by
          rw [Real.div_rpow hLpos.le (by norm_num),
            show (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ a)⁻¹ from Real.rpow_neg (by norm_num) a,
            div_inv_eq_mul, mul_comm]
        have h4 : (2 : ℝ) ^ a * (2 : ℝ) ^ a = (4 : ℝ) ^ a := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc (2 : ℝ) ^ a * K * (1 + (L : ℝ) * (1 - t)) ^ (-a)
            ≤ (2 : ℝ) ^ a * K * ((L : ℝ) / 2) ^ (-a) :=
              mul_le_mul_of_nonneg_left hrle (by positivity)
          _ = ((2 : ℝ) ^ a * (2 : ℝ) ^ a) * K * (L : ℝ) ^ (-a) := by rw [hsplit]; ring
          _ = (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a) := by rw [h4]
      have hmul := mul_le_mul hatom hrem (by positivity) (by positivity)
      have hLcomb : (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (-a) = (L : ℝ) ^ (-a - 1 / 2) := by
        rw [← Real.rpow_add hLpos]; ring_nf
      have hEqC : 7 * Real.sqrt 2 * (L : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
          ((4 : ℝ) ^ a * K * (L : ℝ) ^ (-a)) = C_lo * t ^ (-(1 / 2 : ℝ)) := by
        dsimp only [C_lo]
        calc _ = 7 * Real.sqrt 2 * (4 : ℝ) ^ a * K *
              ((L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) ^ (-a)) * t ^ (-(1 / 2 : ℝ)) := by ring
          _ = _ := by rw [hLcomb]
      linarith
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hrpow_int.const_mul C_lo), intervalIntegral.integral_const_mul, hval_rpow] at hmono
    have hCval : C_lo * Real.sqrt 2 = 14 * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2) := by
      dsimp only [C_lo]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc _ = 7 * (Real.sqrt 2 * Real.sqrt 2) * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2) := by ring
        _ = 14 * (4 : ℝ) ^ a * K * (L : ℝ) ^ (-a - 1 / 2) := by rw [hsq2]; ring
    linarith
  -- Piece 3: bound `P t` on `(1/2, 1)` by `exp(-L(1-t)/8) + 14 · 2^a K (1 + L(1-t))^(-a - 1/2)`.
  have hhi_int : ∫ t in (1 / 2 : ℝ)..1, P t ≤
      (∫ t in (1 / 2 : ℝ)..1, Real.exp (-((L : ℝ) * (1 - t)) / 8)) +
      14 * (2 : ℝ) ^ a * K *
        ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-a - 1 / 2) := by
    have hcont_rpow : ContinuousOn (fun t : ℝ ↦ (1 + (L : ℝ) * (1 - t)) ^ (-a - 1 / 2))
        (Set.uIcc (1 / 2) 1) := by
      apply ContinuousOn.rpow_const
      · fun_prop
      · intro t ht
        left
        have ht1 : t ≤ 1 := by
          rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
        have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
        linarith
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ (1 + (L : ℝ) * (1 - t)) ^ (-a - 1 / 2))
        MeasureTheory.volume (1 / 2 : ℝ) 1 := hcont_rpow.intervalIntegrable
    have hmono : ∫ t in (1 / 2 : ℝ)..1, P t ≤
        ∫ t in (1 / 2 : ℝ)..1,
          (Real.exp (-((L : ℝ) * (1 - t)) / 8) +
            14 * (2 : ℝ) ^ a * K * (1 + (L : ℝ) * (1 - t)) ^ (-a - 1 / 2)) := by
      apply intervalIntegral.integral_mono_ae_restrict (by norm_num)
        (hP_cont.intervalIntegrable _ _)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).add (hint_rpow.const_mul _))
      have hae_lt : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (1 / 2 : ℝ) 1)),
          (1 / 2 : ℝ) < t ∧ t < 1 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 / 2 :=
          MeasureTheory.ae_iff.mpr (by simp)
        have h1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 :=
          MeasureTheory.ae_iff.mpr (by simp)
        filter_upwards [h0, h1] with t ht0 ht1 hmem
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), lt_of_le_of_ne hmem.2 ht1⟩
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hae_lt]
        with t ht ⟨htlo, htlt⟩
      have hpt := hP_le t (by linarith) htlt
      set u := (L : ℝ) * (1 - t)
      have hu_pos : 0 < u := mul_pos hLpos (sub_pos.mpr htlt)
      have hatom : min 1 (7 / Real.sqrt ((L : ℝ) * t * (1 - t))) ≤
          14 * (1 + u) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        by_cases hu1 : u ≤ 1
        · apply le_trans (min_le_left _ _)
          rw [le_div_iff₀ (by positivity), one_mul]
          have hsq : Real.sqrt (1 + u) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
          have hsq2 : Real.sqrt 2 ≤ 14 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          linarith
        · push Not at hu1
          apply le_trans (min_le_right _ _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq_le : Real.sqrt (1 + u) ≤ 2 * Real.sqrt ((L : ℝ) * t * (1 - t)) := by
            have h1 : 1 + u ≤ 4 * ((L : ℝ) * t * (1 - t)) := by
              have htu : u / 2 < (L : ℝ) * t * (1 - t) := by
                have : (L : ℝ) * t * (1 - t) = t * u := by dsimp [u]; ring
                rw [this]; nlinarith [ht.1]
              linarith
            calc Real.sqrt (1 + u) ≤ Real.sqrt (4 * ((L : ℝ) * t * (1 - t))) :=
                  Real.sqrt_le_sqrt h1
              _ = 2 * Real.sqrt ((L : ℝ) * t * (1 - t)) := by
                  rw [Real.sqrt_mul (by norm_num)]
                  norm_num
          linarith
      have hmul := mul_le_mul_of_nonneg_right hatom
        (show 0 ≤ (2 : ℝ) ^ a * K * (1 + u) ^ (-a) by positivity)
      have hcomb : (1 + u) ^ (-(1 / 2 : ℝ)) * (1 + u) ^ (-a) = (1 + u) ^ (-a - 1 / 2) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      have hEq : 14 * (1 + u) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ a * K * (1 + u) ^ (-a)) =
          14 * (2 : ℝ) ^ a * K * (1 + u) ^ (-a - 1 / 2) := by
        calc _ = 14 * (2 : ℝ) ^ a * K * ((1 + u) ^ (-(1 / 2 : ℝ)) * (1 + u) ^ (-a)) := by ring
          _ = _ := by rw [hcomb]
      linarith
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hint_rpow.const_mul _), intervalIntegral.integral_const_mul] at hmono
    exact hmono
  dsimp only
  rw [← hL_eq]
  linarith

/-- Uniform cycle-sum barrier bound: for every finite list `x : α → ℝ`, every `A > 0`, and
every subset `D` of entries with `∀ i ∈ D, A ≤ x i` (same positive sign and magnitude `≥ A`),
`cycleBarrierProb x A ≤ 2 × 10^7 / (1 + |D|)`. -/
theorem cycleBarrierProb_le {α : Type} [Fintype α] (x : α → ℝ) (A : ℝ) (D : Finset α)
    (hA : 0 < A) (hD : ∀ i ∈ D, A ≤ x i) :
    cycleBarrierProb x A ≤ 20000000 / (1 + (D.card : ℝ)) := by
  classical
  -- Helper: convert a bound valid for `2 ≤ D.card` into a bound valid for all `D`.
  have hstep1 : ∀ {β : Type} [Fintype β] (y : β → ℝ) (B : ℝ) (E : Finset β),
      0 < B → (∀ i ∈ E, B ≤ y i) →
      cycleBarrierProb y B ≤ 100 * (1 + (E.card : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    intro β _ y B E hB hE
    by_cases hE2 : 2 ≤ E.card
    · have h0 := cycleBarrierProb_exposure_step (a := 0) (K := 1) le_rfl zero_le_one
        (fun y' B' E' _ _ ↦ by simpa using cycleBarrierProb_le_one y' B') y B E hB hE2 hE
      set L := E.card - 1
      have hL1 : 1 ≤ L := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      -- Evaluate `∫_{1/2}^1 (1 + L(1-t))^(-1/2) dt ≤ 2 / √L`.
      have hint0 : ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(0 : ℝ) - 1 / 2) ≤
          2 / Real.sqrt (L : ℝ) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (1 / 2 : ℝ)) (b := 1)
          (f := fun t ↦ -(2 / (L : ℝ)) * Real.sqrt (1 + (L : ℝ) * (1 - t)))
          (f' := fun t ↦ (1 + (L : ℝ) * (1 - t)) ^ (-(0 : ℝ) - 1 / 2))
          (fun t ht ↦ by
            have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
            have hu_pos : 0 < 1 + (L : ℝ) * (1 - t) := by
              have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
              linarith
            have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (L : ℝ) * (1 - x)) (-(L : ℝ)) t := by
              have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (L : ℝ)
              simpa using h1.const_add (1 : ℝ)
            have hsq := ((hlin.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hu_pos))).const_mul
              (-(2 / (L : ℝ))))
            have hfn : (fun t ↦ -(2 / (L : ℝ)) * Real.sqrt (1 + (L : ℝ) * (1 - t))) =
                (fun t ↦ -(2 / (L : ℝ)) * (1 + (L : ℝ) * (1 - t)) ^ (1 / 2 : ℝ)) := by
              ext s; rw [Real.sqrt_eq_rpow]
            rw [hfn]
            convert hsq using 1
            rw [show (1 / 2 : ℝ) - 1 = -(0 : ℝ) - 1 / 2 by norm_num]
            field_simp [ne_of_gt hLpos])
          (ContinuousOn.intervalIntegrable (by
            apply ContinuousOn.rpow_const (by fun_prop)
            intro t ht
            left
            have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
            have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
            linarith))
        rw [hftc]
        simp only [sub_self, mul_zero, add_zero, Real.sqrt_one, mul_one]
        have hsq_le : Real.sqrt (1 + (L : ℝ) * (1 - 1 / 2)) - 1 ≤ Real.sqrt (L : ℝ) := by
          have h1 : 1 + (L : ℝ) * (1 - 1 / 2) ≤ (Real.sqrt (L : ℝ) + 1) ^ 2 := by
            have hsqL : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hLpos.le
            nlinarith [Real.sqrt_nonneg (L : ℝ)]
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (by positivity)] at h2
          linarith
        have hdiv : -(2 / (L : ℝ)) - -(2 / (L : ℝ)) * Real.sqrt (1 + (L : ℝ) * (1 - 1 / 2)) =
            (2 / (L : ℝ)) * (Real.sqrt (1 + (L : ℝ) * (1 - 1 / 2)) - 1) := by ring
        rw [hdiv]
        calc (2 / (L : ℝ)) * (Real.sqrt (1 + (L : ℝ) * (1 - 1 / 2)) - 1)
            ≤ (2 / (L : ℝ)) * Real.sqrt (L : ℝ) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 2 / Real.sqrt (L : ℝ) := by
              have hsqL : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
                Real.mul_self_sqrt hLpos.le
              field_simp [ne_of_gt hLpos, show Real.sqrt (L : ℝ) ≠ 0 by positivity]
              linarith
      have h50 : cycleBarrierProb y B ≤ 50 / Real.sqrt (L : ℝ) := by
        simp only [Real.rpow_zero, mul_one, neg_zero, zero_sub] at h0
        have hLrpow : (L : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (L : ℝ) := by
          rw [Real.rpow_neg hLpos.le, ← Real.sqrt_eq_rpow, one_div]
        have h8 : 8 / (L : ℝ) ≤ 8 / Real.sqrt (L : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hLpos.le
          nlinarith [Real.sqrt_nonneg (L : ℝ)]
        have h14 : 14 * (L : ℝ) ^ (-(1 / 2 : ℝ)) = 14 / Real.sqrt (L : ℝ) := by
          rw [hLrpow]; ring
        have h28 : 14 * ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ)) ≤
            28 / Real.sqrt (L : ℝ) := by
          rw [show -(0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num] at hint0
          have h1 := mul_le_mul_of_nonneg_left hint0 (by norm_num : (0 : ℝ) ≤ 14)
          calc 14 * ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ))
              ≤ 14 * (2 / Real.sqrt (L : ℝ)) := h1
            _ = 28 / Real.sqrt (L : ℝ) := by ring
        have hadd : 8 / Real.sqrt (L : ℝ) + 14 / Real.sqrt (L : ℝ) + 28 / Real.sqrt (L : ℝ) =
            50 / Real.sqrt (L : ℝ) := by ring
        linarith
      have hconv : 50 / Real.sqrt (L : ℝ) ≤ 100 * (1 + (E.card : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hE_le : 1 + (E.card : ℝ) ≤ 4 * (L : ℝ) := by
          have : (E.card : ℝ) = (L : ℝ) + 1 := by exact_mod_cast (show E.card = L + 1 by omega)
          linarith
        have hsq : Real.sqrt (1 + (E.card : ℝ)) ≤ 2 * Real.sqrt (L : ℝ) := by
          calc Real.sqrt (1 + (E.card : ℝ)) ≤ Real.sqrt (4 * (L : ℝ)) := Real.sqrt_le_sqrt hE_le
            _ = 2 * Real.sqrt (L : ℝ) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        linarith
      exact le_trans h50 hconv
    · -- `E.card ≤ 1`: trivial from `cycleBarrierProb ≤ 1`.
      have hE_le : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hsq : Real.sqrt (1 + (E.card : ℝ)) ≤ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (E.card : ℝ) by positivity),
          Real.sqrt_nonneg (1 + (E.card : ℝ))]
      calc cycleBarrierProb y B ≤ 1 := cycleBarrierProb_le_one y B
        _ ≤ 100 / Real.sqrt (1 + (E.card : ℝ)) := by
            rw [le_div_iff₀ (by positivity), one_mul]; linarith
        _ = 100 * (1 + (E.card : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  -- Step 2: `(1/2, 100) → (3/4, 40000)`.
  have hstep2 : ∀ {β : Type} [Fintype β] (y : β → ℝ) (B : ℝ) (E : Finset β),
      0 < B → (∀ i ∈ E, B ≤ y i) →
      cycleBarrierProb y B ≤ 40000 * (1 + (E.card : ℝ)) ^ (-(3 / 4 : ℝ)) := by
    intro β _ y B E hB hE
    by_cases hE2 : 2 ≤ E.card
    · have h0 := cycleBarrierProb_exposure_step (a := 1 / 2) (K := 100) (by norm_num) (by norm_num)
        hstep1 y B E hB hE2 hE
      set L := E.card - 1
      have hL1 : 1 ≤ L := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      -- Evaluate `∫_{1/2}^1 (1 + L(1-t))^(-1) dt ≤ log(1 + L) / L`.
      have hint1 : ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ) - 1 / 2) ≤
          Real.log (1 + (L : ℝ)) / (L : ℝ) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (1 / 2 : ℝ)) (b := 1)
          (f := fun t ↦ -(1 / (L : ℝ)) * Real.log (1 + (L : ℝ) * (1 - t)))
          (f' := fun t ↦ (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ) - 1 / 2))
          (fun t ht ↦ by
            have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
            have hu_pos : 0 < 1 + (L : ℝ) * (1 - t) := by
              have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
              linarith
            have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (L : ℝ) * (1 - x)) (-(L : ℝ)) t := by
              have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (L : ℝ)
              simpa using h1.const_add (1 : ℝ)
            have hlog := (hlin.log (ne_of_gt hu_pos)).const_mul (-(1 / (L : ℝ)))
            convert hlog using 1
            rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
            field_simp [ne_of_gt hLpos, ne_of_gt hu_pos])
          (ContinuousOn.intervalIntegrable (by
            apply ContinuousOn.rpow_const (by fun_prop)
            intro t ht
            left
            have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
            have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
            linarith))
        rw [hftc]
        simp only [sub_self, mul_zero, add_zero, Real.log_one, mul_zero, zero_sub, neg_mul, neg_neg]
        rw [one_div_mul_eq_div]
        apply div_le_div_of_nonneg_right _ hLpos.le
        exact Real.log_le_log (by positivity) (by linarith)
      have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow]; norm_num
      have h2half : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 142 / 100 := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hLneg1 : (L : ℝ) ^ (-(1 / 2 : ℝ) - 1 / 2) = 1 / (L : ℝ) := by
        rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one, one_div]
      have hlog_bound : Real.log (1 + (L : ℝ)) ≤ 5 * (L : ℝ) ^ (1 / 4 : ℝ) := by
        -- `log u ≤ 4 * u^(1/4)` (from `log(u^(1/4)) ≤ u^(1/4)`) and `(1+L)^(1/4) ≤ (5/4) L^(1/4)`.
        have hu4 : Real.log (1 + (L : ℝ)) ≤ 4 * (1 + (L : ℝ)) ^ (1 / 4 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + (L : ℝ)) ^ (1 / 4 : ℝ) by positivity)
          rw [Real.log_rpow (by positivity)] at h1
          linarith
        have h1L : (1 + (L : ℝ)) ^ (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) := by
          have hpow4 : (1 + (L : ℝ)) ≤ ((5 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
            norm_num
            linarith
          have h := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
            Real.rpow_one] at h
        linarith
      have hterm2 : 14 * (2 : ℝ) ^ (1 / 2 : ℝ) * 100 *
          ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ) - 1 / 2) ≤
          2000 * Real.log (1 + (L : ℝ)) / (L : ℝ) := by
        have h1 : 14 * (2 : ℝ) ^ (1 / 2 : ℝ) * 100 ≤ 2000 := by linarith
        have hint_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1,
            (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ) - 1 / 2) := by
          apply intervalIntegral.integral_nonneg (by norm_num)
          intro t ht
          have : 0 ≤ 1 + (L : ℝ) * (1 - t) := by
            have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith [ht.2])
            linarith
          positivity
        have h2 := mul_le_mul h1 hint1 hint_nn (by norm_num)
        rw [← mul_div_assoc] at h2
        exact h2
      have h13k : cycleBarrierProb y B ≤ 13000 * (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have h0' : cycleBarrierProb y B ≤
            8 / (L : ℝ) + 14 * 2 * 100 * (1 / (L : ℝ)) +
            14 * (2 : ℝ) ^ (1 / 2 : ℝ) * 100 *
              ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 2 : ℝ) - 1 / 2) := by
          simpa only [h4half, hLneg1] using h0
        have hL14_ge : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hLge1 (by norm_num)
        have hcombine : (2808 + 2000 * Real.log (1 + (L : ℝ))) / (L : ℝ) ≤
            13000 * (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
          have hnum : 2808 + 2000 * Real.log (1 + (L : ℝ)) ≤ 13000 * (L : ℝ) ^ (1 / 4 : ℝ) := by
            linarith
          have hdiv_eq : (L : ℝ) ^ (1 / 4 : ℝ) / (L : ℝ) = (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
            calc (L : ℝ) ^ (1 / 4 : ℝ) / (L : ℝ)
                = (L : ℝ) ^ (1 / 4 : ℝ) / (L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (L : ℝ) ^ ((1 / 4 : ℝ) - 1) := (Real.rpow_sub hLpos _ _).symm
              _ = (L : ℝ) ^ (-(3 / 4 : ℝ)) := by norm_num
          calc (2808 + 2000 * Real.log (1 + (L : ℝ))) / (L : ℝ)
              ≤ (13000 * (L : ℝ) ^ (1 / 4 : ℝ)) / (L : ℝ) :=
                div_le_div_of_nonneg_right hnum hLpos.le
            _ = 13000 * (L : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [mul_div_assoc, hdiv_eq]
        have hsum : 8 / (L : ℝ) + 14 * 2 * 100 * (1 / (L : ℝ)) +
            2000 * Real.log (1 + (L : ℝ)) / (L : ℝ) =
            (2808 + 2000 * Real.log (1 + (L : ℝ))) / (L : ℝ) := by ring
        linarith
      -- Convert `L^(-3/4)` to `(1 + E.card)^(-3/4)` using `1 + E.card ≤ 3 * L` and `3^(3/4) ≤ 3`.
      have hconv : 13000 * (L : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          40000 * (1 + (E.card : ℝ)) ^ (-(3 / 4 : ℝ)) := by
        have hE_le : 1 + (E.card : ℝ) ≤ 3 * (L : ℝ) := by
          have : (E.card : ℝ) = (L : ℝ) + 1 := by exact_mod_cast (show E.card = L + 1 by omega)
          linarith
        have h3r : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
            (by norm_num : (3 / 4 : ℝ) ≤ 1)
          simpa using this
        have hpow : (1 + (E.card : ℝ)) ^ (3 / 4 : ℝ) ≤ 3 * (L : ℝ) ^ (3 / 4 : ℝ) := by
          calc (1 + (E.card : ℝ)) ^ (3 / 4 : ℝ)
              ≤ (3 * (L : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hE_le (by norm_num)
            _ = (3 : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) :=
                Real.mul_rpow (by norm_num) hLpos.le
            _ ≤ 3 * (L : ℝ) ^ (3 / 4 : ℝ) := by gcongr
        rw [Real.rpow_neg hLpos.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (L : ℝ) ^ (3 / 4 : ℝ) by positivity]
      exact le_trans h13k hconv
    · have hE_le : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hpow : (1 + (E.card : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc (1 + (E.card : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc cycleBarrierProb y B ≤ 1 := cycleBarrierProb_le_one y B
        _ ≤ 40000 / (1 + (E.card : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [le_div_iff₀ (by positivity), one_mul]; linarith
        _ = 40000 * (1 + (E.card : ℝ)) ^ (-(3 / 4 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  -- Step 3: `(3/4, 40000) → (1, 20000000)`.
  by_cases hD2 : 2 ≤ D.card
  · have h0 := cycleBarrierProb_exposure_step (a := 3 / 4) (K := 40000) (by norm_num) (by norm_num)
      hstep2 x A D hA hD2 hD
    set L := D.card - 1
    have hL1 : 1 ≤ L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    -- Evaluate `∫_{1/2}^1 (1 + L(1-t))^(-5/4) dt ≤ 4 / L`.
    have hint2 : ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(3 / 4 : ℝ) - 1 / 2) ≤
        4 / (L : ℝ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 / 2 : ℝ)) (b := 1)
        (f := fun t ↦ (4 / (L : ℝ)) * (1 + (L : ℝ) * (1 - t)) ^ (-(1 / 4 : ℝ)))
        (f' := fun t ↦ (1 + (L : ℝ) * (1 - t)) ^ (-(3 / 4 : ℝ) - 1 / 2))
        (fun t ht ↦ by
          have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
          have hu_pos : 0 < 1 + (L : ℝ) * (1 - t) := by
            have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
            linarith
          have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (L : ℝ) * (1 - x)) (-(L : ℝ)) t := by
            have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (L : ℝ)
            simpa using h1.const_add (1 : ℝ)
          have hrp := (hlin.rpow_const (p := -(1 / 4 : ℝ))
            (Or.inl (ne_of_gt hu_pos))).const_mul (4 / (L : ℝ))
          convert hrp using 1
          rw [show -(1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) - 1 / 2 by norm_num]
          field_simp [ne_of_gt hLpos])
        (ContinuousOn.intervalIntegrable (by
          apply ContinuousOn.rpow_const (by fun_prop)
          intro t ht
          left
          have ht1 : t ≤ 1 := by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2
          have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith)
          linarith))
      rw [hftc]
      simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one]
      have hpos_sub : 0 < (4 / (L : ℝ)) * (1 + (L : ℝ) * (1 - 1 / 2)) ^ (-(1 / 4 : ℝ)) := by
        positivity
      linarith
    have h4p : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
      have h1 : ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = 64 := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      have h2 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ (81 : ℝ) ^ (1 / 4 : ℝ) := by
        have h64 : ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) ≤ 81 := by linarith
        have := Real.rpow_le_rpow (by positivity) h64 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
          Real.rpow_one] at this
      have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
        rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have h2p : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hL54 : (L : ℝ) ^ (-(3 / 4 : ℝ) - 1 / 2) ≤ 1 / (L : ℝ) := by
      rw [show -(3 / 4 : ℝ) - 1 / 2 = -(5 / 4 : ℝ) by norm_num, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
    have h65 : cycleBarrierProb x A ≤ 6500000 / (L : ℝ) := by
      have ht1 : 14 * (4 : ℝ) ^ (3 / 4 : ℝ) * 40000 * (L : ℝ) ^ (-(3 / 4 : ℝ) - 1 / 2) ≤
          1680000 / (L : ℝ) := by
        have h1 : 14 * (4 : ℝ) ^ (3 / 4 : ℝ) * 40000 ≤ 1680000 := by linarith
        have h2 := mul_le_mul h1 hL54 (by positivity) (by norm_num)
        rw [mul_one_div] at h2
        exact h2
      have ht2 : 14 * (2 : ℝ) ^ (3 / 4 : ℝ) * 40000 *
          ∫ t in (1 / 2 : ℝ)..1, (1 + (L : ℝ) * (1 - t)) ^ (-(3 / 4 : ℝ) - 1 / 2) ≤
          4480000 / (L : ℝ) := by
        have h1 : 14 * (2 : ℝ) ^ (3 / 4 : ℝ) * 40000 ≤ 1120000 := by linarith
        have hint_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1,
            (1 + (L : ℝ) * (1 - t)) ^ (-(3 / 4 : ℝ) - 1 / 2) := by
          apply intervalIntegral.integral_nonneg (by norm_num)
          intro t ht
          have : 0 ≤ 1 + (L : ℝ) * (1 - t) := by
            have : 0 ≤ (L : ℝ) * (1 - t) := mul_nonneg hLpos.le (by linarith [ht.2])
            linarith
          positivity
        have h2 := mul_le_mul h1 hint2 hint_nn (by norm_num)
        calc _ ≤ 1120000 * (4 / (L : ℝ)) := h2
          _ = 4480000 / (L : ℝ) := by ring
      have h8 : 8 / (L : ℝ) + 1680000 / (L : ℝ) + 4480000 / (L : ℝ) ≤ 6500000 / (L : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
      linarith
    have hD_le : 1 + (D.card : ℝ) ≤ 3 * (L : ℝ) := by
      have : (D.card : ℝ) = (L : ℝ) + 1 := by exact_mod_cast (show D.card = L + 1 by omega)
      linarith
    calc cycleBarrierProb x A ≤ 6500000 / (L : ℝ) := h65
      _ ≤ 20000000 / (1 + (D.card : ℝ)) := by
          rw [div_le_div_iff₀ hLpos (by positivity)]
          linarith
  · have hD_le : (D.card : ℝ) ≤ 1 := by exact_mod_cast (show D.card ≤ 1 by omega)
    calc cycleBarrierProb x A ≤ 1 := cycleBarrierProb_le_one x A
      _ ≤ 20000000 / (1 + (D.card : ℝ)) := by
          rw [le_div_iff₀ (by positivity), one_mul]; linarith

open Classical in
/-- **Uniform Prefix-Maximum Barrier Bound**: for every `m : ℕ`, every list `x : Fin m → ℝ`,
and every `A > 0` such that `|∑ i, x i| ≤ 2A` and at least `r` entries satisfy `|x i| ≥ A`,
the fraction of permutations `σ ∈ S_m` with `prefixMax x σ ≤ A` is at most `4 × 10^7 / (1 + r)`. -/
theorem prefixMax_barrier_le {m r : ℕ} (x : Fin m → ℝ) (A : ℝ) (hA : 0 < A)
    (htotal : |∑ i : Fin m, x i| ≤ 2 * A)
    (hr : r ≤ (Finset.univ.filter fun i : Fin m ↦ A ≤ |x i|).card) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ prefixMax x σ ≤ A).card : ℝ) /
      (m.factorial : ℝ) ≤ 40000000 / (1 + (r : ℝ)) := by
  classical
  rw [card_prefixMax_le_eq_card_cyclePosSum_le]
  have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ cyclePosSum x σ ≤ A) ⊆
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ AllCycleSumsBounded x A σ) := by
    intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact allCycleSumsBounded_of_cyclePosSum_le x A hA.le σ (Finset.mem_filter.mp hσ).2
      (by linarith [(abs_le.mp htotal).1])
  have hle_bar :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ cyclePosSum x σ ≤ A).card : ℝ) /
        (m.factorial : ℝ) ≤ cycleBarrierProb x A := by
    unfold cycleBarrierProb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  -- Partition `{i | A ≤ |x i|}` into positive and negative signs.
  let Dpos := Finset.univ.filter fun i : Fin m ↦ A ≤ x i
  let Dneg := Finset.univ.filter fun i : Fin m ↦ x i ≤ -A
  have hcov : (Finset.univ.filter fun i : Fin m ↦ A ≤ |x i|) ⊆ Dpos ∪ Dneg := by
    intro i hi
    have habs : A ≤ |x i| := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union]
    rcases le_abs.mp habs with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hsum_card : r ≤ Dpos.card + Dneg.card :=
    le_trans hr (le_trans (Finset.card_le_card hcov) (Finset.card_union_le Dpos Dneg))
  rcases le_total Dneg.card Dpos.card with hle | hle
  · have hbar := cycleBarrierProb_le x A Dpos hA (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    have h2h : (r : ℝ) ≤ 2 * (Dpos.card : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * Dpos.card)
    calc _ ≤ cycleBarrierProb x A := hle_bar
      _ ≤ 20000000 / (1 + (Dpos.card : ℝ)) := hbar
      _ ≤ 40000000 / (1 + (r : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  · have hbar := cycleBarrierProb_le (fun i ↦ -x i) A Dneg hA
      (fun i hi ↦ by linarith [(Finset.mem_filter.mp hi).2])
    rw [cycleBarrierProb_neg] at hbar
    have h2h : (r : ℝ) ≤ 2 * (Dneg.card : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * Dneg.card)
    calc _ ≤ cycleBarrierProb x A := hle_bar
      _ ≤ 20000000 / (1 + (Dneg.card : ℝ)) := hbar
      _ ≤ 40000000 / (1 + (r : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

end Rwd
