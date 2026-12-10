/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Rwd.Basic
public import Rwd.Equivalences
public import Rwd.Symmetries
public import Rwd.ThreeRay.AdjacentSplit

/-!
# Circle-Arc Vandermonde Reduction for All-Depth Same-Ray / Three-Ray Lists

For any admissible planar step list `s : StepList (d + m)` (`d ≥ 1`, `m ≥ 2`) partitioned into `d`
steps on a positive ray `u_A` (`Fin.castAdd m`) and `m` other steps (`Fin.natAdd d`), this module
establishes the exact **Circle-Arc Vandermonde Reduction**:

1. `vandermonde_factorial_sum`: for all `d ≥ 1` and `m ≥ 2`,
   $$(d - 1)! \sum_{r = 1}^{m - 1} (m - 1)! \binom{m - 2}{r - 1} \binom{d}{r} = (d + m - 2)!.$$
2. `simpleCount_eq_mul_card_start_zero` and `treatProb_le_of_card_start_zero`: fixing a single
   non-`A` step `j₀` at position `0` reduces `s.treatProb ≤ 2 / (d + m - 1)` to
   `|{π | π 0 = j₀ ∧ s.IsSimpleWalk π}| ≤ 2 * (d + m - 2)!`.
3. `samePosRay_sum_fin` & `halfOpenSeg_block_union_samePosRay`: collapsing any contiguous block of
   `k ≥ 1` same-ray steps into a single super-step of their vector sum preserves the half-open
   segment union.
4. `treatProb_le_of_circleArc_vandermonde`: if simple walks starting at `j₀` partition by `A`-run
   count `r ∈ {1, ..., m}` with at most `2 * (d - 1)! * C(d, r) * (m - 1)! * C(m - 2, r - 1)`
   walks for each `1 ≤ r ≤ m - 1` and `0` walks for `r = m`, then `s.treatProb ≤ 2 / (d + m - 1)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRay

/-! ### Section 1: Exact Vandermonde Factorial Identity -/

/-- **Vandermonde Factorial Identity**: for all `d ≥ 1` and `m ≥ 2`,
`(d - 1)! * ∑_{r=1}^{m-1} (m - 1)! * C(m - 2, r - 1) * C(d, r) = (d + m - 2)!`. -/
theorem vandermonde_factorial_sum {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    Nat.factorial (d - 1) *
      ∑ r ∈ Finset.Icc 1 (m - 1),
        Nat.factorial (m - 1) * Nat.choose (m - 2) (r - 1) * Nat.choose d r =
      Nat.factorial (d + m - 2) := by
  have hvan :
      ∑ r ∈ Finset.Icc 1 (m - 1), Nat.choose (m - 2) (r - 1) * Nat.choose d r =
        Nat.choose (d + m - 2) (m - 1) := by
    have hadd := Nat.add_choose_eq d (m - 2) (m - 1)
    rw [show d + (m - 2) = d + m - 2 by omega] at hadd
    rw [hadd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Nat.choose d a * Nat.choose (m - 2) b)]
    have hrange : Finset.range (m - 1 + 1) = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : Nat.choose d 0 * Nat.choose (m - 2) (m - 1 - 0) = 0 := by
      rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (show m - 2 < m - 1 by omega), mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [mul_comm, Nat.choose_symm_of_eq_add (show m - 2 = (r - 1) + (m - 1 - r) by omega)]
  have hpull :
      ∑ r ∈ Finset.Icc 1 (m - 1),
          Nat.factorial (m - 1) * Nat.choose (m - 2) (r - 1) * Nat.choose d r =
        Nat.factorial (m - 1) *
          ∑ r ∈ Finset.Icc 1 (m - 1), Nat.choose (m - 2) (r - 1) * Nat.choose d r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hpull, hvan]
  have hmul := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ d + m - 2 by omega)
  rw [show d + m - 2 - (m - 1) = d - 1 by omega] at hmul
  calc Nat.factorial (d - 1) * (Nat.factorial (m - 1) * Nat.choose (d + m - 2) (m - 1))
      = Nat.choose (d + m - 2) (m - 1) * Nat.factorial (m - 1) * Nat.factorial (d - 1) := by ring
    _ = Nat.factorial (d + m - 2) := hmul

/-- Equivalent identity relating `(d - 1)! * C(d, r) * r = d! * C(d - 1, r - 1)` for `1 ≤ r ≤ d`. -/
lemma factorial_mul_choose_mul_eq {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    Nat.factorial (d - 1) * Nat.choose d r * r = Nat.factorial d * Nat.choose (d - 1) (r - 1) := by
  have hrec := Nat.add_one_mul_choose_eq (d - 1) (r - 1)
  rw [show d - 1 + 1 = d by omega, show r - 1 + 1 = r by omega] at hrec
  have hfac : Nat.factorial d = d * Nat.factorial (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  calc Nat.factorial (d - 1) * Nat.choose d r * r
      = Nat.factorial (d - 1) * (Nat.choose d r * r) := by ring
    _ = Nat.factorial (d - 1) * (d * Nat.choose (d - 1) (r - 1)) := by rw [← hrec]
    _ = (d * Nat.factorial (d - 1)) * Nat.choose (d - 1) (r - 1) := by ring
    _ = Nat.factorial d * Nat.choose (d - 1) (r - 1) := by rw [← hfac]

/-! ### Section 2: Fixing a Non-`A` Step at Position `0` -/

open Classical in
/-- For any cyclic-shift-invariant predicate `P`, the count of permutations satisfying `P` equals
`n` times the count of those fixing `π 0 = j₀`. -/
lemma card_filter_eq_mul_card_start_zero {n : ℕ} (hn : 0 < n) (j₀ : Fin n)
    (P : Equiv.Perm (Fin n) → Prop)
    (hrot : ∀ π, P (π * cyclicShift n) ↔ P π) :
    (Finset.univ.filter P).card =
      n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        π ⟨0, hn⟩ = j₀ ∧ P π).card := by
  have : NeZero n := ⟨by omega⟩
  have hpow : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)), P (π * cyclicShift n ^ k) ↔ P π := by
    intro k
    induction k with
    | zero => intro π; simp
    | succ k ih =>
      intro π
      rw [pow_succ, ← mul_assoc, hrot, ih]
  have hshift_val : ∀ (k : ℕ) (i : Fin n), ((cyclicShift n ^ k) i).val = (i.val + k) % n := by
    intro k
    induction k with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply]
      have h1 : (1 : Fin n).val = 1 % n := rfl
      simp only [Fin.val_add, ih i, h1]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hshift_zero : ∀ p : Fin n, (cyclicShift n ^ p.val) ⟨0, hn⟩ = p := by
    intro p
    ext
    rw [hshift_val]
    simp [Nat.mod_eq_of_lt p.isLt]
  let S0 := Finset.univ.filter fun π : Equiv.Perm (Fin n) => π ⟨0, hn⟩ = j₀ ∧ P π
  have hbij : (Finset.univ.filter P).card = (S0 ×ˢ (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij
      (fun π _ => (π * cyclicShift n ^ (π.symm j₀).val, π.symm j₀)) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      simp only [Finset.mem_product, S0, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine ⟨?_, (hpow _ _).mpr hπ⟩
      change π ((cyclicShift n ^ (π.symm j₀).val) ⟨0, hn⟩) = j₀
      rw [hshift_zero, Equiv.apply_symm_apply]
    · intro π₁ _ π₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [h.2] at h
      exact mul_right_cancel h.1
    · intro ⟨π₀, p⟩ hq
      simp only [Finset.mem_product, S0, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hq
      set c := cyclicShift n ^ p.val
      let π := π₀ * c⁻¹
      have hπp : π p = j₀ := by
        change π₀ (c⁻¹ p) = j₀
        have hinv : c⁻¹ p = ⟨0, hn⟩ := by
          have hc : c ⟨0, hn⟩ = p := hshift_zero p
          rw [← hc]
          exact Equiv.symm_apply_apply c ⟨0, hn⟩
        rw [hinv, hq.1]
      have hsymm : π.symm j₀ = p := (π.symm_apply_eq).mpr hπp.symm
      have hPπ : P π := by
        have hback : π * c = π₀ := by simp [π]
        rw [← hpow p.val π, hback]
        exact hq.2
      refine ⟨π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hPπ
      · refine Prod.ext ?_ hsymm
        rw [hsymm]; simp [π, c]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

open Classical in
lemma simpleCount_eq_mul_card_start_zero {n : ℕ} (hn : 0 < n) (s : StepList n) (j₀ : Fin n) :
    simpleCount s =
      n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        π ⟨0, hn⟩ = j₀ ∧ s.IsSimpleWalk π).card := by
  unfold simpleCount
  exact card_filter_eq_mul_card_start_zero hn j₀ s.IsSimpleWalk s.isSimpleWalk_comp_cyclicShift

open Classical in
/-- Reducing `s.treatProb ≤ 2 / (n - 1)` to counting simple walks starting at a fixed step `j₀`. -/
theorem treatProb_le_of_card_start_zero {n : ℕ} (hn : 3 ≤ n) (s : StepList n) (j₀ : Fin n)
    (hbound :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        π ⟨0, by omega⟩ = j₀ ∧ s.IsSimpleWalk π).card ≤ 2 * Nat.factorial (n - 2)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_eq : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    have h1 : Nat.factorial n = n * Nat.factorial (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have h2 : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    rw [h1, h2, mul_assoc]
  have hsimple : (n - 1) * simpleCount s ≤ 2 * Nat.factorial n := by
    rw [simpleCount_eq_mul_card_start_zero hn0 s j₀, hfac_eq]
    calc (n - 1) * (n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            π ⟨0, hn0⟩ = j₀ ∧ s.IsSimpleWalk π).card)
        = n * (n - 1) * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            π ⟨0, hn0⟩ = j₀ ∧ s.IsSimpleWalk π).card := by ring
      _ ≤ n * (n - 1) * (2 * Nat.factorial (n - 2)) := Nat.mul_le_mul_left _ hbound
      _ = 2 * (n * (n - 1) * Nat.factorial (n - 2)) := by ring
  have hsimpleR : ((n : ℝ) - 1) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial n : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial n : ℝ) := by
      exact_mod_cast hsimple
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rwa [hn1] at hcast
  unfold StepList.treatProb
  rw [div_le_div_iff₀ hfac_pos hn1_pos, ← simpleCount_eq_natCard]
  linarith

/-! ### Section 3: Collapsing Contiguous Same-Ray Blocks -/

/-- A sum of `k + 1` steps all lying on the same positive ray `u` lies on the same positive ray `u`
and is nonzero whenever `u ≠ 0`. -/
lemma samePosRay_sum_fin {k : ℕ} (u : Plane) (v : Fin (k + 1) → Plane)
    (hv : ∀ i : Fin (k + 1), SamePosRay u (v i)) :
    SamePosRay u (∑ i : Fin (k + 1), v i) := by
  induction k with
  | zero =>
    simpa using hv 0
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    obtain ⟨c₁, hc₁, h₁⟩ := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    obtain ⟨c₂, hc₂, h₂⟩ := hv (Fin.last (k + 1))
    refine ⟨c₁ + c₂, by linarith, ?_⟩
    rw [h₁, h₂, add_smul]

private lemma sum_filter_lt_succ {k : ℕ} (v : Fin (k + 2) → Plane) (t : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < t + 1), v j =
      v 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < t), v j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp

/-- The half-open segments of a contiguous block of `k + 1` steps all on the same positive ray `u`
partition the single half-open segment `[p, p + ∑ v_i)` disjointly. -/
lemma halfOpenSeg_block_union_samePosRay {k : ℕ} (p u : Plane) (v : Fin (k + 1) → Plane)
    (hv : ∀ i : Fin (k + 1), SamePosRay u (v i)) :
    (⋃ i : Fin (k + 1),
      halfOpenSeg
        (p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val), v j)
        (p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val + 1), v j)) =
    halfOpenSeg p (p + ∑ j : Fin (k + 1), v j) := by
  induction k generalizing p with
  | zero =>
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : i = 0 := Fin.ext (by omega); rw [hi0] at hi
      have hf0 : Finset.univ.filter (fun j : Fin 1 => j.val < 0) = ∅ := by ext j; simp
      have hf1 : Finset.univ.filter (fun j : Fin 1 => j.val < 1) = Finset.univ := by ext j; simp
      simpa [hf0, hf1] using hi
    · intro hx
      refine ⟨0, ?_⟩
      have hf0 : Finset.univ.filter (fun j : Fin 1 => j.val < 0) = ∅ := by ext j; simp
      have hf1 : Finset.univ.filter (fun j : Fin 1 => j.val < 1) = Finset.univ := by ext j; simp
      simpa [hf0, hf1] using hx
  | succ k ih =>
    have hf0 : Finset.univ.filter (fun j : Fin (k + 2) => j.val < 0) = ∅ := by
      ext j; simp
    have hf1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < 1), v j = v 0 := by
      rw [sum_filter_lt_succ]
      simp
    have hsplit_union :
        (⋃ i : Fin (k + 2),
          halfOpenSeg
            (p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val), v j)
            (p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.val + 1), v j)) =
        halfOpenSeg p (p + v 0) ∪
          (⋃ i : Fin (k + 1),
            halfOpenSeg
              ((p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val),
                v j.succ)
              ((p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val + 1),
                v j.succ)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases ?_ ?_ i hi
        · intro h0
          left
          rw [Fin.val_zero, zero_add, hf0, Finset.sum_empty, add_zero, hf1] at h0
          exact h0
        · intro i hi
          right
          refine ⟨i, ?_⟩
          have h1 : p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.succ.val), v j =
              (p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val),
                v j.succ := by
            rw [Fin.val_succ, sum_filter_lt_succ]; abel
          have h2 : p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.succ.val + 1),
              v j =
              (p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val + 1),
                v j.succ := by
            rw [Fin.val_succ, sum_filter_lt_succ]; abel
          rwa [h1, h2] at hi
      · rintro (h0 | ⟨i, hi⟩)
        · refine ⟨0, ?_⟩
          rw [Fin.val_zero, zero_add, hf0, Finset.sum_empty, add_zero, hf1]
          exact h0
        · refine ⟨i.succ, ?_⟩
          have h1 : p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.succ.val), v j =
              (p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val),
                v j.succ := by
            rw [Fin.val_succ, sum_filter_lt_succ]; abel
          have h2 : p + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => j.val < i.succ.val + 1),
              v j =
              (p + v 0) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val + 1),
                v j.succ := by
            rw [Fin.val_succ, sum_filter_lt_succ]; abel
          rwa [h1, h2]
    rw [hsplit_union, ih (p + v 0) (fun j => v j.succ) (fun j => hv j.succ)]
    have htail := samePosRay_sum_fin u (fun j : Fin (k + 1) => v j.succ) (fun j => hv j.succ)
    have hsame : SamePosRay (v 0) (∑ j : Fin (k + 1), v j.succ) := by
      rcases hv 0 with ⟨c₁, hc₁, h₁⟩
      rcases htail with ⟨c₂, hc₂, h₂⟩
      refine ⟨c₂ / c₁, div_pos hc₂ hc₁, ?_⟩
      rw [h₁, h₂, smul_smul, div_mul_cancel₀ _ hc₁.ne']
    have hadd_eq : p + v 0 + ∑ j : Fin (k + 1), v j.succ =
        p + (v 0 + ∑ j : Fin (k + 1), v j.succ) := by abel
    rw [hadd_eq, halfOpenSeg_union_samePosRay p hsame, ← Fin.sum_univ_succ]

/-! ### Section 4: Master Circle-Arc Vandermonde `treatProb` Reduction -/

open Classical in
/-- **Master Circle-Arc Vandermonde `treatProb` Reduction**:
for any `d ≥ 1`, `m ≥ 2`, and `s : StepList (d + m)` with a distinguished step `j₀ : Fin (d + m)`,
if the simple walks starting at `j₀` are partitioned by a run-count map
`runCount : Equiv.Perm (Fin (d + m)) → ℕ` taking values in `1 .. m` such that:
- for every `r ∈ {1, ..., m - 1}`, the `r`-run stratum has cardinality at most
  `2 * (d - 1)! * C(d, r) * (m - 1)! * C(m - 2, r - 1)`, and
- the `m`-run stratum is empty (cardinality `0`),
then `s.treatProb ≤ 2 / (d + m - 1)`. -/
theorem treatProb_le_of_circleArc_vandermonde {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (s : StepList (d + m)) (j₀ : Fin (d + m))
    (runCount : Equiv.Perm (Fin (d + m)) → ℕ)
    (hrange : ∀ π, π ⟨0, by omega⟩ = j₀ → s.IsSimpleWalk π →
      1 ≤ runCount π ∧ runCount π ≤ m)
    (hno_full : ∀ π, π ⟨0, by omega⟩ = j₀ → s.IsSimpleWalk π → runCount π ≠ m)
    (hbound : ∀ r ∈ Finset.Icc 1 (m - 1),
      (Finset.univ.filter fun π : Equiv.Perm (Fin (d + m)) =>
        π ⟨0, by omega⟩ = j₀ ∧ s.IsSimpleWalk π ∧ runCount π = r).card ≤
      2 * Nat.factorial (d - 1) * Nat.choose d r *
        (Nat.factorial (m - 1) * Nat.choose (m - 2) (r - 1))) :
    s.treatProb ≤ 2 / ((d + m : ℝ) - 1) := by
  have hn : 3 ≤ d + m := by omega
  have hcast : ((d + m : ℕ) : ℝ) - 1 = (d + m : ℝ) - 1 := by push_cast; rfl
  rw [← hcast]
  refine treatProb_le_of_card_start_zero hn s j₀ ?_
  let S0 := Finset.univ.filter fun π : Equiv.Perm (Fin (d + m)) =>
    π ⟨0, by omega⟩ = j₀ ∧ s.IsSimpleWalk π
  have hpart : S0.card =
      ∑ r ∈ Finset.Icc 1 (m - 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (d + m)) =>
          π ⟨0, by omega⟩ = j₀ ∧ s.IsSimpleWalk π ∧ runCount π = r).card := by
    have hmaps : ∀ π ∈ S0, runCount π ∈ Finset.Icc 1 (m - 1) := by
      intro π hπ
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hr := hrange π hπ.1 hπ.2
      have hne := hno_full π hπ.1 hπ.2
      rw [Finset.mem_Icc]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext π
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  change S0.card ≤ 2 * Nat.factorial (d + m - 2)
  rw [hpart]
  calc ∑ r ∈ Finset.Icc 1 (m - 1),
        (Finset.univ.filter fun π : Equiv.Perm (Fin (d + m)) =>
          π ⟨0, by omega⟩ = j₀ ∧ s.IsSimpleWalk π ∧ runCount π = r).card
      ≤ ∑ r ∈ Finset.Icc 1 (m - 1),
          (2 * Nat.factorial (d - 1) * Nat.choose d r *
            (Nat.factorial (m - 1) * Nat.choose (m - 2) (r - 1))) :=
        Finset.sum_le_sum fun r hr => hbound r hr
    _ = 2 * (Nat.factorial (d - 1) *
          ∑ r ∈ Finset.Icc 1 (m - 1),
            Nat.factorial (m - 1) * Nat.choose (m - 2) (r - 1) * Nat.choose d r) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = 2 * Nat.factorial (d + m - 2) := by rw [vandermonde_factorial_sum hd hm]

end ThreeRay

end Rwd
