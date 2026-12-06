/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Topology.Order.Compact
public import Rwd.Basic

/-!
# Finite Two-Dimensional Minimax Spitzer Identity

This module formalizes the finite two-dimensional minimax Spitzer identity for arbitrary labeled
vectors `v : Fin k → Plane`: writing `proj2D θ (x, y) = θ * x + (1 - θ) * y` for `θ ∈ [0, 1]`,
the finite multiset of minimax prefix-sum maxima
`min_{θ ∈ [0, 1]} max_{0 ≤ j ≤ k} proj2D θ (S_j(π))` over all `π : Equiv.Perm (Fin k)` equals
the finite multiset of minimax cycle-sum positive parts
`min_{θ ∈ [0, 1]} ∑_{C ∈ cycles(σ)} max 0 (proj2D θ (V_C))` over all `σ : Equiv.Perm (Fin k)`.

The proof constructs an explicit bijection on `Equiv.Perm (Fin k)` on a dense open set of generic
tuples `v` by taking the upper concave hull at the leftmost minimizing direction `θ*` and turning
each maximal hull face into a cycle, uses a unified convexity argument to recover both the minimax
value and `θ*` (covering interior, endpoint, and flat minima uniformly), and transfers the identity
to arbitrary tuples with ties and nonzero total displacement by uniform Lipschitz continuity.
-/

@[expose] public section

namespace Rwd

/-! ### Core definitions: 2D projections, word maxima, cycle sums, and minimax functionals -/

/-- The interpolated 1D linear functional `f_θ(x, y) = θ x + (1 - θ) y`. -/
def proj2D (θ : ℝ) (p : Plane) : ℝ :=
  θ * p.1 + (1 - θ) * p.2

@[simp] lemma proj2D_zero_vec (θ : ℝ) : proj2D θ 0 = 0 := by
  simp [proj2D]

@[simp] lemma proj2D_zero (p : Plane) : proj2D 0 p = p.2 := by
  simp [proj2D]

@[simp] lemma proj2D_one (p : Plane) : proj2D 1 p = p.1 := by
  simp [proj2D]

lemma proj2D_add (θ : ℝ) (p q : Plane) : proj2D θ (p + q) = proj2D θ p + proj2D θ q := by
  simp only [proj2D, Prod.fst_add, Prod.snd_add]; ring

lemma proj2D_sub (θ : ℝ) (p q : Plane) : proj2D θ (p - q) = proj2D θ p - proj2D θ q := by
  simp only [proj2D, Prod.fst_sub, Prod.snd_sub]; ring

lemma proj2D_smul (θ c : ℝ) (p : Plane) : proj2D θ (c • p) = c * proj2D θ p := by
  simp only [proj2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma proj2D_sum {ι : Type*} (θ : ℝ) (s : Finset ι) (f : ι → Plane) :
    proj2D θ (∑ i ∈ s, f i) = ∑ i ∈ s, proj2D θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, proj2D_add, ih]

lemma proj2D_convex_comb (t θ₁ θ₂ : ℝ) (p : Plane) :
    proj2D ((1 - t) * θ₁ + t * θ₂) p = (1 - t) * proj2D θ₁ p + t * proj2D θ₂ p := by
  simp only [proj2D]; ring

lemma continuous_proj2D (p : Plane) : Continuous (fun θ : ℝ => proj2D θ p) := by
  unfold proj2D
  fun_prop

/-- The `j`-th prefix sum `S_j(π) = ∑_{i < j} v (π i)` (with `S_0(π) = 0`). -/
def permPrefixSum {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (j : ℕ) : Plane :=
  ∑ i : Fin k with i.val < j, v (π i)

@[simp] lemma permPrefixSum_zero {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) :
    permPrefixSum v π 0 = 0 := by
  simp [permPrefixSum]

lemma permPrefixSum_succ {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (j : Fin k) :
    permPrefixSum v π (j.val + 1) = permPrefixSum v π j.val + v (π j) := by
  unfold permPrefixSum
  have hfilter :
      (Finset.univ.filter fun i : Fin k => i.val < j.val + 1) =
        insert j (Finset.univ.filter fun i : Fin k => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- Maximum projected prefix sum `max_{0 ≤ j ≤ k} f_θ(S_j(π))` at direction `θ`. -/
def wordMaxAt {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩
    (fun j : Fin (k + 1) => proj2D θ (permPrefixSum v π j.val))

lemma le_wordMaxAt {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ : ℝ)
    (j : Fin (k + 1)) :
    proj2D θ (permPrefixSum v π j.val) ≤ wordMaxAt v π θ :=
  Finset.le_sup' (f := fun j : Fin (k + 1) => proj2D θ (permPrefixSum v π j.val))
    (Finset.mem_univ j)

lemma wordMaxAt_nonneg {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ : ℝ) :
    0 ≤ wordMaxAt v π θ := by
  have h := le_wordMaxAt v π θ 0
  simpa using h

lemma wordMaxAt_le_iff {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ y : ℝ) :
    wordMaxAt v π θ ≤ y ↔ ∀ j : Fin (k + 1), proj2D θ (permPrefixSum v π j.val) ≤ y :=
  ⟨fun h j => le_trans (le_wordMaxAt v π θ j) h,
    fun h => Finset.sup'_le _ _ fun j _ => h j⟩

lemma continuous_wordMaxAt {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) :
    Continuous (wordMaxAt v π) := by
  unfold wordMaxAt
  have hgen : ∀ (S : Finset (Fin (k + 1))) (hS : S.Nonempty),
      Continuous (fun θ : ℝ => S.sup' hS fun j => proj2D θ (permPrefixSum v π j.val)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have heq : (fun θ : ℝ => (insert a s).sup' (Finset.insert_nonempty a s)
            fun j => proj2D θ (permPrefixSum v π j.val)) =
            (fun θ : ℝ => max (proj2D θ (permPrefixSum v π a.val))
              (s.sup' hs fun j => proj2D θ (permPrefixSum v π j.val))) := by
          ext θ; exact Finset.sup'_insert hs _
        rw [heq]
        exact (continuous_proj2D _).max (ih hs)
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        simpa using continuous_proj2D (permPrefixSum v π a.val)
  exact hgen Finset.univ _

lemma wordMaxAt_convex {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k))
    {θ₁ θ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    wordMaxAt v π ((1 - t) * θ₁ + t * θ₂) ≤
      (1 - t) * wordMaxAt v π θ₁ + t * wordMaxAt v π θ₂ := by
  rw [wordMaxAt_le_iff]
  intro j
  rw [proj2D_convex_comb]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_wordMaxAt v π θ₁ j) (by linarith))
    (mul_le_mul_of_nonneg_left (le_wordMaxAt v π θ₂ j) ht0)

/-- The minimax prefix-sum maximum `min_{θ ∈ [0, 1]} max_{0 ≤ j ≤ k} f_θ(S_j(π))`. -/
noncomputable def minimaxWordMax {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) : ℝ :=
  sInf (wordMaxAt v π '' Set.Icc (0 : ℝ) 1)

/-- The cycle (orbit) of `i` under permutation `σ : Equiv.Perm (Fin k)`. -/
noncomputable def permCycle {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) : Finset (Fin k) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun j => σ.SameCycle i j

/-- The set of all cycles of `σ : Equiv.Perm (Fin k)`, including fixed points (1-cycles). -/
noncomputable def permCycles {k : ℕ} (σ : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (permCycle σ)

lemma mem_permCycle_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    j ∈ permCycle σ i ↔ σ.SameCycle i j := by
  classical
  simp [permCycle]

lemma self_mem_permCycle {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    i ∈ permCycle σ i := by
  rw [mem_permCycle_iff]

lemma permCycle_eq_of_mem {k : ℕ} {σ : Equiv.Perm (Fin k)} {i j : Fin k}
    (h : j ∈ permCycle σ i) : permCycle σ j = permCycle σ i := by
  rw [mem_permCycle_iff] at h
  ext x
  rw [mem_permCycle_iff, mem_permCycle_iff]
  exact ⟨fun hx => h.trans hx, fun hx => h.symm.trans hx⟩

lemma permCycles_nonempty_mem {k : ℕ} {σ : Equiv.Perm (Fin k)} {C : Finset (Fin k)}
    (hC : C ∈ permCycles σ) : C.Nonempty := by
  rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
  exact ⟨i, self_mem_permCycle σ i⟩

lemma permCycles_pairwiseDisjoint {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permCycles σ : Set (Finset (Fin k))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨i₂, _, rfl⟩
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((permCycle_eq_of_mem hx₁).symm.trans (permCycle_eq_of_mem hx₂))

lemma permCycles_biUnion {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permCycles σ).biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨permCycle σ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
    self_mem_permCycle σ i⟩

/-- Sum of positive parts of projected cycle sums `∑_{C ∈ cycles(σ)} max(0, f_θ(V_C))`. -/
noncomputable def cycleSumAt {k : ℕ} (v : Fin k → Plane) (σ : Equiv.Perm (Fin k)) (θ : ℝ) : ℝ :=
  ∑ C ∈ permCycles σ, max 0 (proj2D θ (∑ i ∈ C, v i))

lemma cycleSumAt_nonneg {k : ℕ} (v : Fin k → Plane) (σ : Equiv.Perm (Fin k)) (θ : ℝ) :
    0 ≤ cycleSumAt v σ θ :=
  Finset.sum_nonneg fun _ _ => le_max_left 0 _

lemma continuous_cycleSumAt {k : ℕ} (v : Fin k → Plane) (σ : Equiv.Perm (Fin k)) :
    Continuous (cycleSumAt v σ) := by
  unfold cycleSumAt
  classical
  induction permCycles σ using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert C s hC ih =>
    have heq : (fun θ : ℝ => ∑ D ∈ insert C s, max 0 (proj2D θ (∑ i ∈ D, v i))) =
        fun θ : ℝ => max 0 (proj2D θ (∑ i ∈ C, v i)) +
          ∑ D ∈ s, max 0 (proj2D θ (∑ i ∈ D, v i)) := by
      ext θ; exact Finset.sum_insert hC
    rw [heq]
    exact (continuous_const.max (continuous_proj2D _)).add ih

lemma cycleSumAt_convex {k : ℕ} (v : Fin k → Plane) (σ : Equiv.Perm (Fin k))
    {θ₁ θ₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cycleSumAt v σ ((1 - t) * θ₁ + t * θ₂) ≤
      (1 - t) * cycleSumAt v σ θ₁ + t * cycleSumAt v σ θ₂ := by
  unfold cycleSumAt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [proj2D_convex_comb]
  apply max_le
  · have h1 : 0 ≤ (1 - t) * max 0 (proj2D θ₁ (∑ i ∈ C, v i)) :=
      mul_nonneg (by linarith) (le_max_left 0 _)
    have h2 : 0 ≤ t * max 0 (proj2D θ₂ (∑ i ∈ C, v i)) :=
      mul_nonneg ht0 (le_max_left 0 _)
    linarith
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by linarith))
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) ht0)

/-- The minimax cycle-sum positive part `min_{θ ∈ [0, 1]} ∑_{C ∈ cycles(σ)} max(0, f_θ(V_C))`. -/
noncomputable def minimaxCycleSum {k : ℕ} (v : Fin k → Plane) (σ : Equiv.Perm (Fin k)) : ℝ :=
  sInf (cycleSumAt v σ '' Set.Icc (0 : ℝ) 1)

/-! ### Leftmost minimizer of a continuous function on `[0, 1]` -/

private noncomputable def leftmostMinOnIcc (f : ℝ → ℝ) : ℝ :=
  sInf {θ ∈ Set.Icc (0 : ℝ) 1 | f θ = sInf (f '' Set.Icc (0 : ℝ) 1)}

private lemma sInf_image_Icc_attained {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, f θ = sInf (f '' Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  refine ⟨θ, hθ, le_antisymm ?_ ?_⟩
  · have hne' : (f '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨f θ, θ, hθ, rfl⟩
    exact le_csInf hne' (fun y hy => by rcases hy with ⟨t, ht, rfl⟩; exact hmin ht)
  · have hbdd : BddBelow (f '' Set.Icc (0 : ℝ) 1) :=
      ⟨f θ, fun y hy => by rcases hy with ⟨t, ht, rfl⟩; exact hmin ht⟩
    exact csInf_le hbdd ⟨θ, hθ, rfl⟩

private lemma sInf_image_Icc_le {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    sInf (f '' Set.Icc (0 : ℝ) 1) ≤ f θ := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hf.continuousOn
  have hbdd : BddBelow (f '' Set.Icc (0 : ℝ) 1) :=
    ⟨f θ₀, fun y hy => by rcases hy with ⟨t, ht, rfl⟩; exact hmin ht⟩
  exact csInf_le hbdd ⟨θ, hθ, rfl⟩

private lemma leftmostMinOnIcc_mem {f : ℝ → ℝ} (hf : Continuous f) :
    leftmostMinOnIcc f ∈ Set.Icc (0 : ℝ) 1 ∧
    f (leftmostMinOnIcc f) = sInf (f '' Set.Icc (0 : ℝ) 1) := by
  let K : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | f θ = sInf (f '' Set.Icc (0 : ℝ) 1)}
  have hKne : K.Nonempty := by
    obtain ⟨θ, hθ, hval⟩ := sInf_image_Icc_attained hf
    exact ⟨θ, hθ, hval⟩
  have hKclosed : IsClosed K :=
    isClosed_Icc.inter (isClosed_eq hf continuous_const)
  have hKbdd : BddBelow K := ⟨0, fun θ hθ => hθ.1.1⟩
  exact hKclosed.csInf_mem hKne hKbdd

private lemma leftmostMinOnIcc_lt_gt {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθlt : θ < leftmostMinOnIcc f) :
    sInf (f '' Set.Icc (0 : ℝ) 1) < f θ := by
  have hθ1 : θ ≤ 1 := le_trans hθlt.le (leftmostMinOnIcc_mem hf).1.2
  have hle : sInf (f '' Set.Icc (0 : ℝ) 1) ≤ f θ := sInf_image_Icc_le hf ⟨hθ0, hθ1⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hmem : θ ∈ {t ∈ Set.Icc (0 : ℝ) 1 | f t = sInf (f '' Set.Icc (0 : ℝ) 1)} :=
    ⟨⟨hθ0, hθ1⟩, heq.symm⟩
  have hbdd : BddBelow {t ∈ Set.Icc (0 : ℝ) 1 | f t = sInf (f '' Set.Icc (0 : ℝ) 1)} :=
    ⟨0, fun t ht => ht.1.1⟩
  exact not_le_of_gt hθlt (csInf_le hbdd hmem)

private lemma leftmostMinOnIcc_eq_of_convex {f : ℝ → ℝ} (hf : Continuous f)
    (hconv : ∀ ⦃θ₁ θ₂ t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      f ((1 - t) * θ₁ + t * θ₂) ≤ (1 - t) * f θ₁ + t * f θ₂)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hloc_min : ∃ δ > 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, |θ - θ₀| < δ → f θ₀ ≤ f θ)
    (hloc_left : 0 < θ₀ → ∃ δ > 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < θ₀ → θ₀ - δ < θ → f θ₀ < f θ) :
    sInf (f '' Set.Icc (0 : ℝ) 1) = f θ₀ ∧ leftmostMinOnIcc f = θ₀ := by
  have hglobal : ∀ θ ∈ Set.Icc (0 : ℝ) 1, f θ₀ ≤ f θ := by
    intro θ hθ
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hmin⟩ := hloc_min
    let t : ℝ := min (1 / 2) (δ / (|θ - θ₀| + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let θ' : ℝ := (1 - t) * θ₀ + t * θ
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> dsimp only [θ'] <;> nlinarith [hθ₀.1, hθ₀.2, hθ.1, hθ.2, ht0, ht1]
    have hθ'_near : |θ' - θ₀| < δ := by
      have hrew : θ' - θ₀ = t * (θ - θ₀) := by dsimp only [θ']; ring
      rw [hrew, abs_mul, abs_of_pos ht0]
      have h1 : t * |θ - θ₀| ≤ (δ / (|θ - θ₀| + 1)) * |θ - θ₀| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have h2 : (δ / (|θ - θ₀| + 1)) * |θ - θ₀| < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (θ - θ₀)]
      linarith
    have hge := hmin θ' hθ'_mem hθ'_near
    have hcv := hconv ht0.le ht1 (θ₁ := θ₀) (θ₂ := θ)
    nlinarith
  have hsInf : sInf (f '' Set.Icc (0 : ℝ) 1) = f θ₀ :=
    le_antisymm (sInf_image_Icc_le hf hθ₀)
      (le_csInf ⟨f θ₀, θ₀, hθ₀, rfl⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hglobal θ hθ))
  refine ⟨hsInf, ?_⟩
  have hmem : θ₀ ∈ {t ∈ Set.Icc (0 : ℝ) 1 | f t = sInf (f '' Set.Icc (0 : ℝ) 1)} :=
    ⟨hθ₀, hsInf.symm⟩
  have hbdd : BddBelow {t ∈ Set.Icc (0 : ℝ) 1 | f t = sInf (f '' Set.Icc (0 : ℝ) 1)} :=
    ⟨0, fun t ht => ht.1.1⟩
  have hle : leftmostMinOnIcc f ≤ θ₀ := csInf_le hbdd hmem
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le hθ₀.1 with h0 | hpos
  · rw [← h0]; exact (leftmostMinOnIcc_mem hf).1.1
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hstrict⟩ := hloc_left hpos
    let θ₁ := leftmostMinOnIcc f
    have hθ₁_mem := (leftmostMinOnIcc_mem hf).1
    have hθ₁_val : f θ₁ = f θ₀ := (leftmostMinOnIcc_mem hf).2.trans hsInf
    let t : ℝ := min (1 / 2) (δ / (θ₀ - θ₁ + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let θ' : ℝ := (1 - t) * θ₀ + t * θ₁
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> dsimp only [θ'] <;> nlinarith [hθ₀.1, hθ₀.2, hθ₁_mem.1, hθ₁_mem.2, ht0, ht1]
    have hθ'_lt : θ' < θ₀ := by dsimp only [θ']; nlinarith
    have hθ'_gt : θ₀ - δ < θ' := by
      have hrew : θ₀ - θ' = t * (θ₀ - θ₁) := by dsimp only [θ']; ring
      have h1 : t * (θ₀ - θ₁) ≤ (δ / (θ₀ - θ₁ + 1)) * (θ₀ - θ₁) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      have h2 : (δ / (θ₀ - θ₁ + 1)) * (θ₀ - θ₁) < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hgt := hstrict θ' hθ'_mem hθ'_lt hθ'_gt
    have hcv := hconv ht0.le ht1 (θ₁ := θ₀) (θ₂ := θ₁)
    rw [hθ₁_val] at hcv
    linarith

/-! ### Generic tuples and density in `(Fin k → Plane)` -/

/-- Algebraic non-degeneracy conditions (G1), (G2), and (G3.1)–(G3.4) for `v : Fin k → Plane`. -/
private def IsGenericSpitzer {k : ℕ} (v : Fin k → Plane) : Prop :=
  (∀ A : Finset (Fin k), A.Nonempty →
    (∑ i ∈ A, v i).1 ≠ 0 ∧ (∑ i ∈ A, v i).2 ≠ 0 ∧ (∑ i ∈ A, v i).1 ≠ (∑ i ∈ A, v i).2) ∧
  (∀ A B : Finset (Fin k), A.Nonempty → B.Nonempty → A ≠ B →
    (B.card : ℝ) * (∑ i ∈ A, v i).1 ≠ (A.card : ℝ) * (∑ i ∈ B, v i).1 ∧
    (B.card : ℝ) * (∑ i ∈ A, v i).2 ≠ (A.card : ℝ) * (∑ i ∈ B, v i).2) ∧
  (∀ A B C : Finset (Fin k), A ⊂ B → C ≠ A → C ≠ B →
    det2 ((∑ i ∈ B, v i) - (∑ i ∈ A, v i)) ((∑ i ∈ C, v i) - (∑ i ∈ A, v i)) ≠ 0) ∧
  (∀ D₀ D₁ D₂ : Finset (Fin k), D₀.Nonempty → D₁.Nonempty → D₂.Nonempty → Disjoint D₁ D₂ →
    det2 (∑ i ∈ D₀, v i) ((D₂.card : ℝ) • (∑ i ∈ D₁, v i) - (D₁.card : ℝ) • (∑ i ∈ D₂, v i)) ≠
      0) ∧
  (∀ D₀ E D : Finset (Fin k), D₀.Nonempty → E.Nonempty → E ⊂ D →
    det2 (∑ i ∈ D₀, v i) ((D.card : ℝ) • (∑ i ∈ E, v i) - (E.card : ℝ) • (∑ i ∈ D, v i)) ≠ 0)

/-- An open dense predicate on `Fin k → Plane` (in the sup-norm metric). -/
private def IsOpenDenseVec {k : ℕ} (P : (Fin k → Plane) → Prop) : Prop :=
  (∀ v : Fin k → Plane, P v → ∃ δ > 0, ∀ v' : Fin k → Plane,
    (∀ i, |(v' i).1 - (v i).1| < δ ∧ |(v' i).2 - (v i).2| < δ) → P v') ∧
  (∀ v : Fin k → Plane, ∀ ε > 0, ∃ v' : Fin k → Plane,
    (∀ i, |(v' i).1 - (v i).1| < ε ∧ |(v' i).2 - (v i).2| < ε) ∧ P v')

private lemma isOpenDenseVec_inter {k : ℕ} {P Q : (Fin k → Plane) → Prop}
    (hP : IsOpenDenseVec P) (hQ : IsOpenDenseVec Q) :
    IsOpenDenseVec (fun v => P v ∧ Q v) := by
  refine ⟨fun v ⟨hp, hq⟩ => ?_, fun v ε hε => ?_⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := hP.1 v hp
    obtain ⟨δ₂, hδ₂, h2⟩ := hQ.1 v hq
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' hv' =>
      ⟨h1 v' fun i => ⟨lt_of_lt_of_le (hv' i).1 (min_le_left _ _),
          lt_of_lt_of_le (hv' i).2 (min_le_left _ _)⟩,
       h2 v' fun i => ⟨lt_of_lt_of_le (hv' i).1 (min_le_right _ _),
          lt_of_lt_of_le (hv' i).2 (min_le_right _ _)⟩⟩⟩
  · obtain ⟨v₁, hv₁, hp₁⟩ := hP.2 v (ε / 2) (by linarith)
    obtain ⟨δ₁, hδ₁, hopen₁⟩ := hP.1 v₁ hp₁
    let r : ℝ := min (ε / 2) δ₁
    have hr : 0 < r := lt_min (by linarith) hδ₁
    obtain ⟨v₂, hv₂, hq₂⟩ := hQ.2 v₁ r hr
    refine ⟨v₂, fun i => ?_, hopen₁ v₂ fun i => ⟨lt_of_lt_of_le (hv₂ i).1 (min_le_right _ _),
        lt_of_lt_of_le (hv₂ i).2 (min_le_right _ _)⟩, hq₂⟩
    have h1 := hv₁ i
    have h2 : |(v₂ i).1 - (v₁ i).1| < ε / 2 ∧ |(v₂ i).2 - (v₁ i).2| < ε / 2 :=
      ⟨lt_of_lt_of_le (hv₂ i).1 (min_le_left _ _), lt_of_lt_of_le (hv₂ i).2 (min_le_left _ _)⟩
    constructor
    · calc |(v₂ i).1 - (v i).1| = |((v₂ i).1 - (v₁ i).1) + ((v₁ i).1 - (v i).1)| := by ring_nf
        _ ≤ |(v₂ i).1 - (v₁ i).1| + |(v₁ i).1 - (v i).1| := abs_add_le _ _
        _ < ε := by linarith
    · calc |(v₂ i).2 - (v i).2| = |((v₂ i).2 - (v₁ i).2) + ((v₁ i).2 - (v i).2)| := by ring_nf
        _ ≤ |(v₂ i).2 - (v₁ i).2| + |(v₁ i).2 - (v i).2| := abs_add_le _ _
        _ < ε := by linarith

private lemma isOpenDenseVec_finset_forall {k : ℕ} {α : Type*} (S : Finset α)
    (P : α → (Fin k → Plane) → Prop) (hP : ∀ a ∈ S, IsOpenDenseVec (P a)) :
    IsOpenDenseVec (fun v => ∀ a ∈ S, P a v) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => ⟨1, zero_lt_one, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩,
      fun v ε hε => ⟨v, fun i => by simp [hε], fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  | insert a s ha ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
    have h3 := isOpenDenseVec_inter h1 h2
    refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
    · obtain ⟨δ, hδ, h⟩ := h3.1 v ⟨hv a (Finset.mem_insert_self _ _),
        fun b hb => hv b (Finset.mem_insert_of_mem hb)⟩
      exact ⟨δ, hδ, fun v' hv' b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (h v' hv').1
        · exact (h v' hv').2 b hbs⟩
    · obtain ⟨v', hv', h1', h2'⟩ := h3.2 v ε hε
      exact ⟨v', hv', fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact h1'
        · exact h2' b hbs⟩

private lemma isOpenDenseVec_linear {k : ℕ} (c d : Fin k → ℝ)
    (hne : ∃ i₀ : Fin k, c i₀ ≠ 0 ∨ d i₀ ≠ 0) :
    IsOpenDenseVec (fun v : Fin k → Plane => ∑ i : Fin k, (c i * (v i).1 + d i * (v i).2) ≠ 0) := by
  let L : (Fin k → Plane) → ℝ := fun v => ∑ i : Fin k, (c i * (v i).1 + d i * (v i).2)
  let M : ℝ := (∑ i : Fin k, (|c i| + |d i|)) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin k, (|c i| + |d i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only [M]; linarith
  refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
  · refine ⟨|L v| / M, div_pos (abs_pos.mpr hv) hM, fun v' hv' h0 => ?_⟩
    have hdiff : |L v' - L v| < |L v| := by
      have hrew : L v' - L v =
          ∑ i : Fin k, (c i * ((v' i).1 - (v i).1) + d i * ((v' i).2 - (v i).2)) := by
        dsimp only [L]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      have htri : |∑ i : Fin k, (c i * ((v' i).1 - (v i).1) + d i * ((v' i).2 - (v i).2))| ≤
          ∑ i : Fin k, (|c i| + |d i|) * (|L v| / M) := by
        calc |∑ i : Fin k, (c i * ((v' i).1 - (v i).1) + d i * ((v' i).2 - (v i).2))|
            ≤ ∑ i : Fin k, |c i * ((v' i).1 - (v i).1) + d i * ((v' i).2 - (v i).2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, (|c i| + |d i|) * (|L v| / M) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := (hv' i).1.le
              have h2 := (hv' i).2.le
              calc |c i * ((v' i).1 - (v i).1) + d i * ((v' i).2 - (v i).2)|
                  ≤ |c i * ((v' i).1 - (v i).1)| + |d i * ((v' i).2 - (v i).2)| := abs_add_le _ _
                _ = |c i| * |(v' i).1 - (v i).1| + |d i| * |(v' i).2 - (v i).2| := by
                    rw [abs_mul, abs_mul]
                _ ≤ |c i| * (|L v| / M) + |d i| * (|L v| / M) :=
                    add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                _ = (|c i| + |d i|) * (|L v| / M) := by ring
      rw [← Finset.sum_mul] at htri
      have hlt : (∑ i : Fin k, (|c i| + |d i|)) * (|L v| / M) < |L v| := by
        rw [mul_div_assoc', div_lt_iff₀ hM]
        have hpos : 0 < |L v| := abs_pos.mpr hv
        dsimp only [M]; nlinarith
      linarith
    have hLv' : L v' = 0 := h0
    rw [hLv', zero_sub, abs_neg] at hdiff
    exact lt_irrefl _ hdiff
  · classical
    by_cases hv : L v ≠ 0
    · exact ⟨v, fun i => by simp [hε], hv⟩
    · push Not at hv
      obtain ⟨i₀, hc | hd⟩ := hne
      · let v' : Fin k → Plane := Function.update v i₀ ((v i₀).1 + ε / 2, (v i₀).2)
        refine ⟨v', fun i => ?_, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simp [v', abs_of_pos (show 0 < ε / 2 by linarith), hε]
          · simp [v', hi, hε]
        · have hdiff : L v' - L v = c i₀ * (ε / 2) := by
            dsimp only [L]
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
            · simp [v']; ring
            · intro i _ hi; simp [v', hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          intro h0
          have hLv' : L v' = 0 := h0
          rw [hLv', hv, sub_zero] at hdiff
          exact mul_ne_zero hc (by linarith) hdiff.symm
      · let v' : Fin k → Plane := Function.update v i₀ ((v i₀).1, (v i₀).2 + ε / 2)
        refine ⟨v', fun i => ?_, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simp [v', abs_of_pos (show 0 < ε / 2 by linarith), hε]
          · simp [v', hi, hε]
        · have hdiff : L v' - L v = d i₀ * (ε / 2) := by
            dsimp only [L]
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
            · simp [v']; ring
            · intro i _ hi; simp [v', hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          intro h0
          have hLv' : L v' = 0 := h0
          rw [hLv', hv, sub_zero] at hdiff
          exact mul_ne_zero hd (by linarith) hdiff.symm

private lemma isOpenDenseVec_det2 {k : ℕ} (a b : Fin k → ℝ)
    (hind : ∃ i₀ j₀ : Fin k, a i₀ * b j₀ - a j₀ * b i₀ ≠ 0) :
    IsOpenDenseVec (fun v : Fin k → Plane =>
      det2 (∑ i : Fin k, a i • v i) (∑ i : Fin k, b i • v i) ≠ 0) := by
  let U : (Fin k → Plane) → Plane := fun v => ∑ i : Fin k, a i • v i
  let W : (Fin k → Plane) → Plane := fun v => ∑ i : Fin k, b i • v i
  refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
  · let Ma : ℝ := (∑ i : Fin k, |a i|) + 1
    let Mb : ℝ := (∑ i : Fin k, |b i|) + 1
    have hMa : 0 < Ma := by
      have : 0 ≤ ∑ i : Fin k, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      dsimp only [Ma]; linarith
    have hMb : 0 < Mb := by
      have : 0 ≤ ∑ i : Fin k, |b i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      dsimp only [Mb]; linarith
    let K : ℝ := (|(U v).1| + |(U v).2| + |(W v).1| + |(W v).2| + 1) * (Ma + Mb) + Ma * Mb
    have hK : 0 < K := by positivity
    let δ : ℝ := min 1 (|det2 (U v) (W v)| / (4 * K))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hv) (by positivity))
    refine ⟨δ, hδ, fun v' hv' h0 => ?_⟩
    have hU : |(U v' - U v).1| ≤ Ma * δ ∧ |(U v' - U v).2| ≤ Ma * δ := by
      have h1 : (U v' - U v).1 = ∑ i : Fin k, a i * ((v' i).1 - (v i).1) := by
        dsimp only [U]
        simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : (U v' - U v).2 = ∑ i : Fin k, a i * ((v' i).2 - (v i).2) := by
        dsimp only [U]
        simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      constructor
      · rw [h1]
        calc |∑ i : Fin k, a i * ((v' i).1 - (v i).1)|
            ≤ ∑ i : Fin k, |a i * ((v' i).1 - (v i).1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, |a i| * δ := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv' i).1.le (abs_nonneg _)
          _ = (∑ i : Fin k, |a i|) * δ := by rw [← Finset.sum_mul]
          _ ≤ Ma * δ := by dsimp only [Ma]; nlinarith
      · rw [h2]
        calc |∑ i : Fin k, a i * ((v' i).2 - (v i).2)|
            ≤ ∑ i : Fin k, |a i * ((v' i).2 - (v i).2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, |a i| * δ := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv' i).2.le (abs_nonneg _)
          _ = (∑ i : Fin k, |a i|) * δ := by rw [← Finset.sum_mul]
          _ ≤ Ma * δ := by dsimp only [Ma]; nlinarith
    have hW : |(W v' - W v).1| ≤ Mb * δ ∧ |(W v' - W v).2| ≤ Mb * δ := by
      have h1 : (W v' - W v).1 = ∑ i : Fin k, b i * ((v' i).1 - (v i).1) := by
        dsimp only [W]
        simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : (W v' - W v).2 = ∑ i : Fin k, b i * ((v' i).2 - (v i).2) := by
        dsimp only [W]
        simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      constructor
      · rw [h1]
        calc |∑ i : Fin k, b i * ((v' i).1 - (v i).1)|
            ≤ ∑ i : Fin k, |b i * ((v' i).1 - (v i).1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, |b i| * δ := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv' i).1.le (abs_nonneg _)
          _ = (∑ i : Fin k, |b i|) * δ := by rw [← Finset.sum_mul]
          _ ≤ Mb * δ := by dsimp only [Mb]; nlinarith
      · rw [h2]
        calc |∑ i : Fin k, b i * ((v' i).2 - (v i).2)|
            ≤ ∑ i : Fin k, |b i * ((v' i).2 - (v i).2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, |b i| * δ := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv' i).2.le (abs_nonneg _)
          _ = (∑ i : Fin k, |b i|) * δ := by rw [← Finset.sum_mul]
          _ ≤ Mb * δ := by dsimp only [Mb]; nlinarith
    have hdiff_id : det2 (U v') (W v') - det2 (U v) (W v) =
        det2 (U v' - U v) (W v) + det2 (U v) (W v' - W v) + det2 (U v' - U v) (W v' - W v) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hdet_bound : ∀ p q : Plane, |det2 p q| ≤ |p.1| * |q.2| + |p.2| * |q.1| := fun p q => by
      simp only [det2]
      calc |p.1 * q.2 - p.2 * q.1| ≤ |p.1 * q.2| + |p.2 * q.1| := abs_sub _ _
        _ = |p.1| * |q.2| + |p.2| * |q.1| := by rw [abs_mul, abs_mul]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ |det2 (U v) (W v)| / (4 * K) := min_le_right _ _
    have h1 : |det2 (U v' - U v) (W v)| ≤ Ma * δ * (|(W v).1| + |(W v).2|) := by
      have := hdet_bound (U v' - U v) (W v)
      nlinarith [hU.1, hU.2, abs_nonneg (W v).1, abs_nonneg (W v).2]
    have h2 : |det2 (U v) (W v' - W v)| ≤ Mb * δ * (|(U v).1| + |(U v).2|) := by
      have := hdet_bound (U v) (W v' - W v)
      nlinarith [hW.1, hW.2, abs_nonneg (U v).1, abs_nonneg (U v).2]
    have h3 : |det2 (U v' - U v) (W v' - W v)| ≤ 2 * (Ma * Mb) * δ := by
      have := hdet_bound (U v' - U v) (W v' - W v)
      have hsq : δ * δ ≤ δ := by nlinarith
      have hprod1 : |(U v' - U v).1| * |(W v' - W v).2| ≤ (Ma * δ) * (Mb * δ) :=
        mul_le_mul hU.1 hW.2 (abs_nonneg _) (by positivity)
      have hprod2 : |(U v' - U v).2| * |(W v' - W v).1| ≤ (Ma * δ) * (Mb * δ) :=
        mul_le_mul hU.2 hW.1 (abs_nonneg _) (by positivity)
      nlinarith [mul_nonneg hMa.le hMb.le]
    have htot : |det2 (U v') (W v') - det2 (U v) (W v)| ≤ 2 * K * δ := by
      rw [hdiff_id]
      have htri : |det2 (U v' - U v) (W v) + det2 (U v) (W v' - W v) +
          det2 (U v' - U v) (W v' - W v)| ≤
          |det2 (U v' - U v) (W v)| + |det2 (U v) (W v' - W v)| +
          |det2 (U v' - U v) (W v' - W v)| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      have h12 : Ma * δ * (|(W v).1| + |(W v).2|) + Mb * δ * (|(U v).1| + |(U v).2|) ≤
          (|(U v).1| + |(U v).2| + |(W v).1| + |(W v).2| + 1) * (Ma + Mb) * δ := by
        have hA : 0 ≤ Ma * δ := mul_nonneg hMa.le hδ.le
        have hB : 0 ≤ Mb * δ := mul_nonneg hMb.le hδ.le
        nlinarith [abs_nonneg (U v).1, abs_nonneg (U v).2,
          abs_nonneg (W v).1, abs_nonneg (W v).2]
      have hX_nn : 0 ≤ (|(U v).1| + |(U v).2| + |(W v).1| + |(W v).2| + 1) * (Ma + Mb) * δ :=
        by positivity
      dsimp only [K]
      linarith
    have hlt : 2 * K * δ < |det2 (U v) (W v)| := by
      have hpos : 0 < |det2 (U v) (W v)| := abs_pos.mpr hv
      have : 2 * K * δ ≤ 2 * K * (|det2 (U v) (W v)| / (4 * K)) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have heq : 2 * K * (|det2 (U v) (W v)| / (4 * K)) = |det2 (U v) (W v)| / 2 := by
        field_simp [hK.ne']; ring
      linarith
    rw [h0, zero_sub, abs_neg] at htot
    linarith
  · classical
    obtain ⟨i₀, j₀, hind0⟩ := hind
    have hij : i₀ ≠ j₀ := by
      intro h; subst h; exact hind0 (by ring)
    let vt : ℝ → Fin k → Plane := fun t i =>
      if i = i₀ then ((v i₀).1 + t, (v i₀).2)
      else if i = j₀ then ((v j₀).1, (v j₀).2 + t)
      else v i
    have hUt : ∀ t : ℝ, U (vt t) = U v + (t * a i₀, t * a j₀) := fun t => by
      dsimp only [U]
      have hsub : (∑ i : Fin k, a i • vt t i) - (∑ i : Fin k, a i • v i) =
          (t * a i₀, t * a j₀) := by
        rw [← Finset.sum_sub_distrib]
        have hpair : ∑ i : Fin k, (a i • vt t i - a i • v i) =
            (a i₀ • vt t i₀ - a i₀ • v i₀) + (a j₀ • vt t j₀ - a j₀ • v j₀) := by
          refine (Finset.sum_subset (Finset.subset_univ {i₀, j₀}) fun i _ hi => ?_).symm.trans
            (Finset.sum_pair hij)
          have hi1 : i ≠ i₀ := fun h => hi (by simp [h])
          have hi2 : i ≠ j₀ := fun h => hi (by simp [h])
          simp [vt, hi1, hi2]
        rw [hpair]
        ext <;> simp [vt, Ne.symm hij] <;> ring
      exact eq_add_of_sub_eq' hsub
    have hWt : ∀ t : ℝ, W (vt t) = W v + (t * b i₀, t * b j₀) := fun t => by
      dsimp only [W]
      have hsub : (∑ i : Fin k, b i • vt t i) - (∑ i : Fin k, b i • v i) =
          (t * b i₀, t * b j₀) := by
        rw [← Finset.sum_sub_distrib]
        have hpair : ∑ i : Fin k, (b i • vt t i - b i • v i) =
            (b i₀ • vt t i₀ - b i₀ • v i₀) + (b j₀ • vt t j₀ - b j₀ • v j₀) := by
          refine (Finset.sum_subset (Finset.subset_univ {i₀, j₀}) fun i _ hi => ?_).symm.trans
            (Finset.sum_pair hij)
          have hi1 : i ≠ i₀ := fun h => hi (by simp [h])
          have hi2 : i ≠ j₀ := fun h => hi (by simp [h])
          simp [vt, hi1, hi2]
        rw [hpair]
        ext <;> simp [vt, Ne.symm hij] <;> ring
      exact eq_add_of_sub_eq' hsub
    let A : ℝ := a i₀ * b j₀ - a j₀ * b i₀
    let B : ℝ := (U v).1 * b j₀ - (U v).2 * b i₀ + a i₀ * (W v).2 - a j₀ * (W v).1
    let C : ℝ := det2 (U v) (W v)
    have hquad : ∀ t : ℝ, det2 (U (vt t)) (W (vt t)) = A * t ^ 2 + B * t + C := fun t => by
      rw [hUt t, hWt t]
      simp only [det2, Prod.fst_add, Prod.snd_add, A, B, C]
      ring
    have hvt_close : ∀ t : ℝ, 0 ≤ t → t < ε →
        ∀ i : Fin k, |(vt t i).1 - (v i).1| < ε ∧ |(vt t i).2 - (v i).2| < ε := by
      intro t ht0 htε i
      dsimp only [vt]
      split_ifs with h1 h2
      · subst h1; simp [abs_of_nonneg ht0, htε, hε]
      · subst h2; simp [abs_of_nonneg ht0, htε, hε]
      · simp [hε]
    let d : ℝ := ε / 4
    have hd : 0 < d := by dsimp only [d]; linarith
    by_cases h0 : det2 (U (vt 0)) (W (vt 0)) ≠ 0
    · exact ⟨vt 0, hvt_close 0 le_rfl hε, h0⟩
    · by_cases h1 : det2 (U (vt d)) (W (vt d)) ≠ 0
      · exact ⟨vt d, hvt_close d hd.le (by dsimp only [d]; linarith), h1⟩
      · by_cases h2 : det2 (U (vt (2 * d))) (W (vt (2 * d))) ≠ 0
        · exact ⟨vt (2 * d), hvt_close (2 * d) (by linarith) (by dsimp only [d]; linarith), h2⟩
        · exfalso
          push Not at h0 h1 h2
          rw [hquad 0] at h0
          rw [hquad d] at h1
          rw [hquad (2 * d)] at h2
          have hAd : A * d ^ 2 = 0 := by linarith
          have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
          exact hind0 ((mul_eq_zero.mp hAd).resolve_right hd2)

private lemma exists_close_isGenericSpitzer {k : ℕ} (v : Fin k → Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : Fin k → Plane,
      (∀ i : Fin k, |(v' i).1 - (v i).1| < ε ∧ |(v' i).2 - (v i).2| < ε) ∧
      IsGenericSpitzer v' := by
  classical
  -- G1
  have hG1 : IsOpenDenseVec (fun v : Fin k → Plane =>
      ∀ A ∈ (Finset.univ.filter Finset.Nonempty : Finset (Finset (Fin k))),
        (∑ i ∈ A, v i).1 ≠ 0 ∧ (∑ i ∈ A, v i).2 ≠ 0 ∧ (∑ i ∈ A, v i).1 ≠ (∑ i ∈ A, v i).2) := by
    apply isOpenDenseVec_finset_forall
    intro A hA
    have hAne : A.Nonempty := (Finset.mem_filter.mp hA).2
    obtain ⟨i₀, hi₀⟩ := hAne
    let ind : Fin k → ℝ := fun i => if i ∈ A then 1 else 0
    have hind_x : ∀ v : Fin k → Plane,
        (∑ i ∈ A, v i).1 = ∑ i : Fin k, (ind i * (v i).1 + 0 * (v i).2) := fun v => by
      simp only [Prod.fst_sum, zero_mul, add_zero, ind, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have hind_y : ∀ v : Fin k → Plane,
        (∑ i ∈ A, v i).2 = ∑ i : Fin k, (0 * (v i).1 + ind i * (v i).2) := fun v => by
      simp only [Prod.snd_sum, zero_mul, zero_add, ind, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have hind_xy : ∀ v : Fin k → Plane,
        (∑ i ∈ A, v i).1 - (∑ i ∈ A, v i).2 =
          ∑ i : Fin k, (ind i * (v i).1 + (-ind i) * (v i).2) := fun v => by
      rw [hind_x, hind_y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h1 := isOpenDenseVec_linear ind 0 ⟨i₀, Or.inl (by simp [ind, hi₀])⟩
    have h2 := isOpenDenseVec_linear 0 ind ⟨i₀, Or.inr (by simp [ind, hi₀])⟩
    have h3 := isOpenDenseVec_linear ind (-ind) ⟨i₀, Or.inl (by simp [ind, hi₀])⟩
    have h123 := isOpenDenseVec_inter h1 (isOpenDenseVec_inter h2 h3)
    have hiff : ∀ v : Fin k → Plane,
        ((∑ i ∈ A, v i).1 ≠ 0 ∧ (∑ i ∈ A, v i).2 ≠ 0 ∧ (∑ i ∈ A, v i).1 ≠ (∑ i ∈ A, v i).2) ↔
        ((∑ i : Fin k, (ind i * (v i).1 + 0 * (v i).2) ≠ 0) ∧
         (∑ i : Fin k, (0 * (v i).1 + ind i * (v i).2) ≠ 0) ∧
         (∑ i : Fin k, (ind i * (v i).1 + (-ind) i * (v i).2) ≠ 0)) := fun v => by
      simp only [Pi.neg_apply, ← hind_x, ← hind_y, ← hind_xy, sub_ne_zero]
    exact ⟨fun v hv => by
        obtain ⟨δ, hδ, h⟩ := h123.1 v ((hiff v).mp hv)
        exact ⟨δ, hδ, fun v' hv' => (hiff v').mpr (h v' hv')⟩,
      fun v ε hε => by
        obtain ⟨v', hv', h⟩ := h123.2 v ε hε
        exact ⟨v', hv', (hiff v').mpr h⟩⟩
  -- G2
  let S2 : Finset (Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2
  have hG2 : IsOpenDenseVec (fun v : Fin k → Plane =>
      ∀ p ∈ S2,
        (p.2.card : ℝ) * (∑ i ∈ p.1, v i).1 ≠ (p.1.card : ℝ) * (∑ i ∈ p.2, v i).1 ∧
        (p.2.card : ℝ) * (∑ i ∈ p.1, v i).2 ≠ (p.1.card : ℝ) * (∑ i ∈ p.2, v i).2) := by
    apply isOpenDenseVec_finset_forall
    intro ⟨A, B⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hAne, hBne, hAB⟩
    let c : Fin k → ℝ := fun i =>
      (if i ∈ A then (B.card : ℝ) else 0) - (if i ∈ B then (A.card : ℝ) else 0)
    have hc_ne : ∃ i₀ : Fin k, c i₀ ≠ 0 := by
      by_cases hsub : A ⊆ B
      · have hss : A ⊂ B := ssubset_iff_subset_ne.mpr ⟨hsub, hAB⟩
        obtain ⟨i₀, hi₀B, hi₀A⟩ := Finset.exists_of_ssubset hss
        have hApos : 0 < A.card := Finset.Nonempty.card_pos hAne
        exact ⟨i₀, by simp [c, hi₀A, hi₀B]; omega⟩
      · obtain ⟨i₀, hi₀A, hi₀B⟩ := Finset.not_subset.mp hsub
        have hBpos : 0 < B.card := Finset.Nonempty.card_pos hBne
        exact ⟨i₀, by simp [c, hi₀A, hi₀B]; omega⟩
    have hlin_x : ∀ v : Fin k → Plane,
        (B.card : ℝ) * (∑ i ∈ A, v i).1 - (A.card : ℝ) * (∑ i ∈ B, v i).1 =
          ∑ i : Fin k, (c i * (v i).1 + 0 * (v i).2) := fun v => by
      simp only [Prod.fst_sum, zero_mul, add_zero, c, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    have hlin_y : ∀ v : Fin k → Plane,
        (B.card : ℝ) * (∑ i ∈ A, v i).2 - (A.card : ℝ) * (∑ i ∈ B, v i).2 =
          ∑ i : Fin k, (0 * (v i).1 + c i * (v i).2) := fun v => by
      simp only [Prod.snd_sum, zero_mul, zero_add, c, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    obtain ⟨i₀, hi₀⟩ := hc_ne
    have h12 := isOpenDenseVec_inter
      (isOpenDenseVec_linear c 0 ⟨i₀, Or.inl hi₀⟩)
      (isOpenDenseVec_linear 0 c ⟨i₀, Or.inr hi₀⟩)
    have hiff : ∀ v : Fin k → Plane,
        ((B.card : ℝ) * (∑ i ∈ A, v i).1 ≠ (A.card : ℝ) * (∑ i ∈ B, v i).1 ∧
         (B.card : ℝ) * (∑ i ∈ A, v i).2 ≠ (A.card : ℝ) * (∑ i ∈ B, v i).2) ↔
        ((∑ i : Fin k, (c i * (v i).1 + 0 * (v i).2) ≠ 0) ∧
         (∑ i : Fin k, (0 * (v i).1 + c i * (v i).2) ≠ 0)) := fun v => by
      simp only [← hlin_x, ← hlin_y, sub_ne_zero]
    exact ⟨fun v hv => by
        obtain ⟨δ, hδ, h⟩ := h12.1 v ((hiff v).mp hv)
        exact ⟨δ, hδ, fun v' hv' => (hiff v').mpr (h v' hv')⟩,
      fun v ε hε => by
        obtain ⟨v', hv', h⟩ := h12.2 v ε hε
        exact ⟨v', hv', (hiff v').mpr h⟩⟩
  -- G3.1
  let S31 : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p => p.1 ⊂ p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1
  have hG31 : IsOpenDenseVec (fun v : Fin k → Plane =>
      ∀ p ∈ S31, det2 ((∑ i ∈ p.2.1, v i) - (∑ i ∈ p.1, v i))
        ((∑ i ∈ p.2.2, v i) - (∑ i ∈ p.1, v i)) ≠ 0) := by
    apply isOpenDenseVec_finset_forall
    intro ⟨A, B, C⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hAB, hCA, hCB⟩
    let a : Fin k → ℝ := fun i => (if i ∈ B then 1 else 0) - (if i ∈ A then 1 else 0)
    let b : Fin k → ℝ := fun i => (if i ∈ C then 1 else 0) - (if i ∈ A then 1 else 0)
    have hUa : ∀ v : Fin k → Plane, (∑ i ∈ B, v i) - (∑ i ∈ A, v i) = ∑ i : Fin k, a i • v i := by
      intro v; simp only [a, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have hWb : ∀ v : Fin k → Plane, (∑ i ∈ C, v i) - (∑ i ∈ A, v i) = ∑ i : Fin k, b i • v i := by
      intro v; simp only [b, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have hind : ∃ i₀ j₀ : Fin k, a i₀ * b j₀ - a j₀ * b i₀ ≠ 0 := by
      obtain ⟨i₀, hi₀B, hi₀A⟩ := Finset.exists_of_ssubset hAB
      have hai0 : a i₀ = 1 := by simp [a, hi₀B, hi₀A]
      by_cases hbi0 : i₀ ∈ C
      · have hbi0_val : b i₀ = 1 := by simp [b, hbi0, hi₀A]
        -- Since `C ≠ B`, there is `j₀` where `j₀ ∈ C ↔ j₀ ∉ B`.
        have hex : ∃ j₀ : Fin k, (j₀ ∈ C ∧ j₀ ∉ B) ∨ (j₀ ∈ B ∧ j₀ ∉ C) := by
          by_contra h; push Not at h
          apply hCB; ext x; exact ⟨(h x).1, (h x).2⟩
        obtain ⟨j₀, ⟨hjC, hjB⟩ | ⟨hjB, hjC⟩⟩ := hex
        · have hjA : j₀ ∉ A := fun h => hjB (hAB.1 h)
          refine ⟨i₀, j₀, ?_⟩
          simp [a, b, hi₀B, hi₀A, hbi0, hjC, hjB, hjA]
        · by_cases hjA : j₀ ∈ A
          · refine ⟨i₀, j₀, ?_⟩
            simp [a, b, hi₀B, hi₀A, hbi0, hjC, hjB, hjA]
          · refine ⟨i₀, j₀, ?_⟩
            simp [a, b, hi₀B, hi₀A, hbi0, hjC, hjB, hjA]
      · have hbi0_val : b i₀ = 0 := by simp [b, hbi0, hi₀A]
        have hex : ∃ j₀ : Fin k, (j₀ ∈ C ∧ j₀ ∉ A) ∨ (j₀ ∈ A ∧ j₀ ∉ C) := by
          by_contra h; push Not at h
          apply hCA; ext x; exact ⟨(h x).1, (h x).2⟩
        obtain ⟨j₀, ⟨hjC, hjA⟩ | ⟨hjA, hjC⟩⟩ := hex
        · refine ⟨i₀, j₀, ?_⟩
          simp [hai0, hbi0_val, b, hjC, hjA]
        · refine ⟨i₀, j₀, ?_⟩
          simp [hai0, hbi0_val, b, hjC, hjA]
    have hdet := isOpenDenseVec_det2 a b hind
    refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
    · dsimp only at hv
      rw [hUa v, hWb v] at hv
      obtain ⟨δ, hδ, h⟩ := hdet.1 v hv
      exact ⟨δ, hδ, fun v' hv' => by dsimp only; rw [hUa v', hWb v']; exact h v' hv'⟩
    · obtain ⟨v', hv', h⟩ := hdet.2 v ε hε
      exact ⟨v', hv', by dsimp only; rw [hUa v', hWb v']; exact h⟩
  -- G3.3
  let S33 : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p =>
      p.1.Nonempty ∧ p.2.1.Nonempty ∧ p.2.2.Nonempty ∧ Disjoint p.2.1 p.2.2
  have hG33 : IsOpenDenseVec (fun v : Fin k → Plane =>
      ∀ p ∈ S33, det2 (∑ i ∈ p.1, v i)
        ((p.2.2.card : ℝ) • (∑ i ∈ p.2.1, v i) - (p.2.1.card : ℝ) • (∑ i ∈ p.2.2, v i)) ≠ 0) := by
    apply isOpenDenseVec_finset_forall
    intro ⟨D₀, D₁, D₂⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hD0, hD1, hD2, hdisj⟩
    let a : Fin k → ℝ := fun i => if i ∈ D₀ then 1 else 0
    let b : Fin k → ℝ := fun i =>
      (if i ∈ D₁ then (D₂.card : ℝ) else 0) - (if i ∈ D₂ then (D₁.card : ℝ) else 0)
    have hUa : ∀ v : Fin k → Plane, ∑ i ∈ D₀, v i = ∑ i : Fin k, a i • v i := fun v => by
      simp only [a, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    have hWb : ∀ v : Fin k → Plane,
        (D₂.card : ℝ) • (∑ i ∈ D₁, v i) - (D₁.card : ℝ) • (∑ i ∈ D₂, v i) =
          ∑ i : Fin k, b i • v i := fun v => by
      simp only [b, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
    have hind : ∃ i₀ j₀ : Fin k, a i₀ * b j₀ - a j₀ * b i₀ ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hD0
      obtain ⟨j₁, hj₁⟩ := hD1
      obtain ⟨j₂, hj₂⟩ := hD2
      have hj₁_n2 : j₁ ∉ D₂ := Finset.disjoint_left.mp hdisj hj₁
      have hj₂_n1 : j₂ ∉ D₁ := Finset.disjoint_right.mp hdisj hj₂
      have hb1 : 0 < b j₁ := by
        have hpos : (0 : ℝ) < D₂.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨j₂, hj₂⟩)
        simp only [b, hj₁, hj₁_n2, ↓reduceIte, sub_zero]; exact hpos
      have hb2 : b j₂ < 0 := by
        have hpos : (0 : ℝ) < D₁.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨j₁, hj₁⟩)
        simp only [b, hj₂, hj₂_n1, ↓reduceIte, zero_sub, neg_lt_zero]; exact hpos
      have ha0 : a i₀ = 1 := by simp [a, hi₀]
      have ha1_nn : 0 ≤ a j₁ := by dsimp only [a]; split_ifs <;> norm_num
      have ha2_nn : 0 ≤ a j₂ := by dsimp only [a]; split_ifs <;> norm_num
      by_cases hbi0 : 0 ≤ b i₀
      · refine ⟨i₀, j₂, ?_⟩; rw [ha0]; nlinarith
      · refine ⟨i₀, j₁, ?_⟩; rw [ha0]; nlinarith
    have hdet := isOpenDenseVec_det2 a b hind
    refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
    · dsimp only at hv
      rw [hUa v, hWb v] at hv
      obtain ⟨δ, hδ, h⟩ := hdet.1 v hv
      exact ⟨δ, hδ, fun v' hv' => by dsimp only; rw [hUa v', hWb v']; exact h v' hv'⟩
    · obtain ⟨v', hv', h⟩ := hdet.2 v ε hε
      exact ⟨v', hv', by dsimp only; rw [hUa v', hWb v']; exact h⟩
  -- G3.4
  let S34 : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p => p.1.Nonempty ∧ p.2.1.Nonempty ∧ p.2.1 ⊂ p.2.2
  have hG34 : IsOpenDenseVec (fun v : Fin k → Plane =>
      ∀ p ∈ S34, det2 (∑ i ∈ p.1, v i)
        ((p.2.2.card : ℝ) • (∑ i ∈ p.2.1, v i) - (p.2.1.card : ℝ) • (∑ i ∈ p.2.2, v i)) ≠ 0) := by
    apply isOpenDenseVec_finset_forall
    intro ⟨D₀, E, D⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hD0, hE, hED⟩
    let a : Fin k → ℝ := fun i => if i ∈ D₀ then 1 else 0
    let b : Fin k → ℝ := fun i =>
      (if i ∈ E then (D.card : ℝ) else 0) - (if i ∈ D then (E.card : ℝ) else 0)
    have hUa : ∀ v : Fin k → Plane, ∑ i ∈ D₀, v i = ∑ i : Fin k, a i • v i := fun v => by
      simp only [a, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    have hWb : ∀ v : Fin k → Plane,
        (D.card : ℝ) • (∑ i ∈ E, v i) - (E.card : ℝ) • (∑ i ∈ D, v i) =
          ∑ i : Fin k, b i • v i := fun v => by
      simp only [b, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
    have hind : ∃ i₀ j₀ : Fin k, a i₀ * b j₀ - a j₀ * b i₀ ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hD0
      obtain ⟨j₁, hj₁⟩ := hE
      obtain ⟨j₂, hj₂D, hj₂E⟩ := Finset.exists_of_ssubset hED
      have hb1 : 0 < b j₁ := by
        have hlt : (E.card : ℝ) < D.card := Nat.cast_lt.mpr (Finset.card_lt_card hED)
        simp only [b, hj₁, hED.1 hj₁, ↓reduceIte, sub_pos]; exact hlt
      have hb2 : b j₂ < 0 := by
        have hpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨j₁, hj₁⟩)
        simp only [b, hj₂D, hj₂E, ↓reduceIte, zero_sub, neg_lt_zero]; exact hpos
      have ha0 : a i₀ = 1 := by simp [a, hi₀]
      have ha1_nn : 0 ≤ a j₁ := by dsimp only [a]; split_ifs <;> norm_num
      have ha2_nn : 0 ≤ a j₂ := by dsimp only [a]; split_ifs <;> norm_num
      by_cases hbi0 : 0 ≤ b i₀
      · refine ⟨i₀, j₂, ?_⟩; rw [ha0]; nlinarith
      · refine ⟨i₀, j₁, ?_⟩; rw [ha0]; nlinarith
    have hdet := isOpenDenseVec_det2 a b hind
    refine ⟨fun v hv => ?_, fun v ε hε => ?_⟩
    · dsimp only at hv
      rw [hUa v, hWb v] at hv
      obtain ⟨δ, hδ, h⟩ := hdet.1 v hv
      exact ⟨δ, hδ, fun v' hv' => by dsimp only; rw [hUa v', hWb v']; exact h v' hv'⟩
    · obtain ⟨v', hv', h⟩ := hdet.2 v ε hε
      exact ⟨v', hv', by dsimp only; rw [hUa v', hWb v']; exact h⟩
  have hall := isOpenDenseVec_inter hG1 (isOpenDenseVec_inter hG2
    (isOpenDenseVec_inter hG31 (isOpenDenseVec_inter hG33 hG34)))
  obtain ⟨v', hv', h1, h2, h31, h33, h34⟩ := hall.2 v ε hε
  refine ⟨v', hv',
    fun A hA => h1 A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩),
    fun A B hA hB hAB => h2 (A, B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB, hAB⟩),
    fun A B C hAB hCA hCB =>
      h31 (A, B, C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hCA, hCB⟩),
    fun D₀ D₁ D₂ hD0 hD1 hD2 hdisj =>
      h33 (D₀, D₁, D₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0, hD1, hD2, hdisj⟩),
    fun D₀ E D hD0 hE hED =>
      h34 (D₀, E, D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0, hE, hED⟩)⟩

/-! ### Greedy upper concave hull and block-cycle permutation -/

/-- Slope of the chord `(i, s i) → (j, s j)`. -/
private noncomputable def chordSlope (s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (s j - s i) / ((j - i : ℕ) : ℝ)

/-- Maximizers of `chordSlope s i` over `(i, k]`. -/
private noncomputable def nextHullSet (s : ℕ → ℝ) (k i : ℕ) (hi : i < k) : Finset ℕ :=
  letI := Classical.propDecidable
  let J : Finset ℕ := Finset.Ioc i k
  have hJ : J.Nonempty := ⟨k, Finset.mem_Ioc.mpr ⟨hi, le_rfl⟩⟩
  let M : ℝ := J.sup' hJ (chordSlope s i)
  J.filter fun j => chordSlope s i j = M

private lemma nextHullSet_nonempty (s : ℕ → ℝ) {k i : ℕ} (hi : i < k) :
    (nextHullSet s k i hi).Nonempty := by
  classical
  unfold nextHullSet
  obtain ⟨j, hj, hMj⟩ :=
    Finset.exists_mem_eq_sup' ⟨k, Finset.mem_Ioc.mpr ⟨hi, le_rfl⟩⟩ (chordSlope s i)
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hMj.symm⟩⟩

/-- Given `i < k`, the largest index `j ∈ (i, k]` maximizing `chordSlope s i j`. -/
private noncomputable def nextHullIdx (s : ℕ → ℝ) (k i : ℕ) (hi : i < k) : ℕ :=
  (nextHullSet s k i hi).max' (nextHullSet_nonempty s hi)

private lemma nextHullIdx_mem (s : ℕ → ℝ) {k i : ℕ} (hi : i < k) :
    nextHullIdx s k i hi ∈ nextHullSet s k i hi :=
  Finset.max'_mem (nextHullSet s k i hi) (nextHullSet_nonempty s hi)

private lemma lt_nextHullIdx (s : ℕ → ℝ) {k i : ℕ} (hi : i < k) :
    i < nextHullIdx s k i hi := by
  have hmem := nextHullIdx_mem s hi
  unfold nextHullSet at hmem
  exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1

private lemma nextHullIdx_le (s : ℕ → ℝ) {k i : ℕ} (hi : i < k) :
    nextHullIdx s k i hi ≤ k := by
  have hmem := nextHullIdx_mem s hi
  unfold nextHullSet at hmem
  exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2

private lemma chordSlope_le_nextHullIdx (s : ℕ → ℝ) {k i m : ℕ} (hi : i < k)
    (him : i < m) (hmk : m ≤ k) :
    chordSlope s i m ≤ chordSlope s i (nextHullIdx s k i hi) := by
  have hmem := nextHullIdx_mem s hi
  unfold nextHullSet at hmem
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.le_sup' (chordSlope s i) (Finset.mem_Ioc.mpr ⟨him, hmk⟩)

private lemma chordSlope_lt_nextHullIdx_of_gt (s : ℕ → ℝ) {k i m : ℕ} (hi : i < k)
    (hgt : nextHullIdx s k i hi < m) (hmk : m ≤ k) :
    chordSlope s i m < chordSlope s i (nextHullIdx s k i hi) := by
  have hle := chordSlope_le_nextHullIdx s hi (lt_trans (lt_nextHullIdx s hi) hgt) hmk
  refine lt_of_le_of_ne hle fun heq => ?_
  have hmem := nextHullIdx_mem s hi
  unfold nextHullSet at hmem
  have hm_in : m ∈ nextHullSet s k i hi := by
    unfold nextHullSet
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_trans (lt_nextHullIdx s hi) hgt, hmk⟩,
        heq.trans (Finset.mem_filter.mp hmem).2⟩
  exact not_le_of_gt hgt (Finset.le_max' (nextHullSet s k i hi) m hm_in)

private lemma nextHullIdx_slope_strict_dec (s : ℕ → ℝ) {k i : ℕ} (hi : i < k)
    (hj : nextHullIdx s k i hi < k) :
    chordSlope s (nextHullIdx s k i hi) (nextHullIdx s k (nextHullIdx s k i hi) hj) <
      chordSlope s i (nextHullIdx s k i hi) := by
  let j := nextHullIdx s k i hi
  let l := nextHullIdx s k j hj
  have hij : i < j := lt_nextHullIdx s hi
  have hjl : j < l := lt_nextHullIdx s hj
  have hlk : l ≤ k := nextHullIdx_le s hj
  have hlt : chordSlope s i l < chordSlope s i j := chordSlope_lt_nextHullIdx_of_gt s hi hjl hlk
  have d1 : (0 : ℝ) < ((j - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have d2 : (0 : ℝ) < ((l - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have d3 : ((l - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + ((l - j : ℕ) : ℝ) := by
    exact_mod_cast (show l - i = (j - i) + (l - j) by omega)
  by_contra hle
  push Not at hle
  have hle' : chordSlope s i j ≤ chordSlope s j l := hle
  unfold chordSlope at hlt hle'
  rw [div_lt_div_iff₀ (by linarith) d1] at hlt
  rw [div_le_div_iff₀ d1 d2] at hle'
  have hsum : (s l - s i) * ((j - i : ℕ) : ℝ) =
      (s j - s i) * ((j - i : ℕ) : ℝ) + (s l - s j) * ((j - i : ℕ) : ℝ) := by ring
  have hrhs : (s j - s i) * ((l - i : ℕ) : ℝ) =
      (s j - s i) * ((j - i : ℕ) : ℝ) + (s j - s i) * ((l - j : ℕ) : ℝ) := by rw [d3]; ring
  linarith

/-- Recursive list of upper-concave-hull vertex indices starting at `i ≤ k` and ending at `k`. -/
private noncomputable def hullListFrom (s : ℕ → ℝ) (k i : ℕ) (_hi : i ≤ k) : List ℕ :=
  if h : i < k then
    i :: hullListFrom s k (nextHullIdx s k i h) (nextHullIdx_le s h)
  else
    [i]
termination_by k - i
decreasing_by
  have := lt_nextHullIdx s h
  omega

/-- The list of upper-concave-hull vertex indices `0 = i_0 < i_1 < ... < i_q = k`. -/
private noncomputable def hullList (s : ℕ → ℝ) (k : ℕ) : List ℕ :=
  hullListFrom s k 0 (Nat.zero_le k)

/-- Structural properties of a strictly increasing cut list from `0` to `k`. -/
private structure CutSpec (k : ℕ) (L : List ℕ) : Prop where
  pos_len : 0 < L.length
  head_eq : L[0]'pos_len = 0
  last_eq : L[L.length - 1]'(by omega) = k
  strict_inc : ∀ r : ℕ, (hr : r + 1 < L.length) → L[r]'(by omega) < L[r + 1]'hr

private lemma hullListFrom_spec (s : ℕ → ℝ) (k i : ℕ) (hi : i ≤ k) :
    ∃ hlen : 0 < (hullListFrom s k i hi).length,
      (hullListFrom s k i hi)[0]'hlen = i ∧
      (hullListFrom s k i hi)[(hullListFrom s k i hi).length - 1]'(by omega) = k ∧
      (∀ r : ℕ, (hr : r + 1 < (hullListFrom s k i hi).length) →
        ∃ hlt : (hullListFrom s k i hi)[r]'(by omega) < k,
          (hullListFrom s k i hi)[r + 1]'hr =
            nextHullIdx s k ((hullListFrom s k i hi)[r]'(by omega)) hlt) := by
  unfold hullListFrom
  split_ifs with h
  · have hsub := hullListFrom_spec s k (nextHullIdx s k i h) (nextHullIdx_le s h)
    obtain ⟨hlen, hhead, hlast, hstep⟩ := hsub
    set tail := hullListFrom s k (nextHullIdx s k i h) (nextHullIdx_le s h)
    refine ⟨by simp, rfl, ?_, ?_⟩
    · have heq : (i :: tail)[(i :: tail).length - 1]'(by simp) =
          tail[tail.length - 1]'(by omega) := by
        have hidx : (i :: tail).length - 1 = (tail.length - 1) + 1 := by simp; omega
        simp only [hidx, List.getElem_cons_succ]
      rw [heq, hlast]
    · intro r hr
      cases r with
      | zero =>
        refine ⟨h, ?_⟩
        simpa using hhead
      | succ r =>
        simpa using hstep r (by simpa using hr)
  · have hik : i = k := by omega
    refine ⟨by simp, rfl, by simpa using hik, fun r hr => by simp at hr⟩
termination_by k - i
decreasing_by
  have := lt_nextHullIdx s h
  omega

private lemma hullList_cutSpec (s : ℕ → ℝ) (k : ℕ) : CutSpec k (hullList s k) := by
  unfold hullList
  obtain ⟨hlen, hhead, hlast, hstep⟩ := hullListFrom_spec s k 0 (Nat.zero_le k)
  refine ⟨hlen, hhead, hlast, fun r hr => ?_⟩
  obtain ⟨hlt, heq⟩ := hstep r hr
  rw [heq]
  exact lt_nextHullIdx s hlt

private lemma hullList_step_eq (s : ℕ → ℝ) (k : ℕ) (r : ℕ) (hr : r + 1 < (hullList s k).length) :
    ∃ hlt : (hullList s k)[r]'(by omega) < k,
      (hullList s k)[r + 1]'hr = nextHullIdx s k ((hullList s k)[r]'(by omega)) hlt := by
  unfold hullList at hr ⊢
  obtain ⟨_, _, _, hstep⟩ := hullListFrom_spec s k 0 (Nat.zero_le k)
  exact hstep r hr

private lemma hullList_slope_strict_dec (s : ℕ → ℝ) (k : ℕ) (r : ℕ)
    (hr : r + 2 < (hullList s k).length) :
    chordSlope s ((hullList s k)[r + 1]'(by omega)) ((hullList s k)[r + 2]'hr) <
      chordSlope s ((hullList s k)[r]'(by omega)) ((hullList s k)[r + 1]'(by omega)) := by
  obtain ⟨hlt1, heq1⟩ := hullList_step_eq s k r (by omega)
  obtain ⟨hlt2, heq2⟩ := hullList_step_eq s k (r + 1) hr
  have hj : nextHullIdx s k ((hullList s k)[r]'(by omega)) hlt1 < k := by
    rw [← heq1]; exact hlt2
  have hdec := nextHullIdx_slope_strict_dec s hlt1 hj
  simpa only [← heq1, ← heq2] using hdec

private lemma hullList_le_chord (s : ℕ → ℝ) (k : ℕ) (r : ℕ) (hr : r + 1 < (hullList s k).length)
    {m : ℕ} (hm1 : (hullList s k)[r]'(by omega) < m) (hm2 : m ≤ k) :
    chordSlope s ((hullList s k)[r]'(by omega)) m ≤
      chordSlope s ((hullList s k)[r]'(by omega)) ((hullList s k)[r + 1]'hr) := by
  obtain ⟨hlt, heq⟩ := hullList_step_eq s k r hr
  rw [heq]
  exact chordSlope_le_nextHullIdx s hlt hm1 hm2

private lemma cutSpec_mono {k : ℕ} {L : List ℕ} (hL : CutSpec k L) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < L.length) : L[r₁]'(by omega) ≤ L[r₂]'hr₂ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact le_rfl
  | succ r₂ ih =>
    by_cases h : r₁ ≤ r₂
    · exact le_trans (ih h (by omega)) (hL.strict_inc r₂ hr₂).le
    · have : r₁ = r₂ + 1 := by omega
      subst this; exact le_rfl

private lemma cutSpec_le_k {k : ℕ} {L : List ℕ} (hL : CutSpec k L) {r : ℕ} (hr : r < L.length) :
    L[r]'hr ≤ k := by
  have h := cutSpec_mono hL (show r ≤ L.length - 1 by omega) (by omega)
  rwa [hL.last_eq] at h

/-- Peak height of the upper concave hull equals `∑ max(0, face increment)`. -/
private lemma hullList_peak_eq_sum_pos (s : ℕ → ℝ) (hs0 : s 0 = 0) (k : ℕ) :
    Finset.univ.sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩ (fun j : Fin (k + 1) => s j.val) =
      ∑ r : Fin ((hullList s k).length - 1),
        max 0 (s ((hullList s k)[r.val + 1]'(by omega)) -
          s ((hullList s k)[r.val]'(by omega))) := by
  set L := hullList s k
  set q := L.length - 1
  have hL : CutSpec k L := hullList_cutSpec s k
  have hLlen : 0 < L.length := hL.pos_len
  have htel_all : ∀ r : ℕ, (hr : r < L.length) →
      s (L[r]'hr) = ∑ t : Fin q with t.val < r,
        (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) := by
    intro r hr
    induction r with
    | zero => simp [hL.head_eq, hs0]
    | succ r ih =>
      have hrq : r < q := by omega
      have hfilt : (Finset.univ.filter fun t : Fin q => t.val < r + 1) =
          insert ⟨r, hrq⟩ (Finset.univ.filter fun t : Fin q => t.val < r) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
      rw [hfilt, Finset.sum_insert (by simp), ← ih (by omega)]; ring
  have hvert_le : ∀ r : ℕ, (hr : r < L.length) →
      s (L[r]'hr) ≤ ∑ t : Fin q,
        max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) := by
    intro r hr
    rw [htel_all r hr]
    calc ∑ t : Fin q with t.val < r, (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega)))
        ≤ ∑ t : Fin q with t.val < r,
            max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) :=
          Finset.sum_le_sum fun t _ => le_max_right 0 _
      _ ≤ ∑ t : Fin q, max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) :=
          Finset.sum_le_univ_sum_of_nonneg fun t => le_max_left 0 _
  have hslope_dec : ∀ (r₁ r₂ : ℕ) (hlt : r₁ < r₂) (hr₂ : r₂ + 1 < L.length),
      chordSlope s (L[r₂]'(by omega)) (L[r₂ + 1]'hr₂) <
        chordSlope s (L[r₁]'(by omega)) (L[r₁ + 1]'(by omega)) := by
    intro r₁ r₂ hlt hr₂
    induction r₂ with
    | zero => omega
    | succ r₂ ih =>
      by_cases h : r₁ < r₂
      · exact lt_trans (hullList_slope_strict_dec s k r₂ hr₂) (ih h (by omega))
      · have : r₁ = r₂ := by omega
        subst this
        exact hullList_slope_strict_dec s k r₁ hr₂
  have hpos_iff : ∀ t : Fin q,
      0 < s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega)) ↔
      0 < chordSlope s (L[t.val]'(by omega)) (L[t.val + 1]'(by omega)) := fun t => by
    unfold chordSlope
    have hd : (0 : ℝ) < ((L[t.val + 1]'(by omega) - L[t.val]'(by omega) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hL.strict_inc t.val (by omega)))
    rw [div_pos_iff_of_pos_right hd]
  classical
  let nonposSet : Finset (Fin q) :=
    Finset.univ.filter fun t : Fin q =>
      s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega)) ≤ 0
  let rstar : ℕ :=
    if h : nonposSet.Nonempty then (nonposSet.min' h).val else q
  have hrstar_le : rstar ≤ q := by
    dsimp only [rstar]
    split_ifs with h
    · exact (nonposSet.min' h).isLt.le
    · exact le_rfl
  have hrstar_lt_len : rstar < L.length := by omega
  have hrstar_pos : ∀ t : Fin q, t.val < rstar →
      0 < s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega)) := by
    intro t ht
    by_contra hle; push Not at hle
    have ht_mem : t ∈ nonposSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hne : nonposSet.Nonempty := ⟨t, ht_mem⟩
    have hr_eq : rstar = (nonposSet.min' hne).val := by
      simp only [rstar, hne, ↓reduceDIte]
    rw [hr_eq] at ht
    exact not_le_of_gt ht (Finset.min'_le nonposSet t ht_mem)
  have hrstar_nonpos : ∀ t : Fin q, rstar ≤ t.val →
      s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega)) ≤ 0 := by
    intro t ht
    dsimp only [rstar] at ht
    split_ifs at ht with hne
    · let t₀ : Fin q := nonposSet.min' hne
      have ht₀_le : s (L[t₀.val + 1]'(by omega)) - s (L[t₀.val]'(by omega)) ≤ 0 :=
        (Finset.mem_filter.mp (Finset.min'_mem nonposSet hne)).2
      rcases eq_or_lt_of_le ht with heq | hlt
      · have : t = t₀ := Fin.ext heq.symm; subst this; exact ht₀_le
      · have hdec := hslope_dec t₀.val t.val hlt (by omega)
        have hle0 : chordSlope s (L[t₀.val]'(by omega)) (L[t₀.val + 1]'(by omega)) ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact not_lt_of_ge ht₀_le ((hpos_iff t₀).mpr hpos)
        by_contra hpos; push Not at hpos
        have := (hpos_iff t).mp hpos
        linarith
    · omega
  have hrstar_eq : s (L[rstar]'hrstar_lt_len) =
      ∑ t : Fin q, max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) := by
    rw [htel_all rstar hrstar_lt_len]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin q => t.val < rstar)
      (fun t : Fin q => max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))))).symm
    rw [hsplit]
    have hpart1 : ∑ t : Fin q with t.val < rstar,
        max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) =
        ∑ t : Fin q with t.val < rstar,
          (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) :=
      Finset.sum_congr rfl fun t ht =>
        max_eq_right (hrstar_pos t (Finset.mem_filter.mp ht).2).le
    have hpart2 : ∑ t : Fin q with ¬ t.val < rstar,
        max 0 (s (L[t.val + 1]'(by omega)) - s (L[t.val]'(by omega))) = 0 :=
      Finset.sum_eq_zero fun t ht =>
        max_eq_left (hrstar_nonpos t (not_lt.mp (Finset.mem_filter.mp ht).2))
    rw [hpart1, hpart2, add_zero]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    by_cases hj0 : j.val = 0
    · rw [hj0, hs0]
      exact Finset.sum_nonneg fun _ _ => le_max_left 0 _
    · have hj_le_k : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hex : ∃ r : Fin q, L[r.val]'(by omega) < j.val ∧ j.val ≤ L[r.val + 1]'(by omega) := by
        have hlt_last : j.val ≤ L[q]'(by omega) := by rw [hL.last_eq]; exact hj_le_k
        have hgen : ∀ n : ℕ, (hn : n ≤ q) → j.val ≤ L[n]'(by omega) →
            ∃ r : Fin q, L[r.val]'(by omega) < j.val ∧ j.val ≤ L[r.val + 1]'(by omega) := by
          intro n
          induction n with
          | zero => intro _ hle; rw [hL.head_eq] at hle; omega
          | succ n ih =>
            intro hn hle
            by_cases hprev : j.val ≤ L[n]'(by omega)
            · exact ih (by omega) hprev
            · exact ⟨⟨n, by omega⟩, by dsimp only; omega, hle⟩
        exact hgen q le_rfl hlt_last
      obtain ⟨r, hr1, hr2⟩ := hex
      have hr1_lt : r.val + 1 < (hullList s k).length := by
        change r.val + 1 < L.length; have := r.isLt; omega
      have hchord := hullList_le_chord s k r.val hr1_lt hr1 hj_le_k
      unfold chordSlope at hchord
      have d1 : (0 : ℝ) < ((j.val - L[r.val]'(by omega) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have d2 : (0 : ℝ) < ((L[r.val + 1]'(by omega) - L[r.val]'(by omega) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hle_d : ((j.val - L[r.val]'(by omega) : ℕ) : ℝ) ≤
          ((L[r.val + 1]'(by omega) - L[r.val]'(by omega) : ℕ) : ℝ) := by
        exact_mod_cast (show j.val - L[r.val]'(by omega) ≤
          L[r.val + 1]'(by omega) - L[r.val]'(by omega) by omega)
      rw [div_le_div_iff₀ d1 d2] at hchord
      have hmax : s j.val ≤ max (s (L[r.val]'(by omega))) (s (L[r.val + 1]'(by omega))) := by
        by_cases hinc : s (L[r.val]'(by omega)) ≤ s (L[r.val + 1]'(by omega))
        · rw [max_eq_right hinc]; nlinarith
        · push Not at hinc; rw [max_eq_left hinc.le]; nlinarith
      exact le_trans hmax (max_le (hvert_le r.val (by omega)) (hvert_le (r.val + 1) (by omega)))
  · rw [← hrstar_eq]
    have hlt : L[rstar]'hrstar_lt_len < k + 1 := Nat.lt_succ_of_le (cutSpec_le_k hL hrstar_lt_len)
    exact Finset.le_sup' (f := fun j : Fin (k + 1) => s j.val)
      (Finset.mem_univ (⟨L[rstar]'hrstar_lt_len, hlt⟩ : Fin (k + 1)))

/-- Unique block index `r < L.length - 1` containing `p : Fin k` (i.e., `L[r] ≤ p < L[r + 1]`). -/
private def blockIdxOf {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k) :
    {r : Fin (L.length - 1) //
      L[r.val]'(by have := hL.pos_len; omega) ≤ p.val ∧
      p.val < L[r.val + 1]'(by have := hL.pos_len; omega)} := by
  have hlen := hL.pos_len
  have hgen : ∀ n : ℕ, (hn : n ≤ L.length - 1) → p.val < L[n]'(by omega) →
      {r : Fin (L.length - 1) //
        L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega)} := by
    intro n
    induction n with
    | zero => intro _ hlt; exfalso; rw [hL.head_eq] at hlt; omega
    | succ n ih =>
      intro hn hlt
      by_cases hprev : p.val < L[n]'(by omega)
      · exact ih (by omega) hprev
      · exact ⟨⟨n, by omega⟩, by dsimp only; omega, hlt⟩
  exact hgen (L.length - 1) le_rfl (by rw [hL.last_eq]; exact p.isLt)

private lemma blockIdxOf_eq {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k)
    (r : Fin (L.length - 1))
    (h1 : L[r.val]'(by have := hL.pos_len; omega) ≤ p.val)
    (h2 : p.val < L[r.val + 1]'(by have := hL.pos_len; omega)) :
    (blockIdxOf hL p).val = r := by
  have hlen := hL.pos_len
  have hb := (blockIdxOf hL p).property
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := cutSpec_mono hL (show (blockIdxOf hL p).val.val + 1 ≤ r.val by omega) (by omega)
    omega
  · have := cutSpec_mono hL (show r.val + 1 ≤ (blockIdxOf hL p).val.val by omega) (by omega)
    omega

/-- Forward map of `cutCyclePerm`. -/
private def cutCycleFwd {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k) : Fin k :=
  have hlen := hL.pos_len
  let r := (blockIdxOf hL p).val
  if h : p.val + 1 < L[r.val + 1]'(by omega) then
    ⟨p.val + 1, lt_of_lt_of_le h (cutSpec_le_k hL (by omega))⟩
  else
    ⟨L[r.val]'(by omega), lt_of_le_of_lt (blockIdxOf hL p).property.1 p.isLt⟩

/-- Inverse map of `cutCyclePerm`. -/
private def cutCycleBwd {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k) : Fin k :=
  have hlen := hL.pos_len
  let r := (blockIdxOf hL p).val
  if h : L[r.val]'(by omega) < p.val then
    ⟨p.val - 1, by omega⟩
  else
    ⟨L[r.val + 1]'(by omega) - 1, by
      have := cutSpec_le_k hL (show r.val + 1 < L.length by omega)
      have := hL.strict_inc r.val (by omega)
      omega⟩

private lemma cutCycleFwd_val {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k)
    (r : Fin (L.length - 1)) (hr : (blockIdxOf hL p).val = r) :
    (cutCycleFwd hL p).val =
      if p.val + 1 < L[r.val + 1]'(by have := hL.pos_len; omega) then
        p.val + 1
      else L[r.val]'(by have := hL.pos_len; omega) := by
  have hlen := hL.pos_len
  unfold cutCycleFwd
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; simp only [hr] at h1; exact h2 h1
  · exfalso; simp only [hr] at h1; exact h1 h3
  · simp [hr]

private lemma cutCycleBwd_val {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k)
    (r : Fin (L.length - 1)) (hr : (blockIdxOf hL p).val = r) :
    (cutCycleBwd hL p).val =
      if L[r.val]'(by have := hL.pos_len; omega) < p.val then
        p.val - 1
      else L[r.val + 1]'(by have := hL.pos_len; omega) - 1 := by
  have hlen := hL.pos_len
  unfold cutCycleBwd
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; simp only [hr] at h1; exact h2 h1
  · exfalso; simp only [hr] at h1; exact h1 h3
  · simp [hr]

private lemma blockIdxOf_cutCycleFwd {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k) :
    (blockIdxOf hL (cutCycleFwd hL p)).val = (blockIdxOf hL p).val := by
  have hlen := hL.pos_len
  have hp := (blockIdxOf hL p).property
  set r := (blockIdxOf hL p).val
  have hv := cutCycleFwd_val hL p r rfl
  apply blockIdxOf_eq hL _ r
  · rw [hv]; split_ifs with h1
    · omega
    · exact le_rfl
  · rw [hv]; split_ifs with h1
    · exact h1
    · exact hL.strict_inc r.val (by omega)

private lemma blockIdxOf_cutCycleBwd {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (p : Fin k) :
    (blockIdxOf hL (cutCycleBwd hL p)).val = (blockIdxOf hL p).val := by
  have hlen := hL.pos_len
  have hp := (blockIdxOf hL p).property
  set r := (blockIdxOf hL p).val
  have hv := cutCycleBwd_val hL p r rfl
  have hinc := hL.strict_inc r.val (by omega)
  apply blockIdxOf_eq hL _ r
  · rw [hv]; split_ifs with h1 <;> omega
  · rw [hv]; split_ifs with h1 <;> omega

/-- The permutation on `Fin k` that cyclically shifts each block `[L[r], L[r+1])` by `+1`. -/
private def cutCyclePerm {k : ℕ} {L : List ℕ} (hL : CutSpec k L) : Equiv.Perm (Fin k) where
  toFun := cutCycleFwd hL
  invFun := cutCycleBwd hL
  left_inv p := by
    have hlen := hL.pos_len
    have hp := (blockIdxOf hL p).property
    set r := (blockIdxOf hL p).val
    have hv1 := cutCycleFwd_val hL p r rfl
    have hv2 := cutCycleBwd_val hL (cutCycleFwd hL p) r (blockIdxOf_cutCycleFwd hL p)
    apply Fin.ext
    rw [hv2, hv1]
    split_ifs <;> omega
  right_inv p := by
    have hlen := hL.pos_len
    have hp := (blockIdxOf hL p).property
    set r := (blockIdxOf hL p).val
    have hinc := hL.strict_inc r.val (by omega)
    have hv1 := cutCycleBwd_val hL p r rfl
    have hv2 := cutCycleFwd_val hL (cutCycleBwd hL p) r (blockIdxOf_cutCycleBwd hL p)
    apply Fin.ext
    rw [hv2, hv1]
    split_ifs <;> omega

/-- Conjugating `cutCyclePerm hL` by `π`: maps `π p ↦ π (cutCyclePerm hL p)`. -/
private def blockCyclePerm {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) :=
  π.symm.trans ((cutCyclePerm hL).trans π)

private lemma cutCyclePerm_pow_start {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (r : Fin (L.length - 1)) (t : ℕ)
    (ht : t < L[r.val + 1]'(by have := hL.pos_len; omega) -
      L[r.val]'(by have := hL.pos_len; omega)) :
    ((cutCyclePerm hL) ^ t) ⟨L[r.val]'(by have := hL.pos_len; omega),
      lt_of_lt_of_le (hL.strict_inc r.val (by have := hL.pos_len; omega))
        (cutSpec_le_k hL (by have := hL.pos_len; omega))⟩ =
    ⟨L[r.val]'(by have := hL.pos_len; omega) + t,
      lt_of_lt_of_le (by omega)
        (cutSpec_le_k hL (show r.val + 1 < L.length by have := hL.pos_len; omega))⟩ := by
  have hlen := hL.pos_len
  induction t with
  | zero => ext; simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    let p : Fin k := ⟨L[r.val]'(by omega) + t,
      lt_of_lt_of_le (by omega) (cutSpec_le_k hL (show r.val + 1 < L.length by omega))⟩
    have hrb : (blockIdxOf hL p).val = r := blockIdxOf_eq hL p r (by dsimp only [p]; omega)
      (by dsimp only [p]; omega)
    have hlt : p.val + 1 < L[r.val + 1]'(by omega) := by dsimp only [p]; omega
    change cutCycleFwd hL p = _
    unfold cutCycleFwd
    simp only [hrb, hlt, ↓reduceDIte]
    ext; dsimp only [p]; omega

private lemma blockCyclePerm_pow_start {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (π : Equiv.Perm (Fin k)) (r : Fin (L.length - 1)) (t : ℕ)
    (ht : t < L[r.val + 1]'(by have := hL.pos_len; omega) -
      L[r.val]'(by have := hL.pos_len; omega)) :
    ((blockCyclePerm hL π) ^ t) (π ⟨L[r.val]'(by have := hL.pos_len; omega),
      lt_of_lt_of_le (hL.strict_inc r.val (by have := hL.pos_len; omega))
        (cutSpec_le_k hL (by have := hL.pos_len; omega))⟩) =
    π ⟨L[r.val]'(by have := hL.pos_len; omega) + t,
      lt_of_lt_of_le (by omega)
        (cutSpec_le_k hL (show r.val + 1 < L.length by have := hL.pos_len; omega))⟩ := by
  have hconj : ∀ n : ℕ, ((blockCyclePerm hL π) ^ n) =
      π.symm.trans (((cutCyclePerm hL) ^ n).trans π) := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext x; simp [blockCyclePerm]
  rw [hconj t]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [cutCyclePerm_pow_start hL r t ht]

/-- The `r`-th cycle support `{π p | L[r] ≤ p < L[r + 1]}`. -/
private def blockFinset {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (π : Equiv.Perm (Fin k))
    (r : Fin (L.length - 1)) : Finset (Fin k) :=
  Finset.univ.filter fun x =>
    L[r.val]'(by have := hL.pos_len; omega) ≤ (π.symm x).val ∧
    (π.symm x).val < L[r.val + 1]'(by have := hL.pos_len; omega)

private lemma permCycle_blockCyclePerm {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (π : Equiv.Perm (Fin k)) (p : Fin k) :
    permCycle (blockCyclePerm hL π) (π p) = blockFinset hL π (blockIdxOf hL p).val := by
  have hlen := hL.pos_len
  have hp := (blockIdxOf hL p).property
  generalize hr_eq : (blockIdxOf hL p).val = r at hp ⊢
  have hsame_cut : ∀ q : Fin k, (cutCyclePerm hL).SameCycle p q ↔ (blockIdxOf hL q).val = r := by
    intro q
    constructor
    · rintro ⟨n, hn⟩
      have hpres : ∀ a : Fin k, (blockIdxOf hL (cutCyclePerm hL a)).val = (blockIdxOf hL a).val :=
        blockIdxOf_cutCycleFwd hL
      have hpres_inv : ∀ a : Fin k,
          (blockIdxOf hL ((cutCyclePerm hL)⁻¹ a)).val = (blockIdxOf hL a).val :=
        blockIdxOf_cutCycleBwd hL
      have hpres_zpow : ∀ (m : ℤ) (a : Fin k),
          (blockIdxOf hL (((cutCyclePerm hL) ^ m) a)).val = (blockIdxOf hL a).val := by
        intro m
        induction m with
        | zero => intro a; rw [zpow_zero]; rfl
        | succ n ih =>
          intro a
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hpres]
        | pred n ih =>
          intro a
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hpres_inv]
      rw [← hn, hpres_zpow, hr_eq]
    · intro hq
      have hqp := (blockIdxOf hL q).property
      rw [hq] at hqp
      let s₀ : Fin k := ⟨L[r.val]'(by omega),
        lt_of_lt_of_le (hL.strict_inc r.val (by omega)) (cutSpec_le_k hL (by omega))⟩
      have hp_eq : ((cutCyclePerm hL) ^ (p.val - L[r.val]'(by omega))) s₀ = p := by
        rw [cutCyclePerm_pow_start hL r (p.val - L[r.val]'(by omega)) (by omega)]
        ext; dsimp only; omega
      have hq_eq : ((cutCyclePerm hL) ^ (q.val - L[r.val]'(by omega))) s₀ = q := by
        rw [cutCyclePerm_pow_start hL r (q.val - L[r.val]'(by omega)) (by omega)]
        ext; dsimp only; omega
      have h1 : (cutCyclePerm hL).SameCycle s₀ p :=
        ⟨((p.val - L[r.val]'(by omega) : ℕ) : ℤ), by rw [zpow_natCast]; exact hp_eq⟩
      have h2 : (cutCyclePerm hL).SameCycle s₀ q :=
        ⟨((q.val - L[r.val]'(by omega) : ℕ) : ℤ), by rw [zpow_natCast]; exact hq_eq⟩
      exact h1.symm.trans h2
  ext x
  rw [mem_permCycle_iff]
  have hconj : (blockCyclePerm hL π).SameCycle (π p) x ↔
      (cutCyclePerm hL).SameCycle p (π.symm x) := by
    have hz : ∀ n : ℤ, ((blockCyclePerm hL π) ^ n) =
        π.symm.trans (((cutCyclePerm hL) ^ n).trans π) := by
      intro n
      have hmul : blockCyclePerm hL π = π * cutCyclePerm hL * π⁻¹ := by
        ext y; simp [blockCyclePerm]
      rw [hmul, conj_zpow]
      ext y; simp
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hz n] at hn
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hn
      exact ((Equiv.symm_apply_eq π).mpr hn.symm).symm
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hz n]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hn, Equiv.apply_symm_apply]
  rw [hconj, hsame_cut (π.symm x)]
  simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro heq; have := (blockIdxOf hL (π.symm x)).property; rwa [heq] at this
  · rintro ⟨h1, h2⟩; exact blockIdxOf_eq hL (π.symm x) r h1 h2

private lemma permCycles_blockCyclePerm {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (π : Equiv.Perm (Fin k)) :
    permCycles (blockCyclePerm hL π) = Finset.univ.image (blockFinset hL π) := by
  have hlen := hL.pos_len
  ext C
  simp only [permCycles, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(blockIdxOf hL (π.symm x)).val, ?_⟩
    have := permCycle_blockCyclePerm hL π (π.symm x)
    simpa using this.symm
  · rintro ⟨r, rfl⟩
    let p : Fin k := ⟨L[r.val]'(by omega),
      lt_of_lt_of_le (hL.strict_inc r.val (by omega)) (cutSpec_le_k hL (by omega))⟩
    refine ⟨π p, ?_⟩
    rw [permCycle_blockCyclePerm hL π p,
      blockIdxOf_eq hL p r le_rfl (hL.strict_inc r.val (by omega))]

private lemma blockFinset_injective {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (π : Equiv.Perm (Fin k)) : Function.Injective (blockFinset hL π) := by
  have hlen := hL.pos_len
  intro r₁ r₂ heq
  let p₁ : Fin k := ⟨L[r₁.val]'(by omega),
    lt_of_lt_of_le (hL.strict_inc r₁.val (by omega)) (cutSpec_le_k hL (by omega))⟩
  have hmem : π p₁ ∈ blockFinset hL π r₁ := by
    simp [blockFinset, p₁, hL.strict_inc r₁.val (by omega)]
  rw [heq] at hmem
  simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply] at hmem
  have h1 := blockIdxOf_eq hL p₁ r₁ le_rfl (hL.strict_inc r₁.val (by omega))
  have h2 := blockIdxOf_eq hL p₁ r₂ hmem.1 hmem.2
  exact h1.symm.trans h2

private lemma blockFinset_sum {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (v : Fin k → Plane)
    (π : Equiv.Perm (Fin k)) (r : Fin (L.length - 1)) :
    ∑ x ∈ blockFinset hL π r, v x =
      permPrefixSum v π (L[r.val + 1]'(by have := hL.pos_len; omega)) -
      permPrefixSum v π (L[r.val]'(by have := hL.pos_len; omega)) := by
  have hlen := hL.pos_len
  have hbij : ∑ x ∈ blockFinset hL π r, v x =
      ∑ p : Fin k with L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega), v (π p) := by
    refine Finset.sum_bij (fun x _ => π.symm x) ?_ ?_ ?_ ?_
    · intro x hx; simpa [blockFinset] using hx
    · intro x₁ _ x₂ _ h; exact π.symm.injective h
    · intro p hp; exact ⟨π p, by simpa [blockFinset] using hp, by simp⟩
    · intro x _; simp
  rw [hbij]
  unfold permPrefixSum
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin k => p.val < L[r.val]'(by omega))
      (Finset.univ.filter fun p : Fin k =>
        L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2.1
    omega
  have hunion :
      (Finset.univ.filter fun p : Fin k => p.val < L[r.val]'(by omega)) ∪
      (Finset.univ.filter fun p : Fin k =>
        L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega)) =
      Finset.univ.filter fun p : Fin k => p.val < L[r.val + 1]'(by omega) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hL.strict_inc r.val (by omega)
    omega
  have hadd := Finset.sum_union hdisj (f := fun p : Fin k => v (π p))
  rw [hunion] at hadd
  exact eq_sub_of_add_eq' hadd.symm

private lemma blockFinset_card {k : ℕ} {L : List ℕ} (hL : CutSpec k L) (π : Equiv.Perm (Fin k))
    (r : Fin (L.length - 1)) :
    (blockFinset hL π r).card =
      L[r.val + 1]'(by have := hL.pos_len; omega) - L[r.val]'(by have := hL.pos_len; omega) := by
  have hlen := hL.pos_len
  have h1 : (blockFinset hL π r).card =
      (Finset.univ.filter fun p : Fin k =>
        L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega)).card := by
    refine Finset.card_bij (fun x _ => π.symm x) ?_ ?_ ?_
    · intro x hx; simpa [blockFinset] using hx
    · intro x₁ _ x₂ _ h; exact π.symm.injective h
    · intro p hp; exact ⟨π p, by simpa [blockFinset] using hp, by simp⟩
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Fin k =>
        L[r.val]'(by omega) ≤ p.val ∧ p.val < L[r.val + 1]'(by omega)).card =
      (Finset.Ico (L[r.val]'(by omega)) (L[r.val + 1]'(by omega))).card := by
    refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
    · intro p hp; simpa [Finset.mem_Ico] using hp
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      exact ⟨⟨n, lt_of_lt_of_le h2 (cutSpec_le_k hL (by omega))⟩, by simp [h1, h2], rfl⟩
  rw [h2, Nat.card_Ico]

private lemma cycleSumAt_blockCyclePerm {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ : ℝ) :
    cycleSumAt v (blockCyclePerm hL π) θ =
      ∑ r : Fin (L.length - 1),
        max 0 (proj2D θ (permPrefixSum v π (L[r.val + 1]'(by have := hL.pos_len; omega)) -
          permPrefixSum v π (L[r.val]'(by have := hL.pos_len; omega)))) := by
  unfold cycleSumAt
  rw [permCycles_blockCyclePerm, Finset.sum_image (fun r₁ _ r₂ _ h =>
    blockFinset_injective hL π h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [blockFinset_sum]

/-! ### Generic bijection and recovery of `θ*`, cycle order, and cycle starts -/

private lemma det2_eq_zero_of_proj2D_zero {θ : ℝ} {p q : Plane}
    (hp : proj2D θ p = 0) (hq : proj2D θ q = 0) : det2 p q = 0 := by
  unfold proj2D at hp hq
  unfold det2
  have h1 : θ * (p.1 * q.2 - p.2 * q.1) = 0 := by
    calc θ * (p.1 * q.2 - p.2 * q.1)
        = (θ * p.1 + (1 - θ) * p.2) * q.2 - p.2 * (θ * q.1 + (1 - θ) * q.2) := by ring
      _ = 0 := by rw [hp, hq]; ring
  have h2 : (1 - θ) * (p.1 * q.2 - p.2 * q.1) = 0 := by
    calc (1 - θ) * (p.1 * q.2 - p.2 * q.1)
        = p.1 * (θ * q.1 + (1 - θ) * q.2) - (θ * p.1 + (1 - θ) * p.2) * q.1 := by ring
      _ = 0 := by rw [hp, hq]; ring
  linarith

/-- The set of labels appearing in the first `m` positions of `π`. -/
private def prefixFinset {k : ℕ} (π : Equiv.Perm (Fin k)) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun x => (π.symm x).val < m

private lemma permPrefixSum_eq_sum_prefixFinset {k : ℕ} (v : Fin k → Plane)
    (π : Equiv.Perm (Fin k)) (m : ℕ) :
    permPrefixSum v π m = ∑ x ∈ prefixFinset π m, v x := by
  unfold permPrefixSum prefixFinset
  refine Finset.sum_bij (fun p _ => π p) ?_ ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro p₁ _ p₂ _ h; exact π.injective h
  · intro x hx; exact ⟨π.symm x, by simpa using hx, by simp⟩
  · intro p _; rfl

private lemma prefixFinset_ssubset {k : ℕ} (π : Equiv.Perm (Fin k)) {m₁ m₂ : ℕ}
    (h12 : m₁ < m₂) (hm2 : m₂ ≤ k) :
    prefixFinset π m₁ ⊂ prefixFinset π m₂ := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨π ⟨m₁, by omega⟩, ?_, ?_⟩
    · simp [prefixFinset, h12]
    · simp [prefixFinset]
  · intro x hx
    simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega

private lemma prefixFinset_nonempty {k : ℕ} (π : Equiv.Perm (Fin k)) {m : ℕ}
    (hm0 : 0 < m) (hmk : m ≤ k) : (prefixFinset π m).Nonempty :=
  ⟨π ⟨0, by omega⟩, by simp [prefixFinset, hm0]⟩

private lemma prefixFinset_sdiff_nonempty {k : ℕ} (π : Equiv.Perm (Fin k)) {m₁ m₂ : ℕ}
    (h12 : m₁ < m₂) (hm2 : m₂ ≤ k) : (prefixFinset π m₂ \ prefixFinset π m₁).Nonempty :=
  Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (prefixFinset_ssubset π h12 hm2))

/-- The bijection `Ψ_v : Equiv.Perm (Fin k) → Equiv.Perm (Fin k)` induced by the upper concave
hull at the leftmost minimizing direction `θ*(π)`. -/
private noncomputable def spitzerMap {k : ℕ} (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) :=
  let θ := leftmostMinOnIcc (wordMaxAt v π)
  let s : ℕ → ℝ := fun m => proj2D θ (permPrefixSum v π m)
  blockCyclePerm (hullList_cutSpec s k) π

private lemma active_is_hull_vertex {k : ℕ} {v : Fin k → Plane} (hv : IsGenericSpitzer v)
    (π : Equiv.Perm (Fin k)) {j : Fin (k + 1)}
    (hact : proj2D (leftmostMinOnIcc (wordMaxAt v π)) (permPrefixSum v π j.val) =
      wordMaxAt v π (leftmostMinOnIcc (wordMaxAt v π))) :
    let s : ℕ → ℝ := fun m => proj2D (leftmostMinOnIcc (wordMaxAt v π)) (permPrefixSum v π m)
    ∃ r : ℕ, ∃ hr : r < (hullList s k).length, (hullList s k)[r]'hr = j.val := by
  set θ := leftmostMinOnIcc (wordMaxAt v π)
  set s : ℕ → ℝ := fun m => proj2D θ (permPrefixSum v π m)
  set L := hullList s k
  have hL : CutSpec k L := hullList_cutSpec s k
  have hLlen : 0 < L.length := hL.pos_len
  by_cases hj0 : j.val = 0
  · exact ⟨0, hLlen, by rw [hL.head_eq, hj0]⟩
  · have hj_le_k : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hex : ∃ r : Fin (L.length - 1),
        L[r.val]'(by omega) < j.val ∧ j.val ≤ L[r.val + 1]'(by omega) := by
      have hgen : ∀ n : ℕ, (hn : n ≤ L.length - 1) → j.val ≤ L[n]'(by omega) →
          ∃ r : Fin (L.length - 1),
            L[r.val]'(by omega) < j.val ∧ j.val ≤ L[r.val + 1]'(by omega) := by
        intro n
        induction n with
        | zero => intro _ hle; rw [hL.head_eq] at hle; omega
        | succ n ih =>
          intro hn hle
          by_cases hprev : j.val ≤ L[n]'(by omega)
          · exact ih (by omega) hprev
          · exact ⟨⟨n, by omega⟩, by dsimp only; omega, hle⟩
      exact hgen (L.length - 1) le_rfl (by rw [hL.last_eq]; exact hj_le_k)
    obtain ⟨r, hr1, hr2⟩ := hex
    rcases eq_or_lt_of_le hr2 with heq | hlt
    · exact ⟨r.val + 1, by change r.val + 1 < L.length; have := r.isLt; omega, heq.symm⟩
    · exfalso
      have hle_left : s (L[r.val]'(by omega)) ≤ s j.val := by
        rw [show s j.val = wordMaxAt v π θ from hact]
        exact le_wordMaxAt v π θ ⟨L[r.val]'(by omega),
          Nat.lt_succ_of_le (cutSpec_le_k hL (by omega))⟩
      have hle_right : s (L[r.val + 1]'(by omega)) ≤ s j.val := by
        rw [show s j.val = wordMaxAt v π θ from hact]
        exact le_wordMaxAt v π θ ⟨L[r.val + 1]'(by omega),
          Nat.lt_succ_of_le (cutSpec_le_k hL (by omega))⟩
      have hr1_lt : r.val + 1 < (hullList s k).length := by change r.val + 1 < L.length; omega
      have hchord := hullList_le_chord s k r.val hr1_lt hr1 hj_le_k
      unfold chordSlope at hchord
      have d1 : (0 : ℝ) < ((j.val - L[r.val]'(by omega) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have d2 : (0 : ℝ) < ((L[r.val + 1]'(by omega) - L[r.val]'(by omega) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hd_lt : ((j.val - L[r.val]'(by omega) : ℕ) : ℝ) <
          ((L[r.val + 1]'(by omega) - L[r.val]'(by omega) : ℕ) : ℝ) := by
        exact_mod_cast (show j.val - L[r.val]'(by omega) <
          L[r.val + 1]'(by omega) - L[r.val]'(by omega) by omega)
      rw [div_le_div_iff₀ d1 d2] at hchord
      have hflat : s (L[r.val]'(by omega)) = s j.val ∧
          s (L[r.val + 1]'(by omega)) = s j.val := by
        constructor <;> nlinarith
      let A := prefixFinset π (L[r.val]'(by omega))
      let C := prefixFinset π j.val
      let B := prefixFinset π (L[r.val + 1]'(by omega))
      have hAC : A ⊂ C := prefixFinset_ssubset π hr1 hj_le_k
      have hCB : C ⊂ B := prefixFinset_ssubset π hlt (cutSpec_le_k hL (by omega))
      have hAB : A ⊂ B := hAC.trans hCB
      have hBA_zero : proj2D θ ((∑ i ∈ B, v i) - (∑ i ∈ A, v i)) = 0 := by
        rw [proj2D_sub, ← permPrefixSum_eq_sum_prefixFinset, ← permPrefixSum_eq_sum_prefixFinset]
        change s (L[r.val + 1]'(by omega)) - s (L[r.val]'(by omega)) = 0
        linarith [hflat.1, hflat.2]
      have hCA_zero : proj2D θ ((∑ i ∈ C, v i) - (∑ i ∈ A, v i)) = 0 := by
        rw [proj2D_sub, ← permPrefixSum_eq_sum_prefixFinset, ← permPrefixSum_eq_sum_prefixFinset]
        change s j.val - s (L[r.val]'(by omega)) = 0
        linarith [hflat.1]
      exact hv.2.2.1 A B C hAB hAC.ne' hCB.ne (det2_eq_zero_of_proj2D_zero hBA_zero hCA_zero)

private lemma hull_vertex_le_cycleSumAt {k : ℕ} {L : List ℕ} (hL : CutSpec k L)
    (v : Fin k → Plane) (π : Equiv.Perm (Fin k)) (θ : ℝ) (r : ℕ) (hr : r < L.length) :
    proj2D θ (permPrefixSum v π (L[r]'hr)) ≤ cycleSumAt v (blockCyclePerm hL π) θ := by
  have hlen := hL.pos_len
  rw [cycleSumAt_blockCyclePerm]
  have htel : proj2D θ (permPrefixSum v π (L[r]'hr)) =
      ∑ t : Fin (L.length - 1) with t.val < r,
        proj2D θ (permPrefixSum v π (L[t.val + 1]'(by omega)) -
          permPrefixSum v π (L[t.val]'(by omega))) := by
    induction r with
    | zero => simp [hL.head_eq]
    | succ r ih =>
      have hfilt : (Finset.univ.filter fun t : Fin (L.length - 1) => t.val < r + 1) =
          insert ⟨r, by omega⟩
            (Finset.univ.filter fun t : Fin (L.length - 1) => t.val < r) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
      rw [hfilt, Finset.sum_insert (by simp), ← ih (by omega), proj2D_sub]
      ring
  rw [htel]
  calc ∑ t : Fin (L.length - 1) with t.val < r,
        proj2D θ (permPrefixSum v π (L[t.val + 1]'(by omega)) -
          permPrefixSum v π (L[t.val]'(by omega)))
      ≤ ∑ t : Fin (L.length - 1) with t.val < r,
          max 0 (proj2D θ (permPrefixSum v π (L[t.val + 1]'(by omega)) -
            permPrefixSum v π (L[t.val]'(by omega)))) :=
        Finset.sum_le_sum fun t _ => le_max_right 0 _
    _ ≤ ∑ t : Fin (L.length - 1),
          max 0 (proj2D θ (permPrefixSum v π (L[t.val + 1]'(by omega)) -
            permPrefixSum v π (L[t.val]'(by omega)))) :=
        Finset.sum_le_univ_sum_of_nonneg fun t => le_max_left 0 _

private lemma spitzerMap_val_and_theta {k : ℕ} {v : Fin k → Plane} (hv : IsGenericSpitzer v)
    (π : Equiv.Perm (Fin k)) :
    minimaxCycleSum v (spitzerMap v π) = minimaxWordMax v π ∧
    leftmostMinOnIcc (cycleSumAt v (spitzerMap v π)) = leftmostMinOnIcc (wordMaxAt v π) := by
  set θ₀ := leftmostMinOnIcc (wordMaxAt v π)
  set s : ℕ → ℝ := fun m => proj2D θ₀ (permPrefixSum v π m)
  set L := hullList s k
  have hL : CutSpec k L := hullList_cutSpec s k
  have hθ₀_mem := leftmostMinOnIcc_mem (continuous_wordMaxAt v π)
  have heq_at : cycleSumAt v (spitzerMap v π) θ₀ = wordMaxAt v π θ₀ := by
    unfold spitzerMap
    rw [cycleSumAt_blockCyclePerm]
    have hpeak := hullList_peak_eq_sum_pos s (by simp [s]) k
    have hw : wordMaxAt v π θ₀ =
        Finset.univ.sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩ (fun j : Fin (k + 1) => s j.val) :=
      rfl
    rw [hw, hpeak]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [proj2D_sub]
  -- Local dominance: near `θ₀`, `wordMaxAt v π θ ≤ cycleSumAt v (spitzerMap v π) θ`.
  have hloc_dom : ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ →
      wordMaxAt v π θ ≤ cycleSumAt v (spitzerMap v π) θ := by
    classical
    let Inact : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun j => proj2D θ₀ (permPrefixSum v π j.val) < wordMaxAt v π θ₀
    have hnear_j : ∀ j : Fin (k + 1), j ∈ Inact →
        ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ →
          proj2D θ (permPrefixSum v π j.val) ≤ wordMaxAt v π θ₀ +
            (proj2D θ₀ (permPrefixSum v π j.val) - wordMaxAt v π θ₀) / 2 := by
      intro j hj
      have hlt : proj2D θ₀ (permPrefixSum v π j.val) < wordMaxAt v π θ₀ :=
        (Finset.mem_filter.mp hj).2
      let p := permPrefixSum v π j.val
      let gap : ℝ := (wordMaxAt v π θ₀ - proj2D θ₀ p) / 2
      have hgap : 0 < gap := by dsimp only [gap]; linarith
      let M : ℝ := |p.1 - p.2| + 1
      have hM : 0 < M := by positivity
      refine ⟨gap / M, div_pos hgap hM, fun θ hθ => ?_⟩
      have hdiff : proj2D θ p - proj2D θ₀ p = (θ - θ₀) * (p.1 - p.2) := by
        simp only [proj2D]; ring
      have habs : |proj2D θ p - proj2D θ₀ p| ≤ gap := by
        rw [hdiff, abs_mul]
        have h1 : |θ - θ₀| * |p.1 - p.2| ≤ (gap / M) * |p.1 - p.2| :=
          mul_le_mul_of_nonneg_right hθ.le (abs_nonneg _)
        have h2 : (gap / M) * |p.1 - p.2| ≤ gap := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM]
          dsimp only [M]; nlinarith [abs_nonneg (p.1 - p.2)]
        linarith
      have := (abs_le.mp habs).2
      dsimp only [gap] at this; linarith
    -- Also bound `cycleSumAt` below near `θ₀` via an active vertex `j₀`.
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩
      (fun j : Fin (k + 1) => proj2D θ₀ (permPrefixSum v π j.val))
    have hj₀_act : proj2D θ₀ (permPrefixSum v π j₀.val) = wordMaxAt v π θ₀ := hj₀.symm
    obtain ⟨r₀, hr₀, hLr₀⟩ := active_is_hull_vertex hv π hj₀_act
    have hact_le : ∀ j : Fin (k + 1), j ∉ Inact → ∀ θ : ℝ,
        proj2D θ (permPrefixSum v π j.val) ≤ cycleSumAt v (spitzerMap v π) θ := by
      intro j hj θ
      have hge : wordMaxAt v π θ₀ ≤ proj2D θ₀ (permPrefixSum v π j.val) := by
        by_contra hlt; push Not at hlt
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have heq : proj2D θ₀ (permPrefixSum v π j.val) = wordMaxAt v π θ₀ :=
        le_antisymm (le_wordMaxAt v π θ₀ j) hge
      obtain ⟨r, hr, hLr⟩ := active_is_hull_vertex hv π heq
      rw [← hLr]
      exact hull_vertex_le_cycleSumAt hL v π θ r hr
    -- Find a single `δ > 0` working for all `j ∈ Inact` so `proj2D θ (S_j) ≤ proj2D θ (S_{j₀})`.
    have hgen : ∀ S : Finset (Fin (k + 1)), S ⊆ Inact →
        ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ → ∀ j ∈ S,
          proj2D θ (permPrefixSum v π j.val) ≤ proj2D θ (permPrefixSum v π j₀.val) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
      | insert a s ha ih =>
        intro hsub
        obtain ⟨δ₁, hδ₁, h1⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
        have ha_lt :
            proj2D θ₀ (permPrefixSum v π a.val) < proj2D θ₀ (permPrefixSum v π j₀.val) := by
          rw [hj₀_act]; exact (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).2
        let d := permPrefixSum v π j₀.val - permPrefixSum v π a.val
        have hd_pos : 0 < proj2D θ₀ d := by rw [proj2D_sub]; linarith
        let M : ℝ := |d.1 - d.2| + 1
        have hM : 0 < M := by positivity
        let δ₂ : ℝ := proj2D θ₀ d / M
        refine ⟨min δ₁ δ₂, lt_min hδ₁ (div_pos hd_pos hM), fun θ hθ j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · have hθ₂ : |θ - θ₀| < δ₂ := lt_of_lt_of_le hθ (min_le_right _ _)
          have hdiff : proj2D θ d - proj2D θ₀ d = (θ - θ₀) * (d.1 - d.2) := by
            simp only [proj2D]; ring
          have habs : |proj2D θ d - proj2D θ₀ d| < proj2D θ₀ d := by
            rw [hdiff, abs_mul]
            have h1' : |θ - θ₀| * |d.1 - d.2| ≤ δ₂ * |d.1 - d.2| :=
              mul_le_mul_of_nonneg_right hθ₂.le (abs_nonneg _)
            have h2' : δ₂ * |d.1 - d.2| < proj2D θ₀ d := by
              dsimp only [δ₂]
              rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
              dsimp only [M]; nlinarith [abs_nonneg (d.1 - d.2)]
            linarith
          have := (abs_lt.mp habs).1
          have : 0 < proj2D θ d := by linarith
          rw [proj2D_sub] at this; linarith
        · exact h1 θ (lt_of_lt_of_le hθ (min_le_left _ _)) j hjs
    obtain ⟨δ, hδ, hdom⟩ := hgen Inact (Finset.Subset.refl _)
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    rw [wordMaxAt_le_iff]
    intro j
    by_cases hj : j ∈ Inact
    · have hle1 := hdom θ hθ j hj
      have hle2 : proj2D θ (permPrefixSum v π j₀.val) ≤ cycleSumAt v (spitzerMap v π) θ := by
        rw [← hLr₀]; exact hull_vertex_le_cycleSumAt hL v π θ r₀ hr₀
      exact le_trans hle1 hle2
    · exact hact_le j hj θ
  obtain ⟨δ, hδ, hdom⟩ := hloc_dom
  have hres := leftmostMinOnIcc_eq_of_convex (continuous_cycleSumAt v (spitzerMap v π))
    (fun _ _ _ ht0 ht1 => cycleSumAt_convex v (spitzerMap v π) ht0 ht1)
    hθ₀_mem.1
    ⟨δ, hδ, fun θ hθ hnear => by
      rw [heq_at, hθ₀_mem.2]
      exact le_trans (sInf_image_Icc_le (continuous_wordMaxAt v π) hθ) (hdom θ hnear)⟩
    (fun hpos => ⟨δ, hδ, fun θ hθ hlt hgt => by
      rw [heq_at, hθ₀_mem.2]
      have hnear : |θ - θ₀| < δ := by rw [abs_lt]; constructor <;> linarith
      exact lt_of_lt_of_le (leftmostMinOnIcc_lt_gt (continuous_wordMaxAt v π) hθ.1 hlt)
        (hdom θ hnear)⟩)
  exact ⟨by unfold minimaxCycleSum minimaxWordMax; rw [hres.1, heq_at, hθ₀_mem.2], hres.2⟩

private lemma exists_zero_subset_of_interior_min {k : ℕ} {v : Fin k → Plane}
    (hv : IsGenericSpitzer v) (π : Equiv.Perm (Fin k))
    (h0 : 0 < leftmostMinOnIcc (wordMaxAt v π)) (h1 : leftmostMinOnIcc (wordMaxAt v π) < 1) :
    ∃ D₀ : Finset (Fin k), D₀.Nonempty ∧
      proj2D (leftmostMinOnIcc (wordMaxAt v π)) (∑ i ∈ D₀, v i) = 0 := by
  set θ₀ := leftmostMinOnIcc (wordMaxAt v π)
  obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' ⟨(0 : Fin (k + 1)), Finset.mem_univ _⟩
    (fun j : Fin (k + 1) => proj2D θ₀ (permPrefixSum v π j.val))
  have hj₁_act : proj2D θ₀ (permPrefixSum v π j₁.val) = wordMaxAt v π θ₀ := hj₁.symm
  by_cases hex2 : ∃ j₂ : Fin (k + 1), j₂ ≠ j₁ ∧
      proj2D θ₀ (permPrefixSum v π j₂.val) = wordMaxAt v π θ₀
  · obtain ⟨j₂, hne, hj₂_act⟩ := hex2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨prefixFinset π j₁.val \ prefixFinset π j₂.val,
        prefixFinset_sdiff_nonempty π hlt (Nat.lt_succ_iff.mp j₁.isLt), ?_⟩
      have hsub := (prefixFinset_ssubset π hlt (Nat.lt_succ_iff.mp j₁.isLt)).1
      rw [Finset.sum_sdiff_eq_sub hsub, proj2D_sub,
        ← permPrefixSum_eq_sum_prefixFinset, ← permPrefixSum_eq_sum_prefixFinset,
        hj₁_act, hj₂_act, sub_self]
    · refine ⟨prefixFinset π j₂.val \ prefixFinset π j₁.val,
        prefixFinset_sdiff_nonempty π hgt (Nat.lt_succ_iff.mp j₂.isLt), ?_⟩
      have hsub := (prefixFinset_ssubset π hgt (Nat.lt_succ_iff.mp j₂.isLt)).1
      rw [Finset.sum_sdiff_eq_sub hsub, proj2D_sub,
        ← permPrefixSum_eq_sum_prefixFinset, ← permPrefixSum_eq_sum_prefixFinset,
        hj₁_act, hj₂_act, sub_self]
  · exfalso
    push Not at hex2
    -- `j₁` is the unique active index at `θ₀`, so `wordMaxAt v π θ = proj2D θ (S_{j₁})` near `θ₀`.
    have hloc_eq : ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ →
        wordMaxAt v π θ = proj2D θ (permPrefixSum v π j₁.val) := by
      classical
      have hgen : ∀ S : Finset (Fin (k + 1)),
          (∀ j ∈ S, j ≠ j₁) →
          ∃ δ > 0, ∀ θ : ℝ, |θ - θ₀| < δ → ∀ j ∈ S,
            proj2D θ (permPrefixSum v π j.val) ≤ proj2D θ (permPrefixSum v π j₁.val) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
        | insert a s ha ih =>
          intro hneS
          obtain ⟨δ₁, hδ₁, h1'⟩ := ih fun j hj => hneS j (Finset.mem_insert_of_mem hj)
          have ha_lt : proj2D θ₀ (permPrefixSum v π a.val) <
              proj2D θ₀ (permPrefixSum v π j₁.val) :=
            lt_of_le_of_ne (hj₁_act ▸ le_wordMaxAt v π θ₀ a)
              (hj₁_act ▸ hex2 a (hneS a (Finset.mem_insert_self a s)))
          let d := permPrefixSum v π j₁.val - permPrefixSum v π a.val
          have hd_pos : 0 < proj2D θ₀ d := by rw [proj2D_sub]; linarith
          let M : ℝ := |d.1 - d.2| + 1
          have hM : 0 < M := by positivity
          refine ⟨min δ₁ (proj2D θ₀ d / M), lt_min hδ₁ (div_pos hd_pos hM), fun θ hθ j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · have hθ₂ : |θ - θ₀| < proj2D θ₀ d / M := lt_of_lt_of_le hθ (min_le_right _ _)
            have hdiff : proj2D θ d - proj2D θ₀ d = (θ - θ₀) * (d.1 - d.2) := by
              simp only [proj2D]; ring
            have habs : |proj2D θ d - proj2D θ₀ d| < proj2D θ₀ d := by
              rw [hdiff, abs_mul]
              have hA : |θ - θ₀| * |d.1 - d.2| ≤ (proj2D θ₀ d / M) * |d.1 - d.2| :=
                mul_le_mul_of_nonneg_right hθ₂.le (abs_nonneg _)
              have hB : (proj2D θ₀ d / M) * |d.1 - d.2| < proj2D θ₀ d := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
                dsimp only [M]; nlinarith [abs_nonneg (d.1 - d.2)]
              linarith
            have := (abs_lt.mp habs).1
            have : 0 < proj2D θ d := by linarith
            rw [proj2D_sub] at this; linarith
          · exact h1' θ (lt_of_lt_of_le hθ (min_le_left _ _)) j hjs
      obtain ⟨δ, hδ, hdom⟩ := hgen (Finset.univ.erase j₁) (fun j hj => (Finset.mem_erase.mp hj).1)
      refine ⟨δ, hδ, fun θ hθ => le_antisymm ?_ (le_wordMaxAt v π θ j₁)⟩
      rw [wordMaxAt_le_iff]
      intro j
      by_cases hj : j = j₁
      · subst hj; exact le_rfl
      · exact hdom θ hθ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    obtain ⟨δ, hδ, hloc⟩ := hloc_eq
    have hθ₀_val := (leftmostMinOnIcc_mem (continuous_wordMaxAt v π)).2
    by_cases hj0 : j₁.val = 0
    · let θ' : ℝ := θ₀ - min (δ / 2) (θ₀ / 2)
      have hθ'0 : 0 ≤ θ' := by dsimp only [θ']; linarith [min_le_right (δ / 2) (θ₀ / 2)]
      have hθ'lt : θ' < θ₀ := by
        dsimp only [θ']
        linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < θ₀ / 2 by linarith)]
      have hnear : |θ' - θ₀| < δ := by
        rw [abs_lt]; constructor <;> dsimp only [θ'] <;>
          linarith [min_le_left (δ / 2) (θ₀ / 2)]
      have hgt := leftmostMinOnIcc_lt_gt (continuous_wordMaxAt v π) hθ'0 hθ'lt
      rw [← hθ₀_val, hloc θ' hnear, ← hj₁_act, hj0, permPrefixSum_zero, proj2D_zero_vec,
        proj2D_zero_vec] at hgt
      exact lt_irrefl _ hgt
    · have hne_xy : (permPrefixSum v π j₁.val).1 ≠ (permPrefixSum v π j₁.val).2 := by
        rw [permPrefixSum_eq_sum_prefixFinset]
        exact (hv.1 (prefixFinset π j₁.val)
          (prefixFinset_nonempty π (by omega) (Nat.lt_succ_iff.mp j₁.isLt))).2.2
      let s_val : ℝ := (permPrefixSum v π j₁.val).1 - (permPrefixSum v π j₁.val).2
      let step : ℝ := min (δ / 2) (min (θ₀ / 2) ((1 - θ₀) / 2))
      have hstep : 0 < step := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne_xy) with hneg | hpos
      · let θ' : ℝ := θ₀ + step
        have hstep1 : step ≤ (1 - θ₀) / 2 :=
          le_trans (min_le_right _ _) (min_le_right (θ₀ / 2) ((1 - θ₀) / 2))
        have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
        have hnear : |θ' - θ₀| < δ := by
          rw [abs_lt]; constructor <;> dsimp only [θ'] <;>
            linarith [min_le_left (δ / 2) (min (θ₀ / 2) ((1 - θ₀) / 2))]
        have hle := sInf_image_Icc_le (continuous_wordMaxAt v π) hθ'_mem
        rw [← hθ₀_val, hloc θ' hnear, ← hj₁_act] at hle
        have hdiff : proj2D θ' (permPrefixSum v π j₁.val) -
            proj2D θ₀ (permPrefixSum v π j₁.val) = step * s_val := by
          simp only [proj2D, θ', s_val]; ring
        have : step * s_val < 0 := mul_neg_of_pos_of_neg hstep hneg
        linarith
      · let θ' : ℝ := θ₀ - step
        have hstep2 : step ≤ θ₀ / 2 :=
          le_trans (min_le_right _ _) (min_le_left (θ₀ / 2) ((1 - θ₀) / 2))
        have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
        have hnear : |θ' - θ₀| < δ := by
          rw [abs_lt]; constructor <;> dsimp only [θ'] <;>
            linarith [min_le_left (δ / 2) (min (θ₀ / 2) ((1 - θ₀) / 2))]
        have hle := sInf_image_Icc_le (continuous_wordMaxAt v π) hθ'_mem
        rw [← hθ₀_val, hloc θ' hnear, ← hj₁_act] at hle
        have hdiff : proj2D θ' (permPrefixSum v π j₁.val) -
            proj2D θ₀ (permPrefixSum v π j₁.val) = -step * s_val := by
          simp only [proj2D, θ', s_val]; ring
        have : 0 < step * s_val := mul_pos hstep hpos
        linarith

/-- Two strictly decreasing functions on `Fin q₁` and `Fin q₂` with the same image and an
injective valuation on that image must have equal length and agree pointwise. -/
private lemma eq_of_strictAnti_image_eq {α : Type*} [DecidableEq α] {q₁ q₂ : ℕ}
    (f₁ : Fin q₁ → α) (f₂ : Fin q₂ → α) (val : α → ℝ)
    (h1 : StrictAnti (val ∘ f₁)) (h2 : StrictAnti (val ∘ f₂))
    (him : Finset.univ.image f₁ = Finset.univ.image f₂) :
    ∃ hq : q₁ = q₂, ∀ r : Fin q₁, f₁ r = f₂ (Fin.cast hq r) := by
  have hcard : q₁ = q₂ := by
    have hinj1 : Function.Injective f₁ := fun a b h =>
      h1.injective (congrArg val h)
    have hinj2 : Function.Injective f₂ := fun a b h =>
      h2.injective (congrArg val h)
    have h1c := Finset.card_image_of_injective Finset.univ hinj1
    have h2c := Finset.card_image_of_injective Finset.univ hinj2
    rw [him, h2c] at h1c
    simpa using h1c.symm
  subst hcard
  refine ⟨rfl, ?_⟩
  have hval_im : Finset.univ.image (val ∘ f₁) = Finset.univ.image (val ∘ f₂) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hmem : f₁ r ∈ Finset.univ.image f₂ := by
        rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
      exact ⟨r', congrArg val hr'⟩
    · rintro ⟨r, rfl⟩
      have hmem : f₂ r ∈ Finset.univ.image f₁ := by
        rw [him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
      exact ⟨r', congrArg val hr'⟩
  -- Prove `f₁ r = f₂ r` by strong induction on `r.val`.
  have hpt : ∀ n : ℕ, (hn : n < q₁) → f₁ ⟨n, hn⟩ = f₂ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hmem1 : f₁ ⟨n, hn⟩ ∈ Finset.univ.image f₂ := by
        rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hmem1
      have hmem2 : f₂ ⟨n, hn⟩ ∈ Finset.univ.image f₁ := by
        rw [him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hmem2
      have hr₂_ge : n ≤ r₂.val := by
        by_contra hlt; push Not at hlt
        have heq := ih r₂.val hlt r₂.isLt
        have : f₁ ⟨r₂.val, r₂.isLt⟩ = f₁ ⟨n, hn⟩ := heq.trans hr₂
        have hfin := h1.injective (congrArg val this)
        have hval := congrArg Fin.val hfin
        dsimp only at hval; omega
      have hr₁_ge : n ≤ r₁.val := by
        by_contra hlt; push Not at hlt
        have heq := ih r₁.val hlt r₁.isLt
        have : f₂ ⟨r₁.val, r₁.isLt⟩ = f₂ ⟨n, hn⟩ := heq.symm.trans hr₁
        have hfin := h2.injective (congrArg val this)
        have hval := congrArg Fin.val hfin
        dsimp only at hval; omega
      have hle1 : val (f₁ ⟨n, hn⟩) ≤ val (f₂ ⟨n, hn⟩) := by
        rw [← hr₂]
        rcases eq_or_lt_of_le hr₂_ge with heq | hlt
        · have : r₂ = ⟨n, hn⟩ := Fin.ext heq.symm; rw [this]
        · exact (h2 hlt).le
      have hle2 : val (f₂ ⟨n, hn⟩) ≤ val (f₁ ⟨n, hn⟩) := by
        rw [← hr₁]
        rcases eq_or_lt_of_le hr₁_ge with heq | hlt
        · have : r₁ = ⟨n, hn⟩ := Fin.ext heq.symm; rw [this]
        · exact (h1 hlt).le
      have hval_eq : val (f₂ r₂) = val (f₂ ⟨n, hn⟩) := by rw [hr₂]; exact le_antisymm hle1 hle2
      have hr₂_eq : r₂ = ⟨n, hn⟩ := h2.injective hval_eq
      rw [← hr₂, hr₂_eq]
  intro r
  exact hpt r.val r.isLt

private lemma spitzerMap_injective {k : ℕ} {v : Fin k → Plane} (hv : IsGenericSpitzer v) :
    Function.Injective (spitzerMap v) := by
  intro π₁ π₂ hσ
  have hθ_eq : leftmostMinOnIcc (wordMaxAt v π₁) = leftmostMinOnIcc (wordMaxAt v π₂) := by
    have h1 := (spitzerMap_val_and_theta hv π₁).2
    have h2 := (spitzerMap_val_and_theta hv π₂).2
    rw [hσ] at h1
    exact h1.symm.trans h2
  set θ := leftmostMinOnIcc (wordMaxAt v π₁)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := (leftmostMinOnIcc_mem (continuous_wordMaxAt v π₁)).1
  set s₁ : ℕ → ℝ := fun m => proj2D θ (permPrefixSum v π₁ m)
  set s₂ : ℕ → ℝ := fun m => proj2D θ (permPrefixSum v π₂ m)
  set L₁ := hullList s₁ k
  set L₂ := hullList s₂ k
  have hL₁ : CutSpec k L₁ := hullList_cutSpec s₁ k
  have hL₂ : CutSpec k L₂ := hullList_cutSpec s₂ k
  have hL₁len : 0 < L₁.length := hL₁.pos_len
  have hL₂len : 0 < L₂.length := hL₂.pos_len
  have hσ_eq : blockCyclePerm hL₁ π₁ = blockCyclePerm hL₂ π₂ := by
    have h1 : spitzerMap v π₁ = blockCyclePerm hL₁ π₁ := rfl
    have h2 : spitzerMap v π₂ = blockCyclePerm hL₂ π₂ := by
      unfold spitzerMap; simp only [← hθ_eq]
    rw [← h1, ← h2, hσ]
  -- Mean valuation on nonempty subsets at direction `θ`.
  let mean : Finset (Fin k) → ℝ := fun C => proj2D θ (∑ i ∈ C, v i) / (C.card : ℝ)
  have hmean₁ : ∀ r : Fin (L₁.length - 1),
      mean (blockFinset hL₁ π₁ r) =
        chordSlope s₁ (L₁[r.val]'(by omega)) (L₁[r.val + 1]'(by omega)) := fun r => by
    dsimp only [mean, chordSlope]
    rw [blockFinset_sum, blockFinset_card, proj2D_sub]
  have hmean₂ : ∀ r : Fin (L₂.length - 1),
      mean (blockFinset hL₂ π₂ r) =
        chordSlope s₂ (L₂[r.val]'(by omega)) (L₂[r.val + 1]'(by omega)) := fun r => by
    dsimp only [mean, chordSlope]
    rw [blockFinset_sum, blockFinset_card, proj2D_sub]
  have hanti₁ : StrictAnti (mean ∘ blockFinset hL₁ π₁) := by
    intro r₁ r₂ hlt
    simp only [Function.comp_apply, hmean₁]
    have hdec : ∀ (a b : ℕ) (hab : a < b) (hb : b + 1 < L₁.length),
        chordSlope s₁ (L₁[b]'(by omega)) (L₁[b + 1]'hb) <
          chordSlope s₁ (L₁[a]'(by omega)) (L₁[a + 1]'(by omega)) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a < b
        · exact lt_trans (hullList_slope_strict_dec s₁ k b hb) (ih h (by omega))
        · have hab_eq : a = b := by omega
          subst hab_eq
          exact hullList_slope_strict_dec s₁ k a (by change a + 2 < L₁.length; omega)
    exact hdec r₁.val r₂.val hlt (by omega)
  have hanti₂ : StrictAnti (mean ∘ blockFinset hL₂ π₂) := by
    intro r₁ r₂ hlt
    simp only [Function.comp_apply, hmean₂]
    have hdec : ∀ (a b : ℕ) (hab : a < b) (hb : b + 1 < L₂.length),
        chordSlope s₂ (L₂[b]'(by omega)) (L₂[b + 1]'hb) <
          chordSlope s₂ (L₂[a]'(by omega)) (L₂[a + 1]'(by omega)) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a < b
        · exact lt_trans (hullList_slope_strict_dec s₂ k b hb) (ih h (by omega))
        · have hab_eq : a = b := by omega
          subst hab_eq
          exact hullList_slope_strict_dec s₂ k a (by change a + 2 < L₂.length; omega)
    exact hdec r₁.val r₂.val hlt (by omega)
  have him_eq : Finset.univ.image (blockFinset hL₁ π₁) =
      Finset.univ.image (blockFinset hL₂ π₂) := by
    rw [← permCycles_blockCyclePerm hL₁ π₁, ← permCycles_blockCyclePerm hL₂ π₂, hσ_eq]
  obtain ⟨hq_eq, hblk_eq⟩ := eq_of_strictAnti_image_eq
    (blockFinset hL₁ π₁) (blockFinset hL₂ π₂) mean hanti₁ hanti₂ him_eq
  -- Deduce `L₁[r] = L₂[r]` for all `r ≤ L₁.length - 1`.
  have hL_eq : ∀ r : ℕ, (hr₁ : r < L₁.length) → (hr₂ : r < L₂.length) →
      L₁[r]'hr₁ = L₂[r]'hr₂ := by
    intro r
    induction r with
    | zero => intro _ _; rw [hL₁.head_eq, hL₂.head_eq]
    | succ r ih =>
      intro hr₁ hr₂
      have hprev := ih (by omega) (by omega)
      have hcard := congrArg Finset.card (hblk_eq ⟨r, by omega⟩)
      rw [blockFinset_card, blockFinset_card] at hcard
      have hinc₁ := hL₁.strict_inc r hr₁
      have hinc₂ := hL₂.strict_inc r hr₂
      dsimp only [Fin.cast] at hcard
      omega
  -- Strict mean inequality for proper nonempty subsets `E ⊂ D` at direction `θ`.
  have hmean_ne_ssubset : ∀ E D : Finset (Fin k), E.Nonempty → E ⊂ D →
      (D.card : ℝ) * proj2D θ (∑ i ∈ E, v i) ≠ (E.card : ℝ) * proj2D θ (∑ i ∈ D, v i) := by
    intro E D hE hED heq
    have hD : D.Nonempty := hE.mono hED.1
    rcases eq_or_lt_of_le hθ_mem.1 with h0 | hpos
    · rw [← h0, proj2D_zero, proj2D_zero] at heq
      exact (hv.2.1 E D hE hD hED.ne).2 heq
    · rcases eq_or_lt_of_le hθ_mem.2 with h1 | hlt1
      · rw [h1, proj2D_one, proj2D_one] at heq
        exact (hv.2.1 E D hE hD hED.ne).1 heq
      · obtain ⟨D₀, hD₀, hD₀_zero⟩ := exists_zero_subset_of_interior_min hv π₁ hpos hlt1
        have hsub_zero : proj2D θ ((D.card : ℝ) • (∑ i ∈ E, v i) -
            (E.card : ℝ) • (∑ i ∈ D, v i)) = 0 := by
          rw [proj2D_sub, proj2D_smul, proj2D_smul, heq, sub_self]
        exact hv.2.2.2.2 D₀ E D hD₀ hE hED (det2_eq_zero_of_proj2D_zero hD₀_zero hsub_zero)
  -- Recover `π₁ = π₂` on every block `r` using strict detrended-prefix negativity.
  have hblock_start_eq : ∀ r : Fin (L₁.length - 1),
      π₁ ⟨L₁[r.val]'(by omega),
        lt_of_lt_of_le (hL₁.strict_inc r.val (by omega)) (cutSpec_le_k hL₁ (by omega))⟩ =
      π₂ ⟨L₂[r.val]'(by omega),
        lt_of_lt_of_le (hL₂.strict_inc r.val (by omega)) (cutSpec_le_k hL₂ (by omega))⟩ := by
    intro r
    let r₂ : Fin (L₂.length - 1) := Fin.cast hq_eq r
    have hblk := hblk_eq r
    set a₁ : ℕ := L₁[r.val]'(by omega)
    set b₁ : ℕ := L₁[r.val + 1]'(by omega)
    set len : ℕ := b₁ - a₁
    have hlen_pos : 0 < len := Nat.sub_pos_of_lt (hL₁.strict_inc r.val (by omega))
    have hb₁_le : b₁ ≤ k := cutSpec_le_k hL₁ (by omega)
    have ha_eq : L₂[r₂.val]'(by omega) = a₁ := (hL_eq r.val (by omega) (by omega)).symm
    have hb_eq : L₂[r₂.val + 1]'(by omega) = b₁ := (hL_eq (r.val + 1) (by omega) (by omega)).symm
    let x₁ : Fin k := π₁ ⟨a₁, lt_of_lt_of_le (hL₁.strict_inc r.val (by omega))
      (cutSpec_le_k hL₁ (by omega))⟩
    let x₂ : Fin k := π₂ ⟨L₂[r₂.val]'(by omega),
      lt_of_lt_of_le (hL₂.strict_inc r₂.val (by omega)) (cutSpec_le_k hL₂ (by omega))⟩
    have hx₂_mem : x₂ ∈ blockFinset hL₁ π₁ r := by
      rw [hblk]
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, x₂,
        Equiv.symm_apply_apply]
      exact ⟨le_rfl, hL₂.strict_inc r₂.val (by omega)⟩
    simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂_mem
    let t₀ : ℕ := (π₁.symm x₂).val - a₁
    have ht₀_lt : t₀ < len := by dsimp only [t₀, len]; omega
    have hx₂_eq : x₂ = π₁ ⟨a₁ + t₀, by omega⟩ := by
      apply π₁.symm.injective
      ext; simp only [Equiv.symm_apply_apply]; dsimp only [t₀]; omega
    by_cases ht₀0 : t₀ = 0
    · change π₁ ⟨a₁, _⟩ = x₂
      rw [hx₂_eq]
      congr 1; ext; dsimp only; omega
    · exfalso
      -- Split `D` into `E₁` (first `t₀` of `π₁`) and `E₂` (first `len - t₀` of `π₂`).
      let D := blockFinset hL₁ π₁ r
      let E₁ : Finset (Fin k) :=
        Finset.univ.filter fun x => a₁ ≤ (π₁.symm x).val ∧ (π₁.symm x).val < a₁ + t₀
      let E₂ : Finset (Fin k) :=
        Finset.univ.filter fun x => a₁ + t₀ ≤ (π₁.symm x).val ∧ (π₁.symm x).val < b₁
      have hD_card : D.card = len := blockFinset_card hL₁ π₁ r
      have hE₁_card : E₁.card = t₀ := by
        have h1 : E₁.card =
            (Finset.univ.filter fun p : Fin k => a₁ ≤ p.val ∧ p.val < a₁ + t₀).card :=
          Finset.card_bij (fun x _ => π₁.symm x) (fun x hx => by simpa [E₁] using hx)
            (fun _ _ _ _ h => π₁.symm.injective h)
            (fun p hp => ⟨π₁ p, by simpa [E₁] using hp, by simp⟩)
        rw [h1]
        have h2 : (Finset.univ.filter fun p : Fin k => a₁ ≤ p.val ∧ p.val < a₁ + t₀).card =
            (Finset.Ico a₁ (a₁ + t₀)).card :=
          Finset.card_bij (fun p _ => p.val) (fun p hp => by simpa [Finset.mem_Ico] using hp)
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
              rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
              exact ⟨⟨n, by omega⟩, by simp [h1, h2], rfl⟩)
        rw [h2, Nat.card_Ico]; omega
      have hE₂_card : E₂.card = len - t₀ := by
        have h1 : E₂.card =
            (Finset.univ.filter fun p : Fin k => a₁ + t₀ ≤ p.val ∧ p.val < b₁).card :=
          Finset.card_bij (fun x _ => π₁.symm x) (fun x hx => by simpa [E₂] using hx)
            (fun _ _ _ _ h => π₁.symm.injective h)
            (fun p hp => ⟨π₁ p, by simpa [E₂] using hp, by simp⟩)
        rw [h1]
        have h2 : (Finset.univ.filter fun p : Fin k => a₁ + t₀ ≤ p.val ∧ p.val < b₁).card =
            (Finset.Ico (a₁ + t₀) b₁).card :=
          Finset.card_bij (fun p _ => p.val) (fun p hp => by simpa [Finset.mem_Ico] using hp)
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
              rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
              exact ⟨⟨n, lt_of_lt_of_le h2 (cutSpec_le_k hL₁ (by omega))⟩, by simp [h1, h2], rfl⟩)
        rw [h2, Nat.card_Ico]; dsimp only [len]; omega
      have hdisj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; omega
      have hunion : E₁ ∪ E₂ = D := by
        ext x; simp only [Finset.mem_union, E₁, E₂, D, blockFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]; omega
      have hE₁_ne : E₁.Nonempty := Finset.card_pos.mp (by rw [hE₁_card]; omega)
      have hE₂_ne : E₂.Nonempty := Finset.card_pos.mp (by rw [hE₂_card]; omega)
      have hE₁_ss : E₁ ⊂ D := by
        rw [Finset.ssubset_iff_of_subset (by rw [← hunion]; exact Finset.subset_union_left)]
        obtain ⟨y, hy⟩ := hE₂_ne
        exact ⟨y, by rw [← hunion]; exact Finset.mem_union_right _ hy,
          Finset.disjoint_right.mp hdisj hy⟩
      have hE₂_ss : E₂ ⊂ D := by
        rw [Finset.ssubset_iff_of_subset (by rw [← hunion]; exact Finset.subset_union_right)]
        obtain ⟨y, hy⟩ := hE₁_ne
        exact ⟨y, by rw [← hunion]; exact Finset.mem_union_left _ hy,
          Finset.disjoint_left.mp hdisj hy⟩
      -- Bound `E₁` using `π₁`'s hull chord.
      have hE₁_sum : ∑ x ∈ E₁, v x = permPrefixSum v π₁ (a₁ + t₀) - permPrefixSum v π₁ a₁ := by
        have hbij : ∑ x ∈ E₁, v x =
            ∑ p : Fin k with a₁ ≤ p.val ∧ p.val < a₁ + t₀, v (π₁ p) :=
          Finset.sum_bij (fun x _ => π₁.symm x) (fun x hx => by simpa [E₁] using hx)
            (fun _ _ _ _ h => π₁.symm.injective h)
            (fun p hp => ⟨π₁ p, by simpa [E₁] using hp, by simp⟩) (fun _ _ => by simp)
        rw [hbij]; unfold permPrefixSum
        have hd : Disjoint (Finset.univ.filter fun p : Fin k => p.val < a₁)
            (Finset.univ.filter fun p : Fin k => a₁ ≤ p.val ∧ p.val < a₁ + t₀) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
        have hu : (Finset.univ.filter fun p : Fin k => p.val < a₁) ∪
            (Finset.univ.filter fun p : Fin k => a₁ ≤ p.val ∧ p.val < a₁ + t₀) =
            Finset.univ.filter fun p : Fin k => p.val < a₁ + t₀ := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hadd := Finset.sum_union hd (f := fun p : Fin k => v (π₁ p))
        rw [hu] at hadd; exact eq_sub_of_add_eq' hadd.symm
      have hE₁_lt : (D.card : ℝ) * proj2D θ (∑ x ∈ E₁, v x) <
          (E₁.card : ℝ) * proj2D θ (∑ x ∈ D, v x) := by
        refine lt_of_le_of_ne ?_ (hmean_ne_ssubset E₁ D hE₁_ne hE₁_ss)
        have hch := hullList_le_chord s₁ k r.val (by change r.val + 1 < L₁.length; omega)
          (show L₁[r.val]'(by omega) < a₁ + t₀ by omega)
          (le_trans (by omega : a₁ + t₀ ≤ b₁) (cutSpec_le_k hL₁ (by omega)))
        unfold chordSlope at hch
        have d1 : (0 : ℝ) < ((t₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have d2 : (0 : ℝ) < ((len : ℕ) : ℝ) := Nat.cast_pos.mpr hlen_pos
        rw [show a₁ + t₀ - L₁[r.val]'(by omega) = t₀ by omega,
          show L₁[r.val + 1]'(by omega) - L₁[r.val]'(by omega) = len by rfl,
          div_le_div_iff₀ d1 d2] at hch
        rw [hD_card, hE₁_card, hE₁_sum, blockFinset_sum, proj2D_sub, proj2D_sub]
        linarith
      -- Show `E₂` is the first `len - t₀` elements of `π₂` in block `r₂`.
      have hE₂_eq : E₂ = Finset.univ.filter fun x =>
          L₂[r₂.val]'(by omega) ≤ (π₂.symm x).val ∧
          (π₂.symm x).val < L₂[r₂.val]'(by omega) + (len - t₀) := by
        have hpow : ∀ (t : ℕ) (_ht : t < len - t₀),
            π₂ ⟨L₂[r₂.val]'(by omega) + t, by omega⟩ =
            π₁ ⟨a₁ + t₀ + t, by omega⟩ := by
          intro t ht
          have h2 := blockCyclePerm_pow_start hL₂ π₂ r₂ t (by omega)
          rw [← h2, ← hσ_eq]
          have h1a := blockCyclePerm_pow_start hL₁ π₁ r t₀ (by omega)
          have h1b := blockCyclePerm_pow_start hL₁ π₁ r (t₀ + t) (by omega)
          change ((blockCyclePerm hL₁ π₁) ^ t) x₂ = _
          rw [hx₂_eq, ← h1a, ← Equiv.Perm.mul_apply, ← pow_add, add_comm t t₀, h1b]
          congr 1; ext; dsimp only; omega
        ext x
        simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          let t : ℕ := (π₁.symm x).val - (a₁ + t₀)
          have ht : t < len - t₀ := by dsimp only [t, len]; omega
          have hx_eq : x = π₂ ⟨L₂[r₂.val]'(by omega) + t, by omega⟩ := by
            rw [hpow t ht]
            apply π₁.symm.injective; ext; simp only [Equiv.symm_apply_apply]; dsimp only [t]; omega
          rw [hx_eq, Equiv.symm_apply_apply]; dsimp only; omega
        · rintro ⟨h1, h2⟩
          let t : ℕ := (π₂.symm x).val - L₂[r₂.val]'(by omega)
          have ht : t < len - t₀ := by dsimp only [t]; omega
          have hx_eq : x = π₁ ⟨a₁ + t₀ + t, by omega⟩ := by
            rw [← hpow t ht]
            apply π₂.symm.injective; ext; simp only [Equiv.symm_apply_apply]; dsimp only [t]; omega
          rw [hx_eq, Equiv.symm_apply_apply]; dsimp only [len] at ht ⊢; omega
      -- Bound `E₂` using `π₂`'s hull chord.
      have hE₂_sum : ∑ x ∈ E₂, v x =
          permPrefixSum v π₂ (L₂[r₂.val]'(by omega) + (len - t₀)) -
          permPrefixSum v π₂ (L₂[r₂.val]'(by omega)) := by
        rw [hE₂_eq]
        have hbij : ∑ x ∈ (Finset.univ.filter fun x =>
              L₂[r₂.val]'(by omega) ≤ (π₂.symm x).val ∧
              (π₂.symm x).val < L₂[r₂.val]'(by omega) + (len - t₀)), v x =
            ∑ p : Fin k with L₂[r₂.val]'(by omega) ≤ p.val ∧
              p.val < L₂[r₂.val]'(by omega) + (len - t₀), v (π₂ p) :=
          Finset.sum_bij (fun x _ => π₂.symm x) (fun x hx => by simpa using hx)
            (fun _ _ _ _ h => π₂.symm.injective h)
            (fun p hp => ⟨π₂ p, by simpa using hp, by simp⟩) (fun _ _ => by simp)
        rw [hbij]; unfold permPrefixSum
        have hd : Disjoint (Finset.univ.filter fun p : Fin k => p.val < L₂[r₂.val]'(by omega))
            (Finset.univ.filter fun p : Fin k => L₂[r₂.val]'(by omega) ≤ p.val ∧
              p.val < L₂[r₂.val]'(by omega) + (len - t₀)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
        have hu : (Finset.univ.filter fun p : Fin k => p.val < L₂[r₂.val]'(by omega)) ∪
            (Finset.univ.filter fun p : Fin k => L₂[r₂.val]'(by omega) ≤ p.val ∧
              p.val < L₂[r₂.val]'(by omega) + (len - t₀)) =
            Finset.univ.filter fun p : Fin k =>
              p.val < L₂[r₂.val]'(by omega) + (len - t₀) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hadd := Finset.sum_union hd (f := fun p : Fin k => v (π₂ p))
        rw [hu] at hadd; exact eq_sub_of_add_eq' hadd.symm
      have hE₂_lt : (D.card : ℝ) * proj2D θ (∑ x ∈ E₂, v x) <
          (E₂.card : ℝ) * proj2D θ (∑ x ∈ D, v x) := by
        refine lt_of_le_of_ne ?_ (hmean_ne_ssubset E₂ D hE₂_ne hE₂_ss)
        have hch := hullList_le_chord s₂ k r₂.val (by change r₂.val + 1 < L₂.length; omega)
          (show L₂[r₂.val]'(by omega) < L₂[r₂.val]'(by omega) + (len - t₀) by omega)
          (le_trans (by omega : L₂[r₂.val]'(by omega) + (len - t₀) ≤ L₂[r₂.val + 1]'(by omega))
            (cutSpec_le_k hL₂ (by omega)))
        unfold chordSlope at hch
        have d1 : (0 : ℝ) < ((len - t₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have d2 : (0 : ℝ) < ((len : ℕ) : ℝ) := Nat.cast_pos.mpr hlen_pos
        rw [show L₂[r₂.val]'(by omega) + (len - t₀) - L₂[r₂.val]'(by omega) = len - t₀ by omega,
          show L₂[r₂.val + 1]'(by omega) - L₂[r₂.val]'(by omega) = len by omega,
          div_le_div_iff₀ d1 d2] at hch
        rw [hD_card, hE₂_card, hE₂_sum, show D = blockFinset hL₂ π₂ r₂ from hblk,
          blockFinset_sum, proj2D_sub, proj2D_sub]
        linarith
      have hsum_D : proj2D θ (∑ x ∈ D, v x) =
          proj2D θ (∑ x ∈ E₁, v x) + proj2D θ (∑ x ∈ E₂, v x) := by
        rw [← hunion, Finset.sum_union hdisj, proj2D_add]
      have hcard_D : (D.card : ℝ) = (E₁.card : ℝ) + (E₂.card : ℝ) := by
        exact_mod_cast (show D.card = E₁.card + E₂.card by rw [hD_card, hE₁_card, hE₂_card]; omega)
      have hadd := add_lt_add hE₁_lt hE₂_lt
      rw [← mul_add, ← add_mul, ← hsum_D, ← hcard_D] at hadd
      exact lt_irrefl _ hadd
  -- Finally, `π₁ p = π₂ p` for every `p : Fin k`.
  ext p
  set r := (blockIdxOf hL₁ p).val
  have hp : L₁[r.val]'(by omega) ≤ p.val ∧ p.val < L₁[r.val + 1]'(by omega) :=
    (blockIdxOf hL₁ p).property
  have hbk_le : L₁[r.val + 1]'(by omega) ≤ k := cutSpec_le_k hL₁ (by omega)
  let t : ℕ := p.val - L₁[r.val]'(by omega)
  have ht : t < L₁[r.val + 1]'(by omega) - L₁[r.val]'(by omega) := by dsimp only [t]; omega
  let r₂ : Fin (L₂.length - 1) := Fin.cast hq_eq r
  have ha_eq : L₂[r₂.val]'(by omega) = L₁[r.val]'(by omega) :=
    (hL_eq r.val (by omega) (by omega)).symm
  have hb_eq : L₂[r₂.val + 1]'(by omega) = L₁[r.val + 1]'(by omega) :=
    (hL_eq (r.val + 1) (by omega) (by omega)).symm
  have h1 := blockCyclePerm_pow_start hL₁ π₁ r t ht
  have h2 := blockCyclePerm_pow_start hL₂ π₂ r₂ t (by omega)
  have hstart := hblock_start_eq r
  have hp1 : (⟨L₁[r.val]'(by omega) + t, by omega⟩ : Fin k) = p := by
    ext; dsimp only [t]; omega
  have hp2 : (⟨L₂[r₂.val]'(by omega) + t, by omega⟩ : Fin k) = p := by
    ext; dsimp only [t]; omega
  have hidx_eq : (⟨L₂[r.val]'(by omega),
      lt_of_lt_of_le (hL₂.strict_inc r.val (by omega)) (cutSpec_le_k hL₂ (by omega))⟩ : Fin k) =
      ⟨L₂[r₂.val]'(by omega),
      lt_of_lt_of_le (hL₂.strict_inc r₂.val (by omega)) (cutSpec_le_k hL₂ (by omega))⟩ := by
    ext; rfl
  have heq_p : π₁ p = π₂ p := calc
    π₁ p = π₁ ⟨L₁[r.val]'(by omega) + t, by omega⟩ := congrArg π₁ hp1.symm
    _ = ((blockCyclePerm hL₁ π₁) ^ t) (π₁ ⟨L₁[r.val]'(by omega),
        lt_of_lt_of_le (hL₁.strict_inc r.val (by omega)) (cutSpec_le_k hL₁ (by omega))⟩) := h1.symm
    _ = ((blockCyclePerm hL₂ π₂) ^ t) (π₂ ⟨L₂[r₂.val]'(by omega),
        lt_of_lt_of_le (hL₂.strict_inc r₂.val (by omega)) (cutSpec_le_k hL₂ (by omega))⟩) := by
      rw [hσ_eq, hstart, hidx_eq]
    _ = π₂ ⟨L₂[r₂.val]'(by omega) + t, by omega⟩ := h2
    _ = π₂ p := congrArg π₂ hp2
  exact congrArg Fin.val heq_p

private lemma minimax_spitzer_multiset_of_generic {k : ℕ} {v : Fin k → Plane}
    (hv : IsGenericSpitzer v) :
    (Finset.univ.val.map (minimaxWordMax v) : Multiset ℝ) =
    (Finset.univ.val.map (minimaxCycleSum v) : Multiset ℝ) := by
  have hbij : Function.Bijective (spitzerMap v) :=
    Finite.injective_iff_bijective.mp (spitzerMap_injective hv)
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) := Equiv.ofBijective (spitzerMap v) hbij
  have hval : ∀ π : Equiv.Perm (Fin k), minimaxWordMax v π = minimaxCycleSum v (e π) := fun π =>
    (spitzerMap_val_and_theta hv π).1.symm
  have hmap : Finset.univ.val.map (minimaxWordMax v) =
      (Finset.univ.val.map e).map (minimaxCycleSum v) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun π _ => hval π
  have he_univ : Finset.univ.val.map e = (Finset.univ : Finset (Equiv.Perm (Fin k))).val := by
    have h1 : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (Equiv.Perm (Fin k))) := by
      ext σ; simp
    exact congrArg Finset.val h1
  rw [hmap, he_univ]

/-! ### Uniform Lipschitz continuity and transfer to arbitrary tuples -/

private lemma abs_sInf_Icc_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {C : ℝ}
    (hC : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |f θ - g θ| ≤ C) :
    |sInf (f '' Set.Icc (0 : ℝ) 1) - sInf (g '' Set.Icc (0 : ℝ) 1)| ≤ C := by
  obtain ⟨θf, hθf, hvalf⟩ := sInf_image_Icc_attained hf
  obtain ⟨θg, hθg, hvalg⟩ := sInf_image_Icc_attained hg
  rw [abs_le]
  constructor
  · have h1 : sInf (g '' Set.Icc (0 : ℝ) 1) ≤ g θf := sInf_image_Icc_le hg hθf
    have h2 : |f θf - g θf| ≤ C := hC θf hθf
    have := (abs_le.mp h2).1
    linarith
  · have h1 : sInf (f '' Set.Icc (0 : ℝ) 1) ≤ f θg := sInf_image_Icc_le hf hθg
    have h2 : |f θg - g θg| ≤ C := hC θg hθg
    have := (abs_le.mp h2).2
    linarith

private lemma abs_proj2D_sub_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p q : Plane} {ε : ℝ}
    (h1 : |p.1 - q.1| ≤ ε) (h2 : |p.2 - q.2| ≤ ε) :
    |proj2D θ p - proj2D θ q| ≤ ε := by
  have hrew : proj2D θ p - proj2D θ q = θ * (p.1 - q.1) + (1 - θ) * (p.2 - q.2) := by
    simp only [proj2D]; ring
  rw [hrew]
  calc |θ * (p.1 - q.1) + (1 - θ) * (p.2 - q.2)|
      ≤ |θ * (p.1 - q.1)| + |(1 - θ) * (p.2 - q.2)| := abs_add_le _ _
    _ = θ * |p.1 - q.1| + (1 - θ) * |p.2 - q.2| := by
        have hθ1 : |θ| = θ := abs_of_nonneg hθ.1
        have hθ2 : |1 - θ| = 1 - θ := abs_of_nonneg (by linarith [hθ.2])
        rw [abs_mul, abs_mul, hθ1, hθ2]
    _ ≤ θ * ε + (1 - θ) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hθ.1)
          (mul_le_mul_of_nonneg_left h2 (by linarith [hθ.2]))
    _ = ε := by ring

private lemma abs_minimaxWordMax_sub_le {k : ℕ} {v v' : Fin k → Plane} {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ i : Fin k, |(v' i).1 - (v i).1| ≤ ε ∧ |(v' i).2 - (v i).2| ≤ ε)
    (π : Equiv.Perm (Fin k)) :
    |minimaxWordMax v' π - minimaxWordMax v π| ≤ (k : ℝ) * ε := by
  apply abs_sInf_Icc_sub_le (continuous_wordMaxAt v' π) (continuous_wordMaxAt v π)
  intro θ hθ
  have hstep : ∀ j : Fin (k + 1),
      |proj2D θ (permPrefixSum v' π j.val) - proj2D θ (permPrefixSum v π j.val)| ≤ (k : ℝ) * ε := by
    intro j
    rw [permPrefixSum_eq_sum_prefixFinset, permPrefixSum_eq_sum_prefixFinset,
      proj2D_sum, proj2D_sum, ← Finset.sum_sub_distrib]
    calc |∑ x ∈ prefixFinset π j.val, (proj2D θ (v' x) - proj2D θ (v x))|
        ≤ ∑ x ∈ prefixFinset π j.val, |proj2D θ (v' x) - proj2D θ (v x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ prefixFinset π j.val, ε :=
          Finset.sum_le_sum fun x _ => abs_proj2D_sub_le hθ (hclose x).1 (hclose x).2
      _ = ((prefixFinset π j.val).card : ℝ) * ε := by simp
      _ ≤ (k : ℝ) * ε := by
          have hc : (prefixFinset π j.val).card ≤ k := by
            have := Finset.card_le_univ (prefixFinset π j.val)
            simpa using this
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε
  rw [abs_le]
  constructor
  · have hle : wordMaxAt v π θ ≤ wordMaxAt v' π θ + (k : ℝ) * ε := by
      rw [wordMaxAt_le_iff]
      intro j
      have := (abs_le.mp (hstep j)).1
      linarith [le_wordMaxAt v' π θ j]
    linarith
  · have hle : wordMaxAt v' π θ ≤ wordMaxAt v π θ + (k : ℝ) * ε := by
      rw [wordMaxAt_le_iff]
      intro j
      have := (abs_le.mp (hstep j)).2
      linarith [le_wordMaxAt v π θ j]
    linarith

private lemma abs_minimaxCycleSum_sub_le {k : ℕ} {v v' : Fin k → Plane} {ε : ℝ}
    (hclose : ∀ i : Fin k, |(v' i).1 - (v i).1| ≤ ε ∧ |(v' i).2 - (v i).2| ≤ ε)
    (σ : Equiv.Perm (Fin k)) :
    |minimaxCycleSum v' σ - minimaxCycleSum v σ| ≤ (k : ℝ) * ε := by
  apply abs_sInf_Icc_sub_le (continuous_cycleSumAt v' σ) (continuous_cycleSumAt v σ)
  intro θ hθ
  unfold cycleSumAt
  rw [← Finset.sum_sub_distrib]
  have hsum_card : ∑ C ∈ permCycles σ, C.card = k := by
    have h1 := Finset.card_biUnion (permCycles_pairwiseDisjoint σ)
    rw [permCycles_biUnion] at h1
    simpa using h1.symm
  calc |∑ C ∈ permCycles σ,
          (max 0 (proj2D θ (∑ i ∈ C, v' i)) - max 0 (proj2D θ (∑ i ∈ C, v i)))|
      ≤ ∑ C ∈ permCycles σ,
          |max 0 (proj2D θ (∑ i ∈ C, v' i)) - max 0 (proj2D θ (∑ i ∈ C, v i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C ∈ permCycles σ, |proj2D θ (∑ i ∈ C, v' i) - proj2D θ (∑ i ∈ C, v i)| :=
        Finset.sum_le_sum fun C _ => by
          rw [max_comm 0 _, max_comm 0 _]
          exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
    _ ≤ ∑ C ∈ permCycles σ, (C.card : ℝ) * ε := by
        refine Finset.sum_le_sum fun C _ => ?_
        rw [proj2D_sum, proj2D_sum, ← Finset.sum_sub_distrib]
        calc |∑ i ∈ C, (proj2D θ (v' i) - proj2D θ (v i))|
            ≤ ∑ i ∈ C, |proj2D θ (v' i) - proj2D θ (v i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ C, ε :=
              Finset.sum_le_sum fun i _ => abs_proj2D_sub_le hθ (hclose i).1 (hclose i).2
          _ = (C.card : ℝ) * ε := by simp
    _ = (∑ C ∈ permCycles σ, (C.card : ℝ)) * ε := by rw [← Finset.sum_mul]
    _ = (k : ℝ) * ε := by rw [← Nat.cast_sum, hsum_card]

/-! ### Main theorems: finite 2D minimax Spitzer identity -/

/-- **Finite Two-Dimensional Minimax Spitzer Identity (multiset form)**:
for any `k : ℕ` and arbitrary labeled vectors `v : Fin k → Plane` (including ties and nonzero
total displacement), the finite multiset of minimax prefix-sum maxima
`min_{θ ∈ [0, 1]} max_{0 ≤ j ≤ k} f_θ(S_j(π))` over all `π : Equiv.Perm (Fin k)` equals the
finite multiset of minimax cycle-sum positive parts
`min_{θ ∈ [0, 1]} ∑_{C ∈ cycles(σ)} max(0, f_θ(V_C))` over all `σ : Equiv.Perm (Fin k)`. -/
theorem minimax_spitzer_multiset {k : ℕ} (v : Fin k → Plane) :
    (Finset.univ.val.map (minimaxWordMax v) : Multiset ℝ) =
    (Finset.univ.val.map (minimaxCycleSum v) : Multiset ℝ) := by
  classical
  ext a
  let S : Finset ℝ :=
    (Finset.univ.image (minimaxWordMax v) ∪ Finset.univ.image (minimaxCycleSum v)).erase a
  let δ : ℝ :=
    if h : S.Nonempty then (S.inf' h fun x => |x - a|) / 2 else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hpos : ∀ x ∈ S, 0 < |x - a| := fun x hx =>
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hx).1)
      have hinf : 0 < S.inf' h fun x => |x - a| := (Finset.lt_inf'_iff h).mpr hpos
      linarith
    · exact zero_lt_one
  have hsep : ∀ x ∈ S, 2 * δ ≤ |x - a| := by
    intro x hx
    have hne : S.Nonempty := ⟨x, hx⟩
    dsimp only [δ]
    simp only [hne, ↓reduceDIte]
    have := Finset.inf'_le (fun y => |y - a|) hx
    linarith
  let ε : ℝ := δ / ((k : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨v', hclose, hgen⟩ := exists_close_isGenericSpitzer v hε
  have hle_close : ∀ i : Fin k, |(v' i).1 - (v i).1| ≤ ε ∧ |(v' i).2 - (v i).2| ≤ ε :=
    fun i => ⟨(hclose i).1.le, (hclose i).2.le⟩
  have hke : (k : ℝ) * ε < δ := by
    dsimp only [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hword_iff : ∀ π : Equiv.Perm (Fin k),
      minimaxWordMax v π = a ↔ |minimaxWordMax v' π - a| < δ := by
    intro π
    have hd := abs_minimaxWordMax_sub_le hε.le hle_close π
    constructor
    · intro h; rw [← h]; linarith
    · intro hlt
      by_contra hne
      have hmem : minimaxWordMax v π ∈ S :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h2δ := hsep _ hmem
      have htri : |minimaxWordMax v π - a| ≤
          |minimaxWordMax v' π - minimaxWordMax v π| + |minimaxWordMax v' π - a| := by
        calc |minimaxWordMax v π - a|
            = |(minimaxWordMax v' π - a) - (minimaxWordMax v' π - minimaxWordMax v π)| := by ring_nf
          _ ≤ |minimaxWordMax v' π - a| + |minimaxWordMax v' π - minimaxWordMax v π| := abs_sub _ _
          _ = |minimaxWordMax v' π - minimaxWordMax v π| + |minimaxWordMax v' π - a| := add_comm _ _
      linarith
  have hcyc_iff : ∀ σ : Equiv.Perm (Fin k),
      minimaxCycleSum v σ = a ↔ |minimaxCycleSum v' σ - a| < δ := by
    intro σ
    have hd := abs_minimaxCycleSum_sub_le hle_close σ
    constructor
    · intro h; rw [← h]; linarith
    · intro hlt
      by_contra hne
      have hmem : minimaxCycleSum v σ ∈ S :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h2δ := hsep _ hmem
      have htri : |minimaxCycleSum v σ - a| ≤
          |minimaxCycleSum v' σ - minimaxCycleSum v σ| + |minimaxCycleSum v' σ - a| := by
        calc |minimaxCycleSum v σ - a|
            = |(minimaxCycleSum v' σ - a) - (minimaxCycleSum v' σ - minimaxCycleSum v σ)| := by
              ring_nf
          _ ≤ |minimaxCycleSum v' σ - a| + |minimaxCycleSum v' σ - minimaxCycleSum v σ| :=
              abs_sub _ _
          _ = |minimaxCycleSum v' σ - minimaxCycleSum v σ| + |minimaxCycleSum v' σ - a| :=
              add_comm _ _
      linarith
  have hcount_eq : ∀ (f : Equiv.Perm (Fin k) → ℝ) (g : Equiv.Perm (Fin k) → ℝ),
      (∀ x, f x = a ↔ |g x - a| < δ) →
      Multiset.count a (Finset.univ.val.map f) =
        Multiset.card ((Finset.univ.val.map g).filter fun y => |y - a| < δ) := by
    intro f g hiff
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.filter_map,
      Multiset.card_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr fun x _ => by
      simp only [Function.comp_apply, eq_comm (a := a), hiff x]
  rw [hcount_eq (minimaxWordMax v) (minimaxWordMax v') hword_iff,
    hcount_eq (minimaxCycleSum v) (minimaxCycleSum v') hcyc_iff,
    minimax_spitzer_multiset_of_generic hgen]

/-- **Finite Two-Dimensional Minimax Spitzer Identity (closed threshold count)**:
for every real threshold `t`, the number of permutations `π` with `minimaxWordMax v π ≤ t` equals
the number of permutations `σ` with `minimaxCycleSum v σ ≤ t`. -/
theorem minimax_spitzer_card_le {k : ℕ} (v : Fin k → Plane) (t : ℝ) :
    haveI := Classical.propDecidable
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) => minimaxWordMax v π ≤ t).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => minimaxCycleSum v σ ≤ t).card := by
  classical
  have h := congrArg (fun M : Multiset ℝ => Multiset.card (M.filter fun y => y ≤ t))
    (minimax_spitzer_multiset v)
  have huniv : ∀ (I₁ I₂ : Fintype (Equiv.Perm (Fin k))),
      (@Finset.univ _ I₁).val = (@Finset.univ _ I₂).val := fun I₁ I₂ =>
    congrArg Finset.val (Finset.ext fun _ => by simp)
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.filter_val, Finset.card_def,
    Function.comp_def, huniv _ inferInstance] using h

/-- **Finite Two-Dimensional Minimax Spitzer Identity (strict threshold count)**:
for every real threshold `t`, the number of permutations `π` with `minimaxWordMax v π < t` equals
the number of permutations `σ` with `minimaxCycleSum v σ < t`. -/
theorem minimax_spitzer_card_lt {k : ℕ} (v : Fin k → Plane) (t : ℝ) :
    haveI := Classical.propDecidable
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) => minimaxWordMax v π < t).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => minimaxCycleSum v σ < t).card := by
  classical
  have h := congrArg (fun M : Multiset ℝ => Multiset.card (M.filter fun y => y < t))
    (minimax_spitzer_multiset v)
  have huniv : ∀ (I₁ I₂ : Fintype (Equiv.Perm (Fin k))),
      (@Finset.univ _ I₁).val = (@Finset.univ _ I₂).val := fun I₁ I₂ =>
    congrArg Finset.val (Finset.ext fun _ => by simp)
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.filter_val, Finset.card_def,
    Function.comp_def, huniv _ inferInstance] using h

end Rwd
