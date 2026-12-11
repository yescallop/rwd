/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-!
# General position and planar perturbations

The general-position predicates concern proper subset sums. A small balanced
perturbation preserving a prescribed strict sign chart can avoid all their
finitely many polynomial degeneracies.
-/

@[expose] public section

namespace Rwd
namespace StepList

/-- A step list `s` is in *general position* if every nonempty proper subset sum has nonzero `x`-
and `y`-coordinates and any two disjoint nonempty subset sums whose union is not all of `Fin n`
are linearly independent (in particular, all waypoints of any walk have distinct `x`- and
`y`-coordinates and no three waypoints are collinear). -/
def IsGeneralPosition {n : ℕ} (s : StepList n) : Prop :=
  (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
    (∑ i ∈ A, s.steps i).1 ≠ 0 ∧ (∑ i ∈ A, s.steps i).2 ≠ 0) ∧
  (∀ A B : Finset (Fin n), Disjoint A B → A.Nonempty → B.Nonempty → A ∪ B ≠ Finset.univ →
    det2 (∑ i ∈ A, s.steps i) (∑ i ∈ B, s.steps i) ≠ 0)

/-- A quadratic function `t ↦ c₀ + c₁ t + c₂ t²` with `c₂ ≠ 0` has at most two real roots. -/
private lemma finite_roots_quadratic {c₀ c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    Set.Finite {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0} := by
  by_contra hinf
  have h1 : ∃ t₁ ∈ {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0}, True := by
    by_contra h
    push Not at h
    have hemp : {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht => h t ht
    exact hinf (hemp ▸ Set.finite_empty)
  obtain ⟨t₁, ht₁, _⟩ := h1
  have h2 : ∃ t₂ ∈ {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0}, t₂ ≠ t₁ := by
    by_contra h
    push Not at h
    have hsub : {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0} ⊆ {t₁} := fun t ht => h t ht
    exact hinf ((Set.finite_singleton t₁).subset hsub)
  obtain ⟨t₂, ht₂, h21⟩ := h2
  have h3 : ∃ t₃ ∈ {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0}, t₃ ≠ t₁ ∧ t₃ ≠ t₂ := by
    by_contra h
    push Not at h
    have hsub : {t : ℝ | c₀ + c₁ * t + c₂ * t ^ 2 = 0} ⊆ {t₁, t₂} := fun t ht => by
      by_cases h1t : t = t₁
      · exact Or.inl h1t
      · exact Or.inr (h t ht h1t)
    exact hinf (((Set.finite_singleton t₂).insert t₁).subset hsub)
  obtain ⟨t₃, ht₃, h31, h32⟩ := h3
  change c₀ + c₁ * t₁ + c₂ * t₁ ^ 2 = 0 at ht₁
  change c₀ + c₁ * t₂ + c₂ * t₂ ^ 2 = 0 at ht₂
  change c₀ + c₁ * t₃ + c₂ * t₃ ^ 2 = 0 at ht₃
  have hd12 : (t₂ - t₁) * (c₁ + c₂ * (t₂ + t₁)) = 0 := by linear_combination ht₂ - ht₁
  have hd13 : (t₃ - t₁) * (c₁ + c₂ * (t₃ + t₁)) = 0 := by linear_combination ht₃ - ht₁
  have hq12 : c₁ + c₂ * (t₂ + t₁) = 0 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h21)
  have hq13 : c₁ + c₂ * (t₃ + t₁) = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h31)
  have hdiff : c₂ * (t₃ - t₂) = 0 := by linear_combination hq13 - hq12
  exact (mul_eq_zero.mp hdiff).elim hc₂ (sub_ne_zero.mpr h32)

/-- A linear function `t ↦ c₀ + c₁ t` with `c₁ ≠ 0` has at most one real root. -/
private lemma finite_roots_linear {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    Set.Finite {t : ℝ | c₀ + c₁ * t = 0} := by
  refine (Set.finite_singleton (-c₀ / c₁)).subset fun t ht => ?_
  change c₀ + c₁ * t = 0 at ht
  rw [Set.mem_singleton_iff]
  field_simp [hc₁]
  linarith

open scoped Topology

private def balanced (n : ℕ) : Submodule ℝ (Fin n → Plane) where
  carrier := {x | (∑ i, x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ i, (x i + y i)) = 0
    exact (Finset.sum_add_distrib).trans (by rw [show ∑ i, x i = 0 from hx,
      show ∑ i, y i = 0 from hy, add_zero])
  smul_mem' := by
    intro c x hx
    change (∑ i, (c • x i)) = 0
    rw [← Finset.smul_sum, show ∑ i, x i = 0 from hx, smul_zero]

private def arc {n : ℕ} (x y : balanced n) (t : ℝ) : balanced n :=
  x + t • (y - x)

private lemma continuous_arc {n : ℕ} (x y : balanced n) : Continuous (arc x y) := by
  unfold arc
  fun_prop

private lemma dense_nonzero {n : ℕ} (g : balanced n → ℝ) (hw : ∃ y, g y ≠ 0)
    (hpoly : ∀ x y, ∃ a b c : ℝ, ∀ t, g (arc x y t) = a + b * t + c * t ^ 2) :
    Dense {x | g x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨y, hy⟩ := hw
  obtain ⟨a, b, c, habc⟩ := hpoly x y
  have h1 : a + b * 1 + c * (1 : ℝ) ^ 2 ≠ 0 := by
    rw [← habc 1]
    simpa [arc] using hy
  have hbad : {t : ℝ | g (arc x y t) = 0}.Finite := by
    simp only [habc]
    by_cases hc : c = 0
    · subst c
      simp only [zero_mul, add_zero]
      by_cases hb : b = 0
      · subst b
        have ha : a ≠ 0 := by simpa using h1
        simp [ha]
      · exact finite_roots_linear hb
    · exact finite_roots_quadratic hc
  have hopen := hU.preimage (continuous_arc x y)
  have h0 : 0 ∈ arc x y ⁻¹' U := by simpa [arc] using hx
  have hleft : (arc x y ⁻¹' U).Nonempty := ⟨0, h0⟩
  obtain ⟨l, r, hlr, hI⟩ := hopen.exists_Ioo_subset hleft
  by_contra h
  apply Set.Ioo_infinite hlr
  refine hbad.subset fun t ht => ?_
  by_contra ht'
  exact h ⟨arc x y t, hI ht, ht'⟩

private def sumAt {n : ℕ} (A : Finset (Fin n)) (x : balanced n) : Plane :=
  ∑ i ∈ A, (x : Fin n → Plane) i

private lemma continuous_sumAt {n : ℕ} (A : Finset (Fin n)) :
    Continuous (sumAt A) := by
  unfold sumAt; fun_prop

private lemma sumAt_arc {n : ℕ} (A : Finset (Fin n)) (x y : balanced n) (t : ℝ) :
    sumAt A (arc x y t) = sumAt A x + t • (sumAt A y - sumAt A x) := by
  simp only [sumAt, arc, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_sub_distrib]

private def atom {n : ℕ} (i : Fin n) (p : Plane) (j : Fin n) : Plane :=
  if j = i then p else 0

private lemma sum_atom {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (p : Plane) :
    ∑ j ∈ A, atom i p j = if i ∈ A then p else 0 := by simp [atom]

private lemma exists_coord_witness {n : ℕ} {A : Finset (Fin n)}
    (hA : A.Nonempty) (hAu : A ≠ Finset.univ) :
    ∃ y : balanced n, sumAt A y = (1, 1) := by
  classical
  obtain ⟨i, hi⟩ := hA
  obtain ⟨k, hk⟩ : ∃ k, k ∉ A := by
    by_contra! h
    exact hAu (Finset.eq_univ_of_forall h)
  let y : balanced n := ⟨atom i (1, 1) - atom k (1, 1), by
    change (∑ j, (atom i (1, 1) j - atom k (1, 1) j)) = 0
    simp [Finset.sum_sub_distrib, sum_atom]⟩
  refine ⟨y, ?_⟩
  simp [sumAt, y, Finset.sum_sub_distrib, sum_atom, hi, hk]

private lemma exists_det_witness {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hABu : A ∪ B ≠ Finset.univ) :
    ∃ y : balanced n, sumAt A y = (1, 0) ∧ sumAt B y = (0, 1) := by
  classical
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  obtain ⟨k, hk⟩ : ∃ k, k ∉ A ∪ B := by
    by_contra! h
    exact hABu (Finset.eq_univ_of_forall h)
  have hji : j ∉ A := fun e => Finset.disjoint_left.mp hAB e hj
  have hij : i ∉ B := fun e => Finset.disjoint_left.mp hAB hi e
  have hka : k ∉ A := fun e => hk (Finset.mem_union_left B e)
  have hkb : k ∉ B := fun e => hk (Finset.mem_union_right A e)
  let y : balanced n := ⟨atom i (1, 0) + atom j (0, 1) - atom k (1, 1), by
    change (∑ a, (atom i (1, 0) a + atom j (0, 1) a - atom k (1, 1) a)) = 0
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_atom]⟩
  refine ⟨y, ?_, ?_⟩
  · simp [sumAt, y, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_atom, hi, hji, hka]
  · simp [sumAt, y, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_atom, hj, hij, hkb]

private def coord (b : Bool) (u : Plane) : ℝ := if b then u.1 else u.2

private lemma continuous_coord (b : Bool) : Continuous (coord b) := by
  cases b
  · exact continuous_snd
  · exact continuous_fst

private lemma dense_coord {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (hAu : A ≠ Finset.univ) (b : Bool) :
    Dense {x : balanced n | coord b (sumAt A x) ≠ 0} := by
  refine dense_nonzero _ ?_ ?_
  · obtain ⟨y, hy⟩ := exists_coord_witness hA hAu
    refine ⟨y, ?_⟩
    cases b <;> simp [coord, hy]
  · intro x y
    refine ⟨coord b (sumAt A x), coord b (sumAt A y - sumAt A x), 0, fun t => ?_⟩
    rw [sumAt_arc]
    cases b <;> simp [coord, mul_comm]

private lemma dense_det {n : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) (hABu : A ∪ B ≠ Finset.univ) :
    Dense {x : balanced n | det2 (sumAt A x) (sumAt B x) ≠ 0} := by
  refine dense_nonzero _ ?_ ?_
  · obtain ⟨y, ha, hb⟩ := exists_det_witness hAB hA hB hABu
    exact ⟨y, by norm_num [ha, hb, det2]⟩
  · intro x y
    let u := sumAt A x
    let v := sumAt B x
    let du := sumAt A y - u
    let dv := sumAt B y - v
    refine ⟨det2 u v, det2 u dv + det2 du v, det2 du dv, fun t => ?_⟩
    rw [sumAt_arc, sumAt_arc]
    change det2 (u + t • du) (v + t • dv) = _
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right]
    ring

private lemma open_det {n : ℕ} (A B : Finset (Fin n)) :
    IsOpen {x : balanced n | det2 (sumAt A x) (sumAt B x) ≠ 0} := by
  apply isOpen_ne_fun _ continuous_const
  have hA := continuous_sumAt A
  have hB := continuous_sumAt B
  unfold det2
  fun_prop

private lemma dense_iInter_finite {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) (hd : ∀ i, Dense (V i)) :
    Dense (⋂ i, V i) := by
  classical
  let _ := Fintype.ofFinite ι
  have h (s : Finset ι) : Dense (⋂ i ∈ s, V i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hd a).inter_of_isOpen_left ih (ho a)
  simpa using h Finset.univ

private def rawGP {n : ℕ} (x : balanced n) : Prop :=
  (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
    (sumAt A x).1 ≠ 0 ∧ (sumAt A x).2 ≠ 0) ∧
  (∀ A B : Finset (Fin n), Disjoint A B → A.Nonempty → B.Nonempty →
    A ∪ B ≠ Finset.univ → det2 (sumAt A x) (sumAt B x) ≠ 0)

private lemma dense_rawGP (n : ℕ) : Dense {x : balanced n | rawGP x} := by
  classical
  let S := {A : Finset (Fin n) // A.Nonempty ∧ A ≠ Finset.univ} × Bool
  let T := {p : Finset (Fin n) × Finset (Fin n) //
    Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∪ p.2 ≠ Finset.univ}
  let V (j : S) := {x : balanced n | coord j.2 (sumAt j.1.val x) ≠ 0}
  let U (j : T) := {x : balanced n | det2 (sumAt j.val.1 x) (sumAt j.val.2 x) ≠ 0}
  have ho (j : S) : IsOpen (V j) :=
    isOpen_ne_fun ((continuous_coord _).comp (continuous_sumAt _)) continuous_const
  have hv := dense_iInter_finite V ho fun j =>
    dense_coord j.1.property.1 j.1.property.2 j.2
  have hu := dense_iInter_finite U (fun _ => open_det _ _) fun j =>
    dense_det j.property.1 j.property.2.1 j.property.2.2.1 j.property.2.2.2
  refine (hv.inter_of_isOpen_left hu (isOpen_iInter_of_finite ho)).mono ?_
  intro x hx
  have hvx (j : S) : coord j.2 (sumAt j.1.val x) ≠ 0 := Set.mem_iInter.mp hx.1 j
  have hux (j : T) : det2 (sumAt j.val.1 x) (sumAt j.val.2 x) ≠ 0 := Set.mem_iInter.mp hx.2 j
  refine ⟨fun A hA hAu => ⟨?_, ?_⟩, fun A B hAB hA hB hABu => ?_⟩
  · exact hvx (⟨A, hA, hAu⟩, true)
  · exact hvx (⟨A, hA, hAu⟩, false)
  · exact hux ⟨(A, B), hAB, hA, hB, hABu⟩

/-- Perturb a normalized closed half-plane chart to a strict general-position chart. -/
lemma exists_perturb_openDepth_generalPosition {n d : ℕ} (hn : 3 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) (s : StepList n)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s' : StepList n,
      (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
        |(s'.steps i).2 - (s.steps i).2| < δ) ∧
      (∀ i : Fin n, i.val < d → 0 < (s'.steps i).1) ∧
      (∀ i : Fin n, d ≤ i.val → (s'.steps i).1 < 0) ∧
      s'.IsGeneralPosition := by
  classical
  let x : balanced n := ⟨s.steps, s.sum_eq_zero⟩
  let f (i : Fin n) (z : balanced n) := (z : Fin n → Plane) i
  have hf (i : Fin n) : Continuous (f i) := (continuous_apply i).comp continuous_subtypeVal
  let W := ⋂ i, {z : balanced n | |(f i z).1 - (s.steps i).1| < δ ∧
    |(f i z).2 - (s.steps i).2| < δ}
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    (isOpen_lt (((hf i).fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((hf i).snd.sub continuous_const).abs) continuous_const)
  let P := ⋂ i : {i : Fin n // i.val < d}, {z : balanced n | 0 < (f i.val z).1}
  let N := ⋂ i : {i : Fin n // d ≤ i.val}, {z : balanced n | (f i.val z).1 < 0}
  have hP : IsOpen P := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hf i.val).fst
  have hN : IsOpen N := isOpen_iInter_of_finite fun i => isOpen_lt (hf i.val).fst continuous_const
  have hx : x ∈ W := by simp [W, f, x, hδ]
  -- Transfer a little positive mass to label zero while moving every unmarked x strictly left.
  let Z : Fin n := ⟨0, by omega⟩
  let D := Finset.univ.filter fun i : Fin n => d ≤ i.val
  have hdsize : 0 < D.card := Finset.card_pos.mpr ⟨⟨d, hdn⟩, by simp [D]⟩
  let q (i : Fin n) : Plane := if d ≤ i.val then (-1, 0) else 0
  have hq : (∑ i, q i) = (- (D.card : ℝ), 0) := by
    simp only [q, D, ← Finset.sum_filter, Finset.sum_const]
    ext <;> simp [nsmul_eq_mul]
  let u : balanced n := ⟨atom Z (D.card, 0) + q, by
    change (∑ i, (atom Z (D.card, 0) i + q i)) = 0
    rw [Finset.sum_add_distrib, sum_atom, ite_eq_left (Finset.mem_univ Z), hq]
    ext <;> simp⟩
  let path := arc x (x + u)
  have hpath (i : Fin n) (t : ℝ) :
      (f i (path t)).1 = (s.steps i).1 +
        t * ((atom Z (D.card, 0) i).1 + (q i).1) := by
    have hxu : x + u - x = u := by abel
    simp [path, arc, hxu, f, x, u, Prod.fst_add, mul_add]
  have hO := hW.preimage (continuous_arc x (x + u))
  have hzero : 0 ∈ path ⁻¹' W := by simpa [path, arc] using hx
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hzero)
  let t : ℝ := b / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htW : path t ∈ W := hsub ⟨ha.trans ht, by dsimp [t]; linarith⟩
  have htP : path t ∈ P := by
    apply Set.mem_iInter.mpr
    intro i
    change 0 < (f i.val (path t)).1
    rw [hpath]
    have hq0 : (q i).1 = 0 := by simp [q, not_le.mpr i.property]
    have hu0 : 0 ≤ (atom Z (D.card, 0) (i : Fin n)).1 := by
      unfold atom
      split
      · exact (Nat.cast_pos.mpr hdsize).le
      · exact le_rfl
    rw [hq0, add_zero]
    exact add_pos_of_pos_of_nonneg (hup i i.property) (mul_nonneg ht.le hu0)
  have htN : path t ∈ N := by
    apply Set.mem_iInter.mpr
    intro i
    change (f i.val (path t)).1 < 0
    rw [hpath]
    have hq1 : (q i).1 = -1 := by simp [q, i.property]
    have hi : (i : Fin n) ≠ Z := by
      intro he
      have := i.property
      rw [he] at this
      simp [Z] at this
      omega
    rw [hq1, atom, ite_eq_right hi]
    change (s.steps i).1 + t * (0 + -1) < 0
    linarith [hdown i i.property]
  obtain ⟨y, ⟨hyW, hyP, hyN⟩, hyGP⟩ := (dense_rawGP n).inter_open_nonempty
    (W ∩ (P ∩ N)) (hW.inter (hP.inter hN)) ⟨path t, htW, htP, htN⟩
  have syP : ∀ i : Fin n, i.val < d → 0 < (f i y).1 :=
    fun i hi => Set.mem_iInter.mp hyP ⟨i, hi⟩
  have syN : ∀ i : Fin n, d ≤ i.val → (f i y).1 < 0 :=
    fun i hi => Set.mem_iInter.mp hyN ⟨i, hi⟩
  let s' : StepList n := ⟨(fun i => f i y), fun i h => by
    have he := congrArg Prod.fst h
    change (f i y).1 = 0 at he
    rcases lt_or_ge i.val d with hp | hn'
    · linarith [syP i hp]
    · linarith [syN i hn'], y.property⟩
  exact ⟨s', fun i => Set.mem_iInter.mp hyW i, syP, syN, hyGP⟩

end StepList
end Rwd
