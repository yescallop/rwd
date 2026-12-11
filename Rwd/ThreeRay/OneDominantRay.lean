/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GPT-6.2 Astra
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Rwd.ConicalTail.ConeComplementSingleton
public import Rwd.ThreeRay.CircleArc
public import Rwd.ThreeRay.XRay3H
public import Rwd.TwoThirds.UniversalBallot

/-!
# Sharp probability bound for one dominant vertical step

In the canonical three-ray model root immediately after a fixed B-step. On any
other closed edge of a simple walk, a contact with the line of the star is possible
only before any A or C mass has been spent or after both masses have been exhausted.
The line supports all vertices, and erasing the B plateaus leaves only one contact gap.
Every other mixed A/C gap is B-free: the flanking steps would meet across a shorter
vertical run. These geometric facts use simplicity, not a CDF sign assumption.

The cyclic shift inequality bounds the strict ballot orders on each side of the non-B projection.
A mixed internal seam chosen from that projection must have zero occupancy.
The two label orders and the remaining linear gap occupancies recover the rooted permutation,
giving at most two times (n−2)! star-rooted simple orders. No level separation is assumed.

A separate fixed-skeleton parking equivalence recovers both flanks at the star.
-/

@[expose] public section

namespace Rwd.ThreeRay.ThreeRayList

variable {n : ℕ} (T : ThreeRayList n)

/-- Contribution of label `i` to the mass of ray `r`. -/
def colorMass (r : Ray3) (i : Fin n) : ℝ := if T.ray i = r then T.w i else 0

private lemma colorMass_nonneg (r : Ray3) (i : Fin n) : 0 ≤ T.colorMass r i := by
  unfold colorMass
  split <;> first | exact (T.w_pos _).le | exact le_rfl

private lemma sum_colorMass (π : Equiv.Perm (Fin n)) (r : Ray3) :
    ∑ i, T.colorMass r (π i) = T.rayWeight r := by
  rw [Equiv.sum_comp π (T.colorMass r), rayWeight, Finset.sum_filter]
  rfl

/-- Mass of a ray already traversed, including fraction `t` of the current edge. -/
noncomputable def spentMass (π : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) (r : Ray3) : ℝ :=
  (∑ i : Fin n with i.val < j.val, T.colorMass r (π i)) + t * T.colorMass r (π j)

private lemma spentMass_coords (π : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    T.s.waypoint π j.val + t • T.s.steps (π j) =
      (T.spentMass π j t .A - T.spentMass π j t .C,
       T.spentMass π j t .B - T.spentMass π j t .C) := by
  have he (i : Fin n) : T.s.steps i =
      (T.colorMass .A i - T.colorMass .C i, T.colorMass .B i - T.colorMass .C i) := by
    rw [T.step_eq i]
    cases h : T.ray i <;> simp [colorMass, rayVec, h]
  apply Prod.ext
  · simp only [StepList.waypoint, he, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      smul_eq_mul, Finset.sum_sub_distrib, spentMass]
    ring
  · simp only [StepList.waypoint, he, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
      smul_eq_mul, Finset.sum_sub_distrib, spentMass]
    ring

private lemma spentMass_split (π : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) (r : Ray3) :
    T.spentMass π j t r + (1 - t) * T.colorMass r (π j) +
      (∑ i : Fin n with j.val < i.val, T.colorMass r (π i)) = T.rayWeight r := by
  let f := fun i : Fin n => T.colorMass r (π i)
  have hpost : (Finset.univ.filter fun i : Fin n => ¬ i.val < j.val) =
      insert j (Finset.univ.filter fun i : Fin n => j.val < i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, not_lt]
    omega
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < j.val) f
  rw [hpost, Finset.sum_insert (by simp)] at h
  rw [← T.sum_colorMass π r]
  dsimp [spentMass, f] at *
  linarith

private lemma spentMass_nonneg (π : Equiv.Perm (Fin n)) (j : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (r : Ray3) : 0 ≤ T.spentMass π j t r :=
  add_nonneg (Finset.sum_nonneg fun i _ => T.colorMass_nonneg _ (π i))
    (mul_nonneg ht (T.colorMass_nonneg _ _))

private lemma spentMass_le (π : Equiv.Perm (Fin n)) (j : Fin n) {t : ℝ} (ht : t ≤ 1)
    (r : Ray3) : T.spentMass π j t r ≤ T.rayWeight r := by
  have hpost : 0 ≤ ∑ i : Fin n with j.val < i.val, T.colorMass r (π i) :=
    Finset.sum_nonneg fun i _ => T.colorMass_nonneg _ (π i)
  linarith [T.spentMass_split π j t r, mul_nonneg (sub_nonneg.mpr ht) (T.colorMass_nonneg r (π j))]

private lemma proper_spentMass (π : Equiv.Perm (Fin n)) (j : Fin n) (t e : ℝ) (r : Ray3)
    (hr : T.ray (π j) ≠ r) (hw : ∀ i, T.ray i = r → e < T.w i)
    (hpos : 0 < T.spentMass π j t r) (hlt : T.spentMass π j t r < T.rayWeight r) :
    e < T.spentMass π j t r ∧ e < T.rayWeight r - T.spentMass π j t r := by
  have hcur : T.colorMass r (π j) = 0 := by simp [colorMass, hr]
  have hpre : T.spentMass π j t r =
      ∑ i : Fin n with i.val < j.val, T.colorMass r (π i) := by simp [spentMass, hcur]
  have hpost := T.spentMass_split π j t r
  rw [hcur, mul_zero, add_zero] at hpost
  have hlarge (S : Finset (Fin n)) (hS : 0 < ∑ i ∈ S, T.colorMass r (π i)) :
      e < ∑ i ∈ S, T.colorMass r (π i) := by
    obtain ⟨k, hk, hpos⟩ : ∃ k ∈ S, 0 < T.colorMass r (π k) := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos h)) hS
    have hkr : T.ray (π k) = r := by
      by_contra h
      simp [colorMass, h] at hpos
    exact lt_of_lt_of_le (by simpa [colorMass, hkr] using hw (π k) hkr)
      (Finset.single_le_sum (f := fun i => T.colorMass r (π i))
        (fun i _ => T.colorMass_nonneg _ (π i)) hk)
  constructor
  · rw [hpre] at hpos ⊢
    exact hlarge _ hpos
  · have h := hlarge (Finset.univ.filter fun i : Fin n => j.val < i.val) (by linarith)
    linarith

private lemma before_star_spentMass (π : Equiv.Perm (Fin n)) (j k : Fin n)
    (hjk : j < k) {t : ℝ} (ht : t ≤ 1) (hk : T.ray (π k) = .B) :
    T.spentMass π j t .B ≤ T.rayWeight .B - T.w (π k) := by
  have h := T.spentMass_split π j t .B
  have hle : T.colorMass .B (π k) ≤ ∑ i : Fin n with j.val < i.val, T.colorMass .B (π i) :=
    Finset.single_le_sum (fun i _ => T.colorMass_nonneg _ (π i)) (by simpa using hjk)
  rw [show T.colorMass .B (π k) = T.w (π k) by simp [colorMass, hk]] at hle
  linarith [mul_nonneg (sub_nonneg.mpr ht) (T.colorMass_nonneg .B (π j))]

private lemma avoids_open_star (π : Equiv.Perm (Fin n)) (j k : Fin n)
    (hjk : j < k) (hlast : k.val + 1 = n) (hk : T.ray (π k) = .B)
    (hsimp : T.s.IsSimpleWalk π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) (hylo : -T.w (π k) < y) (hyhi : y < 0) :
    T.s.waypoint π j.val + t • T.s.steps (π j) ≠ (0, y) := by
  intro h
  let w := T.w (π k)
  have hw : 0 < w := T.w_pos (π k)
  have he : T.s.steps (π k) = (0, w) := by rw [T.step_eq, hk]; simp [rayVec, w]
  have hend := T.s.waypoint_succ_sub π k
  rw [hlast, T.s.waypoint_self, zero_sub, he] at hend
  have hstart : T.s.waypoint π k.val = (0, -w) := by
    simpa using congrArg Neg.neg hend
  let a := (k.val : ℝ) + (y + w) / w
  have htstar₀ : 0 < (y + w) / w := div_pos (by dsimp [w]; linarith) hw
  have htstar₁ : (y + w) / w < 1 := (div_lt_one hw).mpr (by linarith)
  have hwalk : T.s.walk π a = (0, y) := by
    rw [T.s.walk_eq_on_Icc π k (by dsimp [a]; constructor <;> linarith), he, hstart]
    dsimp [a]
    ext <;> simp
    field_simp
    ring
  have hwalk' : T.s.walk π (j.val + t) = (0, y) := by
    rw [T.s.walk_eq_on_Icc π j (by constructor <;> linarith [ht.1, ht.2])]
    simpa using h
  have hjk' : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt hjk
  have hn' : (k.val : ℝ) + 1 = n := by exact_mod_cast hlast
  have hk₀ : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have heq := (T.s.isSimpleWalk_iff_injOn_Ico (n := n) (by omega) π).mp hsimp
    (show (j.val : ℝ) + t ∈ Set.Ico 0 (n : ℝ) by constructor <;> linarith [ht.1, ht.2])
    (show a ∈ Set.Ico 0 (n : ℝ) by dsimp [a]; constructor <;> linarith)
    (hwalk'.trans hwalk.symm)
  dsimp [a] at heq
  linarith [ht.2]

/-- On any nonstar closed edge of a simple walk rooted just after the star, contact
with its vertical supporting line is impossible at a proper partial mass. This works
with arbitrary ray populations and repeated weights, also for contact at an endpoint. -/
theorem spentMass_eq_zero_or_total_of_star_line
    (π : Equiv.Perm (Fin n)) (j k : Fin n) (hjk : j < k) (hlast : k.val + 1 = n)
    (hk : T.ray (π k) = .B)
    (hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π k) < T.w i)
    (hsimp : T.s.IsSimpleWalk π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : (T.s.waypoint π j.val + t • T.s.steps (π j)).1 = 0) :
    T.spentMass π j t .A = 0 ∨ T.spentMass π j t .A = T.rayWeight .A := by
  have hxy := T.spentMass_coords π j t
  have hAC : T.spentMass π j t .A = T.spentMass π j t .C := by
    rw [hxy] at hx
    exact sub_eq_zero.mp hx
  by_contra! hbad
  have hpos := lt_of_le_of_ne (T.spentMass_nonneg π j ht.1 .A) (Ne.symm hbad.1)
  have hlt := lt_of_le_of_ne (T.spentMass_le π j ht.2 .A) hbad.2
  let e := T.rayWeight .B - T.w (π k)
  have hsep : e < T.spentMass π j t .A ∧ e < T.rayWeight .A - T.spentMass π j t .A := by
    by_cases hjA : T.ray (π j) = .A
    · rw [hAC, T.sum_weights_A_eq_C]
      exact T.proper_spentMass π j t e .C (by simp [hjA]) (fun i hi => hdom i (Or.inr hi))
        (hAC ▸ hpos) (by rwa [← T.sum_weights_A_eq_C, ← hAC])
    · exact T.proper_spentMass π j t e .A hjA (fun i hi => hdom i (Or.inl hi)) hpos hlt
  obtain ⟨hlo, hhi⟩ := hsep
  dsimp [e] at hlo hhi
  have hb := T.before_star_spentMass π j k hjk ht.2 hk
  have hb₀ := T.spentMass_nonneg π j ht.1 .B
  have hnot := T.avoids_open_star π j k hjk hlast hk hsimp ht
    (T.spentMass π j t .B - T.spentMass π j t .C)
    (by linarith [T.sum_weights_A_eq_B]) (by linarith)
  exact hnot (by rw [hxy, hAC, sub_self])

private lemma not_simple_mixed_flanks (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (hcol : (T.ray (π i) = .A ∧ T.ray (π j) = .C) ∨
      (T.ray (π i) = .C ∧ T.ray (π j) = .A))
    {δ : ℝ} (hδ : 0 < δ) (hi : δ < T.w (π i)) (hj : δ < T.w (π j))
    (hpos : T.s.waypoint π j.val = T.s.waypoint π (i.val + 1) + (0, δ)) :
    ¬ T.s.IsSimpleWalk π := by
  intro hs
  let u := T.w (π i)
  let v := T.w (π j)
  have hu : 0 < u := T.w_pos _
  have hv : 0 < v := T.w_pos _
  let a := 1 - δ / u
  let b := δ / v
  have ha : a ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [a]
    constructor
    · linarith [(div_lt_one hu).mpr hi]
    · linarith [div_pos hδ hu]
  have hb : b ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(div_pos hδ hv).le, (div_lt_one hv).mpr hj⟩
  have hpar (k : Fin n) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      T.s.waypoint π k.val + t • T.s.steps (π k) ∈ T.s.halfOpenStepSeg π k :=
    ⟨t, ht, by rw [T.s.waypoint_succ_sub]⟩
  have hsame : T.s.waypoint π i.val + a • T.s.steps (π i) =
      T.s.waypoint π j.val + b • T.s.steps (π j) := by
    rw [hpos, T.s.waypoint_succ, T.step_eq, T.step_eq]
    rcases hcol with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      ext <;> simp [a, b, u, v, rayVec] <;>
      field_simp [(T.w_pos (π i)).ne', (T.w_pos (π j)).ne'] <;> ring
  have hdis := (T.s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (by omega) π).mp hs hij.ne
  exact Set.disjoint_left.mp hdis (hpar _ _ ha) (hsame ▸ hpar _ _ hb)

/-- Any mixed A/C gap not containing the dominant step is B-free in a simple walk.
This linear interval formulation applies after rooting immediately after the star. -/
theorem adjacent_of_mixed_flanks_before_star
    (π : Equiv.Perm (Fin n)) (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (hk : T.ray (π k) = .B)
    (hcol : (T.ray (π i) = .A ∧ T.ray (π j) = .C) ∨
      (T.ray (π i) = .C ∧ T.ray (π j) = .A))
    (hmid : ∀ p : Fin n, i < p → p < j → T.ray (π p) = .B)
    (hdom : ∀ p, T.ray p = .A ∨ T.ray p = .C → T.rayWeight .B - T.w (π k) < T.w p)
    (hsimp : T.s.IsSimpleWalk π) : j.val = i.val + 1 := by
  let S := Finset.univ.filter fun p : Fin n => i < p ∧ p < j
  let δ := ∑ p ∈ S, T.colorMass .B (π p)
  have hS (p : Fin n) (hp : p ∈ S) : T.ray (π p) = .B := by
    exact hmid p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  have hbound : δ ≤ T.rayWeight .B - T.w (π k) := by
    have hkS : k ∉ S := by simp [S, not_lt_of_ge hjk.le]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (s := insert k S) (t := Finset.univ) (f := fun p => T.colorMass .B (π p))
      (Finset.subset_univ _) (fun p _ _ => T.colorMass_nonneg .B (π p))
    rw [Finset.sum_insert hkS, T.sum_colorMass] at hle
    rw [show T.colorMass .B (π k) = T.w (π k) by simp [colorMass, hk]] at hle
    linarith
  have hpos : T.s.waypoint π j.val = T.s.waypoint π (i.val + 1) + (0, δ) := by
    let P := Finset.univ.filter fun p : Fin n => p.val < i.val + 1
    have hunion : (Finset.univ.filter fun p : Fin n => p.val < j.val) = P ∪ S := by
      ext p
      simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Fin.lt_def]
      omega
    have hd : Disjoint P S := by
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h₁ h₂
      omega
    have hv : ∑ p ∈ S, T.s.steps (π p) = (0, δ) := by
      have he (p) (hp : p ∈ S) : T.s.steps (π p) = (0, T.colorMass .B (π p)) := by
        simp [T.step_eq, hS p hp, colorMass, rayVec]
      rw [Finset.sum_congr rfl he]
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, δ]
    unfold StepList.waypoint
    rw [hunion, Finset.sum_union hd, hv]
  by_contra hne
  let m : Fin n := ⟨i.val + 1, by omega⟩
  have hm : m ∈ S := by
    simp only [S, m, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  have hδ : 0 < δ := by
    have h := Finset.single_le_sum (f := fun p => T.colorMass .B (π p))
      (fun p _ => T.colorMass_nonneg _ (π p)) hm
    rw [show T.colorMass .B (π m) = T.w (π m) by simp [colorMass, hS m hm]] at h
    exact (T.w_pos _).trans_le h
  have hc₁ : T.ray (π i) = .A ∨ T.ray (π i) = .C := hcol.imp And.left And.left
  have hc₂ : T.ray (π j) = .A ∨ T.ray (π j) = .C := hcol.symm.imp And.right And.right
  exact T.not_simple_mixed_flanks π i j hij hcol hδ (hbound.trans_lt (hdom _ hc₁))
    (hbound.trans_lt (hdom _ hc₂)) hpos hsimp

private lemma spentMass_mono_of_lt (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j)
    {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (r : Ray3) :
    T.spentMass π i a r ≤ T.spentMass π j b r := by
  let S := Finset.univ.filter fun p : Fin n => p < i
  let U := Finset.univ.filter fun p : Fin n => p < j
  have hsub : insert i S ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [U] using hij
    · simpa [U] using lt_trans (Finset.mem_filter.mp hp).2 hij
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => T.colorMass r (π p))
    hsub (fun p _ _ => T.colorMass_nonneg _ (π p))
  rw [Finset.sum_insert (by simp [S])] at hsum
  have ha' := mul_le_mul_of_nonneg_right ha (T.colorMass_nonneg r (π i))
  have hb' := mul_nonneg hb (T.colorMass_nonneg r (π j))
  change (∑ p ∈ S, T.colorMass r (π p)) + _ ≤ (∑ p ∈ U, T.colorMass r (π p)) + _
  linarith

/-- The star's line supports the entire vertex set. The simple polygon may lie on
either side. Neither a general-position assumption nor an orientation predicate is needed. -/
theorem star_line_supports (π : Equiv.Perm (Fin n)) (k : Fin n) (hlast : k.val + 1 = n)
    (hk : T.ray (π k) = .B)
    (hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π k) < T.w i)
    (hsimp : T.s.IsSimpleWalk π) :
    (∀ i : Fin n, (T.s.waypoint π i.val).1 ≤ 0) ∨
      (∀ i : Fin n, 0 ≤ (T.s.waypoint π i.val).1) := by
  let x := fun i : Fin n => (T.s.waypoint π i.val).1
  let f := fun t : ℝ => (T.s.walk π t).1
  have fx (i : Fin n) : f i.val = x i := by simp [f, x, T.s.walk_nat π i.isLt.le]
  have hf : Continuous f := (T.s.continuous_walk π).fst
  have hvertex (i : Fin n) :
      x i = T.spentMass π i 0 .A - T.spentMass π i 0 .C := by
    simpa [x] using congrArg Prod.fst (T.spentMass_coords π i 0)
  have hban (i j : Fin n) (hij : i < j)
      (hopp : x i < 0 ∧ 0 < x j ∨ 0 < x i ∧ x j < 0) : False := by
    have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij.le
    have hz : ∃ t ∈ Set.Icc (i.val : ℝ) j.val, f t = 0 := by
      rcases hopp with h | h
      · exact intermediate_value_Icc hle hf.continuousOn (by rw [fx, fx]; exact ⟨h.1.le, h.2.le⟩)
      · exact intermediate_value_Icc' hle hf.continuousOn (by rw [fx, fx]; exact ⟨h.2.le, h.1.le⟩)
    obtain ⟨t, ht, hft⟩ := hz
    have ht₀ := (Nat.cast_nonneg i.val (α := ℝ)).trans ht.1
    have htj : t < j.val := lt_of_le_of_ne ht.2 (by
      rintro rfl
      rw [fx] at hft
      rcases hopp with h | h <;> linarith [h.2])
    have hpj : ⌊t⌋₊ < j.val := (Nat.floor_lt ht₀).mpr htj
    let p : Fin n := ⟨⌊t⌋₊, by omega⟩
    have hip : i ≤ p := Nat.le_floor ht.1
    have hpk : p < k := by change ⌊t⌋₊ < k.val; omega
    let b := t - p.val
    have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le ht₀), by dsimp [b, p]; linarith [Nat.lt_floor_add_one t]⟩
    have hx₀ : (T.s.waypoint π p.val + b • T.s.steps (π p)).1 = 0 := by
      change (T.s.walk π t).1 = 0 at hft
      have hp : t ∈ Set.Icc (p.val : ℝ) (p.val + 1) := by
        dsimp [b] at hb
        constructor <;> linarith [hb.1, hb.2]
      rw [T.s.walk_eq_on_Icc π p hp] at hft
      exact hft
    have heq := congrArg Prod.fst (T.spentMass_coords π p b)
    have hac : T.spentMass π p b .A = T.spentMass π p b .C := by
      apply sub_eq_zero.mp
      exact heq.symm.trans hx₀
    have hbefore (r) : T.spentMass π i 0 r ≤ T.spentMass π p b r := by
      rcases lt_or_eq_of_le hip with h | he
      · exact T.spentMass_mono_of_lt π h zero_le_one hb.1 r
      · rw [he]
        simp only [spentMass, zero_mul, add_zero, le_add_iff_nonneg_right]
        exact mul_nonneg hb.1 (T.colorMass_nonneg _ _)
    have hafter (r) : T.spentMass π p b r ≤ T.spentMass π j 0 r :=
      T.spentMass_mono_of_lt π (show p < j from hpj) hb.2 le_rfl r
    rcases T.spentMass_eq_zero_or_total_of_star_line π p k hpk hlast hk hdom hsimp hb hx₀
      with hz | hz
    · have h₁ := T.spentMass_nonneg π i (le_refl 0) .A
      have h₂ := T.spentMass_nonneg π i (le_refl 0) .C
      rcases hopp with h | h <;> linarith [hvertex i, h.1, hbefore .A, hbefore .C]
    · have h₁ := T.spentMass_le π j zero_le_one .A
      have h₂ := T.spentMass_le π j zero_le_one .C
      rcases hopp with h | h <;>
        linarith [hvertex j, h.2, hafter .A, hafter .C, T.sum_weights_A_eq_C]
  by_contra! h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  change 0 < x i at hi
  change x j < 0 at hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact hban i j h (Or.inr ⟨hi, hj⟩)
  · linarith
  · exact hban j i h (Or.inl ⟨hj, hi⟩)

/-- Every zero vertex is in the single B plateau straddling the cyclic root: either
all earlier labels are B or all remaining labels are B. Thus erasing B collapses
all zero vertices to a single gap, irrespective of partial-sum ties elsewhere. -/
theorem star_line_zero_plateau (π : Equiv.Perm (Fin n)) (j k : Fin n)
    (hlast : k.val + 1 = n) (hk : T.ray (π k) = .B)
    (hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π k) < T.w i)
    (hsimp : T.s.IsSimpleWalk π) (hx : (T.s.waypoint π j.val).1 = 0) :
    (∀ i : Fin n, i < j → T.ray (π i) = .B) ∨ (∀ i : Fin n, j ≤ i → T.ray (π i) = .B) := by
  by_cases hjk : j = k
  · right
    intro i hi
    have : i = k := Fin.ext (by omega)
    rwa [this]
  have hj : j < k := by omega
  have ht := T.spentMass_eq_zero_or_total_of_star_line π j k hj hlast hk hdom hsimp
    (t := 0) ⟨le_rfl, zero_le_one⟩ (by simpa using hx)
  have he := congrArg Prod.fst (T.spentMass_coords π j 0)
  have hac : T.spentMass π j 0 .A = T.spentMass π j 0 .C := by
    apply sub_eq_zero.mp
    simpa using he.symm.trans (by simpa using hx)
  rcases ht with h₀ | hL
  · left
    intro i hi
    have hle (r) : T.colorMass r (π i) ≤ T.spentMass π j 0 r := by
      simp only [spentMass, zero_mul, add_zero]
      exact Finset.single_le_sum (fun p _ => T.colorMass_nonneg r (π p)) (by simpa using hi)
    have hA := hle .A
    have hC := hle .C
    cases hr : T.ray (π i) with
    | A => simp [colorMass, hr] at hA; linarith [T.w_pos (π i)]
    | B => rfl
    | C => simp [colorMass, hr] at hC; linarith [T.w_pos (π i)]
  · right
    intro i hi
    have hle (r) : T.spentMass π j 0 r + T.colorMass r (π i) ≤ T.rayWeight r := by
      have hsplit := T.spentMass_split π j 0 r
      simp only [sub_zero, one_mul] at hsplit
      rcases eq_or_lt_of_le hi with rfl | hj'
      · linarith [show 0 ≤ ∑ p : Fin n with j.val < p.val, T.colorMass r (π p) from
          Finset.sum_nonneg fun p _ => T.colorMass_nonneg r (π p)]
      · have hle : T.colorMass r (π i) ≤ ∑ p : Fin n with j.val < p.val, T.colorMass r (π p) :=
          Finset.single_le_sum (fun p _ => T.colorMass_nonneg r (π p)) (by simpa using hj')
        linarith [T.colorMass_nonneg r (π j)]
    have hA := hle .A
    have hC := hle .C
    have hL' := T.sum_weights_A_eq_C
    cases hr : T.ray (π i) with
    | A => simp [colorMass, hr] at hA; linarith [T.w_pos (π i)]
    | B => rfl
    | C => simp [colorMass, hr] at hC; linarith [T.w_pos (π i)]

/-- Full run stratum exclusion on the original labeled walk. In an alternating
A/non-A word the star would have an A immediately on each side. Its incoming
A would end at `x = 0` and its outgoing A would start at `x = 0`, contradicting
the supporting-line dichotomy. This needs no externally supplied CDF sign. -/
theorem not_both_A_neighbors_of_star {n : ℕ} (hn : 3 ≤ n) (T : ThreeRayList n)
    (π : Equiv.Perm (Fin n)) (j k : Fin n) (hjk : j.val + 1 = k.val)
    (hlast : k.val + 1 = n) (hk : T.ray (π k) = .B)
    (hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π k) < T.w i)
    (hsimp : T.s.IsSimpleWalk π) :
    ¬ (T.ray (π j) = .A ∧ T.ray (π ⟨0, by omega⟩) = .A) := by
  rintro ⟨hleft, hright⟩
  let z : Fin n := ⟨0, by omega⟩
  have hstart := congrArg Prod.fst (T.s.waypoint_succ π z)
  change (T.s.waypoint π 1).1 = (T.s.waypoint π 0 + T.s.steps (π z)).1 at hstart
  have hz : T.ray (π z) = .A := hright
  simp [T.step_eq, hz, rayVec] at hstart
  have hend := congrArg Prod.fst (T.s.waypoint_succ π k)
  rw [hlast, T.s.waypoint_self, T.step_eq, hk] at hend
  simp [rayVec] at hend
  have hj := congrArg Prod.fst (T.s.waypoint_succ π j)
  rw [hjk, T.step_eq, hleft] at hj
  simp [rayVec] at hj
  rcases T.star_line_supports π k hlast hk hdom hsimp with hminus | hplus
  · have h₁ := hminus (⟨1, by omega⟩ : Fin n)
    change (T.s.waypoint π 1).1 ≤ 0 at h₁
    linarith [T.w_pos (π z)]
  · linarith [hplus j, T.w_pos (π j)]

end Rwd.ThreeRay.ThreeRayList

namespace Rwd.ThreeRay

/-- For a fixed erased skeleton, the blank counts in each gap and the position of
the named star in the run at `g`. The selected opposite gap `k` is vacant. -/
def StarRun {ι : Type*} (g k : ι) :=
  {x : (ι → ℕ) × ℕ // x.2 < x.1 g ∧ x.1 k = 0}

/-- Reversible parking of the part before the star into the empty opposite gap.
The source records its length, allowing both flanks to be empty. No step sizes
or distinctness of heights enter this fixed-skeleton codec. -/
def starParkingEquiv {ι : Type*} [DecidableEq ι] {g k : ι} (hgk : g ≠ k) :
    StarRun g k ≃ (ι → ℕ) where
  toFun x := Function.update (Function.update x.val.1 g (x.val.1 g - (x.val.2 + 1))) k x.val.2
  invFun f := ⟨(Function.update (Function.update f g (f k + 1 + f g)) k 0, f k), by
    simp [Function.update_of_ne, hgk]
    omega⟩
  left_inv x := by
    rcases x with ⟨⟨f, p⟩, hp, hk⟩
    change p < f g at hp
    change f k = 0 at hk
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases h₁ : i = k
      · subst i
        simp [hk]
      by_cases h₂ : i = g
      · subst i
        simp [Function.update_of_ne, hgk]
        omega
      simp [Function.update_of_ne, h₁, h₂]
    · simp
  right_inv f := by
    funext i
    by_cases h₁ : i = k
    · subst i
      simp
    by_cases h₂ : i = g
    · subst i
      simp [Function.update_of_ne, hgk]
    simp [Function.update_of_ne, h₁, h₂]

/-- Parking consumes exactly one symbol in the whole gap vector. -/
theorem starParking_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {g k : ι} (hgk : g ≠ k)
    (x : StarRun g k) : (∑ i, starParkingEquiv hgk x i) + 1 = ∑ i, x.val.1 i := by
  let y := starParkingEquiv hgk x
  let S := (Finset.univ.erase k).erase g
  have hsum (f : ι → ℕ) : ∑ i, f i = ∑ i ∈ S, f i + f g + f k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hgk, Finset.mem_univ g⟩)]
  have hrest : ∑ i ∈ S, y i = ∑ i ∈ S, x.val.1 i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h₁ := Finset.ne_of_mem_erase hi
    have h₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    change Function.update (Function.update x.val.1 g _) k _ i = _
    simp [Function.update_of_ne, h₁, h₂]
  change (∑ i, y i) + 1 = ∑ i, x.val.1 i
  rw [hsum y, hsum x.val.1, hrest]
  have hyg : y g = x.val.1 g - (x.val.2 + 1) := by
    change Function.update (Function.update x.val.1 g _) k _ g = _
    simp [Function.update_of_ne, hgk]
  have hyk : y k = x.val.2 := Function.update_self ..
  rw [hyg, hyk, x.property.2]
  have := x.property.1
  omega

/-- For a fixed skeleton, the `b+1`-symbol inputs with the star in the named gap
and the opposite gap vacant have exactly as many parking codes as multisets of `b`
blank symbols on all slots. This counts the position *within* the star run. -/
theorem card_starRun_of_total {ι : Type*} [Fintype ι] {g k : ι} (hgk : g ≠ k)
    (b : ℕ) : Nat.card {x : StarRun g k // ∑ i, x.val.1 i = b + 1} =
      Nat.choose (Fintype.card ι + b - 1) b := by
  classical
  let E : {x : StarRun g k // ∑ i, x.val.1 i = b + 1} ≃ {y : ι → ℕ // ∑ i, y i = b} :=
    (starParkingEquiv hgk).subtypeEquiv fun x => by
      have := starParking_sum hgk x
      omega
  let F := E.trans (Sym.equivNatSumOfFintype ι b).symm
  rw [Nat.card_congr F, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

/-- Arithmetic for the all-run count: multiply the `q!` cyclic orders of
`q+1` non-B labels, `b!` linear orders of nonstar B labels and the parking capacity.
This identity does not presuppose a map from actual permutations to these data. -/
theorem starParking_factorial_capacity (q b : ℕ) :
    q.factorial * b.factorial * Nat.choose (q + b) b = (q + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show b ≤ q + b by omega)
  simpa [Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end Rwd.ThreeRay

namespace Rwd.ThreeRay.ThreeRayList

open ConeComplementSingleton

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private def places {N : ℕ} (H : Finset (Fin N)) (σ : Perm N) : Finset (Fin N) :=
  H.map σ.symm.toEmbedding

private lemma places_card {N h : ℕ} {H : Finset (Fin N)} (hh : H.card = h) (σ : Perm N) :
    (places H σ).card = h := by simp [places, hh]

private lemma mem_places {N : ℕ} (H : Finset (Fin N)) (σ : Perm N) (i : Fin N) :
    i ∈ places H σ ↔ σ i ∈ H := by
  simp [places]

private noncomputable def readOrder {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h)
    (σ : Perm N) : Perm h :=
  (((places H σ).orderIsoOfFin (places_card hh σ)).toEquiv.trans
    (H.equivMap σ.symm.toEmbedding).symm).trans (H.orderIsoOfFin hh).toEquiv.symm

private lemma readOrder_apply {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h)
    (σ : Perm N) (r : Fin h) :
    H.orderEmbOfFin hh (readOrder H hh σ r) =
      σ ((places H σ).orderEmbOfFin (places_card hh σ) r) := by
  let p := (places H σ).orderIsoOfFin (places_card hh σ) r
  let e := H.equivMap σ.symm.toEmbedding
  have he : σ.symm (e.symm p).val = p.val :=
    congrArg Subtype.val (e.apply_symm_apply p)
  change ((H.orderIsoOfFin hh) ((H.orderIsoOfFin hh).symm (e.symm p))).val = σ p.val
  rw [OrderIso.apply_symm_apply, Equiv.symm_apply_eq] at *
  exact he

private lemma eq_on_places {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h)
    (σ τ : Perm N) (hp : places H σ = places H τ)
    (ho : readOrder H hh σ = readOrder H hh τ) (i : Fin N) (hi : i ∈ places H σ) :
    σ i = τ i := by
  obtain ⟨r, hr⟩ := ((places H σ).orderIsoOfFin (places_card hh σ)).surjective ⟨i, hi⟩
  have he : (places H σ).orderEmbOfFin (places_card hh σ) r = i := congrArg Subtype.val hr
  have he' : (places H τ).orderEmbOfFin (places_card hh τ) r = i := by
    simpa only [← hp] using he
  rw [← he, ← readOrder_apply H hh σ, ho, readOrder_apply, he', he]

/- Counting two labeled suborders with one known vacant gap in the merging mask. -/
private lemma card_projected_words {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h)
    (hh0 : 1 ≤ h) (D : Finset (Perm N)) (G : Finset (Perm h))
    (gap : Perm h → Fin (h + 1)) (hG : ∀ σ ∈ D, readOrder H hh σ ∈ G)
    (hgap : ∀ σ ∈ D,
      (subsetToComp hh0 (hh ▸ H.card_le_univ.trans_eq (Fintype.card_fin N))
        (places H σ) (places_card hh σ) (gap (readOrder H hh σ))).val = 0) :
    D.card ≤ G.card * ((N - h).factorial * Nat.choose (h + (N - h) - 1) (N - h)) := by
  classical
  have hhN : h ≤ N := hh ▸ H.card_le_univ.trans_eq (Fintype.card_fin N)
  have hc : Hᶜ.card = N - h := by simp [Finset.card_compl, hh]
  let f (σ : Perm N) := subsetToComp hh0 hhN (places H σ) (places_card hh σ)
  let k (σ : Perm N) := gap (readOrder H hh σ)
  let pack (σ : D) : Sym (Fin h) (N - h) :=
    (Sym.equivNatSumOfFintype _ _).symm ⟨fun i => (f σ ((k σ).succAbove i)).val, by
      have hs := sum_subsetToComp hh0 hhN (places H σ) (places_card hh σ)
      change ∑ i, (f σ i).val = N - h at hs
      rw [Fin.sum_univ_succAbove _ (k σ), hgap σ σ.property, zero_add] at hs
      exact hs⟩
  let enc (σ : D) : G × (Perm (N - h) × Sym (Fin h) (N - h)) :=
    (⟨readOrder H hh σ, hG σ σ.property⟩, readOrder Hᶜ hc σ, pack σ)
  have inj : Function.Injective enc := by
    intro σ τ he
    have ho := congrArg (fun x : G × _ => x.1.val) he
    have hcO := congrArg (fun x : G × (Perm (N - h) × _) => x.2.1) he
    have hpk := (Sym.equivNatSumOfFintype (Fin h) (N - h)).symm.injective
      (congrArg (fun x : G × (Perm (N - h) × _) => x.2.2) he)
    change readOrder H hh σ = readOrder H hh τ at ho
    have hk : k σ = k τ := congrArg gap ho
    have hf : f σ = f τ := by
      funext i
      apply Fin.ext
      by_cases hi : i = k σ
      · rw [hi, show (f σ (k σ)).val = 0 from hgap σ σ.property, hk]
        exact (hgap τ τ.property).symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hej := congrArg (fun u : {u : Fin h → ℕ // ∑ i, u i = N - h} => u.val j) hpk
        change (f σ ((k σ).succAbove j)).val = (f τ ((k τ).succAbove j)).val at hej
        rwa [← hk] at hej
    have hp := subsetToComp_injective hh0 hhN
      (places_card hh σ) (places_card hh τ) hf
    have hpc : places Hᶜ σ = places Hᶜ τ := by
      ext i
      rw [mem_places, mem_places, Finset.mem_compl, Finset.mem_compl,
        ← mem_places H σ, ← mem_places H τ, hp]
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ places H σ
    · exact eq_on_places H hh σ τ hp ho i hi
    · exact eq_on_places Hᶜ hc σ τ hpc hcO i
        ((mem_places _ _ _).mpr (Finset.mem_compl.mpr (hi ∘ (mem_places _ _ _).mpr)))
  simpa [Fintype.card_prod, Fintype.card_perm, Sym.card_sym_eq_choose] using
    Fintype.card_le_of_injective enc inj


private def residualLabel {N : ℕ} (star : Fin (N + 1)) (i : Fin N) : Fin (N + 1) :=
  Equiv.swap 0 star i.succ

private noncomputable def starLast {N : ℕ} (star : Fin (N + 1)) (σ : Perm N) : Perm (N + 1) :=
  Equiv.Perm.decomposeFin.symm (star, σ) * cyclicShift (N + 1)

private lemma starLast_last {N : ℕ} (star : Fin (N + 1)) (σ : Perm N) :
    starLast star σ (Fin.last N) = star := by
  simp [starLast, Equiv.Perm.mul_apply, cyclicShift]

private lemma starLast_cast {N : ℕ} (star : Fin (N + 1)) (σ : Perm N) (i : Fin N) :
    starLast star σ i.castSucc = residualLabel star (σ i) := by
  have hi : finRotate (N + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp [starLast, Equiv.Perm.mul_apply, cyclicShift, hi, residualLabel]

private lemma residual_onto {N : ℕ} {star j : Fin (N + 1)} (hj : j ≠ star) :
    ∃ i, residualLabel star i = j := by
  let s := Equiv.swap (0 : Fin (N + 1)) star
  have hz : s j ≠ 0 := by
    intro h
    have hs : s star = 0 := Equiv.swap_apply_right _ _
    exact hj (s.injective (h.trans hs.symm))
  obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hz
  refine ⟨i, ?_⟩
  change s i.succ = j
  rw [← hi]
  simp [s]

private def residualCore {N : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1)) :=
  Finset.univ.filter fun i : Fin N => T.ray (residualLabel star i) ≠ .B

private lemma mem_core {N : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1)) (i : Fin N) :
    i ∈ residualCore T star ↔ T.ray (residualLabel star i) ≠ .B := by simp [residualCore]

private lemma sum_sorted {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h) (f : Fin N → ℝ)
    (hf : ∀ i ∉ H, f i = 0) : ∑ r, f (H.orderEmbOfFin hh r) = ∑ i, f i := by
  calc
    _ = ∑ i : H, f i.val := (H.orderIsoOfFin hh).toEquiv.sum_comp (fun i : H => f i.val)
    _ = ∑ i ∈ H, f i := Finset.sum_coe_sort H f
    _ = _ := Finset.sum_subset H.subset_univ (fun i _ => hf i)

private lemma prefix_sorted {N h : ℕ} (H : Finset (Fin N)) (hh : H.card = h) (σ : Perm N)
    (x : Fin N → ℝ) (hx : ∀ i ∉ H, x i = 0) (r : Fin h) :
    ballotPrefixSum (fun j => x (H.orderEmbOfFin hh j)) (readOrder H hh σ) r.val =
      ∑ i : Fin N with i < (places H σ).orderEmbOfFin (places_card hh σ) r, x (σ i) := by
  let P := places H σ
  let e := P.orderEmbOfFin (places_card hh σ)
  let f (i : Fin N) := if i < e r then x (σ i) else 0
  have hf (i) (hi : i ∉ P) : f i = 0 := by
    simp [f, hx (σ i) (hi ∘ (mem_places H σ i).mpr)]
  rw [ballotPrefixSum, Finset.sum_filter, Finset.sum_filter]
  change _ = ∑ i, f i
  rw [← sum_sorted P (places_card hh σ) f hf]
  apply Finset.sum_congr rfl
  intro j _
  simp only [readOrder_apply]
  change (if j < r then x (σ (e j)) else 0) = if e j < e r then x (σ (e j)) else 0
  simp only [e.lt_iff_lt]

private lemma residual_prefix {N : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (σ : Perm N) (p : Fin N) :
    (T.s.waypoint (starLast star σ) p.val).1 =
      ∑ i : Fin N with i < p, (T.s.steps (residualLabel star (σ i))).1 := by
  simp only [StepList.waypoint, Prod.fst_sum, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.not_lt_of_ge p.isLt.le, ite_false,
    Prod.fst_zero, add_zero, starLast_cast, Fin.lt_def, apply_ite Prod.fst]

private lemma core_weight_zero {N h : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hk : T.ray star = .B) (hh : (residualCore T star).card = h) :
    ∑ r, (T.s.steps (residualLabel star ((residualCore T star).orderEmbOfFin hh r))).1 = 0 := by
  let x (i : Fin N) := (T.s.steps (residualLabel star i)).1
  have hx (i) (hi : i ∉ residualCore T star) : x i = 0 := by
    have hi' : T.ray (residualLabel star i) = .B := not_not.mp (hi ∘ (mem_core _ _ _).mpr)
    simp [x, T.step_eq, hi', rayVec]
  change ∑ r, x ((residualCore T star).orderEmbOfFin hh r) = 0
  rw [sum_sorted _ hh x hx]
  let π := starLast star 1
  have hz : ∑ i, (T.s.steps (π i)).1 = 0 := by
    rw [Equiv.sum_comp π (fun i => (T.s.steps i).1)]
    simpa only [Prod.fst_sum, Prod.fst_zero] using congrArg Prod.fst T.s.sum_eq_zero
  rw [Fin.sum_univ_castSucc] at hz
  simpa [π, starLast_cast, starLast_last, x, T.step_eq, hk, rayVec] using hz


private def coreStep {N h : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hh : (residualCore T star).card = h) (r : Fin h) :=
  residualLabel star ((residualCore T star).orderEmbOfFin hh r)

private lemma projected_ballot {N h : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hk : T.ray star = .B) (hh : (residualCore T star).card = h) (σ : Perm N)
    (hd : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w star < T.w i)
    (hs : T.s.IsSimpleWalk (starLast star σ)) :
    let w := fun r => (T.s.steps (coreStep T star hh r)).1
    let o := readOrder (residualCore T star) hh σ
    IsStrictPosWalk w o ∨ IsStrictPosWalk (-w) o := by
  let H := residualCore T star
  let e := (places H σ).orderEmbOfFin (places_card hh σ)
  let π := starLast star σ
  let w := fun r => (T.s.steps (coreStep T star hh r)).1
  let o := readOrder H hh σ
  have hπ : π (Fin.last N) = star := starLast_last _ _
  have hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π (Fin.last N)) < T.w i :=
    hπ.symm ▸ hd
  have hnb (r : Fin h) : T.ray (π (e r).castSucc) ≠ .B := by
    rw [show π (e r).castSucc = residualLabel star (σ (e r)) from starLast_cast ..]
    exact (mem_core _ _ _).mp ((mem_places _ _ _).mp ((places H σ).orderEmbOfFin_mem _ r))
  have hp (r : Fin h) : ballotPrefixSum w o r.val = (T.s.waypoint π (e r).val).1 := by
    rw [residual_prefix]
    apply prefix_sorted H hh σ (fun i => (T.s.steps (residualLabel star i)).1)
    intro i hi
    have hb : T.ray (residualLabel star i) = .B := not_not.mp (hi ∘ (mem_core _ _ _).mpr)
    simp [T.step_eq, hb, rayVec]
  have hnz (r : Fin h) (hr : 0 < r.val) : (T.s.waypoint π (e r).val).1 ≠ 0 := by
    intro hz
    rcases T.star_line_zero_plateau π (e r).castSucc (Fin.last N) rfl (hπ ▸ hk) hdom hs hz with
      hbefore | hafter
    · let z : Fin h := ⟨0, by omega⟩
      exact hnb z (hbefore _ (Fin.castSucc_lt_castSucc_iff.mpr (e.strictMono (show z < r from hr))))
    · exact hnb r (hafter _ le_rfl)
  rcases T.star_line_supports π (Fin.last N) rfl (hπ ▸ hk) hdom hs with hneg | hpos
  · right
    intro t ht ht'
    let r : Fin h := ⟨t, ht'⟩
    have hlt := lt_of_le_of_ne (hneg (e r).castSucc) (hnz r ht)
    have hp' := hp r
    change ballotPrefixSum w o t = _ at hp'
    change 0 < ballotPrefixSum (-w) o t
    simpa only [ballotPrefixSum, Pi.neg_apply, Finset.sum_neg_distrib, Left.neg_pos_iff] using
      (show ballotPrefixSum w o t < 0 by rw [hp']; exact hlt)
  · left
    intro t ht ht'
    let r : Fin h := ⟨t, ht'⟩
    change 0 < ballotPrefixSum w o r.val
    rw [hp r]
    exact lt_of_le_of_ne (hpos (e r).castSucc) (Ne.symm (hnz r ht))

private lemma mixed_index {q : ℕ} (c : Fin (q + 1) → Ray3)
    (ha : ∃ r, c r = .A) (hc : ∃ r, c r = .C) :
    ∃ j : Fin q, c j.castSucc ≠ c j.succ := by
  by_contra! he
  have hall (i : Fin (q + 1)) : c i = c 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (he j).symm.trans ih
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hc
  have := hi.symm.trans ((hall i).trans ((hall j).symm.trans hj))
  contradiction

private lemma core_hits {N h : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hk : T.ray star = .B) (hh : (residualCore T star).card = h) (o : Perm h)
    {c : Ray3} (hc : c ≠ .B) {j : Fin (N + 1)} (hj : T.ray j = c) :
    ∃ i, T.ray (coreStep T star hh (o i)) = c := by
  have hjs : j ≠ star := by rintro rfl; exact hc (hj.symm.trans hk)
  obtain ⟨a, ha⟩ := residual_onto hjs
  have hmem := (mem_core T star a).mpr (by rw [ha, hj]; exact hc)
  obtain ⟨i, hi⟩ := ((residualCore T star).orderIsoOfFin hh).surjective ⟨a, hmem⟩
  refine ⟨o.symm i, ?_⟩
  simp only [Equiv.apply_symm_apply, coreStep]
  rw [show (residualCore T star).orderEmbOfFin hh i = a from congrArg Subtype.val hi, ha, hj]


private lemma mixed_gap_empty {N q : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hk : T.ray star = .B) (hh : (residualCore T star).card = q + 1) (σ : Perm N)
    (hd : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w star < T.w i)
    (hs : T.s.IsSimpleWalk (starLast star σ)) (j : Fin q)
    (hmix : let o := readOrder (residualCore T star) hh σ
      T.ray (coreStep T star hh (o j.castSucc)) ≠ T.ray (coreStep T star hh (o j.succ))) :
    (subsetToComp (by omega) (hh ▸ (residualCore T star).card_le_univ.trans_eq (Fintype.card_fin N))
      (places (residualCore T star) σ) (places_card hh σ) j.succ.castSucc).val = 0 := by
  let H := residualCore T star
  let P := places H σ
  let e := P.orderEmbOfFin (places_card hh σ)
  let π := starLast star σ
  let a := e j.castSucc
  let b := e j.succ
  have hab : a < b := e.strictMono j.castSucc_lt_succ
  have hπ : π (Fin.last N) = star := starLast_last ..
  have hdom : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w (π (Fin.last N)) < T.w i :=
    hπ.symm ▸ hd
  have hnb (r : Fin (q + 1)) : T.ray (π (e r).castSucc) ≠ .B := by
    rw [show π (e r).castSucc = residualLabel star (σ (e r)) from starLast_cast ..]
    exact (mem_core _ _ _).mp ((mem_places _ _ _).mp (P.orderEmbOfFin_mem _ r))
  have word (r : Fin (q + 1)) :
      coreStep T star hh (readOrder H hh σ r) = π (e r).castSucc := by
    simp only [coreStep, readOrder_apply, π, starLast_cast, e, P, H]
  have hdif : T.ray (π a.castSucc) ≠ T.ray (π b.castSucc) := by
    change T.ray (π (e j.castSucc).castSucc) ≠ T.ray (π (e j.succ).castSucc)
    rw [← word, ← word]
    exact hmix
  have hcol : (T.ray (π a.castSucc) = .A ∧ T.ray (π b.castSucc) = .C) ∨
      (T.ray (π a.castSucc) = .C ∧ T.ray (π b.castSucc) = .A) := by
    have na := hnb j.castSucc
    have nb := hnb j.succ
    change T.ray (π a.castSucc) ≠ .B at na
    change T.ray (π b.castSucc) ≠ .B at nb
    revert hdif na nb
    cases T.ray (π a.castSucc) <;> cases T.ray (π b.castSucc) <;> decide
  have hmid (p : Fin (N + 1)) (ha : a.castSucc < p) (hb : p < b.castSucc) : T.ray (π p) = .B := by
    let t : Fin N := ⟨p.val, lt_trans (Fin.lt_def.mp hb) b.isLt⟩
    have ht : t.castSucc = p := Fin.ext rfl
    by_contra hc
    have hm : t ∈ P := (mem_places H σ t).mpr ((mem_core T star _).mpr (by
      rwa [← starLast_cast, show starLast star σ = π from rfl, ht]))
    obtain ⟨r, hr⟩ := (P.orderIsoOfFin (places_card hh σ)).surjective ⟨t, hm⟩
    have he : e r = t := congrArg Subtype.val hr
    have h1 : j.castSucc < r := e.lt_iff_lt.mp (by rw [he]; exact ha)
    have h2 : r < j.succ := e.lt_iff_lt.mp (by rw [he]; exact hb)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have hadj := T.adjacent_of_mixed_flanks_before_star π a.castSucc b.castSucc (Fin.last N)
    (Fin.castSucc_lt_castSucc_iff.mpr hab) b.castSucc_lt_last (hπ ▸ hk) hcol hmid hdom hs
  change b.val = a.val + 1 at hadj
  rw [subsetToComp_mid _ _ _ _ (by simp) (by simp; omega)]
  change b.val - (e ⟨j.val + 1 - 1, _⟩).val - 1 = 0
  have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (q + 1)) = j.castSucc := Fin.ext (by simp)
  rw [heq, hadj]
  change a.val + 1 - a.val - 1 = 0
  omega

open Classical in
private lemma residual_bound {N : ℕ} (T : ThreeRayList (N + 1)) (star : Fin (N + 1))
    (hk : T.ray star = .B) (ha : ∃ a, T.ray a = .A) (hc : ∃ c, T.ray c = .C)
    (hd : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w star < T.w i) :
    (Finset.univ.filter fun σ : Perm N => T.s.IsSimpleWalk (starLast star σ)).card ≤
      2 * (N - 1).factorial := by
  classical
  let H := residualCore T star
  obtain ⟨a, ha⟩ := ha
  obtain ⟨c, hc⟩ := hc
  have hpos : 0 < H.card := by
    obtain ⟨i, hi⟩ := residual_onto (star := star) (j := a) (by rintro rfl; rw [hk] at ha; cases ha)
    exact Finset.card_pos.mpr ⟨i, (mem_core _ _ _).mpr (by rw [hi, ha]; decide)⟩
  let q := H.card - 1
  have hh : H.card = q + 1 := by dsimp [q]; omega
  let w (r : Fin (q + 1)) := (T.s.steps (coreStep T star hh r)).1
  let B (v : Fin (q + 1) → ℝ) := Finset.univ.filter (IsStrictPosWalk v)
  have hz : ∑ r, w r = 0 := core_weight_zero T star hk hh
  have hn : ∑ r, (-w) r = 0 := by simp [Pi.neg_apply, hz]
  have hcard : (B w ∪ B (-w)).card ≤ 2 * q.factorial := by
    have hp := card_isStrictPosWalk_le_factorial w hz
    have hm := card_isStrictPosWalk_le_factorial (-w) hn
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add hp hm).trans_eq (two_mul _).symm)
  let col (o : Perm (q + 1)) (i : Fin (q + 1)) := T.ray (coreStep T star hh (o i))
  have hm (o : Perm (q + 1)) : ∃ j : Fin q, col o j.castSucc ≠ col o j.succ :=
    mixed_index (col o) (core_hits T star hk hh o (by decide) ha)
      (core_hits T star hk hh o (by decide) hc)
  let j (o) := Classical.choose (hm o)
  let gap (o) := (j o).succ.castSucc
  let D := Finset.univ.filter fun σ : Perm N => T.s.IsSimpleWalk (starLast star σ)
  have hbound := card_projected_words H hh (by omega) D (B w ∪ B (-w)) gap
    (fun σ hσ => by
      simpa only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using
        projected_ballot T star hk hh σ hd (Finset.mem_filter.mp hσ).2)
    (fun σ hσ => mixed_gap_empty T star hk hh σ hd (Finset.mem_filter.mp hσ).2
      (j _) (Classical.choose_spec (hm _)))
  let b := N - (q + 1)
  have hqN : q + 1 ≤ N := hh ▸ H.card_le_univ.trans_eq (Fintype.card_fin N)
  have hN : N - 1 = q + b := by dsimp [b]; omega
  change D.card ≤ _
  apply hbound.trans
  apply (Nat.mul_le_mul_right _ hcard).trans
  change 2 * q.factorial * (b.factorial * (q + 1 + b - 1).choose b) ≤ _
  rw [show q + 1 + b - 1 = q + b by omega, hN, ← starParking_factorial_capacity q b]
  exact le_of_eq (by ring)

/-- A single B weight larger than the common ray mass minus each original A and C weight
suffices for the sharp probability upper bound, at every population and with arbitrary ties. -/
theorem treatProb_le_of_one_dominant {n : ℕ} (hn : 3 ≤ n) (T : ThreeRayList n)
    (star : Fin n) (hk : T.ray star = .B) (ha : ∃ a, T.ray a = .A) (hc : ∃ c, T.ray c = .C)
    (hd : ∀ i, T.ray i = .A ∨ T.ray i = .C → T.rayWeight .B - T.w star < T.w i) :
    T.s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  obtain _ | N := n
  · omega
  apply treatProb_le_of_card_start_zero hn T.s star
  apply le_trans _ (residual_bound T star hk ha hc hd)
  let e := @Equiv.Perm.decomposeFin N
  have fst (π : Perm (N + 1)) : (e π).1 = π 0 := by
    have h := Equiv.Perm.decomposeFin_symm_apply_zero (e π).1 (e π).2
    change e.symm (e π) 0 = (e π).1 at h
    rw [e.symm_apply_apply] at h
    exact h.symm
  apply Finset.card_le_card_of_injOn (fun π : Perm (N + 1) => (e π).2)
  · intro π hπ
    obtain ⟨hr, hs⟩ := (Finset.mem_filter.mp hπ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hr' : (e π).1 = star := (fst π).trans hr
    have he : e.symm (star, (e π).2) = π := by rw [← hr']; exact e.symm_apply_apply π
    change T.s.IsSimpleWalk (e.symm (star, (e π).2) * cyclicShift _)
    rw [he, T.s.isSimpleWalk_comp_cyclicShift]
    exact hs
  · intro π hπ τ hτ he
    apply e.injective
    apply Prod.ext _ he
    rw [fst, fst]
    exact (Finset.mem_filter.mp hπ).2.1.trans (Finset.mem_filter.mp hτ).2.1.symm

end Rwd.ThreeRay.ThreeRayList
