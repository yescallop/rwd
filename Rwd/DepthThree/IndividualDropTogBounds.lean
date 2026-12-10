/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropTog

/-!
# Individual-Drop Together-Placement Bounds (Lemmas 2, 3, 4)

This module proves the three together-placement structural bounds for `NormIndDrop m` (`m ≥ 6`):

1. **Horizontal reflection `NormIndDrop.reflectX`** `(x, y) ↦ (-x, y)`, which swaps
   `IsTogLeft ↔ IsTogRight` and `IsSepLeft ↔ IsSepRight`, turning every Right-valid bound into a
   3-line corollary of the Left-valid proof.
2. **Lemma 2 (`tog_valid_le_four`, `tog_classify_ge_three`)**: every together placement has at most
   4 valid slots, and whenever it has `≥ 3` valid slots, they are either all `IsTogLeft` or all
   `IsTogRight`, all inside `W₅`, falling into Type I-R, Type I-L, or Type II.
3. **Lemma 3 (`typeIR_sep_le_one`, `typeIL_sep_le_one`, `typeIR_typeIL_collision_zero`)**: exact
   1-to-1 cancellation of Type I excess against adjacent separated placements, plus collision zero.
4. **Lemma 4 (`typeII_gap_unique_left`, `typeII_gap_unique_right`)**: at most 1 Left-Type II gap
   and at most 1 Right-Type II gap for every residual order `σ`.
-/

@[expose] public section

namespace Rwd

namespace IndividualDropTogBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog

/-! ### Section 1: Horizontal Reflection `NormIndDrop.reflectX` & Symmetry Bridges -/

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `Plane`. -/
def reflectXEquiv : Plane ≃ₗ[ℝ] Plane where
  toFun p := (-p.1, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp [mul_neg]
  invFun p := (-p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp] lemma reflectXEquiv_apply (p : Plane) : reflectXEquiv p = (-p.1, p.2) := rfl

/-- Horizontally reflected `NormIndDrop m` (`(x, y) ↦ (-x, y)`). -/
def _root_.Rwd.IndividualDropModel.NormIndDrop.reflectX {m : ℕ} (T : NormIndDrop m) :
    NormIndDrop m where
  hm := T.hm
  s := T.s.mapLinear reflectXEquiv
  hu_x := by simpa [StepList.mapLinear] using T.hu_x
  hu_y := by simpa [StepList.mapLinear] using T.hu_y
  ht1_y := by simpa [StepList.mapLinear] using T.ht1_y
  ht2_y := by simpa [StepList.mapLinear] using T.ht2_y
  hrise j hj := by simpa [StepList.mapLinear] using T.hrise j hj
  hdist i j hij := by
    simp only [StepList.mapLinear, reflectXEquiv_apply, slope, neg_div]
    intro heq
    exact T.hdist i j hij (by unfold slope; linarith)
  hsubsum_x S hSne hSsub := by
    simp only [StepList.mapLinear, reflectXEquiv_apply, Finset.sum_neg_distrib, ne_eq, neg_eq_zero]
    exact T.hsubsum_x S hSne hSsub
  hnotDepth2 := by
    rw [StepList.hasClosedDepthTwo_mapLinear]
    exact T.hnotDepth2

@[simp] lemma reflectX_steps {m : ℕ} (T : NormIndDrop m) (i : Fin (m + 3)) :
    T.reflectX.s.steps i = (-(T.s.steps i).1, (T.s.steps i).2) := rfl

lemma reflectX_slope {m : ℕ} (T : NormIndDrop m) (i : Fin (m + 3)) :
    slope (T.reflectX.s.steps i) = -slope (T.s.steps i) := by
  simp [slope, neg_div]

@[simp] lemma reflectX_resStep {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    resStep T.reflectX σ pl k = (-(resStep T σ pl k).1, (resStep T σ pl k).2) := rfl

lemma reflectX_resStep_slope {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    slope (resStep T.reflectX σ pl k) = -slope (resStep T σ pl k) := by
  simp [slope, neg_div]

lemma reflectX_cycVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : ℕ) :
    cycVert T.reflectX σ pl k = (-(cycVert T σ pl k).1, (cycVert T σ pl k).2) := by
  unfold cycVert
  ext
  · simp [Prod.fst_sum, Finset.sum_neg_distrib]
  · simp [Prod.snd_sum]

lemma reflectX_liftVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    liftVert T.reflectX σ pl z = (-(liftVert T σ pl z).1, (liftVert T σ pl z).2) := by
  unfold liftVert
  rw [reflectX_cycVert]
  have hH : T.reflectX.H = T.H := rfl
  rw [hH]
  ext <;> simp

lemma reflectX_inSlab {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) (r : ℕ) :
    inSlab T.reflectX σ pl k r ↔ inSlab T σ pl k r := by
  unfold inSlab
  simp only [reflectX_liftVert]

lemma reflectX_validSlots {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) :
    validSlots T.reflectX σ pl = validSlots T σ pl := by
  ext k
  simp only [validSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  exact T.s.isSimpleWalk_mapLinear reflectXEquiv (rawInsertPerm σ pl k)

lemma isTogRight_iff_isTogLeft_reflectX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2)) :
    IsTogRight T σ g ord k ↔ IsTogLeft T.reflectX σ g ord k := by
  unfold IsTogRight IsTogLeft
  rw [reflectX_validSlots]
  simp only [reflectX_liftVert, neg_lt_neg_iff]

lemma isSepRight_iff_isSepLeft_reflectX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    IsSepRight T σ pl k ↔ IsSepLeft T.reflectX σ pl k := by
  unfold IsSepRight IsSepLeft
  rw [reflectX_validSlots]
  simp only [reflectX_inSlab, reflectX_liftVert, neg_lt_neg_iff]

lemma tog_U_comp_v3_of_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = -1 ∨ d = 1 ∨ d = 2)
    (hR : IsTogRight T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g + d)).1 <
      (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
  have h := tog_U_comp_v3_of_left T.reflectX σ g ord hd
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR)
  simp only [reflectX_liftVert, neg_lt_neg_iff] at h
  exact h

lemma tog_U_comp_vm1_of_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = 3)
    (hR : IsTogRight T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g + d)).1 <
      (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
  have h := tog_U_comp_vm1_of_left T.reflectX σ g ord hd
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR)
  simp only [reflectX_liftVert, neg_lt_neg_iff] at h
  exact h

/-- **`v₁` Slope Condition (Right-valid)**: mirror of `tog_v1_slope_left`. -/
lemma tog_v1_slope_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hR : IsTogRight T σ g ord (vSlot g 1)) :
    slope (resStep T σ (togPl g ord) (modFin m (togP g - 1))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g))) ∧
    slope (resStep T σ (togPl g ord) (modFin m (togP g + 1))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g + 2))) := by
  have h := tog_v1_slope_left T.reflectX σ g ord
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR)
  simp only [reflectX_resStep_slope, neg_lt_neg_iff] at h
  exact h

/-! ### Section 2: `W₅` Local Geometry & 1D-IVT Crossing Helpers -/

/-- The `y`-orderings among `v_{-2}, v_{-1}, v_0, v_1, v_2, v_3, v_4` in a together placement. -/
lemma tog_y_order {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    let V := liftVert T σ (togPl g ord)
    let p := togP g
    (V (p - 2)).2 < (V (p - 1)).2 ∧
    (V (p - 1)).2 < (V (p + 1)).2 ∧
    (V (p + 1)).2 < (V p).2 ∧
    (V (p + 2)).2 < (V (p + 1)).2 ∧
    (V (p - 2)).2 < (V (p + 2)).2 ∧
    (V (p + 1)).2 < (V (p + 3)).2 ∧
    (V p).2 < (V (p + 4)).2 := by
  set pl := togPl g ord
  set p := togP g
  have hm := T.hm
  have hr_m2 : isRise σ pl (p - 2) := by
    have : modFin m (p - 2) = modFin m (p + ((m : ℕ) : ℤ)) := by
      apply Fin.ext
      change ((p - 2) % ((m + 2 : ℕ) : ℤ)).toNat = ((p + ((m : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show p + ((m : ℕ) : ℤ) = (p - 2) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.add_emod_right]
    unfold isRise; rw [resIdx_congr_modFin σ pl this]
    exact tog_isRise_of_range σ g ord (by omega) (by omega)
  have hr_m1 : isRise σ pl (p - 1) := by
    have : modFin m (p - 1) = modFin m (p + ((m + 1 : ℕ) : ℤ)) := by
      apply Fin.ext
      change ((p - 1) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((p + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show p + ((m + 1 : ℕ) : ℤ) = (p - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.add_emod_right]
    unfold isRise; rw [resIdx_congr_modFin σ pl this]
    exact tog_isRise_of_range σ g ord (by omega) le_rfl
  have hd0 : isDrop σ pl p := tog_isDrop_zero σ g ord
  have hd1 : isDrop σ pl (p + 1) := tog_isDrop_one σ g ord
  have hr2 : isRise σ pl (p + 2) := tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)
  have hr3 : isRise σ pl (p + 3) := tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
  have hym2 := resStep_y_of_isRise T σ pl _ hr_m2
  have hym1 := resStep_y_of_isRise T σ pl _ hr_m1
  have hy0n := resStep_y_neg_of_isDrop T σ pl _ hd0
  have hy1n := resStep_y_neg_of_isDrop T σ pl _ hd1
  have hy0b : -(resStep T σ pl (modFin m p)).2 ≤ max T.δ₁ T.δ₂ := by
    rcases resStep_y_of_isDrop T σ pl _ hd0 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hy1b : -(resStep T σ pl (modFin m (p + 1))).2 ≤ max T.δ₁ T.δ₂ := by
    rcases resStep_y_of_isDrop T σ pl _ hd1 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hy2 := resStep_y_of_isRise T σ pl _ hr2
  have hy3 := resStep_y_of_isRise T σ pl _ hr3
  have hmax : 0 < max T.δ₁ T.δ₂ := lt_max_iff.mpr (Or.inl T.δ₁_pos)
  have hs_m2 : liftVert T σ pl (p - 1) = liftVert T σ pl (p - 2) +
      resStep T σ pl (modFin m (p - 2)) := by
    rw [show p - 1 = (p - 2) + 1 by ring, liftVert_succ]
  have hs_m1 : liftVert T σ pl p = liftVert T σ pl (p - 1) +
      resStep T σ pl (modFin m (p - 1)) := by
    simpa [sub_add_cancel] using liftVert_succ T σ pl (p - 1)
  have hs_0 : liftVert T σ pl (p + 1) = liftVert T σ pl p +
      resStep T σ pl (modFin m p) := liftVert_succ T σ pl p
  have hs_1 : liftVert T σ pl (p + 2) = liftVert T σ pl (p + 1) +
      resStep T σ pl (modFin m (p + 1)) := by
    rw [show p + 2 = (p + 1) + 1 by ring, liftVert_succ]
  have hs_2 : liftVert T σ pl (p + 3) = liftVert T σ pl (p + 2) +
      resStep T σ pl (modFin m (p + 2)) := by
    rw [show p + 3 = (p + 2) + 1 by ring, liftVert_succ]
  have hs_3 : liftVert T σ pl (p + 4) = liftVert T σ pl (p + 3) +
      resStep T σ pl (modFin m (p + 3)) := by
    rw [show p + 4 = (p + 3) + 1 by ring, liftVert_succ]
  have e1 := congrArg Prod.snd hs_m2
  have e2 := congrArg Prod.snd hs_m1
  have e3 := congrArg Prod.snd hs_0
  have e4 := congrArg Prod.snd hs_1
  have e5 := congrArg Prod.snd hs_2
  have e6 := congrArg Prod.snd hs_3
  simp only [Prod.snd_add] at e1 e2 e3 e4 e5 e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `vSlot g (-1)` and `vSlot g 3` cannot both be `IsTogLeft`. -/
lemma not_togLeft_vm1_and_v3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hm1 : IsTogLeft T σ g ord (vSlot g (-1)))
    (h3 : IsTogLeft T σ g ord (vSlot g 3)) : False := by
  have h1 := tog_U_comp_v3_of_left T σ g ord (d := -1) (Or.inl rfl) hm1
  have h2 := tog_U_comp_vm1_of_left T σ g ord (d := 3) (Or.inr (Or.inr rfl)) h3
  have heq : togP g + (-1 : ℤ) = togP g - 1 := by ring
  rw [heq] at h1
  linarith

/-- `v_{-2}` and `v_4` belong to `remoteU g`. -/
lemma vSlot_m2_mem_remoteU {m : ℕ} [NeZero m] (T : NormIndDrop m) (g : Fin m) :
    vSlot g (-2) ∈ remoteU g := by
  have hm := T.hm
  unfold remoteU vSlot
  rw [Finset.mem_image]
  refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  apply Fin.ext
  change ((togP g + (m : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
    ((togP g + -2) % ((m + 2 : ℕ) : ℤ)).toNat
  rw [show togP g + (m : ℤ) = (togP g + -2) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    Int.add_emod_right]

lemma vSlot_4_mem_remoteU {m : ℕ} [NeZero m] (T : NormIndDrop m) (g : Fin m) :
    vSlot g 4 ∈ remoteU g := by
  have hm := T.hm
  unfold remoteU vSlot
  rw [Finset.mem_image]
  exact ⟨4, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩

/-- Distinctness of `vSlot g d₁` and `vSlot g d₂` when `|d₁ - d₂| < m + 2`. -/
lemma vSlot_ne_of_sub_lt {m : ℕ} [NeZero m] (T : NormIndDrop m) (g : Fin m)
    {d₁ d₂ : ℤ} (hne : d₁ ≠ d₂) (hlt : |d₁ - d₂| < ((m + 2 : ℕ) : ℤ)) :
    vSlot g d₁ ≠ vSlot g d₂ := by
  intro heq
  have hm := T.hm
  have hm' : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
  have heq' : (togP g + d₁) % ((m + 2 : ℕ) : ℤ) = (togP g + d₂) % ((m + 2 : ℕ) : ℤ) :=
    (modFin_eq_iff _ _).mp heq
  have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (d₁ - d₂) := by
    have : d₁ - d₂ = (togP g + d₁) - (togP g + d₂) := by ring
    rw [this]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq', sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  have hq0 : q = 0 := by
    rcases lt_trichotomy q 0 with hlt' | rfl | hgt'
    · have : q ≤ -1 := by omega
      have h1 : |d₁ - d₂| = -(d₁ - d₂) := abs_of_neg (by nlinarith)
      nlinarith
    · rfl
    · have : 1 ≤ q := by omega
      have h1 : |d₁ - d₂| = d₁ - d₂ := abs_of_pos (by nlinarith)
      nlinarith
  rw [hq0, mul_zero] at hq
  exact hne (sub_eq_zero.mp hq)

/-- If two edges `a, b ∈ [-2, 3]` with `a + 2 ≤ b` intersect in the unshifted lift `liftVert`,
then every slot `k` NOT strictly between `a` and `b` (i.e. `∀ d ∈ (a, b], k ≠ vSlot g d`)
is invalid. -/
lemma tog_not_valid_of_local_edge_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    {a b : ℤ} (ha : -2 ≤ a) (hb : b ≤ 3) (hab : a + 2 ≤ b)
    (hcross : ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                    (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
      z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                    (liftVert T σ (togPl g ord) (togP g + b + 1)))
    (k : Fin (m + 2))
    (hk : ∀ d : ℤ, a < d → d ≤ b → k ≠ vSlot g d) :
    k ∉ validSlots T σ (togPl g ord) := by
  intro hval
  set pl := togPl g ord
  set p := togP g
  have hm := T.hm
  let N : ℤ := ((m + 2 : ℕ) : ℤ)
  have hNpos : 0 < N := by positivity
  let raZ : ℤ := (p + a - (k.val : ℤ)) % N
  have hra_nonneg : 0 ≤ raZ := Int.emod_nonneg _ hNpos.ne'
  have hra_lt : raZ < N := Int.emod_lt_of_pos _ hNpos
  have hba_pos : 0 < b - a := by omega
  have hba_lt : b - a ≤ 5 := by omega
  have hrb_lt : raZ + (b - a) < N := by
    by_contra hge
    push Not at hge
    let d : ℤ := a + (N - raZ)
    have hd1 : a < d := by omega
    have hd2 : d ≤ b := by omega
    apply hk d hd1 hd2
    apply Fin.ext
    change k.val = ((p + d) % N).toNat
    have hmod : (p + d) % N = (k.val : ℤ) := by
      have h1 : p + d = (k.val : ℤ) + ((p + a - (k.val : ℤ)) - raZ) + N := by
        dsimp only [d]; ring
      have hdiv : N ∣ ((p + a - (k.val : ℤ)) - raZ) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      rcases hdiv with ⟨q, hq⟩
      rw [h1, hq, show (k.val : ℤ) + N * q + N = (k.val : ℤ) + N * (q + 1) by ring,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    exact (Int.toNat_natCast k.val).symm
  let r₁ : ℕ := raZ.toNat
  let r₂ : ℕ := (raZ + (b - a)).toNat
  have hr₁_eq : (r₁ : ℤ) = raZ := Int.toNat_of_nonneg hra_nonneg
  have hr₂_eq : (r₂ : ℤ) = raZ + (b - a) := Int.toNat_of_nonneg (by omega)
  have hr₁₂ : r₁ + 2 ≤ r₂ := by omega
  have hr₂_lt : r₂ < m + 2 := by omega
  have hdiv : N ∣ ((k.val : ℤ) + raZ - (p + a)) := by
    have : (k.val : ℤ) + raZ - (p + a) = raZ - (p + a - (k.val : ℤ)) := by ring
    rw [this]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  have hshift_a : (k.val : ℤ) + (r₁ : ℕ) = (p + a) + ((m + 2 : ℕ) : ℤ) * q := by
    rw [hr₁_eq]; dsimp only [N] at hq; linarith
  have hshift_b : (k.val : ℤ) + (r₂ : ℕ) = (p + b) + ((m + 2 : ℕ) : ℤ) * q := by
    rw [hr₂_eq]; dsimp only [N] at hq; linarith
  rcases hcross with ⟨z, hza, hzb⟩
  apply valid_no_cross_edges T σ pl k hval (r₁ := r₁) (r₂ := r₂) hr₁₂ hr₂_lt
  refine ⟨(z.1, z.2 + (q : ℝ) * T.H), ?_, ?_⟩
  · have h1 : liftVert T σ pl ((k.val : ℤ) + (r₁ : ℕ)) =
        liftVert T σ pl (p + a) + (0, (q : ℝ) * T.H) := by
      rw [hshift_a, liftVert_add_mul_period]
    have h2 : liftVert T σ pl ((k.val : ℤ) + (r₁ : ℕ) + 1) =
        liftVert T σ pl (p + a + 1) + (0, (q : ℝ) * T.H) := by
      rw [show (k.val : ℤ) + (r₁ : ℕ) + 1 = (p + a + 1) + ((m + 2 : ℕ) : ℤ) * q by linarith,
        liftVert_add_mul_period]
    rw [h1, h2]
    rcases hza with ⟨s, t, hs, ht, hst, hzt⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h1x := congrArg Prod.fst hzt
    have h1y := congrArg Prod.snd hzt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hc : (s + t) * ((q : ℝ) * T.H) = (q : ℝ) * T.H := by rw [hst, one_mul]
      linarith [show s * ((liftVert T σ pl (p + a)).2 + (q : ℝ) * T.H) +
          t * ((liftVert T σ pl (p + a + 1)).2 + (q : ℝ) * T.H) =
          (s * (liftVert T σ pl (p + a)).2 + t * (liftVert T σ pl (p + a + 1)).2) +
          (s + t) * ((q : ℝ) * T.H) by ring]
  · have h1 : liftVert T σ pl ((k.val : ℤ) + (r₂ : ℕ)) =
        liftVert T σ pl (p + b) + (0, (q : ℝ) * T.H) := by
      rw [hshift_b, liftVert_add_mul_period]
    have h2 : liftVert T σ pl ((k.val : ℤ) + (r₂ : ℕ) + 1) =
        liftVert T σ pl (p + b + 1) + (0, (q : ℝ) * T.H) := by
      rw [show (k.val : ℤ) + (r₂ : ℕ) + 1 = (p + b + 1) + ((m + 2 : ℕ) : ℤ) * q by linarith,
        liftVert_add_mul_period]
    rw [h1, h2]
    rcases hzb with ⟨s, t, hs, ht, hst, hzt⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h1x := congrArg Prod.fst hzt
    have h1y := congrArg Prod.snd hzt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hc : (s + t) * ((q : ℝ) * T.H) = (q : ℝ) * T.H := by rw [hst, one_mul]
      linarith [show s * ((liftVert T σ pl (p + b)).2 + (q : ℝ) * T.H) +
          t * ((liftVert T σ pl (p + b + 1)).2 + (q : ℝ) * T.H) =
          (s * (liftVert T σ pl (p + b)).2 + t * (liftVert T σ pl (p + b + 1)).2) +
          (s + t) * ((q : ℝ) * T.H) by ring]

/-- 1D-IVT segment intersection on a shared vertical sub-interval `[yLo, yHi]`. -/
lemma seg_cross_on_interval {p₁ p₂ q₁ q₂ : Plane} {yLo yHi : ℝ}
    (hy : yLo < yHi)
    (hp1 : p₁.2 ≤ yLo) (hp2 : yHi ≤ p₂.2)
    (hq1 : q₁.2 ≤ yLo) (hq2 : yHi ≤ q₂.2)
    (hstr : (segXAt p₁ p₂ yLo ≤ segXAt q₁ q₂ yLo ∧ segXAt q₁ q₂ yHi ≤ segXAt p₁ p₂ yHi) ∨
            (segXAt q₁ q₂ yLo ≤ segXAt p₁ p₂ yLo ∧ segXAt p₁ p₂ yHi ≤ segXAt q₁ q₂ yHi)) :
    ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ q₁ q₂ := by
  let a : Plane := (segXAt p₁ p₂ yLo, yLo)
  let b : Plane := (segXAt p₁ p₂ yHi, yHi)
  have ha : a ∈ segment ℝ p₁ p₂ := segXAt_mem_segment hp1 (by linarith) (by linarith)
  have hb : b ∈ segment ℝ p₁ p₂ := segXAt_mem_segment (by linarith) hp2 (by linarith)
  obtain ⟨z, hzab, hzq⟩ := seg_cross_of_x_le_ge (p₁ := a) (p₂ := b) (q₁ := q₁) (q₂ := q₂)
    hy hq1 hq2 hstr
  refine ⟨z, ?_, hzq⟩
  rcases hzab with ⟨u, v, hu, hv, huv, rfl⟩
  rcases ha with ⟨s₁, t₁, hs₁, ht₁, hst₁, haeq⟩
  rcases hb with ⟨s₂, t₂, hs₂, ht₂, hst₂, hbeq⟩
  refine ⟨u * s₁ + v * s₂, u * t₁ + v * t₂, by positivity, by positivity, by nlinarith, ?_⟩
  rw [← haeq, ← hbeq]
  ext <;> simp <;> ring

/-- Piecewise-linear `x`-coordinate of the left rise pair `R_{i-1} ∪ R_i` (`v_{-2} → v_{-1} → v_0`)
at height `y`. -/
noncomputable def leftRiseX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (y : ℝ) : ℝ :=
  let V := liftVert T σ (togPl g ord)
  let p := togP g
  if y ≤ (V (p - 1)).2 then segXAt (V (p - 2)) (V (p - 1)) y
  else segXAt (V (p - 1)) (V p) y

/-- Piecewise-linear `x`-coordinate of the right rise pair `R_{i+1} ∪ R_{i+2}`
(`v_2 → v_3 → v_4`) at height `y`. -/
noncomputable def rightRiseX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (y : ℝ) : ℝ :=
  let V := liftVert T σ (togPl g ord)
  let p := togP g
  if y ≤ (V (p + 3)).2 then segXAt (V (p + 2)) (V (p + 3)) y
  else segXAt (V (p + 3)) (V (p + 4)) y

lemma leftRiseX_of_le {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {y : ℝ}
    (hy : y ≤ (liftVert T σ (togPl g ord) (togP g - 1)).2) :
    leftRiseX T σ g ord y =
      segXAt (liftVert T σ (togPl g ord) (togP g - 2))
             (liftVert T σ (togPl g ord) (togP g - 1)) y := by
  unfold leftRiseX; exact ite_eq_left_iff.mpr (fun h => absurd hy h)

lemma leftRiseX_of_ge {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {y : ℝ}
    (hy : (liftVert T σ (togPl g ord) (togP g - 1)).2 ≤ y) :
    leftRiseX T σ g ord y =
      segXAt (liftVert T σ (togPl g ord) (togP g - 1))
             (liftVert T σ (togPl g ord) (togP g)) y := by
  by_cases heq : y = (liftVert T σ (togPl g ord) (togP g - 1)).2
  · rw [heq, leftRiseX_of_le T σ g ord le_rfl]
    have hlt := (tog_y_order T σ g ord).1
    unfold segXAt
    have hne : (liftVert T σ (togPl g ord) (togP g - 1)).2 -
        (liftVert T σ (togPl g ord) (togP g - 2)).2 ≠ 0 := by linarith
    field_simp [hne]; ring
  · unfold leftRiseX
    exact ite_eq_right_iff.mpr (fun h => absurd (le_antisymm h hy) heq)

lemma rightRiseX_of_le {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {y : ℝ}
    (hy : y ≤ (liftVert T σ (togPl g ord) (togP g + 3)).2) :
    rightRiseX T σ g ord y =
      segXAt (liftVert T σ (togPl g ord) (togP g + 2))
             (liftVert T σ (togPl g ord) (togP g + 3)) y := by
  unfold rightRiseX; exact ite_eq_left_iff.mpr (fun h => absurd hy h)

lemma rightRiseX_of_ge {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {y : ℝ}
    (hy : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤ y) :
    rightRiseX T σ g ord y =
      segXAt (liftVert T σ (togPl g ord) (togP g + 3))
             (liftVert T σ (togPl g ord) (togP g + 4)) y := by
  by_cases heq : y = (liftVert T σ (togPl g ord) (togP g + 3)).2
  · rw [heq, rightRiseX_of_le T σ g ord le_rfl]
    have hyo := tog_y_order T σ g ord
    unfold segXAt
    have hne : (liftVert T σ (togPl g ord) (togP g + 3)).2 -
        (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by
      linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1]
    field_simp [hne]; ring
  · unfold rightRiseX
    exact ite_eq_right_iff.mpr (fun h => absurd (le_antisymm h hy) heq)

lemma reflectX_leftRiseX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (y : ℝ) :
    leftRiseX T.reflectX σ g ord y = -leftRiseX T σ g ord y := by
  unfold leftRiseX segXAt
  simp only [reflectX_liftVert]
  split_ifs <;> ring

lemma reflectX_rightRiseX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (y : ℝ) :
    rightRiseX T.reflectX σ g ord y = -rightRiseX T σ g ord y := by
  unfold rightRiseX segXAt
  simp only [reflectX_liftVert]
  split_ifs <;> ring

lemma leftRiseX_at_vm1 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 =
      (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
  rw [leftRiseX_of_ge T σ g ord le_rfl]; simp [segXAt]

lemma leftRiseX_at_v0 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 =
      (liftVert T σ (togPl g ord) (togP g)).1 := by
  have hy := tog_y_order T σ g ord
  rw [leftRiseX_of_ge T σ g ord (by linarith [hy.2.1, hy.2.2.1])]
  unfold segXAt
  have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
      (liftVert T σ (togPl g ord) (togP g - 1)).2 ≠ 0 := by linarith [hy.2.1, hy.2.2.1]
  field_simp [hne]; ring

lemma rightRiseX_at_v2 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 2)).2 =
      (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
  have hy := tog_y_order T σ g ord
  rw [rightRiseX_of_le T σ g ord (by linarith [hy.2.2.2.1, hy.2.2.2.2.2.1])]; simp [segXAt]

lemma rightRiseX_at_v3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2 =
      (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
  rw [rightRiseX_of_ge T σ g ord le_rfl]; simp [segXAt]

/-- If `leftRiseX` and a segment `q₁ → q₂` straddle each other on `[yLo, yHi] ⊆ [y_{-2}, y_0]`,
then one of `R_{i-1}` (`a = -2`) or `R_i` (`a = -1`) intersects `segment ℝ q₁ q₂`. -/
lemma leftRise_cross_seg {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    {q₁ q₂ : Plane} {yLo yHi : ℝ}
    (hy : yLo < yHi)
    (hlo : (liftVert T σ (togPl g ord) (togP g - 2)).2 ≤ yLo)
    (hhi : yHi ≤ (liftVert T σ (togPl g ord) (togP g)).2)
    (hq1 : q₁.2 ≤ yLo) (hq2 : yHi ≤ q₂.2)
    (hstr : (leftRiseX T σ g ord yLo ≤ segXAt q₁ q₂ yLo ∧
             segXAt q₁ q₂ yHi ≤ leftRiseX T σ g ord yHi) ∨
            (segXAt q₁ q₂ yLo ≤ leftRiseX T σ g ord yLo ∧
             leftRiseX T σ g ord yHi ≤ segXAt q₁ q₂ yHi)) :
    ∃ a : ℤ, (a = -2 ∨ a = -1) ∧
      ∃ z : Plane, z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                                 (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
                   z ∈ segment ℝ q₁ q₂ := by
  have hm2a : togP g + (-2 : ℤ) + 1 = togP g - 1 := by ring
  have hm2b : togP g + (-2 : ℤ) = togP g - 2 := by ring
  have hm1a : togP g + (-1 : ℤ) + 1 = togP g := by ring
  have hm1b : togP g + (-1 : ℤ) = togP g - 1 := by ring
  by_cases h1 : yHi ≤ (liftVert T σ (togPl g ord) (togP g - 1)).2
  · refine ⟨-2, Or.inl rfl, ?_⟩
    rw [leftRiseX_of_le T σ g ord (by linarith), leftRiseX_of_le T σ g ord h1] at hstr
    rw [hm2a, hm2b]
    exact seg_cross_on_interval hy hlo h1 hq1 hq2 hstr
  · by_cases h2 : (liftVert T σ (togPl g ord) (togP g - 1)).2 ≤ yLo
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [leftRiseX_of_ge T σ g ord h2, leftRiseX_of_ge T σ g ord (by linarith)] at hstr
      rw [hm1a, hm1b]
      exact seg_cross_on_interval hy h2 hhi hq1 hq2 hstr
    · push Not at h1 h2
      rw [leftRiseX_of_le T σ g ord h2.le, leftRiseX_of_ge T σ g ord h1.le] at hstr
      have hym1_lo : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
          (liftVert T σ (togPl g ord) (togP g - 1))
          (liftVert T σ (togPl g ord) (togP g - 1)).2 =
          (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
        rw [← leftRiseX_of_le T σ g ord le_rfl, leftRiseX_at_vm1]
      have hym1_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 1))
          (liftVert T σ (togPl g ord) (togP g))
          (liftVert T σ (togPl g ord) (togP g - 1)).2 =
          (liftVert T σ (togPl g ord) (togP g - 1)).1 := by simp [segXAt]
      rcases hstr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases hmid : (liftVert T σ (togPl g ord) (togP g - 1)).1 ≤
            segXAt q₁ q₂ (liftVert T σ (togPl g ord) (togP g - 1)).2
        · refine ⟨-1, Or.inr rfl, ?_⟩
          rw [hm1a, hm1b]
          exact seg_cross_on_interval h1 le_rfl hhi (by linarith) hq2
            (Or.inl ⟨by rw [hym1_hi]; exact hmid, hb⟩)
        · refine ⟨-2, Or.inl rfl, ?_⟩
          rw [hm2a, hm2b]
          exact seg_cross_on_interval h2 hlo le_rfl hq1 (by linarith)
            (Or.inl ⟨ha, by rw [hym1_lo]; linarith⟩)
      · by_cases hmid : segXAt q₁ q₂ (liftVert T σ (togPl g ord) (togP g - 1)).2 ≤
            (liftVert T σ (togPl g ord) (togP g - 1)).1
        · refine ⟨-1, Or.inr rfl, ?_⟩
          rw [hm1a, hm1b]
          exact seg_cross_on_interval h1 le_rfl hhi (by linarith) hq2
            (Or.inr ⟨by rw [hym1_hi]; exact hmid, hb⟩)
        · refine ⟨-2, Or.inl rfl, ?_⟩
          rw [hm2a, hm2b]
          exact seg_cross_on_interval h2 hlo le_rfl hq1 (by linarith)
            (Or.inr ⟨ha, by rw [hym1_lo]; linarith⟩)

/-- Symmetric version of `leftRise_cross_seg` for `rightRiseX` (`R_{i+1} ∪ R_{i+2}`). -/
lemma rightRise_cross_seg {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    {q₁ q₂ : Plane} {yLo yHi : ℝ}
    (hy : yLo < yHi)
    (hlo : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤ yLo)
    (hhi : yHi ≤ (liftVert T σ (togPl g ord) (togP g + 4)).2)
    (hq1 : q₁.2 ≤ yLo) (hq2 : yHi ≤ q₂.2)
    (hstr : (rightRiseX T σ g ord yLo ≤ segXAt q₁ q₂ yLo ∧
             segXAt q₁ q₂ yHi ≤ rightRiseX T σ g ord yHi) ∨
            (segXAt q₁ q₂ yLo ≤ rightRiseX T σ g ord yLo ∧
             rightRiseX T σ g ord yHi ≤ segXAt q₁ q₂ yHi)) :
    ∃ b : ℤ, (b = 2 ∨ b = 3) ∧
      ∃ z : Plane, z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                                 (liftVert T σ (togPl g ord) (togP g + b + 1)) ∧
                   z ∈ segment ℝ q₁ q₂ := by
  have h2a : togP g + (2 : ℤ) + 1 = togP g + 3 := by ring
  have h3a : togP g + (3 : ℤ) + 1 = togP g + 4 := by ring
  by_cases h1 : yHi ≤ (liftVert T σ (togPl g ord) (togP g + 3)).2
  · refine ⟨2, Or.inl rfl, ?_⟩
    rw [rightRiseX_of_le T σ g ord (by linarith), rightRiseX_of_le T σ g ord h1] at hstr
    rw [h2a]
    exact seg_cross_on_interval hy hlo h1 hq1 hq2 hstr
  · by_cases h2 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤ yLo
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [rightRiseX_of_ge T σ g ord h2, rightRiseX_of_ge T σ g ord (by linarith)] at hstr
      rw [h3a]
      exact seg_cross_on_interval hy h2 hhi hq1 hq2 hstr
    · push Not at h1 h2
      rw [rightRiseX_of_le T σ g ord h2.le, rightRiseX_of_ge T σ g ord h1.le] at hstr
      have hy3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 3))
          (liftVert T σ (togPl g ord) (togP g + 3)).2 =
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
        rw [← rightRiseX_of_le T σ g ord le_rfl, rightRiseX_at_v3]
      have hy3_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
          (liftVert T σ (togPl g ord) (togP g + 4))
          (liftVert T σ (togPl g ord) (togP g + 3)).2 =
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
      rcases hstr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases hmid : (liftVert T σ (togPl g ord) (togP g + 3)).1 ≤
            segXAt q₁ q₂ (liftVert T σ (togPl g ord) (togP g + 3)).2
        · refine ⟨3, Or.inr rfl, ?_⟩
          rw [h3a]
          exact seg_cross_on_interval h1 le_rfl hhi (by linarith) hq2
            (Or.inl ⟨by rw [hy3_hi]; exact hmid, hb⟩)
        · refine ⟨2, Or.inl rfl, ?_⟩
          rw [h2a]
          exact seg_cross_on_interval h2 hlo le_rfl hq1 (by linarith)
            (Or.inl ⟨ha, by rw [hy3_lo]; linarith⟩)
      · by_cases hmid : segXAt q₁ q₂ (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
            (liftVert T σ (togPl g ord) (togP g + 3)).1
        · refine ⟨3, Or.inr rfl, ?_⟩
          rw [h3a]
          exact seg_cross_on_interval h1 le_rfl hhi (by linarith) hq2
            (Or.inr ⟨by rw [hy3_hi]; exact hmid, hb⟩)
        · refine ⟨2, Or.inl rfl, ?_⟩
          rw [h2a]
          exact seg_cross_on_interval h2 hlo le_rfl hq1 (by linarith)
            (Or.inr ⟨ha, by rw [hy3_lo]; linarith⟩)

/-- If `leftRiseX` and `rightRiseX` straddle each other on `[yLo, yHi] ⊆ [y_2, y_0]`,
then some `a ∈ {-2, -1}` intersects some `b ∈ {2, 3}`. -/
lemma leftRise_cross_rightRise {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    {yLo yHi : ℝ} (hy : yLo < yHi)
    (hlo : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤ yLo)
    (hhi : yHi ≤ (liftVert T σ (togPl g ord) (togP g)).2)
    (hstr : (leftRiseX T σ g ord yLo ≤ rightRiseX T σ g ord yLo ∧
             rightRiseX T σ g ord yHi ≤ leftRiseX T σ g ord yHi) ∨
            (rightRiseX T σ g ord yLo ≤ leftRiseX T σ g ord yLo ∧
             leftRiseX T σ g ord yHi ≤ rightRiseX T σ g ord yHi)) :
    ∃ a b : ℤ, (a = -2 ∨ a = -1) ∧ (b = 2 ∨ b = 3) ∧
      ∃ z : Plane, z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                                 (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
                   z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                                 (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
  have hyo := tog_y_order T σ g ord
  have hloL : (liftVert T σ (togPl g ord) (togP g - 2)).2 ≤ yLo := le_trans hyo.2.2.2.2.1.le hlo
  have hhiR : yHi ≤ (liftVert T σ (togPl g ord) (togP g + 4)).2 :=
    le_trans hhi hyo.2.2.2.2.2.2.le
  by_cases h1 : yHi ≤ (liftVert T σ (togPl g ord) (togP g + 3)).2
  · rw [rightRiseX_of_le T σ g ord (by linarith), rightRiseX_of_le T σ g ord h1] at hstr
    obtain ⟨a, ha, hc⟩ := leftRise_cross_seg T σ g ord hy hloL hhi hlo h1 hstr
    exact ⟨a, 2, ha, Or.inl rfl, by simpa [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] using hc⟩
  · by_cases h2 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤ yLo
    · rw [rightRiseX_of_ge T σ g ord h2, rightRiseX_of_ge T σ g ord (by linarith)] at hstr
      obtain ⟨a, ha, hc⟩ := leftRise_cross_seg T σ g ord hy hloL hhi h2 hhiR hstr
      exact ⟨a, 3, ha, Or.inr rfl,
        by simpa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] using hc⟩
    · push Not at h1 h2
      rw [rightRiseX_of_le T σ g ord h2.le, rightRiseX_of_ge T σ g ord h1.le] at hstr
      have hy3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 3))
          (liftVert T σ (togPl g ord) (togP g + 3)).2 =
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
        rw [← rightRiseX_of_le T σ g ord le_rfl, rightRiseX_at_v3]
      have hy3_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
          (liftVert T σ (togPl g ord) (togP g + 4))
          (liftVert T σ (togPl g ord) (togP g + 3)).2 =
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
      rcases hstr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases hmid : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
            (liftVert T σ (togPl g ord) (togP g + 3)).1
        · obtain ⟨a, ha', hc⟩ := leftRise_cross_seg T σ g ord h1
            (by linarith) hhi le_rfl hhiR (Or.inl ⟨by rw [hy3_hi]; exact hmid, hb⟩)
          exact ⟨a, 3, ha', Or.inr rfl,
            by simpa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] using hc⟩
        · obtain ⟨a, ha', hc⟩ := leftRise_cross_seg T σ g ord h2
            hloL (by linarith) hlo le_rfl (Or.inl ⟨ha, by rw [hy3_lo]; linarith⟩)
          exact ⟨a, 2, ha', Or.inl rfl,
            by simpa [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] using hc⟩
      · by_cases hmid : (liftVert T σ (togPl g ord) (togP g + 3)).1 ≤
            leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2
        · obtain ⟨a, ha', hc⟩ := leftRise_cross_seg T σ g ord h1
            (by linarith) hhi le_rfl hhiR (Or.inr ⟨by rw [hy3_hi]; exact hmid, hb⟩)
          exact ⟨a, 3, ha', Or.inr rfl,
            by simpa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] using hc⟩
        · obtain ⟨a, ha', hc⟩ := leftRise_cross_seg T σ g ord h2
            hloL (by linarith) hlo le_rfl (Or.inr ⟨ha, by rw [hy3_lo]; linarith⟩)
          exact ⟨a, 2, ha', Or.inl rfl,
            by simpa [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] using hc⟩

end IndividualDropTogBounds

end Rwd

namespace Rwd.IndividualDropTogBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog

/-! ### Section 3: Rise-Path Bounds & Lemma 2 (`tog_valid_le_four`, `tog_classify_ge_three`) -/

lemma segXAt_add_y (p₁ p₂ : Plane) (y c : ℝ) :
    segXAt (p₁ + (0, c)) (p₂ + (0, c)) (y + c) = segXAt p₁ p₂ y := by
  unfold segXAt
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  ring_nf

/-- For `k = vSlot g d`, `liftVert T σ pl (k.val + r)` differs from
`liftVert T σ pl (togP g + d + r)`
by a constant vertical shift `(0, q * T.H)` independent of `r`. -/
lemma tog_vSlot_shift {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (d : ℤ) :
    ∃ q : ℤ, ∀ r : ℤ,
      liftVert T σ (togPl g ord) (((vSlot g d).val : ℤ) + r) =
        liftVert T σ (togPl g ord) (togP g + d + r) + (0, (q : ℝ) * T.H) := by
  set pl := togPl g ord
  let N : ℤ := ((m + 2 : ℕ) : ℤ)
  have hmod : ((vSlot g d).val : ℤ) % N = (togP g + d) % N := by
    have h1 := modFin_val_self (vSlot g d)
    exact (modFin_eq_iff _ _).mp h1
  have hdiv : N ∣ (((vSlot g d).val : ℤ) - (togP g + d)) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  refine ⟨q, fun r => ?_⟩
  have heq : ((vSlot g d).val : ℤ) + r = (togP g + d + r) + ((m + 2 : ℕ) : ℤ) * q := by
    dsimp only [N] at hq; linarith
  rw [heq, liftVert_add_mul_period]

/-- If `vSlot g d` (`d = 1` or `d = 2`) is `IsTogLeft`, then `leftRiseX` at `y(v_d)`
is `< x(v_d)`. -/
lemma leftRiseX_lt_of_togLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 1 ∨ d = 2)
    (hL : IsTogLeft T σ g ord (vSlot g d)) :
    leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + d)).2 <
      (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  set p := togP g
  set k := vSlot g d
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord d
  let r : ℕ := (m - d.toNat)
  have hr_eq : (r : ℤ) = (m : ℤ) - d := by rcases hd with rfl | rfl <;> omega
  have hr1 : 1 ≤ r := by rcases hd with rfl | rfl <;> omega
  have hr2 : r + 1 ≤ m := by rcases hd with rfl | rfl <;> omega
  have hmod_r : modFin m ((k.val : ℤ) + (r : ℤ)) = vSlot g (-2) := by
    have h1 := modFin_add_congr (modFin_val_self k) (r : ℤ)
    rw [h1, hr_eq]
    apply Fin.ext
    change ((p + d + ((m : ℤ) - d)) % ((m + 2 : ℕ) : ℤ)).toNat =
      ((p + -2) % ((m + 2 : ℕ) : ℤ)).toNat
    rw [show p + d + ((m : ℤ) - d) = (p + -2) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      Int.add_emod_right]
  have hslab_r : inSlab T σ pl k r := by
    apply tog_remoteU_inSlab T σ g ord k hr1 (by omega)
    rw [hmod_r]; exact vSlot_m2_mem_remoteU T g
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl (p - 2) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq (r : ℤ), hr_eq,
      show p + d + ((m : ℤ) - d) = (p - 2) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl (p - 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ),
      show p + d + ((r + 1 : ℕ) : ℤ) = (p - 1) + ((m + 2 : ℕ) : ℤ) by
        push_cast; rw [hr_eq]; ring,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_r2 : liftVert T σ pl ((k.val : ℤ) + (r + 2 : ℕ)) =
      liftVert T σ pl p + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq ((r + 2 : ℕ) : ℤ),
      show p + d + ((r + 2 : ℕ) : ℤ) = p + ((m + 2 : ℕ) : ℤ) by
        push_cast; rw [hr_eq]; ring,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + d) + (0, (q : ℝ) * T.H) := by
    simpa using hq 0
  have hshift_top : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      liftVert T σ pl (p + d) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [liftVert_add_period, hshift_k]
    ext <;> simp [pl]; ring
  have hxm2 : (liftVert T σ pl (p - 2)).1 < (liftVert T σ pl (p + d)).1 := by
    have hne : vSlot g (-2) ≠ k := by
      apply vSlot_ne_of_sub_lt T g
      · rcases hd with rfl | rfl <;> omega
      · rcases hd with rfl | rfl <;> norm_num <;> omega
    have hlt := hL.2 (vSlot g (-2)) (vSlot_m2_mem_remoteU T g) hne
    rw [liftVert_x_congr_modFin T σ pl (modFin_val_self (vSlot g (-2))),
        liftVert_x_congr_modFin T σ pl (modFin_val_self k)] at hlt
    rw [show togP g + (-2 : ℤ) = p - 2 by dsimp only [p]; ring] at hlt
    exact hlt
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hyd_gt_m2 : (liftVert T σ pl (p - 2)).2 < (liftVert T σ pl (p + d)).2 := by
    rcases hd with rfl | rfl
    · linarith [hyo.1, hyo.2.1]
    · exact hyo.2.2.2.2.1
  have hyd_lt_0 : (liftVert T σ pl (p + d)).2 < (liftVert T σ pl p).2 := by
    rcases hd with rfl | rfl
    · exact hyo.2.2.1
    · linarith [hyo.2.2.1, hyo.2.2.2.1]
  by_cases hle : (liftVert T σ pl (p + d)).2 ≤ (liftVert T σ pl (p - 1)).2
  · rw [leftRiseX_of_le T σ g ord hle]
    have hs := segXAt_same_side_of_no_cross_u_top
      (p₁ := liftVert T σ pl ((k.val : ℤ) + (r : ℕ)))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by rw [hshift_r, hshift_r1]; simp; linarith [hyo.1])
      ⟨by rw [hshift_r, hshift_top]; simp; linarith,
       by rw [hshift_r1, hshift_top]; simp; linarith⟩
      ⟨by rw [liftVert_add_period]; simp; linarith [T.H_pos], le_rfl⟩
      ⟨hslab_r.1, hslab_r.2⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 hr1 (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + (r : ℕ) + 1 = (k.val : ℤ) + (r + 1 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop_eq]⟩)
    have hlt := hs.1 (by
      rw [hshift_r, hshift_k]; simp only [Int.cast_add, Int.cast_one, Prod.fst_add, add_zero]
      exact hxm2)
    rw [hshift_r, hshift_r1, hshift_top, hshift_k] at hlt
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
    rwa [segXAt_add_y] at hlt
  · push Not at hle
    rw [leftRiseX_of_ge T σ g ord hle.le]
    have hslab_r1 : inSlab T σ pl k (r + 1) := by
      constructor
      · rw [hshift_r1, hshift_k]; simp
        have h1 := hslab_r.1
        rw [hshift_r, hshift_k] at h1; simp at h1
        linarith [hyo.1]
      · rw [hshift_r1, hshift_top]; simp; linarith
    have hxm1 : (liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ))).1 <
        (liftVert T σ pl (k.val : ℤ)).1 := by
      exact (slab_step_same_side T σ pl k hL.1 hr1 (by omega) hslab_r hslab_r1).mp
        (by rw [hshift_r, hshift_k]
            simp only [Int.cast_add, Int.cast_one, Prod.fst_add, add_zero]; exact hxm2)
    have hs := segXAt_same_side_of_no_cross_u_top
      (p₁ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 2 : ℕ)))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by rw [hshift_r1, hshift_r2]; simp; linarith [hyo.2.1, hyo.2.2.1])
      ⟨by rw [hshift_r1, hshift_top]; simp; linarith,
       by rw [hshift_r2, hshift_top]; simp; linarith⟩
      ⟨by rw [liftVert_add_period]; simp; linarith [T.H_pos], le_rfl⟩
      ⟨hslab_r1.1, hslab_r1.2⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 (r := r + 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + (r + 1 : ℕ) + 1 = (k.val : ℤ) + (r + 2 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop_eq]⟩)
    have hlt := hs.1 hxm1
    rw [hshift_r1, hshift_r2, hshift_top, hshift_k] at hlt
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
    rwa [segXAt_add_y] at hlt

/-- If `vSlot g d` (`d ∈ {-1, 0, 1}`) is `IsTogLeft` and `y(v_2) ≤ y(v_d)`, then
`rightRiseX` at `y(v_d)` is `< x(v_d)`. -/
lemma rightRiseX_lt_of_togLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hy2d : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + d)).2)
    (hL : IsTogLeft T σ g ord (vSlot g d)) :
    rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + d)).2 <
      (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  set p := togP g
  set k := vSlot g d
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  have hy34 : (liftVert T σ pl (p + 3)).2 < (liftVert T σ pl (p + 4)).2 := by
    have hr3 : isRise σ pl (p + 3) := tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
    have hpos : 0 < (resStep T σ pl (modFin m (p + 3))).2 :=
      lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (resStep_y_of_isRise T σ pl _ hr3)
    have hs := congrArg Prod.snd (liftVert_succ T σ pl (p + 3))
    rw [show p + 3 + 1 = p + 4 by ring] at hs
    simp only [Prod.snd_add] at hs; linarith
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord d
  let r : ℕ := (2 - d).toNat
  have hr_eq : (r : ℤ) = 2 - d := by rcases hd with rfl | rfl | rfl <;> rfl
  have hr1 : 1 ≤ r := by rcases hd with rfl | rfl | rfl <;> omega
  have hr2 : r + 2 ≤ m + 1 := by rcases hd with rfl | rfl | rfl <;> omega
  have hmod_r2 : modFin m ((k.val : ℤ) + ((r + 2 : ℕ) : ℤ)) = vSlot g 4 := by
    have h1 := modFin_add_congr (modFin_val_self k) ((r + 2 : ℕ) : ℤ)
    rw [h1]
    have : p + d + ((r + 2 : ℕ) : ℤ) = p + 4 := by push_cast; rw [hr_eq]; ring
    rw [this]; rfl
  have hslab_r2 : inSlab T σ pl k (r + 2) := by
    apply tog_remoteU_inSlab T σ g ord k (by omega) hr2
    rw [hmod_r2]; exact vSlot_4_mem_remoteU T g
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by
    rw [hq (r : ℤ), hr_eq, show p + d + (2 - d) = p + 2 by ring]
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ), show p + d + ((r + 1 : ℕ) : ℤ) = p + 3 by
      push_cast; rw [hr_eq]; ring]
  have hshift_r2 : liftVert T σ pl ((k.val : ℤ) + (r + 2 : ℕ)) =
      liftVert T σ pl (p + 4) + (0, (q : ℝ) * T.H) := by
    rw [hq ((r + 2 : ℕ) : ℤ), show p + d + ((r + 2 : ℕ) : ℤ) = p + 4 by
      push_cast; rw [hr_eq]; ring]
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + d) + (0, (q : ℝ) * T.H) := by
    simpa using hq 0
  have hx4 : (liftVert T σ pl (p + 4)).1 < (liftVert T σ pl (p + d)).1 := by
    have hne : vSlot g 4 ≠ k := by
      apply vSlot_ne_of_sub_lt T g
      · rcases hd with rfl | rfl | rfl <;> omega
      · rcases hd with rfl | rfl | rfl <;> norm_num <;> omega
    have hlt := hL.2 (vSlot g 4) (vSlot_4_mem_remoteU T g) hne
    rw [liftVert_x_congr_modFin T σ pl (modFin_val_self (vSlot g 4)),
        liftVert_x_congr_modFin T σ pl (modFin_val_self k)] at hlt
    exact hlt
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hyd_lt_4 : (liftVert T σ pl (p + d)).2 < (liftVert T σ pl (p + 4)).2 := by
    rcases hd with rfl | rfl | rfl
    · have : p + (-1 : ℤ) = p - 1 := by ring
      rw [this]; linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
    · simpa using hyo.2.2.2.2.2.2
    · linarith [hyo.2.2.1, hyo.2.2.2.2.2.2]
  by_cases hlt3 : (liftVert T σ pl (p + d)).2 < (liftVert T σ pl (p + 3)).2
  · rw [rightRiseX_of_le T σ g ord hlt3.le]
    have hslab_r1 : inSlab T σ pl k (r + 1) := by
      constructor
      · rw [hshift_r1, hshift_k]; simp; linarith
      · have h2 := hslab_r2.2
        rw [hshift_r2] at h2; rw [hshift_r1]; simp at h2 ⊢; linarith
    have hx3 : (liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ))).1 <
        (liftVert T σ pl (k.val : ℤ)).1 := by
      exact (slab_step_same_side T σ pl k hL.1 (r := r + 1) (by omega) (by omega)
        hslab_r1 hslab_r2).mpr (by
          rw [hshift_r2, hshift_k]; simp only [Prod.fst_add, add_zero]; exact hx4)
    have hs := segXAt_same_side_of_no_cross_u
      (p₁ := liftVert T σ pl ((k.val : ℤ) + (r : ℕ)))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl (k.val : ℤ)).2)
      (by rw [hshift_r, hshift_r1]; simp; linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
      ⟨by rw [hshift_r, hshift_k]; simp; linarith,
       by rw [hshift_r1, hshift_k]; simp; linarith⟩
      ⟨le_rfl, by rw [liftVert_add_period]; simp; linarith [T.H_pos]⟩
      ⟨hslab_r1.1, hslab_r1.2⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 hr1 (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + (r : ℕ) + 1 = (k.val : ℤ) + (r + 1 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop_eq]⟩)
    have hlt := hs.1 hx3
    rw [hshift_r, hshift_r1, hshift_k] at hlt
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
    rwa [segXAt_add_y] at hlt
  · push Not at hlt3
    rw [rightRiseX_of_ge T σ g ord hlt3]
    have hs := segXAt_same_side_of_no_cross_u
      (p₁ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 2 : ℕ)))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl (k.val : ℤ)).2)
      (by rw [hshift_r1, hshift_r2]; simp; linarith)
      ⟨by rw [hshift_r1, hshift_k]; simp; linarith,
       by rw [hshift_r2, hshift_k]; simp; linarith⟩
      ⟨le_rfl, by rw [liftVert_add_period]; simp; linarith [T.H_pos]⟩
      ⟨hslab_r2.1, hslab_r2.2⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 (r := r + 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + (r + 1 : ℕ) + 1 = (k.val : ℤ) + (r + 2 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop_eq]⟩)
    have hlt := hs.1 (by rw [hshift_r2, hshift_k]; simp only [Prod.fst_add, add_zero]; exact hx4)
    rw [hshift_r1, hshift_r2, hshift_k] at hlt
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
    rwa [segXAt_add_y] at hlt

lemma leftRiseX_gt_of_togRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 1 ∨ d = 2)
    (hR : IsTogRight T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g + d)).1 <
      leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + d)).2 := by
  have h := leftRiseX_lt_of_togLeft T.reflectX σ g ord hd
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR)
  rw [reflectX_liftVert, reflectX_leftRiseX] at h
  linarith

lemma rightRiseX_gt_of_togRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hy2d : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + d)).2)
    (hR : IsTogRight T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g + d)).1 <
      rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + d)).2 := by
  have h := rightRiseX_lt_of_togLeft T.reflectX σ g ord hd
    (by simpa [reflectX_liftVert] using hy2d)
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR)
  rw [reflectX_liftVert, reflectX_rightRiseX] at h
  linarith

end Rwd.IndividualDropTogBounds

namespace Rwd.IndividualDropTogBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog

/-- Helper: `y(v_a) - y(v_b) < H` for any `a, b ∈ [-2, 4]`, since `H > 2(δ₁ + δ₂)` and
the sum of rises outside `[-2, 4]` is positive? Even simpler: `v_{-2} + H` is above `v_4`!
Specifically, from `v_4` to `v_{-2} + H` there are `m - 4 ≥ 2` steps, all rises, so
`y(v_4) < y(v_{-2} + H) = y(v_{-2}) + H`. -/
lemma tog_y4_lt_ym2_add_H {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    (liftVert T σ (togPl g ord) (togP g + 4)).2 <
      (liftVert T σ (togPl g ord) (togP g - 2)).2 + T.H := by
  set pl := togPl g ord
  set p := togP g
  have hm := T.hm
  have hlen : 1 ≤ m - 4 := by omega
  have h1 : (liftVert T σ pl (p + 4)).2 <
      (liftVert T σ pl (p + 4 + ((m - 4 : ℕ) : ℤ))).2 := by
    apply tog_y_gt_of_all_rises T σ g ord (p + 4) hlen
    intro j hj
    have heq : p + 4 + (j : ℤ) = p + ((4 + j : ℕ) : ℤ) := by push_cast; ring
    unfold isRise; rw [heq]
    exact tog_isRise_of_range σ g ord (by omega) (by omega)
  have hsum : p + 4 + ((m - 4 : ℕ) : ℤ) = (p - 2) + ((m + 2 : ℕ) : ℤ) := by
    have : (m - 4 : ℕ) + 4 = m := by omega
    omega
  rw [hsum, liftVert_add_period] at h1
  simpa using h1

/-- Local slab-step helper for `k = vSlot g d` (`d ∈ [-1, 3]`): for `a` with `d < a ≤ 4`,
if `y(v_d) ≤ y(v_a)` and `y(v_d) ≤ y(v_{a+1})` (with `a + 1 ≤ 4`), then
`x(v_a) < x(v_d) ↔ x(v_{a+1}) < x(v_d)` whenever `vSlot g d ∈ validSlots`. -/
lemma tog_local_step_same_side_fwd {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d a : ℤ}
    (hd : -1 ≤ d) (hda : d < a) (ha : a + 1 ≤ 4)
    (hval : vSlot g d ∈ validSlots T σ (togPl g ord))
    (hya : (liftVert T σ (togPl g ord) (togP g + d)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + a)).2)
    (hya1 : (liftVert T σ (togPl g ord) (togP g + d)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + a + 1)).2) :
    (liftVert T σ (togPl g ord) (togP g + a)).1 <
        (liftVert T σ (togPl g ord) (togP g + d)).1 ↔
      (liftVert T σ (togPl g ord) (togP g + a + 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  set p := togP g
  set k := vSlot g d
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  have hyH := tog_y4_lt_ym2_add_H T σ g ord
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord d
  let r : ℕ := (a - d).toNat
  have hr_eq : (r : ℤ) = a - d := by omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ m := by omega
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + d) + (0, (q : ℝ) * T.H) := by simpa using hq 0
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl (p + a) + (0, (q : ℝ) * T.H) := by
    rw [hq (r : ℤ), hr_eq, show p + d + (a - d) = p + a by ring]
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl (p + a + 1) + (0, (q : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ), show p + d + ((r + 1 : ℕ) : ℤ) = p + a + 1 by
      push_cast; rw [hr_eq]; ring]
  have hle4 : ∀ z : ℤ, -2 ≤ z → z ≤ 4 →
      (liftVert T σ pl (p + z)).2 ≤ (liftVert T σ pl (p + 4)).2 := by
    intro z hz1 hz2
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    have hy34 : (liftVert T σ pl (p + 3)).2 < (liftVert T σ pl (p + 4)).2 := by
      have hr3 : isRise σ pl (p + 3) := tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
      have hpos : 0 < (resStep T σ pl (modFin m (p + 3))).2 :=
        lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (resStep_y_of_isRise T σ pl _ hr3)
      have hs := congrArg Prod.snd (liftVert_succ T σ pl (p + 3))
      rw [show p + 3 + 1 = p + 4 by ring] at hs
      simp only [Prod.snd_add] at hs; linarith
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show p + (-2 : ℤ) = p - 2 by ring]; linarith [hyo.1, hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
    · rw [show p + (-1 : ℤ) = p - 1 by ring]; linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
    · rw [add_zero]; exact hyo.2.2.2.2.2.2.le
    · linarith [hyo.2.2.1, hyo.2.2.2.2.2.2]
    · linarith [hyo.2.2.1, hyo.2.2.2.1, hyo.2.2.2.2.2.2]
    · exact hy34.le
    · exact le_rfl
  have hge_m2 : ∀ z : ℤ, -2 ≤ z → z ≤ 4 →
      (liftVert T σ pl (p - 2)).2 ≤ (liftVert T σ pl (p + z)).2 := by
    intro z hz1 hz2
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show p + (-2 : ℤ) = p - 2 by ring]
    · rw [show p + (-1 : ℤ) = p - 1 by ring]; exact hyo.1.le
    · rw [add_zero]; linarith [hyo.1, hyo.2.1, hyo.2.2.1]
    · linarith [hyo.1, hyo.2.1]
    · exact hyo.2.2.2.2.1.le
    · linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1]
    · linarith [hyo.1, hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
  have hslab1 : inSlab T σ pl k r := by
    constructor
    · rw [hshift_r, hshift_k]; simp only [Prod.snd_add]; linarith
    · rw [liftVert_add_period, hshift_r, hshift_k]; simp only [Prod.snd_add]
      linarith [hle4 a (by omega) (by omega), hge_m2 d (by omega) (by omega)]
  have hslab2 : inSlab T σ pl k (r + 1) := by
    constructor
    · rw [hshift_r1, hshift_k]; simp only [Prod.snd_add]; linarith
    · rw [liftVert_add_period, hshift_r1, hshift_k]; simp only [Prod.snd_add]
      have h4a := hle4 (a + 1) (by omega) ha
      rw [show p + (a + 1) = p + a + 1 by ring] at h4a
      linarith [h4a, hge_m2 d (by omega) (by omega)]
  have hss := slab_step_same_side T σ pl k hval hr1 hr2 hslab1 hslab2
  rw [hshift_r, hshift_r1, hshift_k] at hss
  simpa only [Prod.fst_add, add_zero] using hss

/-- Local slab-step helper for `k = vSlot g d` (`d ∈ [-1, 3]`): for `a` with `-2 ≤ a` and
`a + 1 < d`, if `y(v_a) ≤ y(v_d)` and `y(v_{a+1}) ≤ y(v_d)`, then
`x(v_a) < x(v_d) ↔ x(v_{a+1}) < x(v_d)` whenever `vSlot g d ∈ validSlots`. -/
lemma tog_local_step_same_side_bwd {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d a : ℤ}
    (ha : -2 ≤ a) (had : a + 1 < d) (hd : d ≤ 3)
    (hval : vSlot g d ∈ validSlots T σ (togPl g ord))
    (hya : (liftVert T σ (togPl g ord) (togP g + a)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + d)).2)
    (hya1 : (liftVert T σ (togPl g ord) (togP g + a + 1)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + d)).2) :
    (liftVert T σ (togPl g ord) (togP g + a)).1 <
        (liftVert T σ (togPl g ord) (togP g + d)).1 ↔
      (liftVert T σ (togPl g ord) (togP g + a + 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  set p := togP g
  set k := vSlot g d
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  have hyH := tog_y4_lt_ym2_add_H T σ g ord
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord d
  let r : ℕ := ((m + 2 : ℕ) + a - d).toNat
  have hr_eq : (r : ℤ) = ((m + 2 : ℕ) : ℤ) + a - d := by omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ m := by omega
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + d) + (0, (q : ℝ) * T.H) := by simpa using hq 0
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl (p + a) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq (r : ℤ), hr_eq,
      show p + d + (((m + 2 : ℕ) : ℤ) + a - d) = (p + a) + ((m + 2 : ℕ) : ℤ) by ring,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl (p + a + 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ),
      show p + d + ((r + 1 : ℕ) : ℤ) = (p + a + 1) + ((m + 2 : ℕ) : ℤ) by omega,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hle4 : ∀ z : ℤ, -2 ≤ z → z ≤ 4 →
      (liftVert T σ pl (p + z)).2 ≤ (liftVert T σ pl (p + 4)).2 := by
    intro z hz1 hz2
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    have hy34 : (liftVert T σ pl (p + 3)).2 < (liftVert T σ pl (p + 4)).2 := by
      have hr3 : isRise σ pl (p + 3) := tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
      have hpos : 0 < (resStep T σ pl (modFin m (p + 3))).2 :=
        lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (resStep_y_of_isRise T σ pl _ hr3)
      have hs := congrArg Prod.snd (liftVert_succ T σ pl (p + 3))
      rw [show p + 3 + 1 = p + 4 by ring] at hs
      simp only [Prod.snd_add] at hs; linarith
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show p + (-2 : ℤ) = p - 2 by ring]; linarith [hyo.1, hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
    · rw [show p + (-1 : ℤ) = p - 1 by ring]; linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
    · rw [add_zero]; exact hyo.2.2.2.2.2.2.le
    · linarith [hyo.2.2.1, hyo.2.2.2.2.2.2]
    · linarith [hyo.2.2.1, hyo.2.2.2.1, hyo.2.2.2.2.2.2]
    · exact hy34.le
    · exact le_rfl
  have hge_m2 : ∀ z : ℤ, -2 ≤ z → z ≤ 4 →
      (liftVert T σ pl (p - 2)).2 ≤ (liftVert T σ pl (p + z)).2 := by
    intro z hz1 hz2
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show p + (-2 : ℤ) = p - 2 by ring]
    · rw [show p + (-1 : ℤ) = p - 1 by ring]; exact hyo.1.le
    · rw [add_zero]; linarith [hyo.1, hyo.2.1, hyo.2.2.1]
    · linarith [hyo.1, hyo.2.1]
    · exact hyo.2.2.2.2.1.le
    · linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1]
    · linarith [hyo.1, hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2]
  have hslab1 : inSlab T σ pl k r := by
    constructor
    · rw [hshift_r, hshift_k]; simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
      linarith [hle4 d (by omega) (by omega), hge_m2 a ha (by omega)]
    · rw [liftVert_add_period, hshift_r, hshift_k]
      simp only [Prod.snd_add, Int.cast_add, Int.cast_one]; linarith
  have hslab2 : inSlab T σ pl k (r + 1) := by
    constructor
    · rw [hshift_r1, hshift_k]; simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
      have hm2a := hge_m2 (a + 1) (by omega) (by omega)
      rw [show p + (a + 1) = p + a + 1 by ring] at hm2a
      linarith [hle4 d (by omega) (by omega), hm2a]
    · rw [liftVert_add_period, hshift_r1, hshift_k]
      simp only [Prod.snd_add, Int.cast_add, Int.cast_one]; linarith
  have hss := slab_step_same_side T σ pl k hval hr1 hr2 hslab1 hslab2
  rw [hshift_r, hshift_r1, hshift_k] at hss
  simpa only [Prod.fst_add, add_zero] using hss

/-- Helper A1: `v_0 ∈ L` and `v_1 ∈ R` is impossible (`t_a` crosses `R_{i+1} ∪ R_{i+2}`,
killing `v_0`). -/
lemma tog_not_left_v0_right_v1 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL0 : IsTogLeft T σ g ord (vSlot g 0))
    (hR1 : IsTogRight T σ g ord (vSlot g 1)) : False := by
  have hyo := tog_y_order T σ g ord
  have h0 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 <
      (liftVert T σ (togPl g ord) (togP g)).1 := by
    simpa using rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
      (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL0
  have h1 : (liftVert T σ (togPl g ord) (togP g + 1)).1 <
      rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2 :=
    rightRiseX_gt_of_togRight T σ g ord (d := 1) (Or.inr (Or.inr rfl)) hyo.2.2.2.1.le hR1
  have hta_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
      (liftVert T σ (togPl g ord) (togP g))
      (liftVert T σ (togPl g ord) (togP g + 1)).2 =
      (liftVert T σ (togPl g ord) (togP g + 1)).1 := by simp [segXAt]
  have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
      (liftVert T σ (togPl g ord) (togP g))
      (liftVert T σ (togPl g ord) (togP g)).2 =
      (liftVert T σ (togPl g ord) (togP g)).1 := by
    unfold segXAt
    have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
        (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
    field_simp [hne]; ring
  obtain ⟨b, hb, z, hzb, hzta⟩ := rightRise_cross_seg T σ g ord
    (q₁ := liftVert T σ (togPl g ord) (togP g + 1))
    (q₂ := liftVert T σ (togPl g ord) (togP g))
    hyo.2.2.1 hyo.2.2.2.1.le hyo.2.2.2.2.2.2.le le_rfl le_rfl
    (Or.inr ⟨by rw [hta_lo]; exact h1.le, by rw [hta_hi]; exact h0.le⟩)
  have hcross : ∃ z' : Plane,
      z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (0 : ℤ)))
                     (liftVert T σ (togPl g ord) (togP g + (0 : ℤ) + 1)) ∧
      z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                     (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
    refine ⟨z, ?_, hzb⟩
    rw [add_zero, segment_symm]; exact hzta
  exact tog_not_valid_of_local_edge_cross T σ g ord (a := 0) (b := b)
    (by omega) (by rcases hb with rfl | rfl <;> omega) (by rcases hb with rfl | rfl <;> omega)
    hcross (vSlot g 0) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
      have := T.hm; rcases hb with rfl | rfl <;> rw [abs_of_neg (by omega)] <;> omega)) hL0.1

/-- Helper A2: `v_1 ∈ R` and `v_2 ∈ L` is impossible (`t_b` crosses `R_{i-1} ∪ R_i`,
killing `v_2`). -/
lemma tog_not_right_v1_left_v2 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hR1 : IsTogRight T σ g ord (vSlot g 1))
    (hL2 : IsTogLeft T σ g ord (vSlot g 2)) : False := by
  have hyo := tog_y_order T σ g ord
  have h1 : (liftVert T σ (togPl g ord) (togP g + 1)).1 <
      leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2 :=
    leftRiseX_gt_of_togRight T σ g ord (d := 1) (Or.inl rfl) hR1
  have h2 : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 2)).2 <
      (liftVert T σ (togPl g ord) (togP g + 2)).1 :=
    leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
  have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
      (liftVert T σ (togPl g ord) (togP g + 1))
      (liftVert T σ (togPl g ord) (togP g + 2)).2 =
      (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
  have htb_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
      (liftVert T σ (togPl g ord) (togP g + 1))
      (liftVert T σ (togPl g ord) (togP g + 1)).2 =
      (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
    unfold segXAt
    have hne : (liftVert T σ (togPl g ord) (togP g + 1)).2 -
        (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by linarith [hyo.2.2.2.1]
    field_simp [hne]; ring
  obtain ⟨a, ha, z, hza, hztb⟩ := leftRise_cross_seg T σ g ord
    (q₁ := liftVert T σ (togPl g ord) (togP g + 2))
    (q₂ := liftVert T σ (togPl g ord) (togP g + 1))
    hyo.2.2.2.1 hyo.2.2.2.2.1.le hyo.2.2.1.le le_rfl le_rfl
    (Or.inl ⟨by rw [htb_lo]; exact h2.le, by rw [htb_hi]; exact h1.le⟩)
  have hcross : ∃ z' : Plane,
      z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                     (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
      z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (1 : ℤ)))
                     (liftVert T σ (togPl g ord) (togP g + (1 : ℤ) + 1)) := by
    refine ⟨z, hza, ?_⟩
    rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
  exact tog_not_valid_of_local_edge_cross T σ g ord (a := a) (b := 1)
    (by rcases ha with rfl | rfl <;> omega) (by omega) (by rcases ha with rfl | rfl <;> omega)
    hcross (vSlot g 2) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
      have := T.hm; rcases ha with rfl | rfl <;> rw [abs_of_pos (by omega)] <;> omega)) hL2.1

/-- Helper A3: `v_{-1} ∈ L`, `v_0 ∈ R`, `v_1 ∈ L` is impossible (`t_a` crosses `u` of `v_{-1}`). -/
lemma tog_not_left_vm1_right_v0_left_v1 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hLm1 : IsTogLeft T σ g ord (vSlot g (-1)))
    (hR0 : IsTogRight T σ g ord (vSlot g 0))
    (hL1 : IsTogLeft T σ g ord (vSlot g 1)) : False := by
  have hyo := tog_y_order T σ g ord
  have h1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
    tog_U_comp_vm1_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
  have h2 : (liftVert T σ (togPl g ord) (togP g)).1 <
      (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
    simpa using tog_U_comp_vm1_of_right T σ g ord (d := 0) (Or.inl rfl) hR0
  have hss := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 0)
    le_rfl (by omega) (by omega) hLm1.1
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; linarith [hyo.2.1, hyo.2.2.1])
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; exact hyo.2.1.le)
  rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero] at hss
  have hcontra := hss.mp h2
  linarith

/-- Helper A4: `v_1 ∈ L`, `v_2 ∈ R`, `v_3 ∈ L` is impossible (`t_b` crosses `u` of `v_3`). -/
lemma tog_not_left_v1_right_v2_left_v3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL1 : IsTogLeft T σ g ord (vSlot g 1))
    (hR2 : IsTogRight T σ g ord (vSlot g 2))
    (hL3 : IsTogLeft T σ g ord (vSlot g 3)) : False := by
  have hyo := tog_y_order T σ g ord
  have h1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
    tog_U_comp_v3_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
  have h2 : (liftVert T σ (togPl g ord) (togP g + 2)).1 <
      (liftVert T σ (togPl g ord) (togP g + 3)).1 :=
    tog_U_comp_v3_of_right T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hR2
  have hss := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 1)
    (by omega) (by omega) le_rfl hL3.1
    hyo.2.2.2.2.2.1.le
    (by rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring]
        linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
  rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss
  have hcontra := hss.mpr h2
  linarith

/-- Helper A5: `v_{-1} ∈ L`, `v_0 ∈ R`, `v_2 ∈ L` is impossible. -/
lemma tog_not_left_vm1_right_v0_left_v2 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hLm1 : IsTogLeft T σ g ord (vSlot g (-1)))
    (hR0 : IsTogRight T σ g ord (vSlot g 0))
    (hL2 : IsTogLeft T σ g ord (vSlot g 2)) : False := by
  have hyo := tog_y_order T σ g ord
  by_cases h2m1 : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
      (liftVert T σ (togPl g ord) (togP g - 1)).2
  · -- `R_i` (`v_{-1} → v_0`) crosses `R_{i+1} ∪ R_{i+2}` on `[y_{-1}, y_0]`, killing `v_{-1}`!
    have hm1 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      have h := rightRiseX_lt_of_togLeft T σ g ord (d := -1) (Or.inl rfl)
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact h2m1) hLm1
      rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
    have h0 : (liftVert T σ (togPl g ord) (togP g)).1 <
        rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 := by
      simpa using rightRiseX_gt_of_togRight T σ g ord (d := 0) (Or.inr (Or.inl rfl))
        (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hR0
    have hRi_lo : segXAt (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by simp [segXAt]
    have hRi_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g))
        (liftVert T σ (togPl g ord) (togP g)).2 =
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      unfold segXAt
      have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
          (liftVert T σ (togPl g ord) (togP g - 1)).2 ≠ 0 := by linarith [hyo.2.1, hyo.2.2.1]
      field_simp [hne]; ring
    obtain ⟨b, hb, z, hzb, hzRi⟩ := rightRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g - 1))
      (q₂ := liftVert T σ (togPl g ord) (togP g))
      (lt_trans hyo.2.1 hyo.2.2.1) h2m1 hyo.2.2.2.2.2.2.le le_rfl le_rfl
      (Or.inl ⟨by rw [hRi_lo]; exact hm1.le, by rw [hRi_hi]; exact h0.le⟩)
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (-1 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (-1 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                       (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
      refine ⟨z, ?_, hzb⟩
      rwa [show togP g + (-1 : ℤ) + 1 = togP g by ring,
        show togP g + (-1 : ℤ) = togP g - 1 by ring]
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := -1) (b := b)
      (by omega) (by rcases hb with rfl | rfl <;> omega) (by rcases hb with rfl | rfl <;> omega)
      hcross (vSlot g (-1)) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rcases hb with rfl | rfl <;> rw [abs_of_neg (by omega)] <;> omega)) hLm1.1
  · -- `y_{-1} < y_2`: `v_{-1} + H` in slab of `v_2` gives `x(v_{-1}) < x(v_2)`,
    -- then `v_2 → v_3 → v_4` in slab of `v_{-1}` contradicts `x(v_4) < x(v_{-1})`!
    push Not at h2m1
    have hxm2_2 : (liftVert T σ (togPl g ord) (togP g - 2)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
      have h := hL2.2 (vSlot g (-2)) (vSlot_m2_mem_remoteU T g)
        (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
      unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
      rwa [show togP g + (-2 : ℤ) = togP g - 2 by ring] at h
    have hss_m1 := tog_local_step_same_side_bwd T σ g ord (d := 2) (a := -2)
      le_rfl (by omega) (by omega) hL2.1
      (by rw [show togP g + (-2 : ℤ) = togP g - 2 by ring]; exact hyo.2.2.2.2.1.le)
      (by rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring]; exact h2m1.le)
    rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring] at hss_m1
    have hxm1_2 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := hss_m1.mp hxm2_2
    have hss_23 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 2)
      le_rfl (by omega) (by omega) hLm1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact h2m1.le)
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 2 + 1 = togP g + 3 by ring]
          linarith [hyo.2.1, hyo.2.2.2.2.2.1])
    have hss_34 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 3)
      le_rfl (by omega) le_rfl hLm1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; linarith [hyo.2.1, hyo.2.2.2.2.2.1])
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 3 + 1 = togP g + 4 by ring]
          linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2])
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
        show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] at hss_23
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
        show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hss_34
    have hx4_m1 : (liftVert T σ (togPl g ord) (togP g + 4)).1 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      have h := hLm1.2 (vSlot g 4) (vSlot_4_mem_remoteU T g)
        (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
      unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
      rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
    have hcontra : (liftVert T σ (togPl g ord) (togP g + 2)).1 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := hss_23.mpr (hss_34.mpr hx4_m1)
    linarith

/-- Helper A6: `v_0 ∈ L`, `v_2 ∈ R`, `v_3 ∈ L` is impossible (mirror of A5). -/
lemma tog_not_left_v0_right_v2_left_v3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL0 : IsTogLeft T σ g ord (vSlot g 0))
    (hR2 : IsTogRight T σ g ord (vSlot g 2))
    (hL3 : IsTogLeft T σ g ord (vSlot g 3)) : False := by
  have hyo := tog_y_order T σ g ord
  by_cases h30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
      (liftVert T σ (togPl g ord) (togP g)).2
  · -- `R_{i+1}` (`v_2 → v_3`) crosses `R_{i-1} ∪ R_i` on `[y_2, y_3]`, killing `v_3`!
    -- Wait: `leftRiseX(y_2) > x(v_2)` (from `v_2 ∈ R`), and `leftRiseX(y_3)` vs `x(v_3)`!
    -- Since `v_3 ∈ L` and `y_{-2} < y_3 ≤ y_0`, `leftRiseX(y_3) < x(v_3)`?
    -- Wait: let's check! `leftRiseX_lt_of_togLeft` was for `d ∈ {1, 2}`, we also have `v_3`!
    -- Even simpler: compare `leftRiseX(y_3)` with `x(v_3)` using `h30`:
    -- In `v_3 ∈ L`: `v_{-2} + H → v_{-1} + H → v_0 + H` spans `y_3 + H` (`y_{-2} < y_3 ≤ y_0`),
    -- and `x(v_{-2}) < x(v_3)`! Since `y_{-1} < y_1 < y_3`, `v_{-1} + H` is in slab of `v_3`
    -- (gives `x(v_{-1}) < x(v_3)`), and `R_i + H` spans `y_3 + H` (`y_{-1} < y_3 ≤ y_0`),
    -- so `R_i(y_3) < x(v_3)`!
    have h2 : (liftVert T σ (togPl g ord) (togP g + 2)).1 <
        leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 2)).2 :=
      leftRiseX_gt_of_togRight T σ g ord (d := 2) (Or.inr rfl) hR2
    have hxm1_3 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + 3)).1 :=
      tog_U_comp_vm1_of_left T σ g ord (d := 3) (Or.inr (Or.inr rfl)) hL3
    have h3 : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2 <
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
      have hm13 : (liftVert T σ (togPl g ord) (togP g - 1)).2 <
          (liftVert T σ (togPl g ord) (togP g + 3)).2 := lt_trans hyo.2.1 hyo.2.2.2.2.2.1
      rw [leftRiseX_of_ge T σ g ord hm13.le]
      set pl := togPl g ord; set p := togP g; set k := vSlot g 3
      have hm := T.hm
      obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
      let r : ℕ := m - 2
      have hshift_k : liftVert T σ pl (k.val : ℤ) =
          liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by simpa using hq 0
      have hshift_top : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
          liftVert T σ pl (p + 3) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
        rw [liftVert_add_period, hshift_k]; ext <;> simp [pl]; ring
      have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
          liftVert T σ pl (p - 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
        rw [hq (r : ℤ),
          show p + 3 + (r : ℤ) = (p - 1) + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
          liftVert_add_period]
        ext <;> simp [pl]; ring
      have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
          liftVert T σ pl p + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
        rw [hq ((r + 1 : ℕ) : ℤ),
          show p + 3 + ((r + 1 : ℕ) : ℤ) = p + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
          liftVert_add_period]
        ext <;> simp [pl]; ring
      have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
          ((liftVert T σ pl (k.val : ℤ)).1,
           (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
        rw [liftVert_add_period]; ext <;> simp
      have hyH := tog_y4_lt_ym2_add_H T σ g ord
      have hs := segXAt_same_side_of_no_cross_u_top
        (p₁ := liftVert T σ pl ((k.val : ℤ) + (r : ℕ)))
        (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
        (x := (liftVert T σ pl (k.val : ℤ)).1)
        (yLo := (liftVert T σ pl (k.val : ℤ)).2)
        (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
        (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
        (by rw [hshift_r, hshift_r1]; simp; linarith [hyo.2.1, hyo.2.2.1])
        ⟨by rw [hshift_r, hshift_top]; simp; linarith,
         by rw [hshift_r1, hshift_top]; simp; linarith⟩
        ⟨by rw [liftVert_add_period]; simp; linarith [T.H_pos], le_rfl⟩
        ⟨by rw [hshift_r, hshift_k]; simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
            linarith [hyo.1, hyo.2.2.2.2.2.2],
         by rw [hshift_r, hshift_top]; simp only [Prod.snd_add]; linarith⟩
        (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL3.1 (r := r) (by omega) (by omega)
          ⟨z, by
            have hc : (k.val : ℤ) + (r : ℕ) + 1 = (k.val : ℤ) + (r + 1 : ℕ) := by push_cast; ring
            simpa only [hc] using hz1, by rwa [htop_eq]⟩)
      have hlt := hs.1 (by rw [hshift_r, hshift_k]
                           simp only [Int.cast_add, Int.cast_one, Prod.fst_add, add_zero]
                           exact hxm1_3)
      rw [hshift_r, hshift_r1, hshift_top, hshift_k] at hlt
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
      rwa [segXAt_add_y] at hlt
    have hRi1_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
        (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 =
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
    have hRi1_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
        (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
      unfold segXAt
      have hne : (liftVert T σ (togPl g ord) (togP g + 3)).2 -
          (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by
        linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1]
      field_simp [hne]; ring
    obtain ⟨a, ha, z, hza, hzRi1⟩ := leftRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g + 2))
      (q₂ := liftVert T σ (togPl g ord) (togP g + 3))
      (lt_trans hyo.2.2.2.1 hyo.2.2.2.2.2.1) hyo.2.2.2.2.1.le h30 le_rfl le_rfl
      (Or.inr ⟨by rw [hRi1_lo]; exact h2.le, by rw [hRi1_hi]; exact h3.le⟩)
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                       (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (2 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (2 : ℤ) + 1)) := by
      refine ⟨z, hza, ?_⟩
      rwa [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring]
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := a) (b := 2)
      (by rcases ha with rfl | rfl <;> omega) (by omega) (by rcases ha with rfl | rfl <;> omega)
      hcross (vSlot g 3) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rcases ha with rfl | rfl <;> rw [abs_of_pos (by omega)] <;> omega)) hL3.1
  · -- `y_0 < y_3`: `v_3` in slab of `v_0` gives `x(v_3) < x(v_0)`,
    -- then `v_{-2} + H → v_{-1} + H → v_0 + H` in slab of `v_3` contradicts `x(v_{-2}) < x(v_3)`!
    push Not at h30
    have hx4_0 : (liftVert T σ (togPl g ord) (togP g + 4)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      have h := hL0.2 (vSlot g 4) (vSlot_4_mem_remoteU T g)
        (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
      unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
      simpa using h
    have hss_34 := tog_local_step_same_side_fwd T σ g ord (d := 0) (a := 3)
      (by omega) (by omega) le_rfl hL0.1
      (by rw [add_zero]; exact h30.le)
      (by rw [add_zero, show togP g + 3 + 1 = togP g + 4 by ring]; exact hyo.2.2.2.2.2.2.le)
    rw [add_zero, show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hss_34
    have hx3_0 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1 := hss_34.mpr hx4_0
    have hss_m2 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := -2)
      le_rfl (by omega) le_rfl hL3.1
      (by rw [show togP g + (-2 : ℤ) = togP g - 2 by ring]
          linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1])
      (by rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring]
          linarith [hyo.2.1, hyo.2.2.2.2.2.1])
    have hss_m1 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := -1)
      (by omega) (by omega) le_rfl hL3.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]
          linarith [hyo.2.1, hyo.2.2.2.2.2.1])
      (by rw [show togP g + (-1 : ℤ) + 1 = togP g by ring]; exact h30.le)
    rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring] at hss_m2
    rw [show togP g + (-1 : ℤ) + 1 = togP g by ring,
        show togP g + (-1 : ℤ) = togP g - 1 by ring] at hss_m1
    have hxm2_3 : (liftVert T σ (togPl g ord) (togP g - 2)).1 <
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
      have h := hL3.2 (vSlot g (-2)) (vSlot_m2_mem_remoteU T g)
        (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
      unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
      rwa [show togP g + (-2 : ℤ) = togP g - 2 by ring] at h
    have hcontra : (liftVert T σ (togPl g ord) (togP g)).1 <
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := hss_m1.mp (hss_m2.mp hxm2_3)
    linarith

end Rwd.IndividualDropTogBounds

namespace Rwd.IndividualDropTogBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog

/-- Helper: `leftRiseX (y_3) < x(v_3)` when `v_3 ∈ L` and `y_3 ≤ y_0`. -/
lemma leftRiseX_lt_v3_of_togLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (h30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
      (liftVert T σ (togPl g ord) (togP g)).2)
    (hL3 : IsTogLeft T σ g ord (vSlot g 3)) :
    leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2 <
      (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
  have hyo := tog_y_order T σ g ord
  have hm13 : (liftVert T σ (togPl g ord) (togP g - 1)).2 <
      (liftVert T σ (togPl g ord) (togP g + 3)).2 := lt_trans hyo.2.1 hyo.2.2.2.2.2.1
  rw [leftRiseX_of_ge T σ g ord hm13.le]
  set pl := togPl g ord; set p := togP g; set k := vSlot g 3
  have hm := T.hm
  have hxm1_3 : (liftVert T σ pl (p - 1)).1 < (liftVert T σ pl (p + 3)).1 :=
    tog_U_comp_vm1_of_left T σ g ord (d := 3) (Or.inr (Or.inr rfl)) hL3
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
  let r : ℕ := m - 2
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by simpa using hq 0
  have hshift_top : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      liftVert T σ pl (p + 3) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [liftVert_add_period, hshift_k]; ext <;> simp [pl]; ring
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl (p - 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq (r : ℤ),
      show p + 3 + (r : ℤ) = (p - 1) + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl p + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ),
      show p + 3 + ((r + 1 : ℕ) : ℤ) = p + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hyH := tog_y4_lt_ym2_add_H T σ g ord
  have hs := segXAt_same_side_of_no_cross_u_top
    (p₁ := liftVert T σ pl ((k.val : ℤ) + (r : ℕ)))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
    (x := (liftVert T σ pl (k.val : ℤ)).1)
    (yLo := (liftVert T σ pl (k.val : ℤ)).2)
    (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
    (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
    (by rw [hshift_r, hshift_r1]; simp; linarith [hyo.2.1, hyo.2.2.1])
    ⟨by rw [hshift_r, hshift_top]; simp; linarith,
     by rw [hshift_r1, hshift_top]; simp; linarith⟩
    ⟨by rw [liftVert_add_period]; simp; linarith [T.H_pos], le_rfl⟩
    ⟨by rw [hshift_r, hshift_k]; simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
        linarith [hyo.1, hyo.2.2.2.2.2.2],
     by rw [hshift_r, hshift_top]; simp only [Prod.snd_add]; linarith⟩
    (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL3.1 (r := r) (by omega) (by omega)
      ⟨z, by
        have hc : (k.val : ℤ) + (r : ℕ) + 1 = (k.val : ℤ) + (r + 1 : ℕ) := by push_cast; ring
        simpa only [hc] using hz1, by rwa [htop_eq]⟩)
  have hlt := hs.1 (by rw [hshift_r, hshift_k]
                       simp only [Int.cast_add, Int.cast_one, Prod.fst_add, add_zero]
                       exact hxm1_3)
  rw [hshift_r, hshift_r1, hshift_top, hshift_k] at hlt
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
  rwa [segXAt_add_y] at hlt

/-- If `v_{-1} ∈ L` and `x(v_{-1}) < x(v_d)` for `d ∈ {0, 1, 2}`, then `y(v_2) < y(v_{-1})`. -/
lemma tog_y2_lt_ym1_of_left_vm1_gt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = 2)
    (hLm1 : IsTogLeft T σ g ord (vSlot g (-1)))
    (hgt : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      (liftVert T σ (togPl g ord) (togP g + d)).1) :
    (liftVert T σ (togPl g ord) (togP g + 2)).2 <
      (liftVert T σ (togPl g ord) (togP g - 1)).2 := by
  by_contra hle; push Not at hle
  have hyo := tog_y_order T σ g ord
  have hss23 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 2)
    le_rfl (by omega) (by omega) hLm1.1
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hle)
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 2 + 1 = togP g + 3 by ring]
        linarith [hyo.2.1, hyo.2.2.2.2.2.1])
  have hss34 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 3)
    le_rfl (by omega) le_rfl hLm1.1
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; linarith [hyo.2.1, hyo.2.2.2.2.2.1])
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 3 + 1 = togP g + 4 by ring]
        linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2])
  rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
      show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] at hss23
  rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
      show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hss34
  have hx4 : (liftVert T σ (togPl g ord) (togP g + 4)).1 <
      (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
    have h := hLm1.2 (vSlot g 4) (vSlot_4_mem_remoteU T g)
      (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
    unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
    rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
  have hx2 : (liftVert T σ (togPl g ord) (togP g + 2)).1 <
      (liftVert T σ (togPl g ord) (togP g - 1)).1 := hss23.mpr (hss34.mpr hx4)
  rcases hd with rfl | rfl | rfl
  · have hss12 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 1)
      le_rfl (by omega) (by omega) hLm1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hyo.2.1.le)
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 1 + 1 = togP g + 2 by ring]
          exact hle)
    have hss01 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 0)
      le_rfl (by omega) (by omega) hLm1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; linarith [hyo.2.1, hyo.2.2.1])
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; exact hyo.2.1.le)
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
        show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero] at hss01
    have hx0 := hss01.mpr (hss12.mpr hx2); rw [add_zero] at hgt; linarith
  · have hss12 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 1)
      le_rfl (by omega) (by omega) hLm1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hyo.2.1.le)
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, show togP g + 1 + 1 = togP g + 2 by ring]
          exact hle)
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring,
        show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
    have hx1 := hss12.mpr hx2; linarith
  · linarith

/-- If `v_3 ∈ L` and `x(v_3) < x(v_d)` for `d ∈ {0, 1, 2}`, then `y(v_3) < y(v_0)`. -/
lemma tog_y3_lt_y0_of_left_v3_gt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = 2)
    (hL3 : IsTogLeft T σ g ord (vSlot g 3))
    (hgt : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      (liftVert T σ (togPl g ord) (togP g + d)).1) :
    (liftVert T σ (togPl g ord) (togP g + 3)).2 <
      (liftVert T σ (togPl g ord) (togP g)).2 := by
  by_contra hle; push Not at hle
  have hyo := tog_y_order T σ g ord
  have hssm2 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := -2)
    le_rfl (by omega) le_rfl hL3.1
    (by rw [show togP g + (-2 : ℤ) = togP g - 2 by ring]
        linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1])
    (by rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring]
        linarith [hyo.2.1, hyo.2.2.2.2.2.1])
  have hssm1 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := -1)
    (by omega) (by omega) le_rfl hL3.1
    (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]
        linarith [hyo.2.1, hyo.2.2.2.2.2.1])
    (by rw [show togP g + (-1 : ℤ) + 1 = togP g by ring]; exact hle)
  rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
      show togP g + (-2 : ℤ) = togP g - 2 by ring] at hssm2
  rw [show togP g + (-1 : ℤ) + 1 = togP g by ring,
      show togP g + (-1 : ℤ) = togP g - 1 by ring] at hssm1
  have hxm2 : (liftVert T σ (togPl g ord) (togP g - 2)).1 <
      (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
    have h := hL3.2 (vSlot g (-2)) (vSlot_m2_mem_remoteU T g)
      (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
    unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
    rwa [show togP g + (-2 : ℤ) = togP g - 2 by ring] at h
  have hx0 : (liftVert T σ (togPl g ord) (togP g)).1 <
      (liftVert T σ (togPl g ord) (togP g + 3)).1 := hssm1.mp (hssm2.mp hxm2)
  rcases hd with rfl | rfl | rfl
  · rw [add_zero] at hgt; linarith
  · have hss01 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 0)
      (by omega) (by omega) le_rfl hL3.1
      (by rw [add_zero]; exact hle)
      (by rw [add_zero]; exact hyo.2.2.2.2.2.1.le)
    rw [add_zero] at hss01
    have hx1 := hss01.mp hx0; linarith
  · have hss01 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 0)
      (by omega) (by omega) le_rfl hL3.1
      (by rw [add_zero]; exact hle)
      (by rw [add_zero]; exact hyo.2.2.2.2.2.1.le)
    have hss12 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 1)
      (by omega) (by omega) le_rfl hL3.1
      hyo.2.2.2.2.2.1.le
      (by rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring]
          linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
    rw [add_zero] at hss01
    rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
    have hx2 := hss12.mp (hss01.mp hx0); linarith

/-- Helper: if `v_{-1} ∈ L`, `y_2 < y_{-1}`, and `x(v_{-1}) < x(v_1)`, then
`x(v_{-1}) < segXAt v_2 v_1 y_{-1}` (`t_b` avoids `u` of `v_{-1}`). -/
lemma tog_tb_x_gt_vm1 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hLm1 : IsTogLeft T σ g ord (vSlot g (-1)))
    (hy2m1 : (liftVert T σ (togPl g ord) (togP g + 2)).2 <
      (liftVert T σ (togPl g ord) (togP g - 1)).2)
    (hx1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      (liftVert T σ (togPl g ord) (togP g + 1)).1) :
    (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      segXAt (liftVert T σ (togPl g ord) (togP g + 2))
             (liftVert T σ (togPl g ord) (togP g + 1))
             (liftVert T σ (togPl g ord) (togP g - 1)).2 := by
  set pl := togPl g ord; set p := togP g; set k := vSlot g (-1)
  have hm := T.hm; have hyo := tog_y_order T σ g ord; have hyH := tog_y4_lt_ym2_add_H T σ g ord
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord (-1)
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p - 1) + (0, (q : ℝ) * T.H) := by
    have := hq 0
    rw [add_zero, add_zero, show togP g + (-1 : ℤ) = p - 1 by dsimp only [p]; ring] at this
    exact this
  have hshift_2 : liftVert T σ pl ((k.val : ℤ) + (2 : ℕ)) =
      liftVert T σ pl (p + 1) + (0, (q : ℝ) * T.H) := by
    push_cast; rw [hq (2 : ℤ), show togP g + (-1 : ℤ) + 2 = p + 1 by dsimp only [p]; ring]
  have hshift_3 : liftVert T σ pl ((k.val : ℤ) + (3 : ℕ)) =
      liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by
    push_cast; rw [hq (3 : ℤ), show togP g + (-1 : ℤ) + 3 = p + 2 by dsimp only [p]; ring]
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hs := segXAt_same_side_of_no_cross_u
    (p₁ := liftVert T σ pl ((k.val : ℤ) + (3 : ℕ)))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + (2 : ℕ)))
    (x := (liftVert T σ pl (k.val : ℤ)).1)
    (yLo := (liftVert T σ pl (k.val : ℤ)).2)
    (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
    (y₀ := (liftVert T σ pl (k.val : ℤ)).2)
    (by rw [hshift_3, hshift_2]; simp only [Prod.snd_add, add_lt_add_iff_right]; exact hyo.2.2.2.1)
    ⟨by rw [hshift_3, hshift_k]; simp only [Prod.snd_add, add_le_add_iff_right]; exact hy2m1.le,
     by rw [hshift_2, hshift_k]; simp only [Prod.snd_add, add_le_add_iff_right]; exact hyo.2.1.le⟩
    ⟨le_rfl, by rw [liftVert_add_period]; simp; linarith [T.H_pos]⟩
    ⟨by rw [hshift_2, hshift_k]; simp only [Prod.snd_add, add_le_add_iff_right]; exact hyo.2.1.le,
     by rw [liftVert_add_period, hshift_2, hshift_k]; simp
        linarith [hyo.1, hyo.2.2.1, hyo.2.2.2.2.2.2]⟩
    (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hLm1.1 (r := 2) (by omega) (by omega)
      ⟨z, by
        have hc : (k.val : ℤ) + (2 : ℕ) + 1 = (k.val : ℤ) + (3 : ℕ) := by push_cast; ring
        rw [hc, segment_symm]; exact hz1, by rwa [htop_eq]⟩)
  have hlt := hs.2 (by rw [hshift_2, hshift_k]; simp only [Prod.fst_add, add_zero]; exact hx1)
  rw [hshift_3, hshift_2, hshift_k] at hlt
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
  rwa [segXAt_add_y] at hlt

/-- Helper: if `v_3 ∈ L`, `y_3 < y_0`, and `x(v_3) < x(v_1)`, then
`x(v_3) < segXAt v_1 v_0 y_3` (`t_a` avoids `u` of `v_3`). -/
lemma tog_ta_x_gt_v3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL3 : IsTogLeft T σ g ord (vSlot g 3))
    (hy30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 <
      (liftVert T σ (togPl g ord) (togP g)).2)
    (hx1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      (liftVert T σ (togPl g ord) (togP g + 1)).1) :
    (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      segXAt (liftVert T σ (togPl g ord) (togP g + 1))
             (liftVert T σ (togPl g ord) (togP g))
             (liftVert T σ (togPl g ord) (togP g + 3)).2 := by
  set pl := togPl g ord; set p := togP g; set k := vSlot g 3
  have hm := T.hm; have hyo := tog_y_order T σ g ord; have hyH := tog_y4_lt_ym2_add_H T σ g ord
  obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
  let r : ℕ := m - 1
  have hshift_k : liftVert T σ pl (k.val : ℤ) =
      liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by simpa using hq 0
  have hshift_top : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      liftVert T σ pl (p + 3) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [liftVert_add_period, hshift_k]; ext <;> simp [pl]; ring
  have hshift_r : liftVert T σ pl ((k.val : ℤ) + (r : ℕ)) =
      liftVert T σ pl p + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq (r : ℤ),
      show p + 3 + (r : ℤ) = p + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have hshift_r1 : liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)) =
      liftVert T σ pl (p + 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
    rw [hq ((r + 1 : ℕ) : ℤ),
      show p + 3 + ((r + 1 : ℕ) : ℤ) = (p + 1) + ((m + 2 : ℕ) : ℤ) by dsimp only [r]; omega,
      liftVert_add_period]
    ext <;> simp [pl]; ring
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hs := segXAt_same_side_of_no_cross_u_top
    (p₁ := liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ)))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + (r : ℕ)))
    (x := (liftVert T σ pl (k.val : ℤ)).1)
    (yLo := (liftVert T σ pl (k.val : ℤ)).2)
    (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
    (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
    (by rw [hshift_r1, hshift_r]
        simp only [Int.cast_add, Int.cast_one, Prod.snd_add, add_lt_add_iff_right]; exact hyo.2.2.1)
    ⟨by rw [hshift_r1, hshift_top]
        simp only [Int.cast_add, Int.cast_one, Prod.snd_add, add_le_add_iff_right]
        exact hyo.2.2.2.2.2.1.le,
     by rw [hshift_r, hshift_top]
        simp only [Int.cast_add, Int.cast_one, Prod.snd_add, add_le_add_iff_right]; exact hy30.le⟩
    ⟨by rw [liftVert_add_period]; simp; linarith [T.H_pos], le_rfl⟩
    ⟨by rw [hshift_r1, hshift_k]; simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
        linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.2],
     by rw [hshift_r1, hshift_top]; simp only [Prod.snd_add]; linarith [hyo.2.2.2.2.2.1]⟩
    (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL3.1 (r := r) (by omega) (by omega)
      ⟨z, by
        have hc : (k.val : ℤ) + (r : ℕ) + 1 = (k.val : ℤ) + (r + 1 : ℕ) := by push_cast; ring
        rw [hc, segment_symm]; exact hz1, by rwa [htop_eq]⟩)
  have hlt := hs.2 (by rw [hshift_r1, hshift_k]
                       simp only [Int.cast_add, Int.cast_one, Prod.fst_add, add_zero]
                       exact hx1)
  rw [hshift_r1, hshift_r, hshift_top, hshift_k] at hlt
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hlt
  rwa [segXAt_add_y] at hlt

/-- **Helper B**: For any two distinct `d₁ < d₂` in `{-1, 0, 1, 2, 3}` (excluding `(-1, 3)`),
if both `vSlot g d₁` and `vSlot g d₂` are `IsTogLeft`, then there exist edges `a < d₁` and
`b ≥ d₂` (`a ∈ [-2, 0]`, `b ∈ [1, 3]`) that intersect in the unshifted lift. -/
lemma tog_two_left_forces_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d₁ d₂ : ℤ}
    (hd1 : d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3)
    (hd2 : d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3)
    (hlt : d₁ < d₂)
    (hL1 : IsTogLeft T σ g ord (vSlot g d₁))
    (hL2 : IsTogLeft T σ g ord (vSlot g d₂)) :
    ∃ a b : ℤ, -2 ≤ a ∧ a < d₁ ∧ d₂ ≤ b ∧ b ≤ 3 ∧
      ∃ z : Plane,
        z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                      (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
        z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                      (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
  have hyo := tog_y_order T σ g ord
  rcases hd1 with rfl | rfl | rfl | rfl | rfl <;>
  rcases hd2 with rfl | rfl | rfl | rfl | rfl
  any_goals omega
  · -- Pair `(-1, 0)`: `a = -2`, `b ∈ {1, 2, 3}`!
    have hx0 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      simpa using tog_U_comp_vm1_of_left T σ g ord (d := 0) (Or.inl rfl) hL2
    have hy2m1 := tog_y2_lt_ym1_of_left_vm1_gt T σ g ord (d := 0) (Or.inl rfl) hL1
      (by simpa using hx0)
    have hss01 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 0)
      le_rfl (by omega) (by omega) hL1.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; linarith [hyo.2.1, hyo.2.2.1])
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; exact hyo.2.1.le)
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero] at hss01
    have hx1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
      by_contra hle; push Not at hle
      have hne : (liftVert T σ (togPl g ord) (togP g + 1)).1 ≠
          (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
        intro heq
        have h1 : (liftVert T σ (togPl g ord) ((vSlot g (-1)).val : ℤ)).1 =
            (liftVert T σ (togPl g ord) (((vSlot g (-1)).val : ℤ) + (2 : ℕ))).1 := by
          obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord (-1)
          have ha := congrArg Prod.fst (hq 0)
          have hb := congrArg Prod.fst (hq 2)
          simp only [add_zero, Prod.fst_add] at ha hb
          rw [show togP g + (-1 : ℤ) = togP g - 1 by ring] at ha
          rw [show togP g + (-1 : ℤ) + 2 = togP g + 1 by ring] at hb
          push_cast; linarith
        exact liftVert_x_ne T σ (togPl g ord) (vSlot g (-1)) (r := 2) (by omega)
          (by have := T.hm; omega) h1.symm
      have hlt1 := lt_of_le_of_ne hle hne
      have hlt0 := hss01.mpr hlt1; linarith
    have htb_m1 := tog_tb_x_gt_vm1 T σ g ord hL1 hy2m1 hx1
    have hrR_m1 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      have h := rightRiseX_lt_of_togLeft T σ g ord (d := -1) (Or.inl rfl)
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hy2m1.le) hL1
      rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
    have hm2_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      rw [← leftRiseX_of_le T σ g ord le_rfl, leftRiseX_at_vm1]
    by_cases hcmp : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
        (liftVert T σ (togPl g ord) (togP g + 2)).1
    · obtain ⟨b, hb, z, hzb, hzm2⟩ := rightRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g - 2))
        (q₂ := liftVert T σ (togPl g ord) (togP g - 1))
        hy2m1 le_rfl (by linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2])
        hyo.2.2.2.2.1.le le_rfl
        (Or.inr ⟨by rw [rightRiseX_at_v2]; exact hcmp, by rw [hm2_hi]; exact hrR_m1.le⟩)
      refine ⟨-2, b, le_rfl, by omega, by rcases hb with rfl | rfl <;> omega,
        by rcases hb with rfl | rfl <;> omega, z, ?_, hzb⟩
      rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring]
    · push Not at hcmp
      have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g + 2)).2 =
          (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
      obtain ⟨z, hzm2, hztb⟩ := seg_cross_on_interval hy2m1 hyo.2.2.2.2.1.le le_rfl
        le_rfl hyo.2.1.le (Or.inr ⟨by rw [htb_lo]; exact hcmp.le, by rw [hm2_hi]; exact htb_m1.le⟩)
      refine ⟨-2, 1, le_rfl, by omega, by omega, by omega, z, ?_, ?_⟩
      · rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
          show togP g + (-2 : ℤ) = togP g - 2 by ring]
      · rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
  · -- Pair `(-1, 1)`: `a = -2`, `b ∈ {1, 2, 3}`!
    have hx1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
      tog_U_comp_vm1_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL2
    have hy2m1 := tog_y2_lt_ym1_of_left_vm1_gt T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1 hx1
    have htb_m1 := tog_tb_x_gt_vm1 T σ g ord hL1 hy2m1 hx1
    have hrR_m1 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      have h := rightRiseX_lt_of_togLeft T σ g ord (d := -1) (Or.inl rfl)
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hy2m1.le) hL1
      rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
    have hm2_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      rw [← leftRiseX_of_le T σ g ord le_rfl, leftRiseX_at_vm1]
    by_cases hcmp : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
        (liftVert T σ (togPl g ord) (togP g + 2)).1
    · obtain ⟨b, hb, z, hzb, hzm2⟩ := rightRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g - 2))
        (q₂ := liftVert T σ (togPl g ord) (togP g - 1))
        hy2m1 le_rfl (by linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2])
        hyo.2.2.2.2.1.le le_rfl
        (Or.inr ⟨by rw [rightRiseX_at_v2]; exact hcmp, by rw [hm2_hi]; exact hrR_m1.le⟩)
      refine ⟨-2, b, le_rfl, by omega, by rcases hb with rfl | rfl <;> omega,
        by rcases hb with rfl | rfl <;> omega, z, ?_, hzb⟩
      rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring]
    · push Not at hcmp
      have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g + 2)).2 =
          (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
      obtain ⟨z, hzm2, hztb⟩ := seg_cross_on_interval hy2m1 hyo.2.2.2.2.1.le le_rfl
        le_rfl hyo.2.1.le (Or.inr ⟨by rw [htb_lo]; exact hcmp.le, by rw [hm2_hi]; exact htb_m1.le⟩)
      refine ⟨-2, 1, le_rfl, by omega, le_rfl, by omega, z, ?_, ?_⟩
      · rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
          show togP g + (-2 : ℤ) = togP g - 2 by ring]
      · rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
  · -- Pair `(-1, 2)`: `a = -2`, `b ∈ {2, 3}`!
    have hy2m1 : (liftVert T σ (togPl g ord) (togP g + 2)).2 <
        (liftVert T σ (togPl g ord) (togP g - 1)).2 := by
      by_contra hle; push Not at hle
      have hxm2_2 : (liftVert T σ (togPl g ord) (togP g - 2)).1 <
          (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
        have h := hL2.2 (vSlot g (-2)) (vSlot_m2_mem_remoteU T g)
          (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
        unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h
        rwa [show togP g + (-2 : ℤ) = togP g - 2 by ring] at h
      have hss := tog_local_step_same_side_bwd T σ g ord (d := 2) (a := -2)
        le_rfl (by omega) (by omega) hL2.1
        (by rw [show togP g + (-2 : ℤ) = togP g - 2 by ring]; exact hyo.2.2.2.2.1.le)
        (by rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring]; exact hle)
      rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
          show togP g + (-2 : ℤ) = togP g - 2 by ring] at hss
      exact absurd (tog_y2_lt_ym1_of_left_vm1_gt T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hL1
        (hss.mp hxm2_2)) (not_lt.mpr hle)
    have hrL2 : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
      have h := leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
      rwa [leftRiseX_of_le T σ g ord hy2m1.le] at h
    have hrR_m1 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 <
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      have h := rightRiseX_lt_of_togLeft T σ g ord (d := -1) (Or.inl rfl)
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hy2m1.le) hL1
      rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
    have hm2_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      rw [← leftRiseX_of_le T σ g ord le_rfl, leftRiseX_at_vm1]
    obtain ⟨b, hb, z, hzb, hzm2⟩ := rightRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g - 2))
      (q₂ := liftVert T σ (togPl g ord) (togP g - 1))
      hy2m1 le_rfl (by linarith [hyo.2.1, hyo.2.2.1, hyo.2.2.2.2.2.2])
      hyo.2.2.2.2.1.le le_rfl
      (Or.inr ⟨by rw [rightRiseX_at_v2]; exact hrL2.le, by rw [hm2_hi]; exact hrR_m1.le⟩)
    refine ⟨-2, b, le_rfl, by omega, by rcases hb with rfl | rfl <;> omega,
      by rcases hb with rfl | rfl <;> omega, z, ?_, hzb⟩
    rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
      show togP g + (-2 : ℤ) = togP g - 2 by ring]
  · -- Pair `(-1, 3)`: impossible!
    exact absurd hL2 (fun h => not_togLeft_vm1_and_v3 T σ g ord hL1 h)
  · -- Pair `(0, 1)`: `a ∈ {-2, -1}`, `b ∈ {1, 2, 3}`!
    have hrR0 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      simpa using rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
        (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL1
    have hrL1 := leftRiseX_lt_of_togLeft T σ g ord (d := 1) (Or.inl rfl) hL2
    by_cases hcmp : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2 ≤
        rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2
    · obtain ⟨a, b, ha, hb, hc⟩ := leftRise_cross_rightRise T σ g ord hyo.2.2.1 hyo.2.2.2.1.le
        le_rfl (Or.inl ⟨hcmp, by rw [leftRiseX_at_v0]; exact hrR0.le⟩)
      exact ⟨a, b, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
        by rcases hb with rfl | rfl <;> omega, by rcases hb with rfl | rfl <;> omega, hc⟩
    · push Not at hcmp
      by_cases hcmp2 : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
          (liftVert T σ (togPl g ord) (togP g + 2)).1
      · obtain ⟨a, b, ha, hb, hc⟩ := leftRise_cross_rightRise T σ g ord hyo.2.2.2.1 le_rfl
          hyo.2.2.1.le (Or.inl ⟨by rw [rightRiseX_at_v2]; exact hcmp2, hcmp.le⟩)
        exact ⟨a, b, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
          by rcases hb with rfl | rfl <;> omega, by rcases hb with rfl | rfl <;> omega, hc⟩
      · push Not at hcmp2
        have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
            (liftVert T σ (togPl g ord) (togP g + 1))
            (liftVert T σ (togPl g ord) (togP g + 2)).2 =
            (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
        have htb_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
            (liftVert T σ (togPl g ord) (togP g + 1))
            (liftVert T σ (togPl g ord) (togP g + 1)).2 =
            (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
          unfold segXAt
          have hne : (liftVert T σ (togPl g ord) (togP g + 1)).2 -
              (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by linarith [hyo.2.2.2.1]
          field_simp [hne]; ring
        obtain ⟨a, ha, z, hza, hztb⟩ := leftRise_cross_seg T σ g ord
          (q₁ := liftVert T σ (togPl g ord) (togP g + 2))
          (q₂ := liftVert T σ (togPl g ord) (togP g + 1))
          hyo.2.2.2.1 hyo.2.2.2.2.1.le hyo.2.2.1.le le_rfl le_rfl
          (Or.inr ⟨by rw [htb_lo]; exact hcmp2.le, by rw [htb_hi]; exact hrL1.le⟩)
        refine ⟨a, 1, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
          le_rfl, by omega, z, hza, ?_⟩
        rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
  · -- Pair `(0, 2)`: `a ∈ {-2, -1}`, `b ∈ {2, 3}`!
    have hrR0 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      simpa using rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
        (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL1
    have hrL2 := leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
    obtain ⟨a, b, ha, hb, hc⟩ := leftRise_cross_rightRise T σ g ord
      (lt_trans hyo.2.2.2.1 hyo.2.2.1) le_rfl le_rfl
      (Or.inl ⟨by rw [rightRiseX_at_v2]; exact hrL2.le, by rw [leftRiseX_at_v0]; exact hrR0.le⟩)
    exact ⟨a, b, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
      by rcases hb with rfl | rfl <;> omega, by rcases hb with rfl | rfl <;> omega, hc⟩
  · -- Pair `(0, 3)`: `a ∈ {-2, -1}`, `b = 3`!
    have hy30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 <
        (liftVert T σ (togPl g ord) (togP g)).2 := by
      by_contra hle; push Not at hle
      have hx4_0 : (liftVert T σ (togPl g ord) (togP g + 4)).1 <
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        have h := hL1.2 (vSlot g 4) (vSlot_4_mem_remoteU T g)
          (vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega))
        unfold vSlot at h; rw [liftVert_x_modFin, liftVert_x_modFin] at h; simpa using h
      have hss := tog_local_step_same_side_fwd T σ g ord (d := 0) (a := 3)
        (by omega) (by omega) le_rfl hL1.1
        (by rw [add_zero]; exact hle)
        (by rw [add_zero, show togP g + 3 + 1 = togP g + 4 by ring]; exact hyo.2.2.2.2.2.2.le)
      rw [add_zero, show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hss
      exact absurd (tog_y3_lt_y0_of_left_v3_gt T σ g ord (d := 0) (Or.inl rfl) hL2
        (by simpa using hss.mpr hx4_0)) (not_lt.mpr hle)
    have hrL3 := leftRiseX_lt_v3_of_togLeft T σ g ord hy30.le hL2
    have hrR0 : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g)).2 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      have h : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 <
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        simpa using rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
          (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL1
      rwa [rightRiseX_of_ge T σ g ord hy30.le] at h
    have h3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
    obtain ⟨a, ha, z, hza, hz3⟩ := leftRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g + 3))
      (q₂ := liftVert T σ (togPl g ord) (togP g + 4))
      hy30 (by linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1]) le_rfl le_rfl hyo.2.2.2.2.2.2.le
      (Or.inl ⟨by rw [h3_lo]; exact hrL3.le, by rw [leftRiseX_at_v0]; exact hrR0.le⟩)
    refine ⟨a, 3, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
      le_rfl, le_rfl, z, hza, ?_⟩
    rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]
  · -- Pair `(1, 2)`: `a ∈ {-2, -1, 0}`, `b ∈ {2, 3}`!
    have hrL2 := leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
    have hrR1 := rightRiseX_lt_of_togLeft T σ g ord (d := 1) (Or.inr (Or.inr rfl))
      hyo.2.2.2.1.le hL1
    by_cases hcmp : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2 ≤
        leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 1)).2
    · obtain ⟨a, b, ha, hb, hc⟩ := leftRise_cross_rightRise T σ g ord hyo.2.2.2.1 le_rfl
        hyo.2.2.1.le (Or.inl ⟨by rw [rightRiseX_at_v2]; exact hrL2.le, hcmp⟩)
      exact ⟨a, b, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
        by rcases hb with rfl | rfl <;> omega, by rcases hb with rfl | rfl <;> omega, hc⟩
    · push Not at hcmp
      by_cases hcmp0 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 ≤
          (liftVert T σ (togPl g ord) (togP g)).1
      · obtain ⟨a, b, ha, hb, hc⟩ := leftRise_cross_rightRise T σ g ord hyo.2.2.1 hyo.2.2.2.1.le
          le_rfl (Or.inl ⟨hcmp.le, by rw [leftRiseX_at_v0]; exact hcmp0⟩)
        exact ⟨a, b, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
          by rcases hb with rfl | rfl <;> omega, by rcases hb with rfl | rfl <;> omega, hc⟩
      · push Not at hcmp0
        have hta_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
            (liftVert T σ (togPl g ord) (togP g))
            (liftVert T σ (togPl g ord) (togP g + 1)).2 =
            (liftVert T σ (togPl g ord) (togP g + 1)).1 := by simp [segXAt]
        have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
            (liftVert T σ (togPl g ord) (togP g))
            (liftVert T σ (togPl g ord) (togP g)).2 =
            (liftVert T σ (togPl g ord) (togP g)).1 := by
          unfold segXAt
          have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
              (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
          field_simp [hne]; ring
        obtain ⟨b, hb, z, hzb, hzta⟩ := rightRise_cross_seg T σ g ord
          (q₁ := liftVert T σ (togPl g ord) (togP g + 1))
          (q₂ := liftVert T σ (togPl g ord) (togP g))
          hyo.2.2.1 hyo.2.2.2.1.le hyo.2.2.2.2.2.2.le le_rfl le_rfl
          (Or.inl ⟨by rw [hta_lo]; exact hrR1.le, by rw [hta_hi]; exact hcmp0.le⟩)
        refine ⟨0, b, by omega, by omega, by rcases hb with rfl | rfl <;> omega,
          by rcases hb with rfl | rfl <;> omega, z, ?_, hzb⟩
        rw [add_zero, segment_symm]; exact hzta
  · -- Pair `(1, 3)`: `a ∈ {-2, -1, 0}`, `b = 3`!
    have hx1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
      tog_U_comp_v3_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
    have hy30 := tog_y3_lt_y0_of_left_v3_gt T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL2 hx1
    have hta_3 := tog_ta_x_gt_v3 T σ g ord hL2 hy30 hx1
    have hrL3 := leftRiseX_lt_v3_of_togLeft T σ g ord hy30.le hL2
    have h3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
    by_cases hcmp : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g)).2 ≤
        (liftVert T σ (togPl g ord) (togP g)).1
    · obtain ⟨a, ha, z, hza, hz3⟩ := leftRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g + 3))
        (q₂ := liftVert T σ (togPl g ord) (togP g + 4))
        hy30 (by linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1]) le_rfl le_rfl hyo.2.2.2.2.2.2.le
        (Or.inl ⟨by rw [h3_lo]; exact hrL3.le, by rw [leftRiseX_at_v0]; exact hcmp⟩)
      refine ⟨a, 3, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
        le_rfl, le_rfl, z, hza, ?_⟩
      rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]
    · push Not at hcmp
      have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g))
          (liftVert T σ (togPl g ord) (togP g)).2 =
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        unfold segXAt
        have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
            (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
        field_simp [hne]; ring
      obtain ⟨z, hzta, hz3⟩ := seg_cross_on_interval hy30 hyo.2.2.2.2.2.1.le le_rfl
        le_rfl hyo.2.2.2.2.2.2.le
        (Or.inr ⟨by rw [h3_lo]; exact hta_3.le, by rw [hta_hi]; exact hcmp.le⟩)
      refine ⟨0, 3, by omega, by omega, le_rfl, le_rfl, z, ?_, ?_⟩
      · rw [add_zero, segment_symm]; exact hzta
      · rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]
  · -- Pair `(2, 3)`: `a ∈ {-2, -1, 0}`, `b = 3`!
    have hx2 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 :=
      tog_U_comp_v3_of_left T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hL1
    have hy30 := tog_y3_lt_y0_of_left_v3_gt T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hL2 hx2
    have hss12 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 1)
      (by omega) (by omega) le_rfl hL2.1
      hyo.2.2.2.2.2.1.le
      (by rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring]
          linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
    rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
    have hx1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
      by_contra hle; push Not at hle
      have hne : (liftVert T σ (togPl g ord) (togP g + 1)).1 ≠
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
        intro heq
        have h1 : (liftVert T σ (togPl g ord) ((vSlot g 3).val : ℤ)).1 =
            (liftVert T σ (togPl g ord) (((vSlot g 3).val : ℤ) + ((m : ℕ) : ℤ))).1 := by
          obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
          have ha := congrArg Prod.fst (hq 0)
          have hb := congrArg Prod.fst (hq m)
          have hmod : togP g + 3 + (m : ℤ) = (togP g + 1) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [hmod, liftVert_add_period] at hb
          simp only [add_zero, Prod.fst_add] at ha hb
          linarith
        exact liftVert_x_ne T σ (togPl g ord) (vSlot g 3) (r := m) (by have := T.hm; omega)
          (by omega) h1.symm
      have hlt2 := hss12.mp (lt_of_le_of_ne hle hne); linarith
    have hta_3 := tog_ta_x_gt_v3 T σ g ord hL2 hy30 hx1
    have hrL3 := leftRiseX_lt_v3_of_togLeft T σ g ord hy30.le hL2
    have h3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
    by_cases hcmp : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g)).2 ≤
        (liftVert T σ (togPl g ord) (togP g)).1
    · obtain ⟨a, ha, z, hza, hz3⟩ := leftRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g + 3))
        (q₂ := liftVert T σ (togPl g ord) (togP g + 4))
        hy30 (by linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1]) le_rfl le_rfl hyo.2.2.2.2.2.2.le
        (Or.inl ⟨by rw [h3_lo]; exact hrL3.le, by rw [leftRiseX_at_v0]; exact hcmp⟩)
      refine ⟨a, 3, by rcases ha with rfl | rfl <;> omega, by rcases ha with rfl | rfl <;> omega,
        le_rfl, le_rfl, z, hza, ?_⟩
      rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]
    · push Not at hcmp
      have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g))
          (liftVert T σ (togPl g ord) (togP g)).2 =
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        unfold segXAt
        have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
            (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
        field_simp [hne]; ring
      obtain ⟨z, hzta, hz3⟩ := seg_cross_on_interval hy30 hyo.2.2.2.2.2.1.le le_rfl
        le_rfl hyo.2.2.2.2.2.2.le
        (Or.inr ⟨by rw [h3_lo]; exact hta_3.le, by rw [hta_hi]; exact hcmp.le⟩)
      refine ⟨0, 3, by omega, by omega, le_rfl, le_rfl, z, ?_, ?_⟩
      · rw [add_zero, segment_symm]; exact hzta
      · rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]

/-- **Core Lemma 2 Exclusivity**: if at least two distinct slots are `IsTogLeft`, then NO slot
is `IsTogRight`. -/
lemma reflectX_reflectX {m : ℕ} (T : NormIndDrop m) : T.reflectX.reflectX = T := by
  cases T with
  | mk hm s hu_x hu_y ht1_y ht2_y hrise hdist hsubsum_x hnotDepth2 =>
    dsimp only [NormIndDrop.reflectX]
    congr 1
    cases s with
    | mk steps sum_eq_zero =>
      dsimp only [StepList.mapLinear]
      congr 1
      funext i; ext <;> simp [reflectXEquiv]

/-- Helper: `leftRiseX (y_3) > x(v_3)` when `v_3 ∈ R` and `y_3 ≤ y_0`. -/
lemma leftRiseX_gt_v3_of_togRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (h30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
      (liftVert T σ (togPl g ord) (togP g)).2)
    (hR3 : IsTogRight T σ g ord (vSlot g 3)) :
    (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 3)).2 := by
  have h := leftRiseX_lt_v3_of_togLeft T.reflectX σ g ord
    (by simpa [reflectX_liftVert] using h30)
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR3)
  rw [reflectX_liftVert, reflectX_leftRiseX] at h
  linarith

/-- Helper: `v_{-1} ∈ R` with `y_2 ≤ y_{-1}` cannot coexist with `v_0 ∈ L` or `v_1 ∈ L`. -/
lemma tog_not_right_vm1_of_y2_le {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hRm1 : IsTogRight T σ g ord (vSlot g (-1)))
    (hy2m1 : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
      (liftVert T σ (togPl g ord) (togP g - 1)).2)
    (hL01 : IsTogLeft T σ g ord (vSlot g 0) ∨ IsTogLeft T σ g ord (vSlot g 1)) : False := by
  have hyo := tog_y_order T σ g ord
  have hm1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g - 1)).2 := by
    have h := rightRiseX_gt_of_togRight T σ g ord (d := -1) (Or.inl rfl)
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring]; exact hy2m1) hRm1
    rwa [show togP g + (-1 : ℤ) = togP g - 1 by ring] at h
  by_cases h0 : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 ≤
      (liftVert T σ (togPl g ord) (togP g)).1
  · have hRi_lo : segXAt (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by simp [segXAt]
    have hRi_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g))
        (liftVert T σ (togPl g ord) (togP g)).2 =
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      unfold segXAt
      have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
          (liftVert T σ (togPl g ord) (togP g - 1)).2 ≠ 0 := by linarith [hyo.2.1, hyo.2.2.1]
      field_simp [hne]; ring
    obtain ⟨b, hb, z, hzb, hzRi⟩ := rightRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g - 1))
      (q₂ := liftVert T σ (togPl g ord) (togP g))
      (lt_trans hyo.2.1 hyo.2.2.1) hy2m1 hyo.2.2.2.2.2.2.le le_rfl le_rfl
      (Or.inr ⟨by rw [hRi_lo]; exact hm1.le, by rw [hRi_hi]; exact h0⟩)
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (-1 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (-1 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                       (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
      refine ⟨z, ?_, hzb⟩
      rwa [show togP g + (-1 : ℤ) + 1 = togP g by ring,
        show togP g + (-1 : ℤ) = togP g - 1 by ring]
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := -1) (b := b)
      (by omega) (by rcases hb with rfl | rfl <;> omega) (by rcases hb with rfl | rfl <;> omega)
      hcross (vSlot g (-1)) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rcases hb with rfl | rfl <;> rw [abs_of_neg (by omega)] <;> omega)) hRm1.1
  · push Not at h0
    rcases hL01 with hL0 | hL1
    · have h0' : rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 <
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        simpa using rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
          (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL0
      linarith
    · have h1 := rightRiseX_lt_of_togLeft T σ g ord (d := 1) (Or.inr (Or.inr rfl))
        hyo.2.2.2.1.le hL1
      have hta_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g))
          (liftVert T σ (togPl g ord) (togP g + 1)).2 =
          (liftVert T σ (togPl g ord) (togP g + 1)).1 := by simp [segXAt]
      have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g))
          (liftVert T σ (togPl g ord) (togP g)).2 =
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        unfold segXAt
        have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
            (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
        field_simp [hne]; ring
      obtain ⟨b, hb, z, hzb, hzta⟩ := rightRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g + 1))
        (q₂ := liftVert T σ (togPl g ord) (togP g))
        hyo.2.2.1 hyo.2.2.2.1.le hyo.2.2.2.2.2.2.le le_rfl le_rfl
        (Or.inl ⟨by rw [hta_lo]; exact h1.le, by rw [hta_hi]; exact h0.le⟩)
      have hcross : ∃ z' : Plane,
          z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (0 : ℤ)))
                         (liftVert T σ (togPl g ord) (togP g + (0 : ℤ) + 1)) ∧
          z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                         (liftVert T σ (togPl g ord) (togP g + b + 1)) := by
        refine ⟨z, ?_, hzb⟩
        rw [add_zero, segment_symm]; exact hzta
      exact tog_not_valid_of_local_edge_cross T σ g ord (a := 0) (b := b)
        (by omega) (by rcases hb with rfl | rfl <;> omega) (by rcases hb with rfl | rfl <;> omega)
        hcross (vSlot g (-1)) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
          have := T.hm; rcases hb with rfl | rfl <;> rw [abs_of_neg (by omega)] <;> omega)) hRm1.1

/-- Helper: `v_3 ∈ R` with `y_3 ≤ y_0` cannot coexist with `v_1 ∈ L` or `v_2 ∈ L`. -/
lemma tog_not_right_v3_of_y3_le {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hR3 : IsTogRight T σ g ord (vSlot g 3))
    (hy30 : (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
      (liftVert T σ (togPl g ord) (togP g)).2)
    (hL12 : IsTogLeft T σ g ord (vSlot g 1) ∨ IsTogLeft T σ g ord (vSlot g 2)) : False := by
  have hyo := tog_y_order T σ g ord
  have h3 := leftRiseX_gt_v3_of_togRight T σ g ord hy30 hR3
  by_cases h2 : leftRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
      (liftVert T σ (togPl g ord) (togP g + 2)).1
  · have hRi1_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
        (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 =
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
    have hRi1_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
        (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
      unfold segXAt
      have hne : (liftVert T σ (togPl g ord) (togP g + 3)).2 -
          (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by
        linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1]
      field_simp [hne]; ring
    obtain ⟨a, ha, z, hza, hzRi1⟩ := leftRise_cross_seg T σ g ord
      (q₁ := liftVert T σ (togPl g ord) (togP g + 2))
      (q₂ := liftVert T σ (togPl g ord) (togP g + 3))
      (lt_trans hyo.2.2.2.1 hyo.2.2.2.2.2.1) hyo.2.2.2.2.1.le hy30 le_rfl le_rfl
      (Or.inl ⟨by rw [hRi1_lo]; exact h2, by rw [hRi1_hi]; exact h3.le⟩)
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                       (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (2 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (2 : ℤ) + 1)) := by
      refine ⟨z, hza, ?_⟩
      rwa [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring]
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := a) (b := 2)
      (by rcases ha with rfl | rfl <;> omega) (by omega) (by rcases ha with rfl | rfl <;> omega)
      hcross (vSlot g 3) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rcases ha with rfl | rfl <;> rw [abs_of_pos (by omega)] <;> omega)) hR3.1
  · push Not at h2
    rcases hL12 with hL1 | hL2
    · have h1 := leftRiseX_lt_of_togLeft T σ g ord (d := 1) (Or.inl rfl) hL1
      have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g + 2)).2 =
          (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
      have htb_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
          (liftVert T σ (togPl g ord) (togP g + 1))
          (liftVert T σ (togPl g ord) (togP g + 1)).2 =
          (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
        unfold segXAt
        have hne : (liftVert T σ (togPl g ord) (togP g + 1)).2 -
            (liftVert T σ (togPl g ord) (togP g + 2)).2 ≠ 0 := by linarith [hyo.2.2.2.1]
        field_simp [hne]; ring
      obtain ⟨a, ha, z, hza, hztb⟩ := leftRise_cross_seg T σ g ord
        (q₁ := liftVert T σ (togPl g ord) (togP g + 2))
        (q₂ := liftVert T σ (togPl g ord) (togP g + 1))
        hyo.2.2.2.1 hyo.2.2.2.2.1.le hyo.2.2.1.le le_rfl le_rfl
        (Or.inr ⟨by rw [htb_lo]; exact h2.le, by rw [htb_hi]; exact h1.le⟩)
      have hcross : ∃ z' : Plane,
          z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                         (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
          z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (1 : ℤ)))
                         (liftVert T σ (togPl g ord) (togP g + (1 : ℤ) + 1)) := by
        refine ⟨z, hza, ?_⟩
        rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
      exact tog_not_valid_of_local_edge_cross T σ g ord (a := a) (b := 1)
        (by rcases ha with rfl | rfl <;> omega) (by omega) (by rcases ha with rfl | rfl <;> omega)
        hcross (vSlot g 3) (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
          have := T.hm; rcases ha with rfl | rfl <;> rw [abs_of_pos (by omega)] <;> omega)) hR3.1
    · have h2' := leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
      linarith

/-- Helper: `y(z) ≤ y_{-1}` for any point `z ∈ segment (v_{-2}) (v_{-1})`, and
`y_3 ≤ y(z)` for any point `z ∈ segment (v_3) (v_4)`, so `a = -2` cannot cross `b = 3`,
`a = -2` crossing `b ≥ 0` gives `y_2 ≤ y_{-1}`, and `b = 3` crossing `a ≤ 1` gives `y_3 ≤ y_0`. -/
lemma tog_y_bounds_of_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {a b : ℤ}
    (hcross : ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + a))
                    (liftVert T σ (togPl g ord) (togP g + a + 1)) ∧
      z ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + b))
                    (liftVert T σ (togPl g ord) (togP g + b + 1))) :
    (a = -2 → b = 3 → False) ∧
    (a = -2 → (b = 0 ∨ b = 1 ∨ b = 2) →
      (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
        (liftVert T σ (togPl g ord) (togP g - 1)).2) ∧
    (b = 3 → (a = -1 ∨ a = 0 ∨ a = 1) →
      (liftVert T σ (togPl g ord) (togP g + 3)).2 ≤
        (liftVert T σ (togPl g ord) (togP g)).2) := by
  have hyo := tog_y_order T σ g ord
  have hy34 : (liftVert T σ (togPl g ord) (togP g + 3)).2 <
      (liftVert T σ (togPl g ord) (togP g + 4)).2 := by
    have hr3 : isRise σ (togPl g ord) (togP g + 3) :=
      tog_isRise_of_range σ g ord (d := 3) (by omega) (by have := T.hm; omega)
    have hpos : 0 < (resStep T σ (togPl g ord) (modFin m (togP g + 3))).2 :=
      lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (resStep_y_of_isRise T σ _ _ hr3)
    have hs := congrArg Prod.snd (liftVert_succ T σ (togPl g ord) (togP g + 3))
    rw [show togP g + 3 + 1 = togP g + 4 by ring] at hs
    simp only [Prod.snd_add] at hs; linarith
  rcases hcross with ⟨z, hza, hzb⟩
  have hseg_le : ∀ p₁ p₂ : Plane, z ∈ segment ℝ p₁ p₂ → z.2 ≤ max p₁.2 p₂.2 := by
    intro p₁ p₂ ⟨s, t, hs, ht, hst, hzt⟩
    have hy := congrArg Prod.snd hzt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy
    rw [← hy]
    have h1 : s * p₁.2 ≤ s * max p₁.2 p₂.2 := mul_le_mul_of_nonneg_left (le_max_left _ _) hs
    have h2 : t * p₂.2 ≤ t * max p₁.2 p₂.2 := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
    have h3 : s * max p₁.2 p₂.2 + t * max p₁.2 p₂.2 = max p₁.2 p₂.2 := by
      calc s * max p₁.2 p₂.2 + t * max p₁.2 p₂.2 = (s + t) * max p₁.2 p₂.2 := by ring
      _ = max p₁.2 p₂.2 := by rw [hst, one_mul]
    linarith
  have hseg_ge : ∀ p₁ p₂ : Plane, z ∈ segment ℝ p₁ p₂ → min p₁.2 p₂.2 ≤ z.2 := by
    intro p₁ p₂ ⟨s, t, hs, ht, hst, hzt⟩
    have hy := congrArg Prod.snd hzt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy
    rw [← hy]
    have h1 : s * min p₁.2 p₂.2 ≤ s * p₁.2 := mul_le_mul_of_nonneg_left (min_le_left _ _) hs
    have h2 : t * min p₁.2 p₂.2 ≤ t * p₂.2 := mul_le_mul_of_nonneg_left (min_le_right _ _) ht
    have h3 : s * min p₁.2 p₂.2 + t * min p₁.2 p₂.2 = min p₁.2 p₂.2 := by
      calc s * min p₁.2 p₂.2 + t * min p₁.2 p₂.2 = (s + t) * min p₁.2 p₂.2 := by ring
      _ = min p₁.2 p₂.2 := by rw [hst, one_mul]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl
    rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring] at hza
    rw [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hzb
    have h1 := hseg_le _ _ hza
    have h2 := hseg_ge _ _ hzb
    rw [max_eq_right hyo.1.le] at h1
    rw [min_eq_left hy34.le] at h2
    linarith [hyo.2.1, hyo.2.2.2.2.2.1]
  · rintro rfl hb
    rw [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
        show togP g + (-2 : ℤ) = togP g - 2 by ring] at hza
    have h1 := hseg_le _ _ hza
    rw [max_eq_right hyo.1.le] at h1
    have h2 := hseg_ge _ _ hzb
    rcases hb with rfl | rfl | rfl
    · rw [add_zero] at h2
      have : (liftVert T σ (togPl g ord) (togP g + 2)).2 ≤
          min (liftVert T σ (togPl g ord) (togP g)).2 (liftVert T σ (togPl g ord) (togP g + 1)).2 :=
        le_min (by linarith [hyo.2.2.1, hyo.2.2.2.1]) hyo.2.2.2.1.le
      linarith
    · rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at h2
      rw [min_eq_right hyo.2.2.2.1.le] at h2; linarith
    · rw [show togP g + (2 : ℤ) + 1 = togP g + 3 by ring] at h2
      rw [min_eq_left (by linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])] at h2; linarith
  · rintro rfl ha
    rw [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring] at hzb
    have h2 := hseg_ge _ _ hzb
    rw [min_eq_left hy34.le] at h2
    have h1 := hseg_le _ _ hza
    rcases ha with rfl | rfl | rfl
    · rw [show togP g + (-1 : ℤ) + 1 = togP g by ring,
          show togP g + (-1 : ℤ) = togP g - 1 by ring] at h1
      rw [max_eq_right (by linarith [hyo.2.1, hyo.2.2.1])] at h1; linarith
    · rw [add_zero] at h1
      rw [max_eq_left hyo.2.2.1.le] at h1; linarith
    · rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at h1
      rw [max_eq_left hyo.2.2.2.1.le] at h1; linarith [hyo.2.2.1]

/-- **Core Lemma 2 Exclusivity**: if at least two distinct slots are `IsTogLeft`, then NO slot
is `IsTogRight`. -/
lemma tog_no_right_of_two_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {k₁ k₂ k₃ : Fin (m + 2)}
    (hne : k₁ ≠ k₂) (hL1 : IsTogLeft T σ g ord k₁) (hL2 : IsTogLeft T σ g ord k₂)
    (hR3 : IsTogRight T σ g ord k₃) : False := by
  have hk1W : k₁ = vSlot g (-1) ∨ k₁ = vSlot g 0 ∨ k₁ = vSlot g 1 ∨
      k₁ = vSlot g 2 ∨ k₁ = vSlot g 3 := by
    rcases mem_remoteU_or_W5 T g k₁ with hU | hW
    · exact absurd (tog_remoteU_unique_left T σ g ord hU hL1 hL2).symm hne
    · exact hW
  have hk2W : k₂ = vSlot g (-1) ∨ k₂ = vSlot g 0 ∨ k₂ = vSlot g 1 ∨
      k₂ = vSlot g 2 ∨ k₂ = vSlot g 3 := by
    rcases mem_remoteU_or_W5 T g k₂ with hU | hW
    · exact absurd (tog_remoteU_unique_left T σ g ord hU hL2 hL1) hne
    · exact hW
  have hex : ∃ d₁ d₂ : ℤ,
      (d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3) ∧
      (d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3) ∧
      d₁ < d₂ ∧ IsTogLeft T σ g ord (vSlot g d₁) ∧ IsTogLeft T σ g ord (vSlot g d₂) := by
    have h1 : ∃ d₁ : ℤ, (d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3) ∧ k₁ = vSlot g d₁ := by
      rcases hk1W with rfl | rfl | rfl | rfl | rfl
      · exact ⟨-1, Or.inl rfl, rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    have h2 : ∃ d₂ : ℤ, (d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3) ∧ k₂ = vSlot g d₂ := by
      rcases hk2W with rfl | rfl | rfl | rfl | rfl
      · exact ⟨-1, Or.inl rfl, rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    rcases h1 with ⟨d₁, hd1, rfl⟩; rcases h2 with ⟨d₂, hd2, rfl⟩
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact ⟨d₁, d₂, hd1, hd2, hlt, hL1, hL2⟩
    · exact absurd rfl hne
    · exact ⟨d₂, d₁, hd2, hd1, hgt, hL2, hL1⟩
  rcases hex with ⟨d₁, d₂, hd1, hd2, hlt, hLa, hLb⟩
  obtain ⟨a, b, ha, had1, hd2b, hb, hcross⟩ :=
    tog_two_left_forces_cross T σ g ord hd1 hd2 hlt hLa hLb
  have hbetween : ∃ d : ℤ, a < d ∧ d ≤ b ∧ k₃ = vSlot g d := by
    by_contra hno; push Not at hno
    exact tog_not_valid_of_local_edge_cross T σ g ord ha hb (by omega) hcross k₃ hno hR3.1
  rcases hbetween with ⟨d₃, hd3a, hd3b, rfl⟩
  have hd3_range : d₃ = -1 ∨ d₃ = 0 ∨ d₃ = 1 ∨ d₃ = 2 ∨ d₃ = 3 := by omega
  have hnot_R0_L1 : IsTogRight T σ g ord (vSlot g 0) → IsTogLeft T σ g ord (vSlot g 1) → False := by
    intro h0 h1
    exact tog_not_left_v0_right_v1 T.reflectX σ g ord
      ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp h0)
      ((isTogRight_iff_isTogLeft_reflectX T.reflectX σ g ord _).mpr
        (by rwa [reflectX_reflectX]))
  have hnot_L1_R2 : IsTogLeft T σ g ord (vSlot g 1) → IsTogRight T σ g ord (vSlot g 2) → False := by
    intro h1 h2
    exact tog_not_right_v1_left_v2 T.reflectX σ g ord
      ((isTogRight_iff_isTogLeft_reflectX T.reflectX σ g ord _).mpr
        (by rwa [reflectX_reflectX]))
      ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp h2)
  have hyb := tog_y_bounds_of_cross T σ g ord hcross
  rcases hd1 with rfl | rfl | rfl | rfl | rfl <;>
  rcases hd2 with rfl | rfl | rfl | rfl | rfl <;>
  rcases hd3_range with rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals try exact not_togLeft_and_togRight T σ g ord _ ⟨hLa, hR3⟩
  all_goals try exact not_togLeft_and_togRight T σ g ord _ ⟨hLb, hR3⟩
  all_goals try exact not_togLeft_vm1_and_v3 T σ g ord hLa hLb
  all_goals try exact tog_not_left_v0_right_v1 T σ g ord hLa hR3
  all_goals try exact tog_not_left_v0_right_v1 T σ g ord hLb hR3
  all_goals try exact tog_not_right_v1_left_v2 T σ g ord hR3 hLa
  all_goals try exact tog_not_right_v1_left_v2 T σ g ord hR3 hLb
  all_goals try exact hnot_R0_L1 hR3 hLa
  all_goals try exact hnot_R0_L1 hR3 hLb
  all_goals try exact hnot_L1_R2 hLa hR3
  all_goals try exact hnot_L1_R2 hLb hR3
  all_goals try exact tog_not_left_vm1_right_v0_left_v2 T σ g ord hLa hR3 hLb
  all_goals try exact tog_not_left_v0_right_v2_left_v3 T σ g ord hLa hR3 hLb
  -- First close all `a = -2, b = 3` impossible cases in one stroke!
  all_goals try exact hyb.1 (by omega) (by omega)
  -- Close all `d₃ = -1` (`v_{-1} ∈ R`) cases with `hLa` or `hLb` at `0` or `1`
  all_goals try (
    have ha2 : a = -2 := by omega
    have hb_ne3 : b ≠ 3 := fun hb3 => hyb.1 ha2 hb3
    exact tog_not_right_vm1_of_y2_le T σ g ord hR3 (hyb.2.1 ha2 (by omega)) (Or.inl hLa))
  all_goals try (
    have ha2 : a = -2 := by omega
    have hb_ne3 : b ≠ 3 := fun hb3 => hyb.1 ha2 hb3
    exact tog_not_right_vm1_of_y2_le T σ g ord hR3 (hyb.2.1 ha2 (by omega)) (Or.inr hLa))
  -- Close all `d₃ = 3` (`v_3 ∈ R`) cases with `hLa` or `hLb` at `1` or `2`
  all_goals try (
    have hb3 : b = 3 := by omega
    have ha_ne : a ≠ -2 := fun ha2 => hyb.1 ha2 hb3
    exact tog_not_right_v3_of_y3_le T σ g ord hR3 (hyb.2.2 hb3 (by omega)) (Or.inl hLa))
  all_goals try (
    have hb3 : b = 3 := by omega
    have ha_ne : a ≠ -2 := fun ha2 => hyb.1 ha2 hb3
    exact tog_not_right_v3_of_y3_le T σ g ord hR3 (hyb.2.2 hb3 (by omega)) (Or.inl hLb))
  all_goals try (
    have hb3 : b = 3 := by omega
    have ha_ne : a ≠ -2 := fun ha2 => hyb.1 ha2 hb3
    exact tog_not_right_v3_of_y3_le T σ g ord hR3 (hyb.2.2 hb3 (by omega)) (Or.inr hLb))
  -- Remaining 2 cases: `(-1, 0)` with `d₃ = 2`, and `(2, 3)` with `d₃ = 0`!
  · -- `(-1, 0)` with `d₃ = 2`: `R_{i-1}` (`a = -2`) crosses `t_b` (`b = 1`), killing `v_2`!
    have hyo := tog_y_order T σ g ord
    have hx0 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      simpa using tog_U_comp_vm1_of_left T σ g ord (d := 0) (Or.inl rfl) hLb
    have hy2m1 := tog_y2_lt_ym1_of_left_vm1_gt T σ g ord (d := 0) (Or.inl rfl) hLa
      (by simpa using hx0)
    have hss01 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 0)
      le_rfl (by omega) (by omega) hLa.1
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; linarith [hyo.2.1, hyo.2.2.1])
      (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; exact hyo.2.1.le)
    rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero] at hss01
    have hx1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
      by_contra hle; push Not at hle
      have hne : (liftVert T σ (togPl g ord) (togP g + 1)).1 ≠
          (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
        intro heq
        have h1 : (liftVert T σ (togPl g ord) ((vSlot g (-1)).val : ℤ)).1 =
            (liftVert T σ (togPl g ord) (((vSlot g (-1)).val : ℤ) + (2 : ℕ))).1 := by
          obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord (-1)
          have hq0 := congrArg Prod.fst (hq 0); have hq2 := congrArg Prod.fst (hq 2)
          simp only [add_zero, Prod.fst_add] at hq0 hq2
          rw [show togP g + (-1 : ℤ) = togP g - 1 by ring] at hq0
          rw [show togP g + (-1 : ℤ) + 2 = togP g + 1 by ring] at hq2
          push_cast; linarith
        exact liftVert_x_ne T σ (togPl g ord) (vSlot g (-1)) (r := 2) (by omega)
          (by have := T.hm; omega) h1.symm
      have hlt0 := hss01.mpr (lt_of_le_of_ne hle hne); linarith
    have htb_m1 := tog_tb_x_gt_vm1 T σ g ord hLa hy2m1 hx1
    have hrL2 : (liftVert T σ (togPl g ord) (togP g + 2)).1 <
        segXAt (liftVert T σ (togPl g ord) (togP g - 2))
               (liftVert T σ (togPl g ord) (togP g - 1))
               (liftVert T σ (togPl g ord) (togP g + 2)).2 := by
      have h := leftRiseX_gt_of_togRight T σ g ord (d := 2) (Or.inr rfl) hR3
      rwa [leftRiseX_of_le T σ g ord hy2m1.le] at h
    have hm2_hi : segXAt (liftVert T σ (togPl g ord) (togP g - 2))
        (liftVert T σ (togPl g ord) (togP g - 1))
        (liftVert T σ (togPl g ord) (togP g - 1)).2 =
        (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
      rw [← leftRiseX_of_le T σ g ord le_rfl, leftRiseX_at_vm1]
    have htb_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 2))
        (liftVert T σ (togPl g ord) (togP g + 1))
        (liftVert T σ (togPl g ord) (togP g + 2)).2 =
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by simp [segXAt]
    obtain ⟨z, hzm2, hztb⟩ := seg_cross_on_interval hy2m1 hyo.2.2.2.2.1.le le_rfl
      le_rfl hyo.2.1.le (Or.inr ⟨by rw [htb_lo]; exact hrL2.le, by rw [hm2_hi]; exact htb_m1.le⟩)
    have hcross' : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (-2 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (-2 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (1 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (1 : ℤ) + 1)) := by
      refine ⟨z, ?_, ?_⟩
      · rwa [show togP g + (-2 : ℤ) + 1 = togP g - 1 by ring,
          show togP g + (-2 : ℤ) = togP g - 2 by ring]
      · rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring, segment_symm]; exact hztb
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := -2) (b := 1)
      le_rfl (by omega) (by omega) hcross' (vSlot g 2)
      (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rw [abs_of_pos (by omega)]; omega)) hR3.1
  · -- `(2, 3)` with `d₃ = 0`: `t_a` (`a = 0`) crosses `R_{i+2}` (`b = 3`), killing `v_0`!
    have hyo := tog_y_order T σ g ord
    have hx2 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 :=
      tog_U_comp_v3_of_left T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hLa
    have hy30 := tog_y3_lt_y0_of_left_v3_gt T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hLb hx2
    have hss12 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 1)
      (by omega) (by omega) le_rfl hLb.1
      hyo.2.2.2.2.2.1.le
      (by rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring]
          linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
    rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
    have hx1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 1)).1 := by
      by_contra hle; push Not at hle
      have hne : (liftVert T σ (togPl g ord) (togP g + 1)).1 ≠
          (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
        intro heq
        have h1 : (liftVert T σ (togPl g ord) ((vSlot g 3).val : ℤ)).1 =
            (liftVert T σ (togPl g ord) (((vSlot g 3).val : ℤ) + ((m : ℕ) : ℤ))).1 := by
          obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
          have hq0 := congrArg Prod.fst (hq 0); have hqm := congrArg Prod.fst (hq m)
          have hmod : togP g + 3 + (m : ℤ) = (togP g + 1) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [hmod, liftVert_add_period] at hqm
          simp only [add_zero, Prod.fst_add] at hq0 hqm
          linarith
        exact liftVert_x_ne T σ (togPl g ord) (vSlot g 3) (r := m) (by have := T.hm; omega)
          (by omega) h1.symm
      have hlt2 := hss12.mp (lt_of_le_of_ne hle hne); linarith
    have hta_3 := tog_ta_x_gt_v3 T σ g ord hLb hy30 hx1
    have hrR0 : (liftVert T σ (togPl g ord) (togP g)).1 <
        segXAt (liftVert T σ (togPl g ord) (togP g + 3))
               (liftVert T σ (togPl g ord) (togP g + 4))
               (liftVert T σ (togPl g ord) (togP g)).2 := by
      have h : (liftVert T σ (togPl g ord) (togP g)).1 <
          rightRiseX T σ g ord (liftVert T σ (togPl g ord) (togP g)).2 := by
        simpa using rightRiseX_gt_of_togRight T σ g ord (d := 0) (Or.inr (Or.inl rfl))
          (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1]) hR3
      rwa [rightRiseX_of_ge T σ g ord hy30.le] at h
    have h3_lo : segXAt (liftVert T σ (togPl g ord) (togP g + 3))
        (liftVert T σ (togPl g ord) (togP g + 4))
        (liftVert T σ (togPl g ord) (togP g + 3)).2 =
        (liftVert T σ (togPl g ord) (togP g + 3)).1 := by simp [segXAt]
    have hta_hi : segXAt (liftVert T σ (togPl g ord) (togP g + 1))
        (liftVert T σ (togPl g ord) (togP g))
        (liftVert T σ (togPl g ord) (togP g)).2 =
        (liftVert T σ (togPl g ord) (togP g)).1 := by
      unfold segXAt
      have hne : (liftVert T σ (togPl g ord) (togP g)).2 -
          (liftVert T σ (togPl g ord) (togP g + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
      field_simp [hne]; ring
    obtain ⟨z, hzta, hz3⟩ := seg_cross_on_interval hy30 hyo.2.2.2.2.2.1.le le_rfl
      le_rfl hyo.2.2.2.2.2.2.le
      (Or.inr ⟨by rw [h3_lo]; exact hta_3.le, by rw [hta_hi]; exact hrR0.le⟩)
    have hcross' : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (0 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (0 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ (togPl g ord) (togP g + (3 : ℤ)))
                       (liftVert T σ (togPl g ord) (togP g + (3 : ℤ) + 1)) := by
      refine ⟨z, ?_, ?_⟩
      · rw [add_zero, segment_symm]; exact hzta
      · rwa [show togP g + (3 : ℤ) + 1 = togP g + 4 by ring]
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := 0) (b := 3)
      (by omega) le_rfl (by omega) hcross' (vSlot g 0)
      (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        have := T.hm; rw [abs_of_neg (by omega)]; omega)) hR3.1

/-- Mirror of `tog_no_right_of_two_left`: if two distinct slots are `IsTogRight`, then NO slot
is `IsTogLeft`. -/
lemma tog_no_left_of_two_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {k₁ k₂ k₃ : Fin (m + 2)}
    (hne : k₁ ≠ k₂) (hR1 : IsTogRight T σ g ord k₁) (hR2 : IsTogRight T σ g ord k₂)
    (hL3 : IsTogLeft T σ g ord k₃) : False :=
  tog_no_right_of_two_left T.reflectX σ g ord hne
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR1)
    ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp hR2)
    ((isTogRight_iff_isTogLeft_reflectX T.reflectX σ g ord _).mpr
      (by rwa [reflectX_reflectX]))

/-- **Lemma 2 (Cardinality Bound)**: every together placement has at most `4` valid slots! -/
theorem tog_valid_le_four {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    (validSlots T σ (togPl g ord)).card ≤ 4 := by
  classical
  have hcard4 : ∀ a b c d : Fin (m + 2), ({a, b, c, d} : Finset (Fin (m + 2))).card ≤ 4 := by
    intro a b c d
    calc ({a, b, c, d} : Finset _).card ≤ ({b, c, d} : Finset _).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ ({c, d} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({d} : Finset _).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp
  let L := (validSlots T σ (togPl g ord)).filter (fun k => IsTogLeft T σ g ord k)
  let R := (validSlots T σ (togPl g ord)).filter (fun k => IsTogRight T σ g ord k)
  have hsub : validSlots T σ (togPl g ord) ⊆ L ∪ R := by
    intro k hk
    rw [Finset.mem_union]
    rcases tog_valid_left_or_right T σ g ord k hk with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hR⟩)
  have hcard_le : (validSlots T σ (togPl g ord)).card ≤ L.card + R.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le L R)
  have hL_le : L.card ≤ 4 := by
    by_cases hL2 : L.card ≤ 1
    · omega
    · push Not at hL2
      obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hL2
      have hL_W5 : L ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
        intro k hk
        have hLk := (Finset.mem_filter.mp hk).2
        rcases mem_remoteU_or_W5 T g k with hU | hW
        · have h1 := tog_remoteU_unique_left T σ g ord hU hLk (Finset.mem_filter.mp hk₁).2
          have h2 := tog_remoteU_unique_left T σ g ord hU hLk (Finset.mem_filter.mp hk₂).2
          exact absurd (h1.trans h2.symm) hne
        · rcases hW with rfl | rfl | rfl | rfl | rfl <;> simp
      by_cases hm1 : vSlot g (-1) ∈ L
      · have hsub4 : L ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2} := by
          intro k hk
          have h5 := hL_W5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd (Finset.mem_filter.mp hk).2
              (fun h3 => not_togLeft_vm1_and_v3 T σ g ord (Finset.mem_filter.mp hm1).2 h3)
        exact le_trans (Finset.card_le_card hsub4) (hcard4 _ _ _ _)
      · have hsub4 : L ⊆ {vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
          intro k hk
          have h5 := hL_W5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hk hm1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        exact le_trans (Finset.card_le_card hsub4) (hcard4 _ _ _ _)
  have hR_le : R.card ≤ 4 := by
    -- By `reflectX`, `R` is `L` of `T.reflectX`!
    by_cases hR2 : R.card ≤ 1
    · omega
    · push Not at hR2
      obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hR2
      have hR_W5 : R ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
        intro k hk
        have hRk := (Finset.mem_filter.mp hk).2
        rcases mem_remoteU_or_W5 T g k with hU | hW
        · have h1 := tog_remoteU_unique_right T σ g ord hU hRk (Finset.mem_filter.mp hk₁).2
          have h2 := tog_remoteU_unique_right T σ g ord hU hRk (Finset.mem_filter.mp hk₂).2
          exact absurd (h1.trans h2.symm) hne
        · rcases hW with rfl | rfl | rfl | rfl | rfl <;> simp
      by_cases hm1 : vSlot g (-1) ∈ R
      · have hsub4 : R ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2} := by
          intro k hk
          have h5 := hR_W5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp
                (Finset.mem_filter.mp hk).2)
              (fun h3 => not_togLeft_vm1_and_v3 T.reflectX σ g ord
                ((isTogRight_iff_isTogLeft_reflectX T σ g ord _).mp
                  (Finset.mem_filter.mp hm1).2) h3)
        exact le_trans (Finset.card_le_card hsub4) (hcard4 _ _ _ _)
      · have hsub4 : R ⊆ {vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
          intro k hk
          have h5 := hR_W5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hk hm1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        exact le_trans (Finset.card_le_card hsub4) (hcard4 _ _ _ _)
  by_cases hL2 : 2 ≤ L.card
  · have hR0 : R.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro k hk
      obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      exact tog_no_right_of_two_left T σ g ord hne
        (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 (Finset.mem_filter.mp hk).2
    omega
  · by_cases hR2 : 2 ≤ R.card
    · have hL0 : L.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk
        obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        exact tog_no_left_of_two_right T σ g ord hne
          (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 (Finset.mem_filter.mp hk).2
      omega
    · omega

/-- **Left Type II property** for a together placement `(g, ord)`: every remote vertex `u ∈ U`
satisfies `x(u) < x(v_0) ∧ x(u) < x(v_2)`, and `x(v_{-1}) < x(v_0) ∧ x(v_3) < x(v_2)`. -/
def IsTogTypeIILeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) : Prop :=
  (∀ u ∈ remoteU g,
    (liftVert T σ (togPl g ord) (u.val : ℤ)).1 < (liftVert T σ (togPl g ord) (togP g)).1 ∧
    (liftVert T σ (togPl g ord) (u.val : ℤ)).1 < (liftVert T σ (togPl g ord) (togP g + 2)).1) ∧
  (liftVert T σ (togPl g ord) (togP g - 1)).1 < (liftVert T σ (togPl g ord) (togP g)).1 ∧
  (liftVert T σ (togPl g ord) (togP g + 3)).1 < (liftVert T σ (togPl g ord) (togP g + 2)).1

/-- **Right Type II property** (exact `reflectX` mirror of `IsTogTypeIILeft`). -/
def IsTogTypeIIRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) : Prop :=
  IsTogTypeIILeft T.reflectX σ g ord

/-- **Left Type I-R** (`validSlots = {v_1, v_2, v_3}`, all `IsTogLeft`, `v_0 ∉ validSlots`). -/
def IsTogTypeIRLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) : Prop :=
  validSlots T σ (togPl g ord) = {vSlot g 1, vSlot g 2, vSlot g 3} ∧
  IsTogLeft T σ g ord (vSlot g 1) ∧
  IsTogLeft T σ g ord (vSlot g 2) ∧
  IsTogLeft T σ g ord (vSlot g 3)

/-- **Left Type I-L** (`validSlots = {v_{-1}, v_0, v_1}`, all `IsTogLeft`, `v_2 ∉ validSlots`). -/
def IsTogTypeILLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) : Prop :=
  validSlots T σ (togPl g ord) = {vSlot g (-1), vSlot g 0, vSlot g 1} ∧
  IsTogLeft T σ g ord (vSlot g (-1)) ∧
  IsTogLeft T σ g ord (vSlot g 0) ∧
  IsTogLeft T σ g ord (vSlot g 1)

/-- **Lemma 2 Classification (Left branch)**: if `3 ≤ (validSlots T σ (togPl g ord)).card` and
all valid slots are `IsTogLeft`, then `(g, ord)` is Type I-R, Type I-L, or Type II Left. -/
lemma tog_classify_ge_three_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hcard : 3 ≤ (validSlots T σ (togPl g ord)).card)
    (hall : ∀ k ∈ validSlots T σ (togPl g ord), IsTogLeft T σ g ord k) :
    IsTogTypeIRLeft T σ g ord ∨ IsTogTypeILLeft T σ g ord ∨ IsTogTypeIILeft T σ g ord := by
  set S := validSlots T σ (togPl g ord)
  have hcard3 : ∀ a b c : Fin (m + 2), ({a, b, c} : Finset (Fin (m + 2))).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset _).card ≤ ({b, c} : Finset _).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ ({c} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 3 := by simp
  have hW5 : S ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
    intro k hk
    rcases mem_remoteU_or_W5 T g k with hU | hW
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have h1 := tog_remoteU_unique_left T σ g ord hU (hall k hk) (hall k₁ hk₁)
      have h2 := tog_remoteU_unique_left T σ g ord hU (hall k hk) (hall k₂ hk₂)
      exact absurd (h1.trans h2.symm) hne
    · rcases hW with rfl | rfl | rfl | rfl | rfl <;> simp
  have hv0_mem_imp : vSlot g 0 ∈ S →
      (∀ u ∈ remoteU g, (liftVert T σ (togPl g ord) (u.val : ℤ)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1) ∧
      (liftVert T σ (togPl g ord) (togP g - 1)).1 <
        (liftVert T σ (togPl g ord) (togP g)).1 := by
    intro h0
    refine ⟨fun u hu => ?_, by
      simpa using tog_U_comp_vm1_of_left T σ g ord (d := 0) (Or.inl rfl) (hall _ h0)⟩
    have hne : u ≠ vSlot g 0 := by
      intro heq; subst heq
      obtain ⟨k₁, hk₁, k₂, hk₂, hne'⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have h1 := tog_remoteU_unique_left T σ g ord hu (hall _ h0) (hall k₁ hk₁)
      have h2 := tog_remoteU_unique_left T σ g ord hu (hall _ h0) (hall k₂ hk₂)
      exact absurd (h1.trans h2.symm) hne'
    have hlt := (hall _ h0).2 u hu hne
    unfold vSlot at hlt; rw [liftVert_x_modFin] at hlt; simpa using hlt
  have hv2_mem_imp : vSlot g 2 ∈ S →
      (∀ u ∈ remoteU g, (liftVert T σ (togPl g ord) (u.val : ℤ)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1) ∧
      (liftVert T σ (togPl g ord) (togP g + 3)).1 <
        (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
    intro h2
    refine ⟨fun u hu => ?_, tog_U_comp_v3_of_left T σ g ord (d := 2)
      (Or.inr (Or.inr rfl)) (hall _ h2)⟩
    have hne : u ≠ vSlot g 2 := by
      intro heq; subst heq
      obtain ⟨k₁, hk₁, k₂, hk₂, hne'⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have h1 := tog_remoteU_unique_left T σ g ord hu (hall _ h2) (hall k₁ hk₁)
      have h2' := tog_remoteU_unique_left T σ g ord hu (hall _ h2) (hall k₂ hk₂)
      exact absurd (h1.trans h2'.symm) hne'
    have hlt := (hall _ h2).2 u hu hne
    unfold vSlot at hlt; rw [liftVert_x_modFin] at hlt; exact hlt
  by_cases h0 : vSlot g 0 ∈ S
  · by_cases h2 : vSlot g 2 ∈ S
    · -- Both `v_0, v_2 ∈ S` → Type II Left!
      right; right
      have p0 := hv0_mem_imp h0; have p2 := hv2_mem_imp h2
      exact ⟨fun u hu => ⟨p0.1 u hu, p2.1 u hu⟩, p0.2, p2.2⟩
    · -- `v_0 ∈ S, v_2 ∉ S`: either `{v_{-1}, v_0, v_1}` or `{v_0, v_1, v_3}`.
      by_cases hm1 : vSlot g (-1) ∈ S
      · -- `v_3 ∉ S`, so `S = {v_{-1}, v_0, v_1}` (Type I-L).
        have hsub3 : S ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1} := by
          intro k hk
          have h5 := hW5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hk h2
          · exact absurd (hall _ hk) (fun h3 => not_togLeft_vm1_and_v3 T σ g ord (hall _ hm1) h3)
        have heq : S = {vSlot g (-1), vSlot g 0, vSlot g 1} :=
          Finset.eq_of_subset_of_card_le hsub3 (by
            have := hcard3 (vSlot g (-1)) (vSlot g 0) (vSlot g 1)
            omega)
        right; left
        refine ⟨heq, hall _ hm1, hall _ h0, hall _ (by rw [heq]; simp)⟩
      · -- `v_{-1} ∉ S, v_2 ∉ S` → `S ⊆ {v_0, v_1, v_3}` and `S.card ≥ 3` → `S = {v_0, v_1, v_3}`!
        -- Prove Type II Left (`v_1, v_3 ∈ L` gives `x(v_3) < x(v_2)` via `t_b`).
        have hsub3 : S ⊆ {vSlot g 0, vSlot g 1, vSlot g 3} := by
          intro k hk
          have h5 := hW5 hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hk hm1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hk h2
          · exact Or.inr (Or.inr rfl)
        have heq : S = {vSlot g 0, vSlot g 1, vSlot g 3} :=
          Finset.eq_of_subset_of_card_le hsub3 (by
            have := hcard3 (vSlot g 0) (vSlot g 1) (vSlot g 3)
            omega)
        have hL1 : IsTogLeft T σ g ord (vSlot g 1) := hall _ (by rw [heq]; simp)
        have hL3 : IsTogLeft T σ g ord (vSlot g 3) := hall _ (by rw [heq]; simp)
        have hx1 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
            (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
          tog_U_comp_v3_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
        have hyo := tog_y_order T σ g ord
        have hss12 := tog_local_step_same_side_bwd T σ g ord (d := 3) (a := 1)
          (by omega) (by omega) le_rfl hL3.1
          hyo.2.2.2.2.2.1.le
          (by rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring]
              linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
        rw [show togP g + (1 : ℤ) + 1 = togP g + 2 by ring] at hss12
        have hx3_2 : (liftVert T σ (togPl g ord) (togP g + 3)).1 <
            (liftVert T σ (togPl g ord) (togP g + 2)).1 := by
          by_contra hle; push Not at hle
          have hne : (liftVert T σ (togPl g ord) (togP g + 2)).1 ≠
              (liftVert T σ (togPl g ord) (togP g + 3)).1 := by
            intro heq'
            have h1 : (liftVert T σ (togPl g ord) ((vSlot g 3).val : ℤ)).1 =
                (liftVert T σ (togPl g ord) (((vSlot g 3).val : ℤ) + ((m + 1 : ℕ) : ℤ))).1 := by
              obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 3
              have ha := congrArg Prod.fst (hq 0)
              have hb := congrArg Prod.fst (hq ((m + 1 : ℕ) : ℤ))
              have hmod : togP g + 3 + ((m + 1 : ℕ) : ℤ) =
                  (togP g + 2) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
              rw [hmod, liftVert_add_period] at hb
              simp only [add_zero, Prod.fst_add] at ha hb
              linarith
            exact liftVert_x_ne T σ (togPl g ord) (vSlot g 3) (r := m + 1)
              (by omega) le_rfl h1.symm
          have hlt1 := hss12.mpr (lt_of_le_of_ne hle hne); linarith
        right; right
        have p0 := hv0_mem_imp h0
        refine ⟨fun u hu => ⟨p0.1 u hu, ?_⟩, p0.2, hx3_2⟩
        have hne : u ≠ vSlot g 3 := by
          intro heq'; subst heq'
          obtain ⟨k₁, hk₁, k₂, hk₂, hne'⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have h1 := tog_remoteU_unique_left T σ g ord hu hL3 (hall k₁ hk₁)
          have h2' := tog_remoteU_unique_left T σ g ord hu hL3 (hall k₂ hk₂)
          exact absurd (h1.trans h2'.symm) hne'
        have hlt := hL3.2 u hu hne
        unfold vSlot at hlt; rw [liftVert_x_modFin] at hlt
        linarith
  · -- `v_0 ∉ S`: since `S ⊆ W₅`, `S.card ≥ 3`, `{v_{-1}, v_3} ⊄ S`, either `S = {v_1, v_2, v_3}`
    -- (Type I-R) or `S = {v_{-1}, v_1, v_2}` (Type II Left)!
    by_cases hm1 : vSlot g (-1) ∈ S
    · have hsub3 : S ⊆ {vSlot g (-1), vSlot g 1, vSlot g 2} := by
        intro k hk
        have h5 := hW5 hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hk h0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (hall _ hk) (fun h3 => not_togLeft_vm1_and_v3 T σ g ord (hall _ hm1) h3)
      have heq : S = {vSlot g (-1), vSlot g 1, vSlot g 2} :=
        Finset.eq_of_subset_of_card_le hsub3 (by
          have := hcard3 (vSlot g (-1)) (vSlot g 1) (vSlot g 2)
          omega)
      have hLm1 : IsTogLeft T σ g ord (vSlot g (-1)) := hall _ hm1
      have hL1 : IsTogLeft T σ g ord (vSlot g 1) := hall _ (by rw [heq]; simp)
      have h2 : vSlot g 2 ∈ S := by rw [heq]; simp
      have hx1 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
          (liftVert T σ (togPl g ord) (togP g + 1)).1 :=
        tog_U_comp_vm1_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
      have hyo := tog_y_order T σ g ord
      have hss01 := tog_local_step_same_side_fwd T σ g ord (d := -1) (a := 0)
        le_rfl (by omega) (by omega) hLm1.1
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]
            linarith [hyo.2.1, hyo.2.2.1])
        (by rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero]; exact hyo.2.1.le)
      rw [show togP g + (-1 : ℤ) = togP g - 1 by ring, add_zero] at hss01
      have hxm1_0 : (liftVert T σ (togPl g ord) (togP g - 1)).1 <
          (liftVert T σ (togPl g ord) (togP g)).1 := by
        by_contra hle; push Not at hle
        have hne : (liftVert T σ (togPl g ord) (togP g)).1 ≠
            (liftVert T σ (togPl g ord) (togP g - 1)).1 := by
          intro heq'
          have h1 : (liftVert T σ (togPl g ord) ((vSlot g (-1)).val : ℤ)).1 =
              (liftVert T σ (togPl g ord) (((vSlot g (-1)).val : ℤ) + (1 : ℕ))).1 := by
            obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord (-1)
            have ha := congrArg Prod.fst (hq 0)
            have hb := congrArg Prod.fst (hq 1)
            rw [add_zero, show togP g + (-1 : ℤ) = togP g - 1 by ring] at ha
            rw [show togP g + (-1 : ℤ) + 1 = togP g by ring] at hb
            simp only [Prod.fst_add, add_zero] at ha hb
            push_cast; linarith
          exact liftVert_x_ne T σ (togPl g ord) (vSlot g (-1)) (r := 1) le_rfl
            (by have := T.hm; omega) h1.symm
        have hlt1 := hss01.mp (lt_of_le_of_ne hle hne); linarith
      right; right
      have p2 := hv2_mem_imp h2
      refine ⟨fun u hu => ⟨?_, p2.1 u hu⟩, hxm1_0, p2.2⟩
      have hne : u ≠ vSlot g (-1) := by
        intro heq'; subst heq'
        obtain ⟨k₁, hk₁, k₂, hk₂, hne'⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have h1 := tog_remoteU_unique_left T σ g ord hu hLm1 (hall k₁ hk₁)
        have h2' := tog_remoteU_unique_left T σ g ord hu hLm1 (hall k₂ hk₂)
        exact absurd (h1.trans h2'.symm) hne'
      have hlt := hLm1.2 u hu hne
      unfold vSlot at hlt; rw [liftVert_x_modFin] at hlt
      rw [show togP g + (-1 : ℤ) = togP g - 1 by ring] at hlt
      linarith
    · -- `v_{-1} ∉ S, v_0 ∉ S` → `S = {v_1, v_2, v_3}` (Type I-R Left)!
      have hsub3 : S ⊆ {vSlot g 1, vSlot g 2, vSlot g 3} := by
        intro k hk
        have h5 := hW5 hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact absurd hk hm1
        · exact absurd hk h0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have heq : S = {vSlot g 1, vSlot g 2, vSlot g 3} :=
        Finset.eq_of_subset_of_card_le hsub3 (by
          have := hcard3 (vSlot g 1) (vSlot g 2) (vSlot g 3)
          omega)
      left
      refine ⟨heq, hall _ (by rw [heq]; simp), hall _ (by rw [heq]; simp),
        hall _ (by rw [heq]; simp)⟩

/-- **Lemma 2 Full Classification**: if `3 ≤ (validSlots T σ (togPl g ord)).card`, then all
valid slots have the same orientation (`IsTogLeft` or `IsTogRight`), and `(g, ord)` falls into
Type I-R, Type I-L, or Type II (for `T` or `T.reflectX`). -/
theorem tog_classify_ge_three {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hcard : 3 ≤ (validSlots T σ (togPl g ord)).card) :
    (IsTogTypeIRLeft T σ g ord ∨ IsTogTypeILLeft T σ g ord ∨ IsTogTypeIILeft T σ g ord) ∨
    (IsTogTypeIRLeft T.reflectX σ g ord ∨ IsTogTypeILLeft T.reflectX σ g ord ∨
      IsTogTypeIILeft T.reflectX σ g ord) := by
  classical
  let L := (validSlots T σ (togPl g ord)).filter (fun k => IsTogLeft T σ g ord k)
  let R := (validSlots T σ (togPl g ord)).filter (fun k => IsTogRight T σ g ord k)
  have hsub : validSlots T σ (togPl g ord) ⊆ L ∪ R := by
    intro k hk; rw [Finset.mem_union]
    rcases tog_valid_left_or_right T σ g ord k hk with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hR⟩)
  have hsum : 3 ≤ L.card + R.card :=
    le_trans hcard (le_trans (Finset.card_le_card hsub) (Finset.card_union_le L R))
  by_cases hL2 : 2 ≤ L.card
  · left
    apply tog_classify_ge_three_left T σ g ord hcard
    intro k hk
    rcases tog_valid_left_or_right T σ g ord k hk with hL | hR
    · exact hL
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      exact absurd hR (fun hR' => tog_no_right_of_two_left T σ g ord hne
        (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 hR')
  · right
    have hR2 : 2 ≤ R.card := by omega
    apply tog_classify_ge_three_left T.reflectX σ g ord (by rwa [reflectX_validSlots])
    intro k hk
    rw [reflectX_validSlots] at hk
    rw [← isTogRight_iff_isTogLeft_reflectX]
    rcases tog_valid_left_or_right T σ g ord k hk with hL | hR
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      exact absurd hL (fun hL' => tog_no_left_of_two_right T σ g ord hne
        (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 hL')
    · exact hR

end Rwd.IndividualDropTogBounds
