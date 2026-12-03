/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low Tukey-Depth Bounds, Fixed-Depth O_d(1/n) Bound, and Uniform Vanishing

This file combines general-position perturbation, horizontal ray-crossing parity, supporting-chord
geometry, a sharp scalar marked-maximum gap-swap lemma, and random disjoint triple-contraction
multiplication to obtain sharp low-Tukey-depth, fixed-depth, and unconditional uniform bounds for
all `n ≥ 3`:

* **Harmonic Sum (`Rwd.harmonicSum`)** and its elementary bound `harmonicSum_le_one_add_log`.
* **General-Position Perturbation (`StepList.exists_perturb_openDepth_generalPosition`)**: any
  closed Tukey-depth-`d` list can be normalized via `GL₂(ℝ)` and perturbed within any `δ > 0`
  (without decreasing `treatProb` via `exists_pos_treatProb_le_of_close`) so that `d' ≤ d` steps
  have `x > 0`, `n - d'` steps have `x < 0`, all waypoints have distinct `x`- and `y`-coordinates,
  and no three waypoints of any walk are collinear.
* **Universal Extremum-Orientation Obstruction (`StepList.not_isSimpleWalk_of_top_bot_left`)**:
  an elementary horizontal ray-crossing parity proof showing that in any simple walk, it is
  impossible for both a strict upper-hull extreme point and a strict lower-hull extreme point to
  have both incident steps moving strictly leftward (`dx < 0`).
* **Supporting Chord with Marked Ends (`StepList.exists_supporting_chord_marked_ends`)**: every
  simple general-position walk has a strictly supporting chord whose forward arc starts and ends
  in marked (`x > 0`) steps.
* **Sharp Scalar Marked-Maximum Gap-Swap Lemma (`card_markedEnds_negRoot_le`)**: for any zero-sum
  real vector `z : Fin k → ℝ` (`k ≥ 2`) and marked subset `M`, at most `(|M| - 1) (k - 2)!`
  permutations start and end in `M` with all proper prefix sums strictly negative.
* **Linear-in-Depth Low-Tukey-Depth Bound (`StepList.treatProb_le_of_closedDepth`)**: for all
  `3 ≤ n`, `1 ≤ d`, and `s.HasClosedDepth d`, `p(s) ≤ (2 d + 4 d H_{n - 2}) / (n - 1)`.
* **Hull-Carrying Supporting Chord (`StepList.exists_supporting_chord_marked_ends_hull`)** and
  **Fixed-Depth O_d(1/n) Bound (`StepList.treatProb_le_fixedDepth`)**: choosing the hull chain
  matching the polygon's orientation forces the complementary arc to carry both horizontal extrema,
  yielding `p(s) ≤ 2 d (3 + log (d (d - 1))) / (n - 1)` for all `3 ≤ n`, `3 ≤ d`, and
  `s.HasClosedDepth d`.
* **Random Disjoint Triple-Contraction & Sharp Uniform Vanishing (`StepList.treatProb_le_uniform`,
  `maxTreatProb_le_uniform`, `tendsto_maxTreatProb_zero`)**: combining random disjoint
  triple-contraction with the supporting-chord bound on the contracted list gives
  `p(s) ≤ 16 (1 + log n) d exp(-d² / (120 n)) / n`, hence unconditionally
  `maxTreatProb n ≤ 80 (1 + log n) / √n → 0` as `n → ∞`.
-/

@[expose] public section

namespace Rwd

/-! ### Harmonic sum -/

/-- The `m`-th harmonic number `H_m = ∑_{k=1}^m 1 / k` as a real number. -/
noncomputable def harmonicSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)

lemma harmonicSum_nonneg (m : ℕ) : 0 ≤ harmonicSum m :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma harmonicSum_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : harmonicSum m₁ ≤ harmonicSum m₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

/-- Elementary bound `H_m ≤ 1 + log m` for all `m ≥ 1`. -/
lemma harmonicSum_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    harmonicSum m ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp [harmonicSum]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      rw [harmonicSum, Finset.sum_range_succ]
      change harmonicSum k + 1 / ((k : ℝ) + 1) ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hk_pos.ne' (by positivity)] at h1
        have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
          ring
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

namespace StepList

/-! ### General position and perturbation to normalized open depth `d` -/

/-- A step list `s` is in *general position* if every nonempty proper subset sum has nonzero `x`-
and `y`-coordinates and any two disjoint nonempty subset sums whose union is not all of `Fin n`
are linearly independent (in particular, all waypoints of any walk have distinct `x`- and
`y`-coordinates and no three waypoints are collinear). -/
def IsGeneralPosition {n : ℕ} (s : StepList n) : Prop :=
  (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
    (∑ i ∈ A, s.steps i).1 ≠ 0 ∧ (∑ i ∈ A, s.steps i).2 ≠ 0) ∧
  (∀ A B : Finset (Fin n), Disjoint A B → A.Nonempty → B.Nonempty → A ∪ B ≠ Finset.univ →
    det2 (∑ i ∈ A, s.steps i) (∑ i ∈ B, s.steps i) ≠ 0)

/-- The `y`-reflection `(x, y) ↦ (x, -y)` in `GL₂(ℝ)`. -/
private def reflectY : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
private lemma reflectY_apply (p : Plane) : reflectY p = (p.1, -p.2) := rfl

private lemma isGeneralPosition_reflectY {n : ℕ} {s : StepList n} (hgp : s.IsGeneralPosition) :
    (s.mapLinear reflectY).IsGeneralPosition := by
  have hsum : ∀ A : Finset (Fin n),
      ∑ i ∈ A, (s.mapLinear reflectY).steps i = reflectY (∑ i ∈ A, s.steps i) := fun A => by
    rw [map_sum]; rfl
  constructor
  · intro A hAne hAu
    rw [hsum A, reflectY_apply]
    have h := hgp.1 A hAne hAu
    exact ⟨h.1, neg_ne_zero.mpr h.2⟩
  · intro A B hdisj hAne hBne hABu
    rw [hsum A, hsum B, reflectY_apply, reflectY_apply]
    have hdet : det2 ((∑ i ∈ A, s.steps i).1, -(∑ i ∈ A, s.steps i).2)
        ((∑ i ∈ B, s.steps i).1, -(∑ i ∈ B, s.steps i).2) =
        -det2 (∑ i ∈ A, s.steps i) (∑ i ∈ B, s.steps i) := by
      simp only [det2]; ring
    rw [hdet]
    exact neg_ne_zero.mpr (hgp.2 A B hdisj hAne hBne hABu)

/-- A nonzero linear functional `ℓ : Plane →ₗ[ℝ] ℝ` is transformed to `Prod.fst` by a scaled
rotation in `GL₂(ℝ)`. -/
private lemma exists_linearEquiv_fst_eq (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ∃ v : Plane, ℓ v ≠ 0) :
    ∃ A : Plane ≃ₗ[ℝ] Plane, ∀ p : Plane, (A p).1 = ℓ p := by
  let a : ℝ := ℓ (1, 0)
  let b : ℝ := ℓ (0, 1)
  have hℓ_eq : ∀ p : Plane, ℓ p = a * p.1 + b * p.2 := fun p => by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [a, b]; ring
  have hsq : 0 < a ^ 2 + b ^ 2 := by
    obtain ⟨v, hv⟩ := hℓ
    by_contra hle
    push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hv
    rw [hℓ_eq, ha0, hb0]; ring
  let D : ℝ := a ^ 2 + b ^ 2
  have hD : D ≠ 0 := hsq.ne'
  refine ⟨{
    toFun := fun p => (a * p.1 + b * p.2, -b * p.1 + a * p.2)
    invFun := fun q => ((a * q.1 - b * q.2) / D, (b * q.1 + a * q.2) / D)
    map_add' := fun p q => by ext <;> simp <;> ring
    map_smul' := fun r p => by ext <;> simp <;> ring
    left_inv := fun p => by
      ext <;> dsimp only [D] <;> field_simp [hD] <;> ring
    right_inv := fun q => by
      ext <;> dsimp only [D] <;> field_simp [hD] <;> ring }, fun p => (hℓ_eq p).symm⟩

/-- Helper: `2 * ∑_{j < k} 3^j + 1 = 3^k`. -/
private lemma two_mul_sum_pow_three (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, (3 : ℕ) ^ j) + 1 = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

/-- Helper: `∑_{i ≤ a} 3^(n * i) ≤ 2 * 3^(n * a)` for `n ≥ 1`. -/
private lemma sum_pow_three_mul_le {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), (3 : ℕ) ^ (n * i) ≤ 2 * 3 ^ (n * a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 * 3 ^ (n * a) ≤ 3 ^ (n * (a + 1)) := by
      have h1 : 2 ≤ 3 ^ n := by
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      calc
        2 * 3 ^ (n * a) ≤ 3 ^ n * 3 ^ (n * a) := Nat.mul_le_mul_right _ h1
        _ = 3 ^ (n * a + n) := by rw [pow_add, mul_comm]
        _ = 3 ^ (n * (a + 1)) := by congr 1
    omega

/-- Explicit zero-sum moment-curve perturbation `w : Fin n → Plane` (`n ≥ 3`) satisfying the
general-position conditions on all subsets. -/
private noncomputable def momentPerturb (n : ℕ) (i : Fin n) : Plane :=
  if i.val + 1 < n then ((3 : ℝ) ^ i.val, (3 : ℝ) ^ (n * i.val))
  else (-(∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ j),
        -(∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (n * j)))

private lemma sum_momentPerturb {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, momentPerturb n i = 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∑ i : Fin n, momentPerturb n i =
      momentPerturb n last + ∑ i ∈ Finset.univ.erase last, momentPerturb n i := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have herase : ∑ i ∈ Finset.univ.erase last, momentPerturb n i =
      (∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ j,
       ∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (n * j)) := by
    have hbij : ∑ i ∈ Finset.univ.erase last, momentPerturb n i =
        ∑ j ∈ Finset.range (n - 1), ((3 : ℝ) ^ j, (3 : ℝ) ^ (n * j)) := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_erase] at hi
        rw [Finset.mem_range]
        have hne : i.val ≠ n - 1 := fun h => hi.1 (Fin.ext h)
        omega
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hjl : j < n - 1 := Finset.mem_range.mp hj
        refine ⟨⟨j, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp only [last] at this; omega, Finset.mem_univ _⟩, rfl⟩
      · intro i hi
        rw [Finset.mem_erase] at hi
        have hne : i.val ≠ n - 1 := fun h => hi.1 (Fin.ext h)
        have hlt : i.val + 1 < n := by omega
        simp [momentPerturb, hlt]
    rw [hbij]
    ext
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]
  have hlast : momentPerturb n last =
      (-(∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ j),
       -(∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (n * j))) := by
    have hnot : ¬ (last.val + 1 < n) := by dsimp only [last]; omega
    simp [momentPerturb, hnot]
  rw [hsplit, hlast, herase]
  ext <;> simp

private lemma momentPerturb_subset_ne_zero {n : ℕ} (hn : 3 ≤ n) (A : Finset (Fin n))
    (hAne : A.Nonempty) (hAu : A ≠ Finset.univ) :
    (∑ i ∈ A, momentPerturb n i).1 ≠ 0 ∧ (∑ i ∈ A, momentPerturb n i).2 ≠ 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hpos : ∀ B : Finset (Fin n), B.Nonempty → last ∉ B →
      0 < (∑ i ∈ B, momentPerturb n i).1 ∧ 0 < (∑ i ∈ B, momentPerturb n i).2 := by
    intro B hBne hBnot
    have hlt : ∀ i ∈ B, i.val + 1 < n := fun i hi => by
      have hne : i.val ≠ n - 1 := fun h => hBnot ((show i = last from Fin.ext h) ▸ hi)
      omega
    obtain ⟨i₀, hi₀⟩ := hBne
    constructor
    · rw [Prod.fst_sum]
      refine Finset.sum_pos'
        (fun i hi => by simp only [momentPerturb, hlt i hi, ↓reduceIte]; positivity)
        ⟨i₀, hi₀, by simp only [momentPerturb, hlt i₀ hi₀, ↓reduceIte]; positivity⟩
    · rw [Prod.snd_sum]
      refine Finset.sum_pos'
        (fun i hi => by simp only [momentPerturb, hlt i hi, ↓reduceIte]; positivity)
        ⟨i₀, hi₀, by simp only [momentPerturb, hlt i₀ hi₀, ↓reduceIte]; positivity⟩
  by_cases hmem : last ∈ A
  · let Ac : Finset (Fin n) := Finset.univ \ A
    have hAcne : Ac.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hAu (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
    have hAcnot : last ∉ Ac := fun h => (Finset.mem_sdiff.mp h).2 hmem
    have hsum_neg : ∑ i ∈ A, momentPerturb n i = -(∑ i ∈ Ac, momentPerturb n i) := by
      have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
      have hunion : A ∪ Ac = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
      have h0 : ∑ i ∈ A, momentPerturb n i + ∑ i ∈ Ac, momentPerturb n i = 0 := by
        rw [← Finset.sum_union hdisj, hunion]
        exact sum_momentPerturb (by omega)
      exact eq_neg_of_add_eq_zero_left h0
    rw [hsum_neg, Prod.fst_neg, Prod.snd_neg]
    have h := hpos Ac hAcne hAcnot
    exact ⟨neg_ne_zero.mpr h.1.ne', neg_ne_zero.mpr h.2.ne'⟩
  · have h := hpos A hAne hmem
    exact ⟨h.1.ne', h.2.ne'⟩

private lemma momentPerturb_det2_ne_zero {n : ℕ} (hn : 3 ≤ n) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hABu : A ∪ B ≠ Finset.univ) :
    det2 (∑ i ∈ A, momentPerturb n i) (∑ i ∈ B, momentPerturb n i) ≠ 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hno_last : ∀ P Q : Finset (Fin n), Disjoint P Q → P.Nonempty → Q.Nonempty →
      last ∉ P → last ∉ Q →
      det2 (∑ i ∈ P, momentPerturb n i) (∑ i ∈ Q, momentPerturb n i) ≠ 0 := by
    have hlt_case : ∀ P Q : Finset (Fin n), P.Nonempty → Q.Nonempty →
        last ∉ P → last ∉ Q →
        (∃ a ∈ P, ∀ i ∈ P, i.val ≤ a.val) →
        (∃ b ∈ Q, ∀ j ∈ Q, j.val ≤ b.val) →
        ∀ a b : Fin n, a ∈ P → (∀ i ∈ P, i.val ≤ a.val) → b ∈ Q → a.val < b.val →
        0 < det2 (∑ i ∈ P, momentPerturb n i) (∑ j ∈ Q, momentPerturb n j) := by
      intro P Q hPne hQne hPnot hQnot _ _ a b ha ha_max hb hab
      have hPlt : ∀ i ∈ P, i.val + 1 < n := fun i hi => by
        have : i.val ≠ n - 1 := fun h => hPnot ((show i = last from Fin.ext h) ▸ hi)
        omega
      have hQlt : ∀ j ∈ Q, j.val + 1 < n := fun j hj => by
        have : j.val ≠ n - 1 := fun h => hQnot ((show j = last from Fin.ext h) ▸ hj)
        omega
      let xP : ℕ := ∑ i ∈ P, 3 ^ i.val
      let yP : ℕ := ∑ i ∈ P, 3 ^ (n * i.val)
      let xQ : ℕ := ∑ j ∈ Q, 3 ^ j.val
      let yQ : ℕ := ∑ j ∈ Q, 3 ^ (n * j.val)
      have hP1 : (∑ i ∈ P, momentPerturb n i).1 = (xP : ℝ) := by
        rw [Prod.fst_sum]; dsimp only [xP]; push_cast
        exact Finset.sum_congr rfl fun i hi => by simp [momentPerturb, hPlt i hi]
      have hP2 : (∑ i ∈ P, momentPerturb n i).2 = (yP : ℝ) := by
        rw [Prod.snd_sum]; dsimp only [yP]; push_cast
        exact Finset.sum_congr rfl fun i hi => by simp [momentPerturb, hPlt i hi]
      have hQ1 : (∑ j ∈ Q, momentPerturb n j).1 = (xQ : ℝ) := by
        rw [Prod.fst_sum]; dsimp only [xQ]; push_cast
        exact Finset.sum_congr rfl fun j hj => by simp [momentPerturb, hQlt j hj]
      have hQ2 : (∑ j ∈ Q, momentPerturb n j).2 = (yQ : ℝ) := by
        rw [Prod.snd_sum]; dsimp only [yQ]; push_cast
        exact Finset.sum_congr rfl fun j hj => by simp [momentPerturb, hQlt j hj]
      have hxP_ge : 1 ≤ xP := by
        have h1 : 3 ^ a.val ≤ xP :=
          Finset.single_le_sum (f := fun i : Fin n => 3 ^ i.val) (fun _ _ => Nat.zero_le _) ha
        exact le_trans (Nat.one_le_pow _ _ (by norm_num)) h1
      have hyQ_ge : 3 ^ (n * b.val) ≤ yQ :=
        Finset.single_le_sum (f := fun j : Fin n => 3 ^ (n * j.val)) (fun _ _ => Nat.zero_le _) hb
      have hyP_le : yP ≤ 2 * 3 ^ (n * a.val) := by
        have hsub : P.image Fin.val ⊆ Finset.range (a.val + 1) := fun k hk => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_max i hi))
        have heq : yP = ∑ k ∈ P.image Fin.val, 3 ^ (n * k) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        rw [heq]
        exact (Finset.sum_le_sum_of_subset hsub).trans (sum_pow_three_mul_le (by omega) a.val)
      have hxQ_lt : 2 * xQ < 3 ^ (n - 1) := by
        have hsub : Q.image Fin.val ⊆ Finset.range (n - 1) := fun k hk => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have := hQlt j hj
          exact Finset.mem_range.mpr (by omega)
        have heq : xQ = ∑ k ∈ Q.image Fin.val, 3 ^ k := by
          rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        rw [heq]
        have h1 : ∑ k ∈ Q.image Fin.val, 3 ^ k ≤ ∑ k ∈ Finset.range (n - 1), 3 ^ k :=
          Finset.sum_le_sum_of_subset hsub
        have h2 := two_mul_sum_pow_three (n - 1)
        omega
      have hnat_lt : yP * xQ < xP * yQ := by
        have h1 : yP * xQ ≤ (2 * 3 ^ (n * a.val)) * xQ := Nat.mul_le_mul_right xQ hyP_le
        have h2 : (2 * 3 ^ (n * a.val)) * xQ = 3 ^ (n * a.val) * (2 * xQ) := by ring
        have h3 : 3 ^ (n * a.val) * (2 * xQ) < 3 ^ (n * a.val) * 3 ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_left hxQ_lt (Nat.pos_of_ne_zero (by positivity))
        have h4 : 3 ^ (n * a.val) * 3 ^ (n - 1) ≤ 3 ^ (n * b.val) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by norm_num)
          have : n * a.val + n ≤ n * b.val := by
            calc n * a.val + n = n * (a.val + 1) := by ring
              _ ≤ n * b.val := Nat.mul_le_mul_left n hab
          omega
        have h5 : 3 ^ (n * b.val) ≤ xP * yQ := by
          calc 3 ^ (n * b.val) = 1 * 3 ^ (n * b.val) := (one_mul _).symm
            _ ≤ xP * yQ := Nat.mul_le_mul hxP_ge hyQ_ge
        omega
      have hreal_lt : (yP : ℝ) * (xQ : ℝ) < (xP : ℝ) * (yQ : ℝ) := by exact_mod_cast hnat_lt
      rw [det2, hP1, hP2, hQ1, hQ2]
      linarith
    intro P Q hPQ hPne hQne hPnot hQnot
    obtain ⟨a, ha, ha_max⟩ := Finset.exists_max_image P Fin.val hPne
    obtain ⟨b, hb, hb_max⟩ := Finset.exists_max_image Q Fin.val hQne
    have hab_ne : a.val ≠ b.val := fun h =>
      Finset.disjoint_left.mp hPQ ha (Fin.ext h ▸ hb)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact (hlt_case P Q hPne hQne hPnot hQnot ⟨a, ha, ha_max⟩ ⟨b, hb, hb_max⟩
        a b ha ha_max hb hlt).ne'
    · rw [det2_swap]
      exact neg_ne_zero.mpr (hlt_case Q P hQne hPne hQnot hPnot ⟨b, hb, hb_max⟩ ⟨a, ha, ha_max⟩
        b a hb hb_max ha hgt).ne'
  by_cases hA : last ∈ A
  · let C : Finset (Fin n) := Finset.univ \ (A ∪ B)
    have hCne : C.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hABu (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
    have hCnot : last ∉ C := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left B hA)
    have hBnot : last ∉ B := Finset.disjoint_left.mp hdisj hA
    have hCB : Disjoint C B := Finset.disjoint_left.mpr fun x hxC hxB =>
      (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right A hxB)
    have hsumA : ∑ i ∈ A, momentPerturb n i =
        -(∑ i ∈ B, momentPerturb n i + ∑ i ∈ C, momentPerturb n i) := by
      have hdisj1 : Disjoint (A ∪ B) C := Finset.disjoint_sdiff
      have hunion1 : (A ∪ B) ∪ C = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have h0 : ∑ i ∈ A, momentPerturb n i +
          (∑ i ∈ B, momentPerturb n i + ∑ i ∈ C, momentPerturb n i) = 0 := by
        rw [← add_assoc, ← Finset.sum_union hdisj, ← Finset.sum_union hdisj1, hunion1]
        exact sum_momentPerturb (by omega)
      exact eq_neg_of_add_eq_zero_left h0
    rw [hsumA, det2_neg_left, det2_add_left, det2_self, zero_add]
    exact neg_ne_zero.mpr (hno_last C B hCB hCne hBne hCnot hBnot)
  · by_cases hB : last ∈ B
    · let C : Finset (Fin n) := Finset.univ \ (A ∪ B)
      have hCne : C.Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hABu (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
      have hCnot : last ∉ C := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right A hB)
      have hAC : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC =>
        (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left B hxA)
      have hsumB : ∑ i ∈ B, momentPerturb n i =
          -(∑ i ∈ A, momentPerturb n i + ∑ i ∈ C, momentPerturb n i) := by
        have hdisj1 : Disjoint (A ∪ B) C := Finset.disjoint_sdiff
        have hunion1 : (A ∪ B) ∪ C = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have h0 : ∑ i ∈ B, momentPerturb n i +
            (∑ i ∈ A, momentPerturb n i + ∑ i ∈ C, momentPerturb n i) = 0 := by
          have : ∑ i ∈ A, momentPerturb n i + ∑ i ∈ B, momentPerturb n i +
              ∑ i ∈ C, momentPerturb n i = 0 := by
            rw [← Finset.sum_union hdisj, ← Finset.sum_union hdisj1, hunion1]
            exact sum_momentPerturb (by omega)
          rw [← this]; abel
        exact eq_neg_of_add_eq_zero_left h0
      rw [hsumB, det2_neg_right, det2_add_right, det2_self, zero_add]
      exact neg_ne_zero.mpr (hno_last A C hAC hAne hCne hA hCnot)
    · exact hno_last A B hdisj hAne hBne hA hB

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

/-- Perturb a step list `s` whose first `d` steps have `x > 0` and remaining `n - d` steps have
`x ≤ 0` (`1 ≤ d < n`, `3 ≤ n`) within any `δ > 0` to a general-position step list `s'` with
`x > 0` on `i < d` and `x < 0` on `d ≤ i`. -/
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
  -- Step 1: horizontal shift making `x < 0` strictly for `d ≤ i.val` within `δ / 2`.
  let m : ℕ := n - d
  have hm1 : 1 ≤ m := by omega
  let ε : ℝ := δ / (4 * ((n : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let f1 : Fin n → Plane := fun i =>
    if i.val < d then ((s.steps i).1 + ((m : ℝ) / (d : ℝ)) * ε, (s.steps i).2)
    else ((s.steps i).1 - ε, (s.steps i).2)
  have hf1_sum : ∑ i : Fin n, f1 i = 0 := by
    let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < d
    let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d ≤ i.val
    have hUcard : U.card = d := by
      have hbij : U.card = (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv)
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
            Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hDcard : D.card = m := by
      have hdisj : Disjoint U D := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion : U ∪ D = Finset.univ := by
        ext i; simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact lt_or_ge i.val d
      have hsum : U.card + D.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hdisj : Disjoint U D := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : U ∪ D = Finset.univ := by
      ext i; simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge i.val d
    have hdiff_sum : ∑ i : Fin n, (f1 i - s.steps i) = 0 := by
      rw [← hunion, Finset.sum_union hdisj]
      have hUsum : ∑ i ∈ U, (f1 i - s.steps i) = ((((m : ℝ) : ℝ) * ε), 0) := by
        have hpt : ∀ i ∈ U, f1 i - s.steps i = (((m : ℝ) / (d : ℝ)) * ε, 0) := fun i hi => by
          have hlt : i.val < d := (Finset.mem_filter.mp hi).2
          ext <;> simp [f1, hlt]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hUcard]
        have hsmul : d • (((m : ℝ) / (d : ℝ)) * ε, (0 : ℝ)) =
            ((d : ℝ) * (((m : ℝ) / (d : ℝ)) * ε), (0 : ℝ)) := by
          rw [Prod.smul_mk, nsmul_eq_mul, smul_zero]
        rw [hsmul]
        ext
        · dsimp only
          have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
          field_simp [hd_ne]
        · rfl
      have hDsum : ∑ i ∈ D, (f1 i - s.steps i) = (-((m : ℝ) * ε), 0) := by
        have hpt : ∀ i ∈ D, f1 i - s.steps i = (-ε, 0) := fun i hi => by
          have hge : ¬ i.val < d := by have := (Finset.mem_filter.mp hi).2; omega
          ext <;> simp [f1, hge]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hDcard]
        ext <;> simp [nsmul_eq_mul]
      rw [hUsum, hDsum]
      ext <;> simp
    have hsplit : ∑ i : Fin n, (f1 i - s.steps i) = ∑ i : Fin n, f1 i - ∑ i : Fin n, s.steps i :=
      Finset.sum_sub_distrib f1 s.steps
    rw [s.sum_eq_zero, sub_zero] at hsplit
    exact hsplit.symm.trans hdiff_sum
  have hf1_close : ∀ i : Fin n, |(f1 i).1 - (s.steps i).1| < δ / 2 ∧
      |(f1 i).2 - (s.steps i).2| = 0 := fun i => by
    by_cases hlt : i.val < d
    · refine ⟨?_, by simp [f1, hlt]⟩
      have heq : (f1 i).1 - (s.steps i).1 = ((m : ℝ) / (d : ℝ)) * ε := by simp [f1, hlt]
      rw [heq, abs_of_pos (by positivity)]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hdiv_le : (m : ℝ) / (d : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h1 : (n : ℝ) * ε < δ / 2 := by
        dsimp only [ε]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith
    · refine ⟨?_, by simp [f1, hlt]⟩
      have heq : (f1 i).1 - (s.steps i).1 = -ε := by simp [f1, hlt]
      rw [heq, abs_neg, abs_of_pos hε]
      dsimp only [ε]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  have hf1_up : ∀ i : Fin n, i.val < d → 0 < (f1 i).1 := fun i hlt => by
    have h1 := hup i hlt
    have h2 : (f1 i).1 = (s.steps i).1 + ((m : ℝ) / (d : ℝ)) * ε := by simp [f1, hlt]
    rw [h2]; positivity
  have hf1_down : ∀ i : Fin n, d ≤ i.val → (f1 i).1 < 0 := fun i hge => by
    have h1 := hdown i hge
    have hnot : ¬ i.val < d := by omega
    have h2 : (f1 i).1 = (s.steps i).1 - ε := by simp [f1, hnot]
    linarith
  -- Step 2: perturb along `momentPerturb n` for a small root-avoiding `t ∈ (0, t_max)`.
  let w : Fin n → Plane := momentPerturb n
  let M : ℝ := (∑ i : Fin n, (|(w i).1| + |(w i).2|)) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin n, (|(w i).1| + |(w i).2|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hw_le : ∀ i : Fin n, |(w i).1| < M ∧ |(w i).2| < M := fun i => by
    have hle : |(w i).1| + |(w i).2| ≤ ∑ j : Fin n, (|(w j).1| + |(w j).2|) :=
      Finset.single_le_sum (f := fun j : Fin n => |(w j).1| + |(w j).2|)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    exact ⟨by linarith [abs_nonneg (w i).2], by linarith [abs_nonneg (w i).1]⟩
  have hxmin_pos : ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n, r ≤ |(f1 i).1| := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne (fun i => |(f1 i).1|), (Finset.lt_inf'_iff hne).mpr fun i _ => ?_,
      fun i => Finset.inf'_le (fun i => |(f1 i).1|) (Finset.mem_univ i)⟩
    by_cases hlt : i.val < d
    · exact abs_pos.mpr (hf1_up i hlt).ne'
    · exact abs_pos.mpr (hf1_down i (by omega)).ne
  obtain ⟨r0, hr0_pos, hr0_le⟩ := hxmin_pos
  let tmax : ℝ := min (δ / (2 * M)) (r0 / (2 * M))
  have htmax_pos : 0 < tmax := lt_min (by positivity) (by positivity)
  -- Finite bad set of `t` where some subset-sum coordinate or pair determinant vanishes.
  let subSet : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A => A.Nonempty ∧ A ≠ Finset.univ
  let pairSet : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p =>
      Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∪ p.2 ≠ Finset.univ
  let bad1 : Set ℝ := ⋃ A ∈ subSet,
    {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).1 = 0} ∪ {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).2 = 0}
  let bad2 : Set ℝ := ⋃ p ∈ pairSet,
    {t : ℝ | det2 (∑ i ∈ p.1, (f1 i + t • w i)) (∑ i ∈ p.2, (f1 i + t • w i)) = 0}
  have hbad1_fin : bad1.Finite := by
    refine Set.Finite.biUnion subSet.finite_toSet fun A hA => ?_
    have hA' := (Finset.mem_filter.mp hA).2
    have hwA := momentPerturb_subset_ne_zero hn A hA'.1 hA'.2
    refine Set.Finite.union ?_ ?_
    · have heq : {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).1 = 0} =
          {t : ℝ | (∑ i ∈ A, f1 i).1 + (∑ i ∈ A, w i).1 * t = 0} := by
        ext t; simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.smul_sum,
          Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_comm]
      rw [heq]; exact finite_roots_linear hwA.1
    · have heq : {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).2 = 0} =
          {t : ℝ | (∑ i ∈ A, f1 i).2 + (∑ i ∈ A, w i).2 * t = 0} := by
        ext t; simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.smul_sum,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_comm]
      rw [heq]; exact finite_roots_linear hwA.2
  have hbad2_fin : bad2.Finite := by
    refine Set.Finite.biUnion pairSet.finite_toSet fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hwP := momentPerturb_det2_ne_zero hn p.1 p.2 hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
    let u1 := ∑ i ∈ p.1, f1 i
    let v1 := ∑ i ∈ p.1, w i
    let u2 := ∑ i ∈ p.2, f1 i
    let v2 := ∑ i ∈ p.2, w i
    have heq : {t : ℝ | det2 (∑ i ∈ p.1, (f1 i + t • w i)) (∑ i ∈ p.2, (f1 i + t • w i)) = 0} =
        {t : ℝ | det2 u1 u2 + (det2 u1 v2 + det2 v1 u2) * t + det2 v1 v2 * t ^ 2 = 0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.smul_sum,
        det2_add_left, det2_add_right, det2_smul_left, det2_smul_right]
      dsimp only [u1, v1, u2, v2]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact finite_roots_quadratic hwP
  have hinf : (Set.Ioo (0 : ℝ) tmax).Infinite := Set.Ioo_infinite htmax_pos
  have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) tmax, t ∉ bad1 ∪ bad2 := by
    by_contra h
    push Not at h
    exact hinf ((hbad1_fin.union hbad2_fin).subset h)
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_not⟩ := hex_t
  have ht_le1 : t ≤ δ / (2 * M) := le_trans ht_lt.le (min_le_left _ _)
  have ht_le2 : t ≤ r0 / (2 * M) := le_trans ht_lt.le (min_le_right _ _)
  have htw_half : ∀ i : Fin n, |t * (w i).1| < δ / 2 ∧ |t * (w i).2| < δ / 2 := fun i => by
    have hwi := hw_le i
    rw [abs_mul, abs_mul, abs_of_pos ht_pos]
    have hmul1 : t * |(w i).1| < t * M := mul_lt_mul_of_pos_left hwi.1 ht_pos
    have hmul2 : t * |(w i).2| < t * M := mul_lt_mul_of_pos_left hwi.2 ht_pos
    have htM : t * M ≤ δ / 2 := by
      calc t * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le1 hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    exact ⟨lt_of_lt_of_le hmul1 htM, lt_of_lt_of_le hmul2 htM⟩
  have htw_r0 : ∀ i : Fin n, |t * (w i).1| < r0 / 2 := fun i => by
    rw [abs_mul, abs_of_pos ht_pos]
    have hmul : t * |(w i).1| < t * M := mul_lt_mul_of_pos_left (hw_le i).1 ht_pos
    have htM : t * M ≤ r0 / 2 := by
      calc t * M ≤ (r0 / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le2 hM_pos.le
        _ = r0 / 2 := by field_simp [hM_pos.ne']
    exact lt_of_lt_of_le hmul htM
  have hs'_up : ∀ i : Fin n, i.val < d → 0 < (f1 i + t • w i).1 := fun i hlt => by
    have h1 := hf1_up i hlt
    have h2 : r0 ≤ (f1 i).1 := by
      have := hr0_le i; rwa [abs_of_pos h1] at this
    have h3 := (abs_lt.mp (htw_r0 i)).1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  have hs'_down : ∀ i : Fin n, d ≤ i.val → (f1 i + t • w i).1 < 0 := fun i hge => by
    have h1 := hf1_down i hge
    have h2 : r0 ≤ -(f1 i).1 := by
      have := hr0_le i; rwa [abs_of_neg h1] at this
    have h3 := (abs_lt.mp (htw_r0 i)).2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  let s' : StepList n :=
    { steps := fun i => f1 i + t • w i
      nonzero := fun i h0 => by
        have hx0 : (f1 i + t • w i).1 = 0 := congrArg Prod.fst h0
        by_cases hlt : i.val < d
        · linarith [hs'_up i hlt]
        · linarith [hs'_down i (by omega)]
      sum_eq_zero := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, hf1_sum,
          sum_momentPerturb (by omega), smul_zero, add_zero] }
  refine ⟨s', fun i => ?_, hs'_up, hs'_down, ?_⟩
  · have hc1 := hf1_close i
    have hc2 := htw_half i
    constructor
    · have hrew : (s'.steps i).1 - (s.steps i).1 = ((f1 i).1 - (s.steps i).1) + t * (w i).1 := by
        simp [s']; ring
      rw [hrew]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    · have hrew : (s'.steps i).2 - (s.steps i).2 = ((f1 i).2 - (s.steps i).2) + t * (w i).2 := by
        simp [s']; ring
      have hc1y : (f1 i).2 - (s.steps i).2 = 0 := abs_eq_zero.mp hc1.2
      rw [hrew, hc1y, zero_add]
      linarith [hc2.2]
  · constructor
    · intro A hAne hAu
      have hAmem : A ∈ subSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne, hAu⟩
      have hnot1 : t ∉ bad1 := fun h => ht_not (Or.inl h)
      have hnotA : t ∉ {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).1 = 0} ∪
          {t : ℝ | (∑ i ∈ A, (f1 i + t • w i)).2 = 0} :=
        fun h => hnot1 (Set.mem_biUnion hAmem h)
      exact ⟨fun h => hnotA (Or.inl h), fun h => hnotA (Or.inr h)⟩
    · intro A B hdisj hAne hBne hABu
      have hPmem : (A, B) ∈ pairSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hAne, hBne, hABu⟩
      have hnot2 : t ∉ bad2 := fun h => ht_not (Or.inr h)
      exact fun h => hnot2 (Set.mem_biUnion hPmem h)

/-- Consequences of `IsGeneralPosition` on the waypoints of any walk `π`. -/
private lemma waypoint_distinct_xy_of_generalPosition {n : ℕ} {s : StepList n}
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) {j k : Fin n} (hjk : j ≠ k) :
    (s.waypoint π j.val).1 ≠ (s.waypoint π k.val).1 ∧
      (s.waypoint π j.val).2 ≠ (s.waypoint π k.val).2 := by
  have hlt_case : ∀ a b : Fin n, a < b →
      (s.waypoint π a.val).1 ≠ (s.waypoint π b.val).1 ∧
        (s.waypoint π a.val).2 ≠ (s.waypoint π b.val).2 := by
    intro a b hab
    let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a.val ≤ i.val ∧ i.val < b.val
    let A : Finset (Fin n) := I.image π
    have hAne : A.Nonempty :=
      ⟨π a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩, rfl⟩⟩
    have hAu : A ≠ Finset.univ := by
      intro hu
      have hbmem : π b ∈ A := hu ▸ Finset.mem_univ (π b)
      obtain ⟨i, hi, hiπ⟩ := Finset.mem_image.mp hbmem
      have hib : i = b := π.injective hiπ
      have := (Finset.mem_filter.mp hi).2.2
      rw [hib] at this
      exact lt_irrefl _ this
    have hdiff : s.waypoint π b.val - s.waypoint π a.val = ∑ x ∈ A, s.steps x := by
      rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
      unfold waypoint
      have hsub : (Finset.univ.filter fun i : Fin n => i.val < a.val) ⊆
          (Finset.univ.filter fun i : Fin n => i.val < b.val) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hab⟩
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < a.val) I := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion : (Finset.univ.filter fun i : Fin n => i.val < a.val) ∪ I =
          Finset.univ.filter fun i : Fin n => i.val < b.val := by
        ext i; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have h := hgp.1 A hAne hAu
    rw [← hdiff] at h
    exact ⟨fun heq => h.1 (by simp [heq]), fun heq => h.2 (by simp [heq])⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hlt_case j k hlt
  · have h := hlt_case k j hgt
    exact ⟨h.1.symm, h.2.symm⟩

private lemma waypoint_not_collinear_of_generalPosition {n : ℕ} {s : StepList n}
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (s.waypoint π b.val - s.waypoint π a.val)
      (s.waypoint π c.val - s.waypoint π a.val) ≠ 0 := by
  have hord : ∀ x y z : Fin n, x < y → y < z →
      det2 (s.waypoint π y.val - s.waypoint π x.val)
        (s.waypoint π z.val - s.waypoint π y.val) ≠ 0 := by
    intro x y z hxy hyz
    let I1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x.val ≤ i.val ∧ i.val < y.val
    let I2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => y.val ≤ i.val ∧ i.val < z.val
    let A : Finset (Fin n) := I1.image π
    let B : Finset (Fin n) := I2.image π
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨i2, hi2, hπ⟩ := Finset.mem_image.mp hu2
      have heq : i2 = i1 := π.injective hπ
      rw [heq] at hi2
      have h1 := (Finset.mem_filter.mp hi1).2.2
      have h2 := (Finset.mem_filter.mp hi2).2.1
      omega
    have hAne : A.Nonempty :=
      ⟨π x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩, rfl⟩⟩
    have hBne : B.Nonempty :=
      ⟨π y, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hyz⟩, rfl⟩⟩
    have hABu : A ∪ B ≠ Finset.univ := by
      intro hu
      have hzmem : π z ∈ A ∪ B := hu ▸ Finset.mem_univ (π z)
      rcases Finset.mem_union.mp hzmem with h1 | h2
      · obtain ⟨i, hi, hπ⟩ := Finset.mem_image.mp h1
        have := (Finset.mem_filter.mp hi).2.2
        rw [π.injective hπ] at this
        exact absurd (lt_trans this hyz) (lt_irrefl _)
      · obtain ⟨i, hi, hπ⟩ := Finset.mem_image.mp h2
        have := (Finset.mem_filter.mp hi).2.2
        rw [π.injective hπ] at this
        exact lt_irrefl _ this
    have hdiff : ∀ p q : Fin n, p < q →
        s.waypoint π q.val - s.waypoint π p.val =
          ∑ u ∈ (Finset.univ.filter fun i : Fin n => p.val ≤ i.val ∧ i.val < q.val).image π,
            s.steps u := fun p q hpq => by
      rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
      unfold waypoint
      have hdisj' : Disjoint (Finset.univ.filter fun i : Fin n => i.val < p.val)
          (Finset.univ.filter fun i : Fin n => p.val ≤ i.val ∧ i.val < q.val) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion' : (Finset.univ.filter fun i : Fin n => i.val < p.val) ∪
          (Finset.univ.filter fun i : Fin n => p.val ≤ i.val ∧ i.val < q.val) =
          Finset.univ.filter fun i : Fin n => i.val < q.val := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hunion', Finset.sum_union hdisj', add_sub_cancel_left]
    rw [hdiff x y hxy, hdiff y z hyz]
    exact hgp.2 A B hdisj hAne hBne hABu
  let Va := s.waypoint π a.val
  let Vb := s.waypoint π b.val
  let Vc := s.waypoint π c.val
  change det2 (Vb - Va) (Vc - Va) ≠ 0
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · rw [show det2 (Vb - Va) (Vc - Va) = det2 (Vb - Va) (Vc - Vb) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact hord a b c h1 h3
  · rw [show det2 (Vb - Va) (Vc - Va) = -det2 (Vc - Va) (Vb - Vc) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact neg_ne_zero.mpr (hord a c b h2 h3)
  · exact absurd (lt_trans h1 h3) (not_lt.mpr h2.le)
  · rw [show det2 (Vb - Va) (Vc - Va) = det2 (Va - Vc) (Vb - Va) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact hord c a b h2 h1
  · rw [show det2 (Vb - Va) (Vc - Va) = -det2 (Va - Vb) (Vc - Va) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact neg_ne_zero.mpr (hord b a c h1 h2)
  · exact absurd (lt_trans h3 h1) (not_lt.mpr h2.le)
  · rw [show det2 (Vb - Va) (Vc - Va) = det2 (Vc - Vb) (Va - Vc) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact hord b c a h3 h2
  · rw [show det2 (Vb - Va) (Vc - Va) = -det2 (Vb - Vc) (Va - Vb) by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring]
    exact neg_ne_zero.mpr (hord c b a h3 h1)

/-! ### Universal extremum-orientation obstruction (horizontal ray-crossing parity) -/

/-- Rightward horizontal ray crossing test for segment `[a, b]` against query point `q`:
returns `true` iff the horizontal ray `{(x, q.2) : x > q.1}` crosses `[a, b]` using the
half-open `y`-interval `(min a.2 b.2, max a.2 b.2]`. -/
private noncomputable def segCross (a b q : Plane) : Bool :=
  decide ((a.2 < q.2 ∧ q.2 ≤ b.2 ∧ 0 < det2 (b - a) (q - a)) ∨
          (b.2 < q.2 ∧ q.2 ≤ a.2 ∧ 0 < det2 (a - b) (q - b)))

private lemma segCross_comm (a b q : Plane) : segCross a b q = segCross b a q := by
  unfold segCross; simp [or_comm]

/-- Rightward horizontal ray crossing test for upward vertical ray `{(p.1, y) : y ≥ p.2}`. -/
private noncomputable def rayTopCross (p q : Plane) : Bool :=
  decide (p.2 < q.2 ∧ q.1 < p.1)

/-- Rightward horizontal ray crossing test for downward vertical ray `{(p.1, y) : y ≤ p.2}`. -/
private noncomputable def rayBotCross (p q : Plane) : Bool :=
  decide (q.2 ≤ p.2 ∧ q.1 < p.1)

/-- XOR of `segCross (V k) (V (k + 1)) q` over `b ≤ k < m`. -/
private noncomputable def arcCross (V : ℕ → Plane) (b : ℕ) (q : Plane) : ℕ → Bool
  | 0 => false
  | m + 1 => if b ≤ m then xor (arcCross V b q m) (segCross (V m) (V (m + 1)) q) else false

private lemma arcCross_self (V : ℕ → Plane) (b : ℕ) (q : Plane) : arcCross V b q b = false := by
  cases b <;> simp [arcCross]

/-- A locally constant `Bool`-valued function on `[0, 1]` satisfies `f 0 = f 1`. -/
private lemma bool_const_on_Icc {f : ℝ → Bool}
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s, |s - t| < δ → f s = f t) :
    f 0 = f 1 := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, f s = f 0}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this]⟩
  have hbdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let c : ℝ := sSup S
  have hc0 : 0 ≤ c := le_csSup hbdd h0S
  have hc1 : c ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2
  obtain ⟨δ, hδ, hfc⟩ := hloc c ⟨hc0, hc1⟩
  have hex : ∃ t₀ ∈ S, c - δ < t₀ ∧ t₀ ≤ c := by
    by_cases hc_zero : c = 0
    · exact ⟨0, h0S, by linarith, by linarith⟩
    · have hlt : c - δ < c := by linarith
      obtain ⟨t₀, ht₀S, ht₀_gt⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hlt
      exact ⟨t₀, ht₀S, ht₀_gt, le_csSup hbdd ht₀S⟩
  obtain ⟨t₀, ht₀S, ht₀_gt, ht₀_le⟩ := hex
  have hfc0 : f c = f 0 := by
    have h1 : f t₀ = f c := hfc t₀ (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h2 : f t₀ = f 0 := ht₀S.2 t₀ ⟨ht₀S.1.1, le_rfl⟩
    exact h1.symm.trans h2
  let c' : ℝ := min 1 (c + δ / 2)
  have hc'S : c' ∈ S := by
    refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, fun s hs => ?_⟩
    by_cases hst : s ≤ t₀
    · exact ht₀S.2 s ⟨hs.1, hst⟩
    · have hsc : |s - c| < δ :=
        abs_lt.mpr ⟨by linarith, by linarith [hs.2, min_le_right 1 (c + δ / 2)]⟩
      exact (hfc s hsc).trans hfc0
  have hc'_le : c' ≤ c := le_csSup hbdd hc'S
  have hc_eq_one : c = 1 := by
    by_contra hne
    have hlt1 : c < 1 := lt_of_le_of_ne hc1 hne
    have : c < c' := lt_min hlt1 (by linarith)
    linarith
  have h1S : (1 : ℝ) ∈ S := by
    have : c' = 1 := by dsimp only [c']; rw [hc_eq_one]; exact min_eq_left (by linarith)
    exact this ▸ hc'S
  exact (h1S.2 1 ⟨zero_le_one, le_rfl⟩).symm

/-- If `q` lies strictly outside the horizontal strip and off `[a, b]` (in particular `q.2 ≠ a.2`,
`q.2 ≠ b.2`, and `q ∉ closedSeg a b`), then `segCross a b` is locally constant at `q`. -/
private lemma segCross_locally_const {a b q : Plane}
    (ha : q.2 ≠ a.2) (hb : q.2 ≠ b.2) (hnot : q ∉ closedSeg a b) :
    ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
      segCross a b q' = segCross a b q := by
  have hpos_of_det : ∀ x y : Plane, x.2 < q.2 → q.2 < y.2 → q ∉ closedSeg x y →
      det2 (y - x) (q - x) ≠ 0 := by
    intro x y hx hy hnx hdet
    apply hnx
    let t : ℝ := (q.2 - x.2) / (y.2 - x.2)
    have hdy : 0 < y.2 - x.2 := by linarith
    refine ⟨t, ⟨div_nonneg (by linarith) hdy.le, (div_le_one hdy).mpr (by linarith)⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      dsimp only [t]
      unfold det2 at hdet
      simp only [Prod.fst_sub, Prod.snd_sub] at hdet
      field_simp [hdy.ne']
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      dsimp only [t]
      field_simp [hdy.ne']
      ring
  have hdet_open : ∀ u v : Plane, det2 u v ≠ 0 →
      ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
        (0 < det2 u (q' - (q - v)) ↔ 0 < det2 u v) := by
    intro u v hdet
    let M : ℝ := |u.1| + |u.2| + 1
    have hM : 0 < M := by positivity
    refine ⟨|det2 u v| / (2 * M), by positivity, fun q' h1 h2 => ?_⟩
    have hdiff : det2 u (q' - (q - v)) - det2 u v = u.1 * (q'.2 - q.2) - u.2 * (q'.1 - q.1) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have habs : |det2 u (q' - (q - v)) - det2 u v| < |det2 u v| := by
      rw [hdiff]
      have htri : |u.1 * (q'.2 - q.2) - u.2 * (q'.1 - q.1)| ≤
          |u.1| * |q'.2 - q.2| + |u.2| * |q'.1 - q.1| := by
        have h := abs_sub (u.1 * (q'.2 - q.2)) (u.2 * (q'.1 - q.1))
        simp only [abs_mul] at h; exact h
      have hbound : |u.1| * |q'.2 - q.2| + |u.2| * |q'.1 - q.1| ≤
          (|u.1| + |u.2|) * (|det2 u v| / (2 * M)) := by
        nlinarith [abs_nonneg u.1, abs_nonneg u.2]
      have hlt : (|u.1| + |u.2|) * (|det2 u v| / (2 * M)) < |det2 u v| := by
        have hpos : 0 < |det2 u v| := abs_pos.mpr hdet
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        dsimp only [M]; nlinarith [abs_nonneg u.1, abs_nonneg u.2]
      linarith
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · rw [abs_of_neg hneg] at habs
      have h1' := (abs_lt.mp habs).2
      constructor <;> intro h <;> linarith
    · rw [abs_of_pos hpos] at habs
      have h1' := (abs_lt.mp habs).1
      constructor <;> intro h <;> linarith
  let ry : ℝ := min |q.2 - a.2| |q.2 - b.2|
  have hry : 0 < ry := lt_min (abs_pos.mpr (sub_ne_zero.mpr ha)) (abs_pos.mpr (sub_ne_zero.mpr hb))
  by_cases hab1 : a.2 < q.2 ∧ q.2 < b.2
  · have hdet : det2 (b - a) (q - a) ≠ 0 := hpos_of_det a b hab1.1 hab1.2 hnot
    obtain ⟨rd, hrd, hdet_c⟩ := hdet_open (b - a) (q - a) hdet
    refine ⟨min ry rd, lt_min hry hrd, fun q' h1 h2 => ?_⟩
    have hqa : a.2 < q'.2 := by
      have := (abs_lt.mp h2).1
      have hle : min ry rd ≤ q.2 - a.2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (by rw [abs_of_pos (by linarith)]))
      linarith
    have hqb : q'.2 < b.2 := by
      have := (abs_lt.mp h2).2
      have hle : min ry rd ≤ b.2 - q.2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
        (by rw [abs_of_neg (by linarith)]; linarith))
      linarith
    have hsub : q' - (q - (q - a)) = q' - a := by abel
    have hiff := hdet_c q' (lt_of_lt_of_le h1 (min_le_right _ _))
      (lt_of_lt_of_le h2 (min_le_right _ _))
    rw [hsub] at hiff
    unfold segCross
    simp only [decide_eq_decide]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨h', _, _⟩)
      · exact Or.inl ⟨hab1.1, hab1.2.le, hiff.mp h⟩
      · linarith
    · rintro (⟨_, _, h⟩ | ⟨h', _, _⟩)
      · exact Or.inl ⟨hqa, hqb.le, hiff.mpr h⟩
      · linarith
  · by_cases hab2 : b.2 < q.2 ∧ q.2 < a.2
    · have hnot' : q ∉ closedSeg b a := fun ⟨t, ht, hxt⟩ =>
        hnot ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          rw [← hxt]; ext <;> simp <;> ring⟩
      have hdet : det2 (a - b) (q - b) ≠ 0 := hpos_of_det b a hab2.1 hab2.2 hnot'
      obtain ⟨rd, hrd, hdet_c⟩ := hdet_open (a - b) (q - b) hdet
      refine ⟨min ry rd, lt_min hry hrd, fun q' h1 h2 => ?_⟩
      have hqb : b.2 < q'.2 := by
        have := (abs_lt.mp h2).1
        have hle : min ry rd ≤ q.2 - b.2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
          (by rw [abs_of_pos (by linarith)]))
        linarith
      have hqa : q'.2 < a.2 := by
        have := (abs_lt.mp h2).2
        have hle : min ry rd ≤ a.2 - q.2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
          (by rw [abs_of_neg (by linarith)]; linarith))
        linarith
      have hsub : q' - (q - (q - b)) = q' - b := by abel
      have hiff := hdet_c q' (lt_of_lt_of_le h1 (min_le_right _ _))
        (lt_of_lt_of_le h2 (min_le_right _ _))
      rw [hsub] at hiff
      unfold segCross
      simp only [decide_eq_decide]
      constructor
      · rintro (⟨h', _, _⟩ | ⟨_, _, h⟩)
        · linarith
        · exact Or.inr ⟨hab2.1, hab2.2.le, hiff.mp h⟩
      · rintro (⟨h', _, _⟩ | ⟨_, _, h⟩)
        · linarith
        · exact Or.inr ⟨hqb, hqa.le, hiff.mpr h⟩
    · refine ⟨ry, hry, fun q' _ h2 => ?_⟩
      have ha_sign : (a.2 < q'.2 ↔ a.2 < q.2) ∧ (q'.2 < a.2 ↔ q.2 < a.2) := by
        have hle : ry ≤ |q.2 - a.2| := min_le_left _ _
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hle
          have := (abs_lt.mp h2).2
          exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun _ => hlt, fun _ => by linarith⟩⟩
        · rw [abs_of_pos (by linarith)] at hle
          have := (abs_lt.mp h2).1
          exact ⟨⟨fun _ => hgt, fun _ => by linarith⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
      have hb_sign : (b.2 < q'.2 ↔ b.2 < q.2) ∧ (q'.2 < b.2 ↔ q.2 < b.2) := by
        have hle : ry ≤ |q.2 - b.2| := min_le_right _ _
        rcases lt_or_gt_of_ne hb with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hle
          have := (abs_lt.mp h2).2
          exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun _ => hlt, fun _ => by linarith⟩⟩
        · rw [abs_of_pos (by linarith)] at hle
          have := (abs_lt.mp h2).1
          exact ⟨⟨fun _ => hgt, fun _ => by linarith⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
      have hfalse1 : segCross a b q = false := by
        unfold segCross; simp only [decide_eq_false_iff_not, not_or]
        exact ⟨fun h => hab1 ⟨h.1, lt_of_le_of_ne h.2.1 hb⟩,
          fun h => hab2 ⟨h.1, lt_of_le_of_ne h.2.1 ha⟩⟩
      have hfalse2 : segCross a b q' = false := by
        unfold segCross; simp only [decide_eq_false_iff_not, not_or]
        constructor
        · rintro ⟨h1, h2', _⟩
          have hq'b : q'.2 ≠ b.2 := by
            have := abs_lt.mp h2
            have hle : ry ≤ |q.2 - b.2| := min_le_right _ _
            rcases lt_or_gt_of_ne hb with h | h
            · rw [abs_of_neg (by linarith)] at hle; linarith
            · rw [abs_of_pos (by linarith)] at hle; linarith
          exact hab1 ⟨ha_sign.1.mp h1, hb_sign.2.mp (lt_of_le_of_ne h2' hq'b)⟩
        · rintro ⟨h1, h2', _⟩
          have hq'a : q'.2 ≠ a.2 := by
            have := abs_lt.mp h2
            have hle : ry ≤ |q.2 - a.2| := min_le_left _ _
            rcases lt_or_gt_of_ne ha with h | h
            · rw [abs_of_neg (by linarith)] at hle; linarith
            · rw [abs_of_pos (by linarith)] at hle; linarith
          exact hab2 ⟨hb_sign.1.mp h1, ha_sign.2.mp (lt_of_le_of_ne h2' hq'a)⟩
      rw [hfalse1, hfalse2]

/-- Near a vertex `p` with `q.2 = p.2` and `q.1 ≠ p.1`, `segCross p w q'` depends only on
`q.1 < p.1` and whether `q'.2` falls in the half-open vertical side containing `w.2`. -/
private lemma segCross_near_endpoint {p w q : Plane}
    (hqy : q.2 = p.2) (hqx : q.1 ≠ p.1) (hwy : w.2 ≠ p.2) :
    ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
      segCross p w q' =
        decide (q.1 < p.1 ∧ ((p.2 < w.2 ∧ p.2 < q'.2) ∨ (w.2 < p.2 ∧ q'.2 ≤ p.2))) := by
  let dy : ℝ := |w.2 - p.2|
  have hdy : 0 < dy := abs_pos.mpr (sub_ne_zero.mpr hwy)
  let dx : ℝ := |p.1 - q.1|
  have hdx : 0 < dx := abs_pos.mpr (sub_ne_zero.mpr hqx.symm)
  let M : ℝ := |w.1 - p.1| + dy + 1
  have hM : 0 < M := by positivity
  let r : ℝ := min (dy / 2) (dx * dy / (2 * M))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, hr, fun q' h1 h2 => ?_⟩
  have hr1 : r ≤ dy / 2 := min_le_left _ _
  have hr2 : r ≤ dx * dy / (2 * M) := min_le_right _ _
  have hdet_eval : det2 (w - p) (q' - p) =
      (w.1 - p.1) * (q'.2 - p.2) + (w.2 - p.2) * (p.1 - q'.1) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hdet_near : |det2 (w - p) (q' - p) - (w.2 - p.2) * (p.1 - q.1)| < dx * dy := by
    have hrew : det2 (w - p) (q' - p) - (w.2 - p.2) * (p.1 - q.1) =
        (w.1 - p.1) * (q'.2 - q.2) - (w.2 - p.2) * (q'.1 - q.1) := by
      rw [hdet_eval, hqy]; ring
    rw [hrew]
    have htri : |(w.1 - p.1) * (q'.2 - q.2) - (w.2 - p.2) * (q'.1 - q.1)| ≤
        |w.1 - p.1| * |q'.2 - q.2| + dy * |q'.1 - q.1| := by
      have h := abs_sub ((w.1 - p.1) * (q'.2 - q.2)) ((w.2 - p.2) * (q'.1 - q.1))
      simp only [abs_mul] at h; exact h
    have hbound : |w.1 - p.1| * |q'.2 - q.2| + dy * |q'.1 - q.1| ≤ (|w.1 - p.1| + dy) * r := by
      nlinarith [abs_nonneg (w.1 - p.1)]
    have hlt : (|w.1 - p.1| + dy) * r < dx * dy := by
      have h1' : (|w.1 - p.1| + dy) * r ≤ (|w.1 - p.1| + dy) * (dx * dy / (2 * M)) :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h2' : (|w.1 - p.1| + dy) * (dx * dy / (2 * M)) < dx * dy := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        dsimp only [M]; nlinarith [mul_pos hdx hdy]
      linarith
    linarith
  have hdet_swap_pw : det2 (p - w) (q' - w) = -det2 (w - p) (q' - p) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  rcases lt_or_gt_of_ne hwy with hlt_y | hgt_y
  · -- `w.2 < p.2`
    have hq'_gt_w : w.2 < q'.2 := by
      have := (abs_lt.mp h2).1
      have hdy_eq : dy = p.2 - w.2 := by dsimp only [dy]; rw [abs_of_neg (by linarith)]; linarith
      linarith
    unfold segCross
    simp only [decide_eq_decide]
    rcases lt_or_gt_of_ne hqx with hlt_x | hgt_x
    · -- `q.1 < p.1`, `w.2 < p.2`
      have hdx_eq : dx = p.1 - q.1 := by dsimp only [dx]; rw [abs_of_pos (by linarith)]
      have hdy_eq : dy = p.2 - w.2 := by dsimp only [dy]; rw [abs_of_neg (by linarith)]; linarith
      have hdet_pos : 0 < det2 (p - w) (q' - w) := by
        rw [hdet_swap_pw]
        have := (abs_lt.mp hdet_near).2
        nlinarith
      constructor
      · rintro (⟨h1', h2', _⟩ | ⟨_, h2', _⟩)
        · linarith
        · exact ⟨hlt_x, Or.inr ⟨hlt_y, h2'⟩⟩
      · rintro ⟨_, ⟨h', _⟩ | ⟨_, h2'⟩⟩
        · linarith
        · exact Or.inr ⟨hq'_gt_w, h2', hdet_pos⟩
    · -- `p.1 < q.1`, `w.2 < p.2`
      have hdx_eq : dx = q.1 - p.1 := by dsimp only [dx]; rw [abs_of_neg (by linarith)]; linarith
      have hdy_eq : dy = p.2 - w.2 := by dsimp only [dy]; rw [abs_of_neg (by linarith)]; linarith
      have hdet_neg : det2 (p - w) (q' - w) < 0 := by
        rw [hdet_swap_pw]
        have := (abs_lt.mp hdet_near).1
        nlinarith
      constructor
      · rintro (⟨h1', h2', _⟩ | ⟨_, _, hd⟩) <;> linarith
      · rintro ⟨h', _⟩; linarith
  · -- `p.2 < w.2`
    have hq'_lt_w : q'.2 < w.2 := by
      have := (abs_lt.mp h2).2
      have hdy_eq : dy = w.2 - p.2 := by dsimp only [dy]; rw [abs_of_pos (by linarith)]
      linarith
    unfold segCross
    simp only [decide_eq_decide]
    rcases lt_or_gt_of_ne hqx with hlt_x | hgt_x
    · -- `q.1 < p.1`, `p.2 < w.2`
      have hdx_eq : dx = p.1 - q.1 := by dsimp only [dx]; rw [abs_of_pos (by linarith)]
      have hdy_eq : dy = w.2 - p.2 := by dsimp only [dy]; rw [abs_of_pos (by linarith)]
      have hdet_pos : 0 < det2 (w - p) (q' - p) := by
        have := (abs_lt.mp hdet_near).1
        nlinarith
      constructor
      · rintro (⟨h1', _, _⟩ | ⟨h1', h2', _⟩)
        · exact ⟨hlt_x, Or.inl ⟨hgt_y, h1'⟩⟩
        · linarith
      · rintro ⟨_, ⟨_, h1'⟩ | ⟨h', _⟩⟩
        · exact Or.inl ⟨h1', hq'_lt_w.le, hdet_pos⟩
        · linarith
    · -- `p.1 < q.1`, `p.2 < w.2`
      have hdx_eq : dx = q.1 - p.1 := by dsimp only [dx]; rw [abs_of_neg (by linarith)]; linarith
      have hdy_eq : dy = w.2 - p.2 := by dsimp only [dy]; rw [abs_of_pos (by linarith)]
      have hdet_neg : det2 (w - p) (q' - p) < 0 := by
        have := (abs_lt.mp hdet_near).2
        nlinarith
      constructor
      · rintro (⟨_, _, hd⟩ | ⟨h1', h2', _⟩) <;> linarith
      · rintro ⟨h', _⟩; linarith

/-- Local constancy of the combined parity `chi` away from the barrier `R_bot ∪ B ∪ R_top`. -/
private lemma barrier_parity_locally_const {n : ℕ} (V : ℕ → Plane) {b : ℕ} (hb0 : 0 < b)
    (hbn : b < n) (hVn : V n = V 0)
    (hdist_y : ∀ j k : ℕ, b ≤ j → j < k → k ≤ n → (V j).2 ≠ (V k).2)
    {q : Plane}
    (hnotB : ∀ k : ℕ, b ≤ k → k < n → q ∉ closedSeg (V k) (V (k + 1)))
    (hnotTop : ¬ (q.1 = (V 0).1 ∧ (V 0).2 ≤ q.2))
    (hnotBot : ¬ (q.1 = (V b).1 ∧ q.2 ≤ (V b).2)) :
    ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
      xor (xor (rayBotCross (V b) q') (arcCross V b q' n)) (rayTopCross (V 0) q') =
      xor (xor (rayBotCross (V b) q) (arcCross V b q n)) (rayTopCross (V 0) q) := by
  have hnotV : ∀ k : ℕ, b ≤ k → k ≤ n → q ≠ V k := fun k hbk hkn hq => by
    subst hq
    by_cases hlt : k < n
    · exact hnotB k hbk hlt (left_mem_closedSeg _ _)
    · have hkeq : k = n := by omega
      have hnb := hnotB (n - 1) (by omega) (by omega)
      rw [show n - 1 + 1 = n by omega, ← hkeq] at hnb
      exact hnb (right_mem_closedSeg _ _)
  -- Helper: locally constant `arcCross` on any range `[b, m]` avoiding `q.2`.
  have harc_const : ∀ m : ℕ, m ≤ n →
      (∀ k : ℕ, b ≤ k → k < m → q.2 ≠ (V k).2 ∧ q.2 ≠ (V (k + 1)).2) →
      ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
        arcCross V b q' m = arcCross V b q m := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm hno
      by_cases hbm : b ≤ m
      · obtain ⟨r1, hr1, h1⟩ := ih (by omega) fun k hbk hkm => hno k hbk (by omega)
        obtain ⟨r2, hr2, h2⟩ := segCross_locally_const (hno m hbm (by omega)).1
          (hno m hbm (by omega)).2 (hnotB m hbm (by omega))
        refine ⟨min r1 r2, lt_min hr1 hr2, fun q' hx hy => ?_⟩
        simp only [arcCross, hbm, ↓reduceIte]
        rw [h1 q' (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _)),
          h2 q' (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _))]
      · exact ⟨1, zero_lt_one, fun _ _ _ => by simp [arcCross, hbm]⟩
  have hrayBot_const : q.2 ≠ (V b).2 →
      ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
        rayBotCross (V b) q' = rayBotCross (V b) q := fun hne => by
    by_cases hlt : q.2 < (V b).2
    · have hqx : q.1 ≠ (V b).1 := fun h => hnotBot ⟨h, hlt.le⟩
      let r : ℝ := min ((V b).2 - q.2) |q.1 - (V b).1|
      refine ⟨r, lt_min (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hqx)), fun q' hx hy => ?_⟩
      have h1 : q'.2 ≤ (V b).2 := by
        linarith [(abs_lt.mp hy).2, min_le_left ((V b).2 - q.2) |q.1 - (V b).1|]
      have h2 : q'.1 < (V b).1 ↔ q.1 < (V b).1 := by
        have hle : r ≤ |q.1 - (V b).1| := min_le_right _ _
        rcases lt_or_gt_of_ne hqx with h | h
        · rw [abs_of_neg (by linarith)] at hle; have := (abs_lt.mp hx).2
          exact ⟨fun _ => h, fun _ => by linarith⟩
        · rw [abs_of_pos (by linarith)] at hle; have := (abs_lt.mp hx).1
          exact ⟨fun h' => by linarith, fun h' => by linarith⟩
      unfold rayBotCross; simp [hlt.le, h1, h2]
    · have hgt : (V b).2 < q.2 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨q.2 - (V b).2, by linarith, fun q' _ hy => ?_⟩
      have h1 : ¬ q'.2 ≤ (V b).2 := by linarith [(abs_lt.mp hy).1]
      unfold rayBotCross; simp [not_le.mpr hgt, h1]
  have hrayTop_const : q.2 ≠ (V 0).2 →
      ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
        rayTopCross (V 0) q' = rayTopCross (V 0) q := fun hne => by
    by_cases hgt : (V 0).2 < q.2
    · have hqx : q.1 ≠ (V 0).1 := fun h => hnotTop ⟨h, hgt.le⟩
      let r : ℝ := min (q.2 - (V 0).2) |q.1 - (V 0).1|
      refine ⟨r, lt_min (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hqx)), fun q' hx hy => ?_⟩
      have h1 : (V 0).2 < q'.2 := by
        linarith [(abs_lt.mp hy).1, min_le_left (q.2 - (V 0).2) |q.1 - (V 0).1|]
      have h2 : q'.1 < (V 0).1 ↔ q.1 < (V 0).1 := by
        have hle : r ≤ |q.1 - (V 0).1| := min_le_right _ _
        rcases lt_or_gt_of_ne hqx with h | h
        · rw [abs_of_neg (by linarith)] at hle; have := (abs_lt.mp hx).2
          exact ⟨fun _ => h, fun _ => by linarith⟩
        · rw [abs_of_pos (by linarith)] at hle; have := (abs_lt.mp hx).1
          exact ⟨fun h' => by linarith, fun h' => by linarith⟩
      unfold rayTopCross; simp [hgt, h1, h2]
    · have hlt : q.2 < (V 0).2 := lt_of_le_of_ne (not_lt.mp hgt) hne
      refine ⟨(V 0).2 - q.2, by linarith, fun q' _ hy => ?_⟩
      have h1 : ¬ (V 0).2 < q'.2 := by linarith [(abs_lt.mp hy).2]
      unfold rayTopCross; simp [not_lt.mpr hlt.le, h1]
  -- Helper: split `arcCross V b q n` into prefix `[b, k]` + suffix `[k, n]`.
  have harc_split : ∀ (m : ℕ) (k : ℕ), b ≤ k → k ≤ m → ∀ q' : Plane,
      arcCross V b q' m =
        xor (arcCross V b q' k) (arcCross V k q' m) := by
    intro m k hbk hkm q'
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hkm' : k ≤ m
      · have hbm : b ≤ m := le_trans hbk hkm'
        simp only [arcCross, hbm, hkm', ↓reduceIte]
        rw [ih hkm', Bool.xor_assoc]
      · have heq : k = m + 1 := by omega
        subst heq
        simp only [arcCross, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, Bool.xor_false]
  -- Case split on whether `q.2` equals `(V k₀).2` for some `b ≤ k₀ ≤ n`.
  by_cases hex : ∃ k₀ : ℕ, b ≤ k₀ ∧ k₀ ≤ n ∧ q.2 = (V k₀).2
  · obtain ⟨k₀, hbk₀, hk₀n, hqk₀⟩ := hex
    have huniq : ∀ j : ℕ, b ≤ j → j ≤ n → j ≠ k₀ → q.2 ≠ (V j).2 := fun j hbj hjn hne hq => by
      have heq : (V j).2 = (V k₀).2 := hq.symm.trans hqk₀
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdist_y j k₀ hbj hlt hk₀n heq
      · exact hdist_y k₀ j hbk₀ hgt hjn heq.symm
    have hqx : q.1 ≠ (V k₀).1 := fun h => hnotV k₀ hbk₀ hk₀n (Prod.ext h hqk₀)
    by_cases hk₀b : k₀ = b
    · -- `k₀ = b`: cancel `rayBotCross (V b)` with `segCross (V b) (V (b + 1))`.
      subst k₀
      have htop_ne : q.2 ≠ (V 0).2 := hVn ▸ huniq n (by omega) le_rfl (by omega)
      obtain ⟨rt, hrt, htop_c⟩ := hrayTop_const htop_ne
      obtain ⟨rs, hrs, hseg_c⟩ := segCross_near_endpoint hqk₀ hqx
        (hdist_y b (b + 1) le_rfl (by omega) (by omega)).symm
      obtain ⟨ra, hra, harc_c⟩ := by
        have : ∀ k : ℕ, b + 1 ≤ k → k < n → q.2 ≠ (V k).2 ∧ q.2 ≠ (V (k + 1)).2 :=
          fun k hk1 hkn => ⟨huniq k (by omega) (by omega) (by omega),
            huniq (k + 1) (by omega) (by omega) (by omega)⟩
        have hstep : ∀ m : ℕ, m ≤ n →
            (∀ k : ℕ, b + 1 ≤ k → k < m → q.2 ≠ (V k).2 ∧ q.2 ≠ (V (k + 1)).2) →
            ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
              arcCross V (b + 1) q' m = arcCross V (b + 1) q m := by
          intro m
          induction m with
          | zero => intro _ _; exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
          | succ m ih =>
            intro hm hno
            by_cases hbm : b + 1 ≤ m
            · obtain ⟨r1, hr1, h1⟩ := ih (by omega) fun k h1 h2 => hno k h1 (by omega)
              obtain ⟨r2, hr2, h2⟩ := segCross_locally_const (hno m hbm (by omega)).1
                (hno m hbm (by omega)).2 (hnotB m (by omega) (by omega))
              refine ⟨min r1 r2, lt_min hr1 hr2, fun q' hx hy => ?_⟩
              simp only [arcCross, hbm, ↓reduceIte]
              rw [h1 q' (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _)),
                h2 q' (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _))]
            · exact ⟨1, zero_lt_one, fun _ _ _ => by simp [arcCross, hbm]⟩
        exact hstep n le_rfl this
      let rx : ℝ := |q.1 - (V b).1|
      have hrx : 0 < rx := abs_pos.mpr (sub_ne_zero.mpr hqx)
      let r : ℝ := min (min rt rs) (min ra rx)
      have hr : 0 < r := lt_min (lt_min hrt hrs) (lt_min hra hrx)
      refine ⟨r, hr, fun q' hx hy => ?_⟩
      have hsp1 : arcCross V b q' n =
          xor (segCross (V b) (V (b + 1)) q') (arcCross V (b + 1) q' n) := by
        rw [harc_split n (b + 1) (by omega) (by omega) q']
        simp [arcCross, arcCross_self]
      have hsp2 : arcCross V b q n =
          xor (segCross (V b) (V (b + 1)) q) (arcCross V (b + 1) q n) := by
        rw [harc_split n (b + 1) (by omega) (by omega) q]
        simp [arcCross, arcCross_self]
      have hpair : xor (rayBotCross (V b) q') (segCross (V b) (V (b + 1)) q') =
          xor (rayBotCross (V b) q) (segCross (V b) (V (b + 1)) q) := by
        have hqx_iff : q'.1 < (V b).1 ↔ q.1 < (V b).1 := by
          have hle : r ≤ rx := le_trans (min_le_right _ _) (min_le_right _ _)
          rcases lt_or_gt_of_ne hqx with h | h
          · have : rx = (V b).1 - q.1 := by dsimp only [rx]; rw [abs_of_neg (by linarith)]; linarith
            have := (abs_lt.mp hx).2; exact ⟨fun _ => h, fun _ => by linarith⟩
          · have : rx = q.1 - (V b).1 := by dsimp only [rx]; rw [abs_of_pos (by linarith)]
            have := (abs_lt.mp hx).1; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
        have hs' := hseg_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _)))
          (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_right _ _)))
        have hs0 := hseg_c q (by simp [hrs]) (by simp [hrs])
        rw [hs', hs0]
        unfold rayBotCross
        have hwy := hdist_y b (b + 1) le_rfl (by omega) (by omega)
        by_cases hlt_x : q.1 < (V b).1
        · have hlt_x' : q'.1 < (V b).1 := hqx_iff.mpr hlt_x
          rcases lt_or_gt_of_ne hwy with hlt_y | hgt_y
          · by_cases hle' : q'.2 ≤ (V b).2 <;>
              simp [hlt_x, hlt_x', hlt_y, not_lt.mpr hlt_y.le, hqk₀, hle', not_le.mp]
          · by_cases hle' : q'.2 ≤ (V b).2 <;>
              simp [hlt_x, hlt_x', hgt_y, not_lt.mpr hgt_y.le, hqk₀, hle', not_le.mp]
        · have hlt_x' : ¬ q'.1 < (V b).1 := fun h => hlt_x (hqx_iff.mp h)
          simp [hlt_x, hlt_x']
      rw [hsp1, hsp2, ← Bool.xor_assoc, ← Bool.xor_assoc, hpair,
        harc_c q' (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))
          (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _))),
        htop_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _)))
          (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_left _ _)))]
    · by_cases hk₀n' : k₀ = n
      · -- `k₀ = n`: cancel `segCross (V (n - 1)) (V n)` with `rayTopCross (V 0)`.
        subst k₀
        have hbot_ne : q.2 ≠ (V b).2 := huniq b le_rfl (by omega) (by omega)
        obtain ⟨rb, hrb, hbot_c⟩ := hrayBot_const hbot_ne
        obtain ⟨ra, hra, harc_c⟩ := harc_const (n - 1) (by omega) fun k hbk hkm =>
          ⟨huniq k hbk (by omega) (by omega), huniq (k + 1) (by omega) (by omega) (by omega)⟩
        have hwy : (V (n - 1)).2 ≠ (V n).2 := hdist_y (n - 1) n (by omega) (by omega) le_rfl
        obtain ⟨rs, hrs, hseg_c⟩ := segCross_near_endpoint hqk₀ hqx hwy
        let rx : ℝ := |q.1 - (V n).1|
        have hrx : 0 < rx := abs_pos.mpr (sub_ne_zero.mpr hqx)
        let r : ℝ := min (min rb rs) (min ra rx)
        have hr : 0 < r := lt_min (lt_min hrb hrs) (lt_min hra hrx)
        refine ⟨r, hr, fun q' hx hy => ?_⟩
        have hsp1 : arcCross V b q' n =
            xor (arcCross V b q' (n - 1)) (segCross (V (n - 1)) (V n) q') := by
          obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
          subst hm
          simp [arcCross, show b ≤ m by omega]
        have hsp2 : arcCross V b q n =
            xor (arcCross V b q (n - 1)) (segCross (V (n - 1)) (V n) q) := by
          obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
          subst hm
          simp [arcCross, show b ≤ m by omega]
        have hpair : xor (segCross (V (n - 1)) (V n) q') (rayTopCross (V 0) q') =
            xor (segCross (V (n - 1)) (V n) q) (rayTopCross (V 0) q) := by
          rw [segCross_comm (V (n - 1)) (V n) q', segCross_comm (V (n - 1)) (V n) q, ← hVn]
          have hqx_iff : q'.1 < (V n).1 ↔ q.1 < (V n).1 := by
            have hle : r ≤ rx := le_trans (min_le_right _ _) (min_le_right _ _)
            rcases lt_or_gt_of_ne hqx with h | h
            · have : rx = (V n).1 - q.1 := by
                dsimp only [rx]; rw [abs_of_neg (by linarith)]; linarith
              have := (abs_lt.mp hx).2; exact ⟨fun _ => h, fun _ => by linarith⟩
            · have : rx = q.1 - (V n).1 := by dsimp only [rx]; rw [abs_of_pos (by linarith)]
              have := (abs_lt.mp hx).1; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          have hs' := hseg_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _)))
            (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_right _ _)))
          have hs0 := hseg_c q (by simp [hrs]) (by simp [hrs])
          rw [hs', hs0]
          unfold rayTopCross
          by_cases hlt_x : q.1 < (V n).1
          · have hlt_x' : q'.1 < (V n).1 := hqx_iff.mpr hlt_x
            rcases lt_or_gt_of_ne hwy with hlt_y | hgt_y
            · by_cases hle' : (V n).2 < q'.2 <;>
                simp [hlt_x, hlt_x', hlt_y, not_lt.mpr hlt_y.le, hqk₀, hle', not_lt.mp]
            · by_cases hle' : (V n).2 < q'.2 <;>
                simp [hlt_x, hlt_x', hgt_y, not_lt.mpr hgt_y.le, hqk₀, hle', not_lt.mp]
          · have hlt_x' : ¬ q'.1 < (V n).1 := fun h => hlt_x (hqx_iff.mp h)
            simp [hlt_x, hlt_x']
        rw [hsp1, hsp2, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_assoc, hpair,
          hbot_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _)))
            (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_left _ _))),
          harc_c q' (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))
            (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))]
      · -- `b < k₀ < n`: cancel `segCross (V (k₀ - 1)) (V k₀)` with `segCross (V k₀) (V (k₀ + 1))`.
        have hbot_ne : q.2 ≠ (V b).2 := huniq b le_rfl (by omega) (by omega)
        have htop_ne : q.2 ≠ (V 0).2 := hVn ▸ huniq n (by omega) le_rfl (by omega)
        obtain ⟨rb, hrb, hbot_c⟩ := hrayBot_const hbot_ne
        obtain ⟨rt, hrt, htop_c⟩ := hrayTop_const htop_ne
        obtain ⟨ra1, hra1, harc1_c⟩ := harc_const (k₀ - 1) (by omega) fun k hbk hkm =>
          ⟨huniq k hbk (by omega) (by omega), huniq (k + 1) (by omega) (by omega) (by omega)⟩
        obtain ⟨ra2, hra2, harc2_c⟩ := by
          have hstep : ∀ m : ℕ, m ≤ n →
              (∀ k : ℕ, k₀ + 1 ≤ k → k < m → q.2 ≠ (V k).2 ∧ q.2 ≠ (V (k + 1)).2) →
              ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
                arcCross V (k₀ + 1) q' m = arcCross V (k₀ + 1) q m := by
            intro m
            induction m with
            | zero => intro _ _; exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
            | succ m ih =>
              intro hm hno
              by_cases hbm : k₀ + 1 ≤ m
              · obtain ⟨r1, hr1, h1⟩ := ih (by omega) fun k h1 h2 => hno k h1 (by omega)
                obtain ⟨r2, hr2, h2⟩ := segCross_locally_const (hno m hbm (by omega)).1
                  (hno m hbm (by omega)).2 (hnotB m (by omega) (by omega))
                refine ⟨min r1 r2, lt_min hr1 hr2, fun q' hx hy => ?_⟩
                simp only [arcCross, hbm, ↓reduceIte]
                have hx1 : |q'.1 - q.1| < r1 := lt_of_lt_of_le hx (min_le_left _ _)
                have hy1 : |q'.2 - q.2| < r1 := lt_of_lt_of_le hy (min_le_left _ _)
                have hx2 : |q'.1 - q.1| < r2 := lt_of_lt_of_le hx (min_le_right _ _)
                have hy2 : |q'.2 - q.2| < r2 := lt_of_lt_of_le hy (min_le_right _ _)
                rw [h1 q' hx1 hy1, h2 q' hx2 hy2]
              · exact ⟨1, zero_lt_one, fun _ _ _ => by simp [arcCross, hbm]⟩
          exact hstep n le_rfl fun k hk1 hkn =>
            ⟨huniq k (by omega) (by omega) (by omega),
             huniq (k + 1) (by omega) (by omega) (by omega)⟩
        have huy : (V (k₀ - 1)).2 ≠ (V k₀).2 := hdist_y (k₀ - 1) k₀ (by omega) (by omega) (by omega)
        have hwy : (V (k₀ + 1)).2 ≠ (V k₀).2 :=
          (hdist_y k₀ (k₀ + 1) (by omega) (by omega) (by omega)).symm
        obtain ⟨rs1, hrs1, hseg1_c⟩ := segCross_near_endpoint hqk₀ hqx huy
        obtain ⟨rs2, hrs2, hseg2_c⟩ := segCross_near_endpoint hqk₀ hqx hwy
        let r : ℝ := min (min (min rb rt) (min ra1 ra2)) (min rs1 rs2)
        have hr : 0 < r := lt_min (lt_min (lt_min hrb hrt) (lt_min hra1 hra2)) (lt_min hrs1 hrs2)
        refine ⟨r, hr, fun q' hx hy => ?_⟩
        have hsp : ∀ p : Plane, arcCross V b p n =
            xor (xor (arcCross V b p (k₀ - 1))
              (xor (segCross (V (k₀ - 1)) (V k₀) p) (segCross (V k₀) (V (k₀ + 1)) p)))
              (arcCross V (k₀ + 1) p n) := fun p => by
          rw [harc_split n (k₀ + 1) (by omega) (by omega) p,
            harc_split (k₀ + 1) (k₀ - 1) (by omega) (by omega) p]
          congr 1
          have h2 : arcCross V (k₀ - 1) p (k₀ + 1) =
              xor (segCross (V (k₀ - 1)) (V k₀) p) (segCross (V k₀) (V (k₀ + 1)) p) := by
            have hk_eq : k₀ + 1 = (k₀ - 1) + 2 := by omega
            conv_lhs => rw [hk_eq]
            simp only [arcCross, le_rfl, Nat.le_succ, ↓reduceIte, arcCross_self, Bool.false_xor]
            rw [show k₀ - 1 + 1 = k₀ by omega]
          rw [h2]
        have hpair : xor (segCross (V (k₀ - 1)) (V k₀) q') (segCross (V k₀) (V (k₀ + 1)) q') =
            xor (segCross (V (k₀ - 1)) (V k₀) q) (segCross (V k₀) (V (k₀ + 1)) q) := by
          rw [segCross_comm (V (k₀ - 1)) (V k₀) q', segCross_comm (V (k₀ - 1)) (V k₀) q]
          have h1' := hseg1_c q'
            (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))
            (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_left _ _)))
          have h10 := hseg1_c q (by simp [hrs1]) (by simp [hrs1])
          have h2' := hseg2_c q'
            (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _)))
            (lt_of_lt_of_le hy (le_trans (min_le_right _ _) (min_le_right _ _)))
          have h20 := hseg2_c q (by simp [hrs2]) (by simp [hrs2])
          rw [h1', h10, h2', h20]
          by_cases hlt_x : q.1 < (V k₀).1
          · rcases lt_or_gt_of_ne huy with hu | hu <;>
              rcases lt_or_gt_of_ne hwy with hw | hw <;>
              by_cases hq' : (V k₀).2 < q'.2
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_le.mpr hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_lt.mp hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_le.mpr hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_lt.mp hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_le.mpr hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_lt.mp hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_le.mpr hq']
            · simp [hlt_x, hu, hw, hqk₀, hq', not_lt.mpr hu.le, not_lt.mpr hw.le, not_lt.mp hq']
          · simp [hlt_x]
        have hr_rb : r ≤ rb :=
          le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
        have hr_rt : r ≤ rt :=
          le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
        have hr_ra1 : r ≤ ra1 :=
          le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hr_ra2 : r ≤ ra2 :=
          le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        rw [hsp q', hsp q, hpair,
          hbot_c q' (lt_of_lt_of_le hx hr_rb) (lt_of_lt_of_le hy hr_rb),
          htop_c q' (lt_of_lt_of_le hx hr_rt) (lt_of_lt_of_le hy hr_rt),
          harc1_c q' (lt_of_lt_of_le hx hr_ra1) (lt_of_lt_of_le hy hr_ra1),
          harc2_c q' (lt_of_lt_of_le hx hr_ra2) (lt_of_lt_of_le hy hr_ra2)]
  · -- No vertex of `Λ` has `y = q.2`.
    push Not at hex
    obtain ⟨rb, hrb, hbot_c⟩ := hrayBot_const (hex b le_rfl (by omega))
    obtain ⟨rt, hrt, htop_c⟩ := hrayTop_const (hVn ▸ hex n (by omega) le_rfl)
    obtain ⟨ra, hra, harc_c⟩ := harc_const n le_rfl fun k hbk hkn =>
      ⟨hex k hbk (by omega), hex (k + 1) (by omega) (by omega)⟩
    let r : ℝ := min (min rb rt) ra
    refine ⟨r, lt_min (lt_min hrb hrt) hra, fun q' hx hy => ?_⟩
    rw [hbot_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _)))
          (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_left _ _))),
      htop_c q' (lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _)))
          (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_right _ _))),
      harc_c q' (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _))]

/-- Constant parity along any closed segment `[p₁, p₂]` disjoint from the barrier `Λ`. -/
private lemma barrier_parity_eq_of_seg_disjoint {n : ℕ} (V : ℕ → Plane) {b : ℕ} (hb0 : 0 < b)
    (hbn : b < n) (hVn : V n = V 0)
    (hdist_y : ∀ j k : ℕ, b ≤ j → j < k → k ≤ n → (V j).2 ≠ (V k).2)
    {p₁ p₂ : Plane}
    (hdisjB : ∀ k : ℕ, b ≤ k → k < n → Disjoint (closedSeg p₁ p₂) (closedSeg (V k) (V (k + 1))))
    (hdisjTop : ∀ q ∈ closedSeg p₁ p₂, ¬ (q.1 = (V 0).1 ∧ (V 0).2 ≤ q.2))
    (hdisjBot : ∀ q ∈ closedSeg p₁ p₂, ¬ (q.1 = (V b).1 ∧ q.2 ≤ (V b).2)) :
    xor (xor (rayBotCross (V b) p₁) (arcCross V b p₁ n)) (rayTopCross (V 0) p₁) =
    xor (xor (rayBotCross (V b) p₂) (arcCross V b p₂ n)) (rayTopCross (V 0) p₂) := by
  let γ : ℝ → Plane := fun t => p₁ + t • (p₂ - p₁)
  let f : ℝ → Bool := fun t =>
    xor (xor (rayBotCross (V b) (γ t)) (arcCross V b (γ t) n)) (rayTopCross (V 0) (γ t))
  have h0 : γ 0 = p₁ := by simp [γ]
  have h1 : γ 1 = p₂ := by simp [γ]
  have heq : f 0 = f 1 := by
    apply bool_const_on_Icc
    intro t ht
    have hmem : γ t ∈ closedSeg p₁ p₂ := ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hloc⟩ := barrier_parity_locally_const V hb0 hbn hVn hdist_y
      (fun k hbk hkn h => Set.disjoint_left.mp (hdisjB k hbk hkn) hmem h)
      (hdisjTop (γ t) hmem) (hdisjBot (γ t) hmem)
    let L : ℝ := |(p₂ - p₁).1| + |(p₂ - p₁).2| + 1
    have hL : 0 < L := by positivity
    refine ⟨r / L, by positivity, fun s hs => ?_⟩
    have hdx : |(γ s).1 - (γ t).1| < r := by
      have hrew : (γ s).1 - (γ t).1 = (s - t) * (p₂ - p₁).1 := by simp [γ]; ring
      rw [hrew, abs_mul]
      have hle : |s - t| * |(p₂ - p₁).1| ≤ (r / L) * |(p₂ - p₁).1| :=
        mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      have hlt : (r / L) * |(p₂ - p₁).1| < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        dsimp only [L]; nlinarith [abs_nonneg (p₂ - p₁).1, abs_nonneg (p₂ - p₁).2]
      linarith
    have hdy : |(γ s).2 - (γ t).2| < r := by
      have hrew : (γ s).2 - (γ t).2 = (s - t) * (p₂ - p₁).2 := by simp [γ]; ring
      rw [hrew, abs_mul]
      have hle : |s - t| * |(p₂ - p₁).2| ≤ (r / L) * |(p₂ - p₁).2| :=
        mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      have hlt : (r / L) * |(p₂ - p₁).2| < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        dsimp only [L]; nlinarith [abs_nonneg (p₂ - p₁).1, abs_nonneg (p₂ - p₁).2]
      linarith
    exact hloc (γ s) hdx hdy
  dsimp only [f] at heq
  rwa [h0, h1] at heq

/-- Step A of the extremum-orientation obstruction: a point `q₁` just to the left of `V 0` with
`η₁(q₁) > η₁(V 0) - g₁` has barrier parity `true` via an upward vertical segment. -/
private lemma barrier_parity_near_top {n b : ℕ} (V : ℕ → Plane)
    (hb_pos : 0 < b) (hbn : b < n) (hVn : V n = V 0)
    (hdist_y : ∀ j k : ℕ, b ≤ j → j < k → k ≤ n → (V j).2 ≠ (V k).2)
    (c₁ g₁ M : ℝ) (q₁ : Plane)
    (hq1_x_lt : q₁.1 < (V 0).1) (hq1_x_neb : q₁.1 ≠ (V b).1)
    (hq1_eta : (V 0).2 + c₁ * (V 0).1 - g₁ < q₁.2 + c₁ * q₁.1)
    (hVn1_x : (V 0).1 < (V (n - 1)).1)
    (hg₁ : ∀ k : ℕ, 0 < k → k < n → (V k).2 + c₁ * (V k).1 ≤ (V 0).2 + c₁ * (V 0).1 - g₁)
    (hM_gt : ∀ k : ℕ, k ≤ n → |(V k).2| < M) (hM_q1 : q₁.2 < M) :
    xor (xor (rayBotCross (V b) q₁) (arcCross V b q₁ n)) (rayTopCross (V 0) q₁) = true := by
  let q₁H : Plane := (q₁.1, M)
  have hEq1 : xor (xor (rayBotCross (V b) q₁) (arcCross V b q₁ n)) (rayTopCross (V 0) q₁) =
      xor (xor (rayBotCross (V b) q₁H) (arcCross V b q₁H n)) (rayTopCross (V 0) q₁H) := by
    apply barrier_parity_eq_of_seg_disjoint V hb_pos hbn hVn hdist_y
    · intro k hbk hkn
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨u, hu, hxu⟩
      have hx1 : (q₁ + t • (q₁H - q₁)).1 = q₁.1 := by simp [q₁H]
      have hx2 : q₁.2 ≤ (q₁ + t • (q₁H - q₁)).2 := by
        simp only [q₁H, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        have hmul : 0 ≤ t * (M - q₁.2) := mul_nonneg ht.1 (by linarith)
        linarith
      dsimp only at hxu
      by_cases hlast : k + 1 = n
      · have hk_eq : k = n - 1 := by omega
        subst k
        have hxu1 := congrArg Prod.fst hxu
        rw [hx1, hlast, hVn] at hxu1
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at hxu1
        have hmul : u * ((V 0).1 - (V (n - 1)).1) ≥ 1 * ((V 0).1 - (V (n - 1)).1) :=
          mul_le_mul_of_nonpos_right hu.2 (by linarith)
        linarith
      · have h1 := hg₁ k (by omega) hkn
        have h2 := hg₁ (k + 1) (by omega) (by omega)
        have hxu_eta : (V k + u • (V (k + 1) - V k)).2 +
            c₁ * (V k + u • (V (k + 1) - V k)).1 ≤ (V 0).2 + c₁ * (V 0).1 - g₁ := by
          have hlin : (V k + u • (V (k + 1) - V k)).2 +
              c₁ * (V k + u • (V (k + 1) - V k)).1 =
              (1 - u) * ((V k).2 + c₁ * (V k).1) +
                u * ((V (k + 1)).2 + c₁ * (V (k + 1)).1) := by
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          rw [hlin]
          have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2)
          have hm2 := mul_le_mul_of_nonneg_left h2 hu.1
          linarith
        rw [hxu, hx1] at hxu_eta
        linarith
    · rintro x ⟨t, _, rfl⟩ ⟨hx, _⟩
      have : (q₁ + t • (q₁H - q₁)).1 = q₁.1 := by simp [q₁H]
      linarith
    · rintro x ⟨t, _, rfl⟩ ⟨hx, _⟩
      have : (q₁ + t • (q₁H - q₁)).1 = q₁.1 := by simp [q₁H]
      exact hq1_x_neb (this.symm.trans hx)
  have hH_arc : ∀ m : ℕ, m ≤ n → arcCross V b q₁H m = false := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      by_cases hbm : b ≤ m
      · simp only [arcCross, hbm, ↓reduceIte, ih (by omega), Bool.false_xor]
        have h1 : (V m).2 < M := lt_of_le_of_lt (le_abs_self _) (hM_gt m (by omega))
        have h2 : (V (m + 1)).2 < M := lt_of_le_of_lt (le_abs_self _) (hM_gt (m + 1) hm)
        unfold segCross; simp only [q₁H, decide_eq_false_iff_not, not_or]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      · simp [arcCross, hbm]
  have hH_bot : rayBotCross (V b) q₁H = false := by
    have h1 : (V b).2 < M := lt_of_le_of_lt (le_abs_self _) (hM_gt b hbn.le)
    unfold rayBotCross; simp [q₁H, not_le.mpr h1]
  have hH_top : rayTopCross (V 0) q₁H = true := by
    have h1 : (V 0).2 < M := lt_of_le_of_lt (le_abs_self _) (hM_gt 0 (Nat.zero_le n))
    unfold rayTopCross; simp [q₁H, h1, hq1_x_lt]
  rw [hEq1, hH_bot, hH_arc n le_rfl, hH_top]
  rfl

/-- Step B of the extremum-orientation obstruction: a point `q₂` just to the right of `V b` with
`η₂(q₂) < η₂(V b) + g₂` has barrier parity `false` via a downward vertical segment. -/
private lemma barrier_parity_near_bot {n b : ℕ} (V : ℕ → Plane)
    (hb_pos : 0 < b) (hbn : b < n) (hVn : V n = V 0)
    (hdist_y : ∀ j k : ℕ, b ≤ j → j < k → k ≤ n → (V j).2 ≠ (V k).2)
    (c₂ g₂ M : ℝ) (q₂ : Plane)
    (hq2_x_gt : (V b).1 < q₂.1) (hq2_x_ne0 : q₂.1 ≠ (V 0).1)
    (hq2_eta : q₂.2 + c₂ * q₂.1 < (V b).2 + c₂ * (V b).1 + g₂)
    (hVb1_x : (V (b + 1)).1 < (V b).1)
    (hg₂ : ∀ k : ℕ, k < n → k ≠ b → (V b).2 + c₂ * (V b).1 + g₂ ≤ (V k).2 + c₂ * (V k).1)
    (hM_gt : ∀ k : ℕ, k ≤ n → |(V k).2| < M) (hM_q2 : -M < q₂.2) :
    xor (xor (rayBotCross (V b) q₂) (arcCross V b q₂ n)) (rayTopCross (V 0) q₂) = false := by
  let q₂L : Plane := (q₂.1, -M)
  have hEq2 : xor (xor (rayBotCross (V b) q₂) (arcCross V b q₂ n)) (rayTopCross (V 0) q₂) =
      xor (xor (rayBotCross (V b) q₂L) (arcCross V b q₂L n)) (rayTopCross (V 0) q₂L) := by
    apply barrier_parity_eq_of_seg_disjoint V hb_pos hbn hVn hdist_y
    · intro k hbk hkn
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨u, hu, hxu⟩
      have hx1 : (q₂ + t • (q₂L - q₂)).1 = q₂.1 := by simp [q₂L]
      have hx2 : (q₂ + t • (q₂L - q₂)).2 ≤ q₂.2 := by
        simp only [q₂L, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        have hmul : t * (-M - q₂.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
        linarith
      dsimp only at hxu
      by_cases hkb : k = b
      · subst k
        have hxu1 := congrArg Prod.fst hxu
        rw [hx1] at hxu1
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at hxu1
        have hmul : u * ((V (b + 1)).1 - (V b).1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith)
        linarith
      · have h1 := hg₂ k hkn hkb
        have h2 : (V b).2 + c₂ * (V b).1 + g₂ ≤ (V (k + 1)).2 + c₂ * (V (k + 1)).1 := by
          by_cases hlast : k + 1 = n
          · rw [hlast, hVn]; exact hg₂ 0 (by omega) (by omega)
          · exact hg₂ (k + 1) (by omega) (by omega)
        have hxu_eta : (V b).2 + c₂ * (V b).1 + g₂ ≤
            (V k + u • (V (k + 1) - V k)).2 + c₂ * (V k + u • (V (k + 1) - V k)).1 := by
          have hlin : (V k + u • (V (k + 1) - V k)).2 +
              c₂ * (V k + u • (V (k + 1) - V k)).1 =
              (1 - u) * ((V k).2 + c₂ * (V k).1) +
                u * ((V (k + 1)).2 + c₂ * (V (k + 1)).1) := by
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          rw [hlin]
          have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2)
          have hm2 := mul_le_mul_of_nonneg_left h2 hu.1
          linarith
        rw [hxu, hx1] at hxu_eta
        linarith
    · rintro x ⟨t, _, rfl⟩ ⟨hx, _⟩
      have : (q₂ + t • (q₂L - q₂)).1 = q₂.1 := by simp [q₂L]
      exact hq2_x_ne0 (this.symm.trans hx)
    · rintro x ⟨t, _, rfl⟩ ⟨hx, _⟩
      have : (q₂ + t • (q₂L - q₂)).1 = q₂.1 := by simp [q₂L]
      linarith
  have hL_arc : ∀ m : ℕ, m ≤ n → arcCross V b q₂L m = false := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      by_cases hbm : b ≤ m
      · simp only [arcCross, hbm, ↓reduceIte, ih (by omega), Bool.false_xor]
        have h1 : -M < (V m).2 := by linarith [neg_abs_le (V m).2, hM_gt m (by omega)]
        have h2 : -M < (V (m + 1)).2 := by linarith [neg_abs_le (V (m + 1)).2, hM_gt (m + 1) hm]
        unfold segCross; simp only [q₂L, decide_eq_false_iff_not, not_or]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      · simp [arcCross, hbm]
  have hL_bot : rayBotCross (V b) q₂L = false := by
    unfold rayBotCross; simp [q₂L, not_lt.mpr hq2_x_gt.le]
  have hL_top : rayTopCross (V 0) q₂L = false := by
    have h1 : -M < (V 0).2 := by linarith [neg_abs_le (V 0).2, hM_gt 0 (Nat.zero_le n)]
    unfold rayTopCross; simp [q₂L, not_lt.mpr h1.le]
  rw [hEq2, hL_bot, hL_arc n le_rfl, hL_top]
  rfl

/-- Case `k_top = 0` of the Universal Extremum-Orientation Obstruction. -/
private lemma not_isSimpleWalk_of_top_bot_left_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) (π' : Equiv.Perm (Fin n)) (b : Fin n)
    (c₁ c₂ : ℝ)
    (htop0 : ∀ j : Fin n, j ≠ 0 →
      (s.waypoint π' j.val).2 + c₁ * (s.waypoint π' j.val).1 <
        (s.waypoint π' 0).2 + c₁ * (s.waypoint π' 0).1)
    (hbot0 : ∀ j : Fin n, j ≠ b →
      (s.waypoint π' b.val).2 + c₂ * (s.waypoint π' b.val).1 <
        (s.waypoint π' j.val).2 + c₂ * (s.waypoint π' j.val).1)
    (h0_in : (s.steps (π' ⟨n - 1, by omega⟩)).1 < 0)
    (h0_out : (s.steps (π' ⟨0, by omega⟩)).1 < 0)
    (hb_in : (s.steps (π' ((finRotate n)⁻¹ b))).1 < 0)
    (hb_out : (s.steps (π' b)).1 < 0) :
    ¬ s.IsSimpleWalk π' := by
  intro hsimp
  let V : ℕ → Plane := fun k => s.waypoint π' k
  have hV0 : V 0 = 0 := s.waypoint_zero π'
  have hVn : V n = V 0 := by simp [V]
  have hVsucc : ∀ k : Fin n, V (k.val + 1) = V k.val + s.steps (π' k) :=
    fun k => s.waypoint_succ π' k
  -- First show `b ≠ 0` by comparing incoming and outgoing slopes at `V 0`.
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    subst hb0
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h => by
      have := congrArg Fin.val h; simp at this
    have hn1_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hV1 : V 1 = s.steps (π' ⟨0, by omega⟩) := by
      have h := hVsucc ⟨0, by omega⟩
      change V 1 = V 0 + s.steps (π' ⟨0, by omega⟩) at h
      rw [hV0, zero_add] at h
      exact h
    have hVn1 : V (n - 1) = -s.steps (π' ⟨n - 1, by omega⟩) := by
      have := hVsucc ⟨n - 1, by omega⟩
      rw [show n - 1 + 1 = n by omega, hVn, hV0] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    have ht1 := htop0 ⟨1, by omega⟩ h1_ne
    have htn1 := htop0 ⟨n - 1, by omega⟩ hn1_ne
    have hb1 := hbot0 ⟨1, by omega⟩ h1_ne
    have hbn1 := hbot0 ⟨n - 1, by omega⟩ hn1_ne
    change (V 1).2 + c₁ * (V 1).1 < (V 0).2 + c₁ * (V 0).1 at ht1
    change (V (n - 1)).2 + c₁ * (V (n - 1)).1 < (V 0).2 + c₁ * (V 0).1 at htn1
    change (V 0).2 + c₂ * (V 0).1 < (V 1).2 + c₂ * (V 1).1 at hb1
    change (V 0).2 + c₂ * (V 0).1 < (V (n - 1)).2 + c₂ * (V (n - 1)).1 at hbn1
    rw [hV0, hV1] at ht1 hb1
    rw [hV0, hVn1] at htn1 hbn1
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.fst_neg,
      Prod.snd_neg] at ht1 htn1 hb1 hbn1
    let a := s.steps (π' ⟨0, by omega⟩)
    let d := s.steps (π' ⟨n - 1, by omega⟩)
    have ha : a.1 < 0 := h0_out
    have hd : d.1 < 0 := h0_in
    have htop_comb : a.2 * (-d.1) < d.2 * (-a.1) := by nlinarith
    have hbot_comb : d.2 * (-a.1) < a.2 * (-d.1) := by nlinarith
    linarith
  have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb_ne0 (Fin.ext h)
  have hbn : b.val < n := b.isLt
  have hdist_y : ∀ j k : ℕ, b.val ≤ j → j < k → k ≤ n → (V j).2 ≠ (V k).2 := by
    intro j k hbj hjk hkn
    by_cases hkn' : k < n
    · exact (waypoint_distinct_xy_of_generalPosition hgp π'
        (show (⟨j, by omega⟩ : Fin n) ≠ ⟨k, hkn'⟩ from fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega)).2
    · have hk_eq : k = n := by omega
      subst k
      rw [hVn]
      exact (waypoint_distinct_xy_of_generalPosition hgp π'
        (show (⟨j, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ from fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega)).2
  have hbot0_zero : (V b.val).2 + c₂ * (V b.val).1 < (V 0).2 + c₂ * (V 0).1 := by
    have h := hbot0 0 hb_ne0.symm
    simp only [Fin.val_zero] at h
    exact h
  -- Disjointness of `R_top` and `R_bot` from walk edges away from `V 0` and `V b`.
  have heta1_edge : ∀ k : Fin n, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      (k.val ≠ 0 ∨ t ≠ 0) → (k.val + 1 ≠ n ∨ t ≠ 1) →
      let q := V k.val + t • (V (k.val + 1) - V k.val)
      q.2 + c₁ * q.1 < (V 0).2 + c₁ * (V 0).1 := by
    intro k t ht hk0 hkn
    have hle_left : (V k.val).2 + c₁ * (V k.val).1 ≤ (V 0).2 + c₁ * (V 0).1 := by
      by_cases hk : k = 0
      · rw [hk]; rfl
      · exact (htop0 k hk).le
    have hle_right : (V (k.val + 1)).2 + c₁ * (V (k.val + 1)).1 ≤ (V 0).2 + c₁ * (V 0).1 := by
      by_cases hlast : k.val + 1 = n
      · rw [hlast, hVn]
      · exact (htop0 ⟨k.val + 1, by omega⟩ fun h => by
          have := congrArg Fin.val h; simp at this).le
    have hlin : (V k.val + t • (V (k.val + 1) - V k.val)).2 +
        c₁ * (V k.val + t • (V (k.val + 1) - V k.val)).1 =
        (1 - t) * ((V k.val).2 + c₁ * (V k.val).1) +
          t * ((V (k.val + 1)).2 + c₁ * (V (k.val + 1)).1) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    by_cases ht0 : t = 0
    · subst ht0
      have hk_ne : k ≠ 0 :=
        fun h => hk0.elim (fun h1 => h1 (congrArg Fin.val h)) (fun h2 => h2 rfl)
      have hlt := htop0 k hk_ne
      linarith
    · by_cases ht1 : t = 1
      · subst ht1
        have hlast_ne : k.val + 1 ≠ n := hkn.resolve_right (fun h => h rfl)
        have hlt := htop0 ⟨k.val + 1, by omega⟩ fun h => by
          have := congrArg Fin.val h; simp at this
        linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
        by_cases hk : k = 0
        · have hlast_ne : k.val + 1 ≠ n := by rw [hk]; simp; omega
          have hlt := htop0 ⟨k.val + 1, by omega⟩ fun h => by
            have := congrArg Fin.val h; simp at this
          nlinarith
        · have hlt := htop0 k hk
          nlinarith
  have heta2_edge : ∀ k : Fin n, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      (k.val ≠ b.val ∨ t ≠ 0) → (k.val + 1 ≠ b.val ∨ t ≠ 1) →
      let q := V k.val + t • (V (k.val + 1) - V k.val)
      (V b.val).2 + c₂ * (V b.val).1 < q.2 + c₂ * q.1 := by
    intro k t ht hkb0 hkb1
    have hge_left : (V b.val).2 + c₂ * (V b.val).1 ≤ (V k.val).2 + c₂ * (V k.val).1 := by
      by_cases hk : k = b
      · rw [hk]
      · exact (hbot0 k hk).le
    have hge_right : (V b.val).2 + c₂ * (V b.val).1 ≤
        (V (k.val + 1)).2 + c₂ * (V (k.val + 1)).1 := by
      by_cases hlast : k.val + 1 = n
      · rw [hlast, hVn]; exact hbot0_zero.le
      · by_cases hk1 : k.val + 1 = b.val
        · rw [hk1]
        · exact (hbot0 ⟨k.val + 1, by omega⟩ fun h => hk1 (congrArg Fin.val h)).le
    have hlin : (V k.val + t • (V (k.val + 1) - V k.val)).2 +
        c₂ * (V k.val + t • (V (k.val + 1) - V k.val)).1 =
        (1 - t) * ((V k.val).2 + c₂ * (V k.val).1) +
          t * ((V (k.val + 1)).2 + c₂ * (V (k.val + 1)).1) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    by_cases ht0 : t = 0
    · subst ht0
      have hk_ne : k ≠ b :=
        fun h => hkb0.elim (fun h1 => h1 (congrArg Fin.val h)) (fun h2 => h2 rfl)
      have hlt := hbot0 k hk_ne
      linarith
    · by_cases ht1 : t = 1
      · subst ht1
        have hk1_ne : k.val + 1 ≠ b.val := hkb1.resolve_right (fun h => h rfl)
        by_cases hlast : k.val + 1 = n
        · rw [hlast, hVn]; linarith
        · have hlt := hbot0 ⟨k.val + 1, by omega⟩ fun h => hk1_ne (congrArg Fin.val h)
          linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
        by_cases hk : k = b
        · by_cases hlast : k.val + 1 = n
          · rw [hlast, hVn]; nlinarith
          · have hlt := hbot0 ⟨k.val + 1, by omega⟩ fun h => by
              have := congrArg Fin.val h; dsimp only at this; rw [hk] at this; omega
            nlinarith
        · have hlt := hbot0 k hk
          nlinarith
  -- Pick positive spectral gaps `g₁` (for edges `b .. n-2` below `η₁(V 0)`) and
  -- `g₂` (for edges `b+1 .. n-1` above `η₂(V b)`).
  have hex_g1 : ∃ g₁ > 0, ∀ j : Fin n, j ≠ 0 →
      (V j.val).2 + c₁ * (V j.val).1 ≤ (V 0).2 + c₁ * (V 0).1 - g₁ := by
    let S1 : Finset (Fin n) := Finset.univ.erase 0
    have hne : S1.Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hb_ne0, Finset.mem_univ _⟩⟩
    let f : Fin n → ℝ := fun j =>
      ((V 0).2 + c₁ * (V 0).1) - ((V j.val).2 + c₁ * (V j.val).1)
    refine ⟨S1.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun j hj => by
      have := htop0 j (Finset.mem_erase.mp hj).1; dsimp only [f]; linarith,
      fun j hj => by
        have := Finset.inf'_le f (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        dsimp only [f] at this; linarith⟩
  obtain ⟨g₁, hg₁_pos, hg₁⟩ := hex_g1
  have hex_g2 : ∃ g₂ > 0, ∀ j : Fin n, j ≠ b →
      (V b.val).2 + c₂ * (V b.val).1 + g₂ ≤ (V j.val).2 + c₂ * (V j.val).1 := by
    let S2 : Finset (Fin n) := Finset.univ.erase b
    have hne : S2.Nonempty := ⟨0, Finset.mem_erase.mpr ⟨hb_ne0.symm, Finset.mem_univ _⟩⟩
    let f : Fin n → ℝ := fun j =>
      ((V j.val).2 + c₂ * (V j.val).1) - ((V b.val).2 + c₂ * (V b.val).1)
    refine ⟨S2.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun j hj => by
      have := hbot0 j (Finset.mem_erase.mp hj).1; dsimp only [f]; linarith,
      fun j hj => by
        have := Finset.inf'_le f (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        dsimp only [f] at this; linarith⟩
  obtain ⟨g₂, hg₂_pos, hg₂⟩ := hex_g2
  -- Choose tiny `ε₁, ε₂ ∈ (0, 1/3)` for `q₁` just after `V 0` on edge `0` and `q₂` just before
  -- `V b` on edge `b - 1`.
  have hV0b_x : (V 0).1 ≠ (V b.val).1 :=
    (waypoint_distinct_xy_of_generalPosition hgp π' hb_ne0.symm).1
  let d0 : Plane := V 1 - V 0
  have hd0_eq : d0 = s.steps (π' ⟨0, by omega⟩) := by
    dsimp only [d0]; rw [hVsucc ⟨0, by omega⟩, add_sub_cancel_left]
  have hd0_x : d0.1 < 0 := hd0_eq ▸ h0_out
  let db : Plane := V b.val - V (b.val - 1)
  have hdb_eq : db = s.steps (π' ⟨b.val - 1, by omega⟩) := by
    dsimp only [db]
    have h1 := hVsucc ⟨b.val - 1, by omega⟩
    rw [show b.val - 1 + 1 = b.val by omega] at h1
    rw [h1, add_sub_cancel_left]
  have hrot_inv_b : (finRotate n)⁻¹ b = ⟨b.val - 1, by omega⟩ := by
    apply (finRotate n).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rcases n with _ | m
    · omega
    · apply Fin.ext
      rw [coe_finRotate]
      split_ifs with hlast
      · have := congrArg Fin.val hlast; simp [Fin.val_last] at this; omega
      · dsimp only; omega
  have hdb_x : db.1 < 0 := by rw [hdb_eq, ← hrot_inv_b]; exact hb_in
  let ε₁ : ℝ := min (1 / 3) (min (g₁ / (2 * (|d0.2 + c₁ * d0.1| + 1)))
    (|(V 0).1 - (V b.val).1| / (2 * (|d0.1| + 1))))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hV0b_x)) (by positivity)))
  have hε₁_lt : ε₁ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ε₂ : ℝ := min (1 / 3) (min (g₂ / (2 * (|db.2 + c₂ * db.1| + 1)))
    (|(V b.val).1 - (V 0).1| / (2 * (|db.1| + 1))))
  have hε₂_pos : 0 < ε₂ := lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hV0b_x.symm)) (by positivity)))
  have hε₂_lt : ε₂ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q₁ : Plane := V 0 + ε₁ • d0
  let q₂ : Plane := V b.val - ε₂ • db
  -- Global vertical bound `M` strictly above `|(V k).2|` for all `k ≤ n`, `|q₁.2|`, `|q₂.2|`.
  let M : ℝ := (∑ k ∈ Finset.range (n + 1), |(V k).2|) + |q₁.2| + |q₂.2| + 1
  have hM_gt : ∀ k : ℕ, k ≤ n → |(V k).2| < M := fun k hk => by
    have hle : |(V k).2| ≤ ∑ j ∈ Finset.range (n + 1), |(V j).2| :=
      Finset.single_le_sum (f := fun j : ℕ => |(V j).2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    dsimp only [M]; linarith [abs_nonneg q₁.2, abs_nonneg q₂.2]
  have hM_q1 : q₁.2 < M := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (n + 1), |(V j).2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]; linarith [le_abs_self q₁.2, abs_nonneg q₂.2]
  have hM_q2 : -M < q₂.2 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (n + 1), |(V j).2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]; linarith [neg_abs_le q₂.2, abs_nonneg q₁.2]
  let chi : Plane → Bool := fun p =>
    xor (xor (rayBotCross (V b.val) p) (arcCross V b.val p n)) (rayTopCross (V 0) p)
  -- Step A: `chi q₁ = true` via `barrier_parity_near_top`.
  have hchi1 : chi q₁ = true := by
    have hq1_x_lt : q₁.1 < (V 0).1 := by
      dsimp only [q₁]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    have hq1_x_neb : q₁.1 ≠ (V b.val).1 := by
      have h1 : |q₁.1 - (V 0).1| < |(V 0).1 - (V b.val).1| := by
        have hrew : q₁.1 - (V 0).1 = ε₁ * d0.1 := by simp [q₁]
        rw [hrew, abs_mul, abs_of_pos hε₁_pos]
        have hle : ε₁ ≤ |(V 0).1 - (V b.val).1| / (2 * (|d0.1| + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul : ε₁ * |d0.1| ≤ (|(V 0).1 - (V b.val).1| / (2 * (|d0.1| + 1))) * |d0.1| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hlt : (|(V 0).1 - (V b.val).1| / (2 * (|d0.1| + 1))) * |d0.1| <
            |(V 0).1 - (V b.val).1| := by
          have hpos : 0 < |(V 0).1 - (V b.val).1| := abs_pos.mpr (sub_ne_zero.mpr hV0b_x)
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg d0.1]
        linarith
      intro heq
      rw [heq, abs_sub_comm] at h1
      exact lt_irrefl _ h1
    have hq1_eta : (V 0).2 + c₁ * (V 0).1 - g₁ < q₁.2 + c₁ * q₁.1 := by
      have hrew : (q₁.2 + c₁ * q₁.1) - ((V 0).2 + c₁ * (V 0).1) = ε₁ * (d0.2 + c₁ * d0.1) := by
        simp [q₁]; ring
      have habs : |ε₁ * (d0.2 + c₁ * d0.1)| < g₁ := by
        rw [abs_mul, abs_of_pos hε₁_pos]
        have hle : ε₁ ≤ g₁ / (2 * (|d0.2 + c₁ * d0.1| + 1)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hmul : ε₁ * |d0.2 + c₁ * d0.1| ≤
            (g₁ / (2 * (|d0.2 + c₁ * d0.1| + 1))) * |d0.2 + c₁ * d0.1| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hlt : (g₁ / (2 * (|d0.2 + c₁ * d0.1| + 1))) * |d0.2 + c₁ * d0.1| < g₁ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (d0.2 + c₁ * d0.1)]
        linarith
      linarith [(abs_lt.mp habs).1]
    have hVn1_x : (V 0).1 < (V (n - 1)).1 := by
      have h1 := hVsucc ⟨n - 1, by omega⟩
      rw [show n - 1 + 1 = n by omega, hVn] at h1
      have hx := congrArg Prod.fst h1
      simp only [Prod.fst_add] at hx
      linarith
    exact barrier_parity_near_top V hb_pos hbn hVn hdist_y c₁ g₁ M q₁
      hq1_x_lt hq1_x_neb hq1_eta hVn1_x
      (fun k hk0 hkn => hg₁ ⟨k, hkn⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega))
      hM_gt hM_q1
  -- Step B: `chi q₂ = false` via `barrier_parity_near_bot`.
  have hchi2 : chi q₂ = false := by
    have hq2_x_gt : (V b.val).1 < q₂.1 := by
      dsimp only [q₂]; simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; nlinarith
    have hq2_x_ne0 : q₂.1 ≠ (V 0).1 := by
      have h1 : |q₂.1 - (V b.val).1| < |(V b.val).1 - (V 0).1| := by
        have hrew : q₂.1 - (V b.val).1 = -(ε₂ * db.1) := by simp [q₂]
        rw [hrew, abs_neg, abs_mul, abs_of_pos hε₂_pos]
        have hle : ε₂ ≤ |(V b.val).1 - (V 0).1| / (2 * (|db.1| + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul : ε₂ * |db.1| ≤ (|(V b.val).1 - (V 0).1| / (2 * (|db.1| + 1))) * |db.1| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hlt : (|(V b.val).1 - (V 0).1| / (2 * (|db.1| + 1))) * |db.1| <
            |(V b.val).1 - (V 0).1| := by
          have hpos : 0 < |(V b.val).1 - (V 0).1| := abs_pos.mpr (sub_ne_zero.mpr hV0b_x.symm)
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg db.1]
        linarith
      intro heq
      rw [heq, abs_sub_comm] at h1
      exact lt_irrefl _ h1
    have hq2_eta : q₂.2 + c₂ * q₂.1 < (V b.val).2 + c₂ * (V b.val).1 + g₂ := by
      have hrew : (q₂.2 + c₂ * q₂.1) - ((V b.val).2 + c₂ * (V b.val).1) =
          -(ε₂ * (db.2 + c₂ * db.1)) := by simp [q₂]; ring
      have habs : |ε₂ * (db.2 + c₂ * db.1)| < g₂ := by
        rw [abs_mul, abs_of_pos hε₂_pos]
        have hle : ε₂ ≤ g₂ / (2 * (|db.2 + c₂ * db.1| + 1)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hmul : ε₂ * |db.2 + c₂ * db.1| ≤
            (g₂ / (2 * (|db.2 + c₂ * db.1| + 1))) * |db.2 + c₂ * db.1| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hlt : (g₂ / (2 * (|db.2 + c₂ * db.1| + 1))) * |db.2 + c₂ * db.1| < g₂ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (db.2 + c₂ * db.1)]
        linarith
      linarith [(abs_lt.mp habs).1]
    have hVb1_x : (V (b.val + 1)).1 < (V b.val).1 := by
      have h1 := hVsucc b
      have hx := congrArg Prod.fst h1
      simp only [Prod.fst_add] at hx
      linarith
    exact barrier_parity_near_bot V hb_pos hbn hVn hdist_y c₂ g₂ M q₂
      hq2_x_gt hq2_x_ne0 hq2_eta hVb1_x
      (fun k hkn hkb => hg₂ ⟨k, hkn⟩ (fun h => hkb (congrArg Fin.val h)))
      hM_gt hM_q2
  -- Step C: `chi q₁ = chi q₂` along Arc `A` (edges `0 .. b - 1`), which is disjoint from `Λ`.
  have hdisj_subseg : ∀ (j : Fin n) (u₁ u₂ : ℝ),
      0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 → j.val < b.val →
      (j.val ≠ 0 ∨ 0 < u₁) → (j.val + 1 ≠ b.val ∨ u₂ < 1) →
      chi (V j.val + u₁ • (V (j.val + 1) - V j.val)) =
        chi (V j.val + u₂ • (V (j.val + 1) - V j.val)) := by
    intro j u₁ u₂ hu1 hu12 hu2 hjb hj0 hjb1
    let p₁ := V j.val + u₁ • (V (j.val + 1) - V j.val)
    let p₂ := V j.val + u₂ • (V (j.val + 1) - V j.val)
    have hsub_seg : ∀ q ∈ closedSeg p₁ p₂,
        ∃ t ∈ Set.Icc (0 : ℝ) 1, q = V j.val + t • (V (j.val + 1) - V j.val) ∧
          (j.val ≠ 0 ∨ 0 < t) ∧ (j.val + 1 ≠ b.val ∨ t < 1) := by
      rintro q ⟨w, hw, rfl⟩
      refine ⟨u₁ + w * (u₂ - u₁), ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩, ?_, ?_, ?_⟩
      · dsimp only [p₁, p₂]; ext <;> simp <;> ring
      · rcases hj0 with h | h
        · exact Or.inl h
        · exact Or.inr (by nlinarith [hw.1])
      · rcases hjb1 with h | h
        · exact Or.inl h
        · exact Or.inr (by nlinarith [hw.2])
    apply barrier_parity_eq_of_seg_disjoint V hb_pos hbn hVn hdist_y
    · intro k hbk hkn
      rw [Set.disjoint_left]
      intro q hq1 hq2
      obtain ⟨t, ht, hqt, ht0, ht1⟩ := hsub_seg q hq1
      have hqj : q ∈ s.closedStepSeg π' j := ⟨t, ht, hqt.symm⟩
      have hqk : q ∈ s.closedStepSeg π' ⟨k, hkn⟩ := hq2
      have hjk : j < ⟨k, hkn⟩ := show j.val < k by omega
      have hinter :=
        (s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π').mp hsimp j ⟨k, hkn⟩ hjk
      have hmem : q ∈ s.closedStepSeg π' j ∩ s.closedStepSeg π' ⟨k, hkn⟩ := ⟨hqj, hqk⟩
      rw [hinter] at hmem
      split_ifs at hmem with hadj hwrap
      · -- `k = j + 1 = b`, so `q = V b`, forcing `t = 1`.
        rw [Set.mem_singleton_iff] at hmem
        have hj_eq : j.val + 1 = b.val := by dsimp only at hadj; omega
        have ht_lt : t < 1 := ht1.resolve_left (fun h => h hj_eq)
        have hne : s.steps (π' j) ≠ 0 := s.nonzero (π' j)
        have hsub : (1 - t) • (V (j.val + 1) - V j.val) = 0 := by
          rw [sub_smul, one_smul]
          have : q = V (j.val + 1) := by rw [hmem, ← hadj]
          have : V j.val + t • (V (j.val + 1) - V j.val) = V (j.val + 1) := hqt.symm.trans this
          ext
          · have := congrArg Prod.fst this; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
              smul_eq_mul, Prod.fst_zero] at this ⊢; linarith
          · have := congrArg Prod.snd this; simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
              smul_eq_mul, Prod.snd_zero] at this ⊢; linarith
        rcases smul_eq_zero.mp hsub with h1t | hstep0
        · linarith
        · exact hne (by rw [← s.waypoint_succ_sub π' j]; exact hstep0)
      · -- `j = 0 ∧ k + 1 = n`, so `q = 0 = V 0`, forcing `t = 0`.
        rw [Set.mem_singleton_iff] at hmem
        have hj_eq : j.val = 0 := hwrap.1
        have ht_gt : 0 < t := ht0.resolve_left (fun h => h hj_eq)
        have hne : s.steps (π' j) ≠ 0 := s.nonzero (π' j)
        have hsub : t • (V (j.val + 1) - V j.val) = 0 := by
          have h0 : V j.val + t • (V (j.val + 1) - V j.val) = 0 := hqt.symm.trans hmem
          rw [hj_eq, hV0, zero_add] at h0
          rw [hj_eq, hV0]
          exact h0
        rcases smul_eq_zero.mp hsub with ht0' | hstep0
        · linarith only [ht_gt, ht0']
        · exact hne (by rw [← s.waypoint_succ_sub π' j]; exact hstep0)
      · exact hmem
    · intro q hq ⟨hx, hy⟩
      obtain ⟨t, ht, rfl, ht0, _⟩ := hsub_seg q hq
      have hlt := heta1_edge j t ht (ht0.imp id fun h => h.ne') (Or.inl (by omega))
      dsimp only at hlt
      rw [hx] at hlt
      linarith only [hy, hlt]
    · intro q hq ⟨hx, hy⟩
      obtain ⟨t, ht, rfl, _, ht1⟩ := hsub_seg q hq
      have hlt := heta2_edge j t ht (Or.inl (by omega)) (ht1.imp id fun h => h.ne)
      dsimp only at hlt
      rw [hx] at hlt
      linarith only [hy, hlt]
  have hchi12 : chi q₁ = chi q₂ := by
    by_cases hb1 : b.val = 1
    · have hq2_eq : q₂ = V 0 + (1 - ε₂) • d0 := by
        dsimp only [q₂, db, d0]
        rw [hb1]
        simp only [Nat.sub_self]
        ext <;> simp <;> ring
      rw [hq2_eq]
      exact hdisj_subseg ⟨0, by omega⟩ ε₁ (1 - ε₂) hε₁_pos.le
        (by linarith only [hε₁_lt, hε₂_lt]) (by linarith only [hε₂_pos])
        (by omega) (Or.inr hε₁_pos) (Or.inr (by linarith only [hε₂_pos]))
    · have h1 : chi q₁ = chi (V 1) := by
        have h := hdisj_subseg ⟨0, by omega⟩ ε₁ 1 hε₁_pos.le
          (by linarith only [hε₁_lt]) le_rfl (by dsimp only; omega)
          (Or.inr hε₁_pos) (Or.inl (by dsimp only; omega))
        simpa [q₁, d0] using h
      have hmid : ∀ k : ℕ, 1 ≤ k → k ≤ b.val - 1 → chi (V 1) = chi (V k) := by
        intro k hk1 hkb
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · have hprev := ih (by omega) (by omega)
            have hstep := hdisj_subseg ⟨k, by omega⟩ 0 1 le_rfl zero_le_one le_rfl
              (by dsimp only; omega) (Or.inl (by dsimp only; omega))
              (Or.inl (by dsimp only; omega))
            simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hstep
            exact hprev.trans hstep
      have h2 : chi (V (b.val - 1)) = chi q₂ := by
        have h := hdisj_subseg ⟨b.val - 1, by omega⟩ 0 (1 - ε₂) le_rfl
          (by linarith only [hε₂_lt]) (by linarith only [hε₂_pos])
          (by dsimp only; omega) (Or.inl (by dsimp only; omega))
          (Or.inr (by linarith only [hε₂_pos]))
        have hrew1 : V (b.val - 1) + (0 : ℝ) • (V (b.val - 1 + 1) - V (b.val - 1)) =
            V (b.val - 1) := by simp
        have hrew2 : V (b.val - 1) + (1 - ε₂) • (V (b.val - 1 + 1) - V (b.val - 1)) = q₂ := by
          rw [show b.val - 1 + 1 = b.val by omega]
          dsimp only [q₂, db]
          ext <;> simp <;> ring
        rw [hrew1, hrew2] at h
        exact h
      exact (h1.trans (hmid (b.val - 1) (by omega) le_rfl)).trans h2
  rw [hchi1, hchi2] at hchi12
  exact Bool.noConfusion hchi12

/-- **Universal Extremum-Orientation Obstruction**: in a general-position simple walk, it is
impossible to have a strict upper-hull extreme vertex `k_top` and a strict lower-hull extreme
vertex `k_bot` both with incoming and outgoing steps pointing strictly left (`dx < 0`). -/
theorem not_isSimpleWalk_of_top_bot_left {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) (k_top k_bot : Fin n)
    (c₁ c₂ : ℝ)
    (htop : ∀ j : Fin n, j ≠ k_top →
      (s.waypoint π j.val).2 + c₁ * (s.waypoint π j.val).1 <
        (s.waypoint π k_top.val).2 + c₁ * (s.waypoint π k_top.val).1)
    (hbot : ∀ j : Fin n, j ≠ k_bot →
      (s.waypoint π k_bot.val).2 + c₂ * (s.waypoint π k_bot.val).1 <
        (s.waypoint π j.val).2 + c₂ * (s.waypoint π j.val).1)
    (htop_in : (s.steps (π ((finRotate n)⁻¹ k_top))).1 < 0)
    (htop_out : (s.steps (π k_top)).1 < 0)
    (hbot_in : (s.steps (π ((finRotate n)⁻¹ k_bot))).1 < 0)
    (hbot_out : (s.steps (π k_bot)).1 < 0) :
    ¬ s.IsSimpleWalk π := by
  -- Apply cyclic shift by `k_top` to reduce to `k_top = 0`.
  intro hsimp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let g : Equiv.Perm (Fin (m + 1)) := dihedralHom m (.r k_top)
  let π' : Equiv.Perm (Fin (m + 1)) := π * g
  have hsimp' : s.IsSimpleWalk π' :=
    (s.isSimpleWalk_comp_dihedral π
      (by rw [← range_dihedralHom m]; exact ⟨.r k_top, rfl⟩)).mpr hsimp
  have hg_apply : ∀ i : Fin (m + 1), g i = i + k_top := fun _ => rfl
  have hwp_shift : ∀ i : Fin (m + 1),
      s.waypoint π' i.val = s.waypoint π (i + k_top).val - s.waypoint π k_top.val := by
    intro i
    -- Prove by induction on `i.val`.
    have hind : ∀ (t : ℕ) (ht : t ≤ m + 1),
        s.waypoint π' t = s.waypoint π ((⟨t % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) +
          k_top).val - s.waypoint π k_top.val := by
      intro t
      induction t with
      | zero =>
        intro _
        have h0 : (⟨0 % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [h0, zero_add, s.waypoint_zero, sub_self]
      | succ t ih =>
        intro ht
        have ht_lt : t < m + 1 := by omega
        have hstep := s.waypoint_succ π' ⟨t, ht_lt⟩
        rw [hstep, ih (by omega)]
        let u : Fin (m + 1) := ⟨t, ht_lt⟩ + k_top
        have hmod_t : (⟨t % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨t, ht_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt ht_lt)
        rw [hmod_t]
        change s.waypoint π u.val - s.waypoint π k_top.val + s.steps (π u) =
          s.waypoint π ((⟨(t + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) +
            k_top).val - s.waypoint π k_top.val
        have hadd : s.waypoint π u.val + s.steps (π u) = s.waypoint π (u.val + 1) :=
          (s.waypoint_succ π u).symm
        have hrew : s.waypoint π u.val - s.waypoint π k_top.val + s.steps (π u) =
            s.waypoint π (u.val + 1) - s.waypoint π k_top.val := by
          rw [← hadd]; abel
        rw [hrew]
        congr 1
        have hfin_eq : (⟨(t + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) + k_top =
            u + 1 := by
          apply Fin.ext
          dsimp only [u]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          simp only [Fin.val_add, h1v]
          rw [Nat.mod_add_mod, Nat.mod_add_mod]
          congr 1; ring
        rw [hfin_eq]
        by_cases hlast : u.val + 1 = m + 1
        · have hu1 : (u + 1).val = 0 := by
            rw [Fin.val_add_one]
            have : u = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            simp [this]
          rw [hlast, hu1, s.waypoint_self, s.waypoint_zero]
        · have hu1 : (u + 1).val = u.val + 1 := by
            rw [Fin.val_add_one]
            have : u ≠ Fin.last m := fun h => hlast
              (by have := congrArg Fin.val h; simp at this; omega)
            simp [this]
          rw [hu1]
    have h := hind i.val i.isLt.le
    have hmod : (⟨i.val % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rwa [hmod] at h
  let b : Fin (m + 1) := k_bot - k_top
  have hrot_add : ∀ x : Fin (m + 1), finRotate (m + 1) x = x + 1 := fun x => by
    rw [finRotate_apply]
  have hrot_inv_eq : ∀ x : Fin (m + 1), (finRotate (m + 1))⁻¹ x = x - 1 := fun x => by
    apply (finRotate (m + 1)).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hrot_add, sub_add_cancel]
  apply not_isSimpleWalk_of_top_bot_left_zero hn s hgp π' b c₁ c₂
  · intro j hj
    have h0w : s.waypoint π' 0 = s.waypoint π k_top.val - s.waypoint π k_top.val := by
      simp [s.waypoint_zero]
    rw [hwp_shift j, h0w]
    have hne : j + k_top ≠ k_top := fun h => hj (add_right_cancel (h.trans (zero_add k_top).symm))
    have h := htop (j + k_top) hne
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  · intro j hj
    rw [hwp_shift b, hwp_shift j]
    have hbk : b + k_top = k_bot := sub_add_cancel k_bot k_top
    rw [hbk]
    have hne : j + k_top ≠ k_bot := fun h => hj (by rw [← hbk] at h; exact add_right_cancel h)
    have h := hbot (j + k_top) hne
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  · have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) + k_top = (finRotate (m + 1))⁻¹ k_top := by
      rw [hrot_inv_eq]
      have h1 : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        apply Fin.ext
        have h1v : (1 : Fin (m + 1)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        simp only [Fin.val_add, h1v, Fin.val_zero]
        rw [show m + 1 - 1 + 1 = m + 1 by omega, Nat.mod_self]
      rw [h1, neg_add_eq_sub]
    change (s.steps (π (g ⟨m + 1 - 1, by omega⟩))).1 < 0
    rw [hg_apply, hlast]
    exact htop_in
  · change (s.steps (π (g ⟨0, by omega⟩))).1 < 0
    have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0, hg_apply, zero_add]
    exact htop_out
  · change (s.steps (π (g ((finRotate (m + 1))⁻¹ b)))).1 < 0
    rw [hg_apply]
    rw [hrot_inv_eq] at hbot_in ⊢
    have heq : b - 1 + k_top = k_bot - 1 := by dsimp only [b]; abel
    rwa [heq]
  · change (s.steps (π (g b))).1 < 0
    rw [hg_apply, show b + k_top = k_bot from sub_add_cancel k_bot k_top]
    exact hbot_out
  · exact hsimp'

/-! ### Jarvis-march upper-hull edge lemma -/

/-- Type classification of vertices relative to upward (`x > 0`) and downward (`x < 0`) steps. -/
private def IsDownInterior {n : ℕ} (d : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  d ≤ (π ((finRotate n)⁻¹ k)).val ∧ d ≤ (π k).val

private def IsTypeB {n : ℕ} (d : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  d ≤ (π ((finRotate n)⁻¹ k)).val ∧ (π k).val < d

private def IsTypeA {n : ℕ} (d : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  (π ((finRotate n)⁻¹ k)).val < d ∧ d ≤ (π k).val

/-- A vertex `k` is a strict upper-hull extreme point of `π` if it uniquely maximizes `y + c x`
for some `c : ℝ`. -/
private def IsUpperExtreme {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∃ c : ℝ, ∀ j : Fin n, j ≠ k →
    (s.waypoint π j.val).2 + c * (s.waypoint π j.val).1 <
      (s.waypoint π k.val).2 + c * (s.waypoint π k.val).1

/-- The *Upper Case*: no interior downward vertex is a strict upper-hull extreme point. -/
private def UpperCase {n : ℕ} (d : ℕ) (s : StepList n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, IsDownInterior d π k → ¬ IsUpperExtreme s π k

/-- **Jarvis-March Upper-Hull Edge Lemma**: in a general-position open-depth-`d` walk with
`UpperCase d s π`, there exist vertices `kB` and `kA` with `(π kB).val < d`, `IsTypeA d π kA`,
and `(V kB).1 < (V kA).1` such that every other vertex lies strictly below the line from
`V kB` to `V kA`. Adjacent marked steps are allowed. -/
private lemma exists_upperHull_edge_up_A {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (huc : UpperCase d s π) :
    ∃ kB kA : Fin n, (π kB).val < d ∧ IsTypeA d π kA ∧
      (s.waypoint π kB.val).1 < (s.waypoint π kA.val).1 ∧
      ∀ j : Fin n, j ≠ kB → j ≠ kA →
        det2 (s.waypoint π kA.val - s.waypoint π kB.val)
          (s.waypoint π j.val - s.waypoint π kB.val) < 0 := by
  classical
  let V : Fin n → Plane := fun k => s.waypoint π k.val
  have hdx : ∀ j k : Fin n, j ≠ k → (V j).1 ≠ (V k).1 := fun j k hjk =>
    (waypoint_distinct_xy_of_generalPosition hgp π hjk).1
  have hcol : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      det2 (V b - V a) (V c - V a) ≠ 0 := fun a b c h1 h2 h3 =>
    waypoint_not_collinear_of_generalPosition hgp π h1 h2 h3
  have hstep_fwd : ∀ k : Fin n, V (finRotate n k) - V k = s.steps (π k) := fun k => by
    rcases n with _ | m
    · omega
    · dsimp only [V]
      rw [coe_finRotate]
      split_ifs with hlast
      · have h1 := s.waypoint_succ π k
        rw [hlast, Fin.val_last] at h1 ⊢
        rw [s.waypoint_zero, ← s.waypoint_self π, h1, add_sub_cancel_left]
      · exact s.waypoint_succ_sub π k
  have hstep_bwd : ∀ k : Fin n, V k - V ((finRotate n)⁻¹ k) = s.steps (π ((finRotate n)⁻¹ k)) :=
    fun k => by
      have h := hstep_fwd ((finRotate n)⁻¹ k)
      rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨kL, -, hkL_min⟩ := Finset.exists_min_image Finset.univ (fun k : Fin n => (V k).1) hne_univ
  obtain ⟨kR, -, hkR_max⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n => (V k).1) hne_univ
  have hkL_B : IsTypeB d π kL := by
    have hprev_ne : (finRotate n)⁻¹ kL ≠ kL := fun h => by
      have h1 := hstep_bwd kL; rw [h, sub_self] at h1
      exact s.nonzero _ h1.symm
    have hnext_ne : finRotate n kL ≠ kL := fun h => by
      have h1 := hstep_fwd kL; rw [h, sub_self] at h1
      exact s.nonzero _ h1.symm
    have hprev_gt : (V kL).1 < (V ((finRotate n)⁻¹ kL)).1 :=
      lt_of_le_of_ne (hkL_min _ (Finset.mem_univ _)) (hdx _ _ hprev_ne.symm)
    have hnext_gt : (V kL).1 < (V (finRotate n kL)).1 :=
      lt_of_le_of_ne (hkL_min _ (Finset.mem_univ _)) (hdx _ _ hnext_ne.symm)
    have hin_neg : (s.steps (π ((finRotate n)⁻¹ kL))).1 < 0 := by
      rw [← hstep_bwd kL]; simp only [Prod.fst_sub]; linarith
    have hout_pos : 0 < (s.steps (π kL)).1 := by
      rw [← hstep_fwd kL]; simp only [Prod.fst_sub]; linarith
    exact ⟨not_lt.mp fun hlt => by linarith [hup _ hlt],
      not_le.mp fun hge => by linarith [hdown _ hge]⟩
  have hkR_A : IsTypeA d π kR := by
    have hprev_ne : (finRotate n)⁻¹ kR ≠ kR := fun h => by
      have h1 := hstep_bwd kR; rw [h, sub_self] at h1
      exact s.nonzero _ h1.symm
    have hnext_ne : finRotate n kR ≠ kR := fun h => by
      have h1 := hstep_fwd kR; rw [h, sub_self] at h1
      exact s.nonzero _ h1.symm
    have hprev_lt : (V ((finRotate n)⁻¹ kR)).1 < (V kR).1 :=
      lt_of_le_of_ne (hkR_max _ (Finset.mem_univ _)) (hdx _ _ hprev_ne)
    have hnext_lt : (V (finRotate n kR)).1 < (V kR).1 :=
      lt_of_le_of_ne (hkR_max _ (Finset.mem_univ _)) (hdx _ _ hnext_ne)
    have hin_pos : 0 < (s.steps (π ((finRotate n)⁻¹ kR))).1 := by
      rw [← hstep_bwd kR]; simp only [Prod.fst_sub]; linarith
    have hout_neg : (s.steps (π kR)).1 < 0 := by
      rw [← hstep_fwd kR]; simp only [Prod.fst_sub]; linarith
    exact ⟨not_le.mp fun hge => by linarith [hdown _ hge],
      not_lt.mp fun hlt => by linarith [hup _ hlt]⟩
  have hkL_ext : IsUpperExtreme s π kL := by
    let S : Finset (Fin n) := Finset.univ.erase kL
    have hSne : S.Nonempty := ⟨kR, Finset.mem_erase.mpr ⟨fun h => by
      rw [h] at hkR_A; exact absurd hkR_A.1 (not_lt.mpr hkL_B.1), Finset.mem_univ _⟩⟩
    let slope : Fin n → ℝ := fun j => ((V j).2 - (V kL).2) / ((V j).1 - (V kL).1)
    obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image S slope hSne
    refine ⟨-(slope j₀ + 1), fun j hj => ?_⟩
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hdx_pos : 0 < (V j).1 - (V kL).1 :=
      sub_pos.mpr (lt_of_le_of_ne (hkL_min j (Finset.mem_univ j)) (hdx kL j hj.symm))
    have hsl : slope j ≤ slope j₀ := hj₀_max j hjS
    have h1 : (V j).2 - (V kL).2 ≤ slope j₀ * ((V j).1 - (V kL).1) := by
      dsimp only [slope] at hsl
      exact (div_le_iff₀ hdx_pos).mp hsl
    nlinarith
  -- Strong induction on the number of vertices strictly to the right of `k`.
  let Right : Fin n → Finset (Fin n) := fun k =>
    Finset.univ.filter fun j : Fin n => (V k).1 < (V j).1
  have hstep_ind : ∀ (m : ℕ) (k : Fin n), (Right k).card ≤ m →
      (π k).val < d → IsUpperExtreme s π k →
      ∃ kB kA : Fin n, (π kB).val < d ∧ IsTypeA d π kA ∧
        (V kB).1 < (V kA).1 ∧
        ∀ j : Fin n, j ≠ kB → j ≠ kA → det2 (V kA - V kB) (V j - V kB) < 0 := by
    intro m
    induction m with
    | zero =>
      intro k hcard hkB _
      have hk_ne_R : k ≠ kR := fun h => by
        rw [h] at hkB; exact absurd hkB (not_lt.mpr hkR_A.2)
      have hR_in : kR ∈ Right k := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hkR_max k (Finset.mem_univ k)) (hdx k kR hk_ne_R)⟩
      have hpos : 0 < (Right k).card := Finset.card_pos.mpr ⟨kR, hR_in⟩
      omega
    | succ m ih =>
      intro k hcard hkB ⟨ck, hck⟩
      have hk_ne_R : k ≠ kR := fun h => by
        rw [h] at hkB; exact absurd hkB (not_lt.mpr hkR_A.2)
      have hRne : (Right k).Nonempty := ⟨kR, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hkR_max k (Finset.mem_univ k)) (hdx k kR hk_ne_R)⟩⟩
      let slope : Fin n → ℝ := fun j => ((V j).2 - (V k).2) / ((V j).1 - (V k).1)
      obtain ⟨k', hk'R, hk'_max⟩ := Finset.exists_max_image (Right k) slope hRne
      have hk'_gt : (V k).1 < (V k').1 := (Finset.mem_filter.mp hk'R).2
      have hk'_ne : k' ≠ k := fun h => by rw [h] at hk'_gt; exact lt_irrefl _ hk'_gt
      let sl : ℝ := slope k'
      -- Show every `j ∉ {k, k'}` lies strictly below the line `[V k, V k']`.
      have hall_below : ∀ j : Fin n, j ≠ k → j ≠ k' → det2 (V k' - V k) (V j - V k) < 0 := by
        intro j hjk hjk'
        have hdet_ne : det2 (V k' - V k) (V j - V k) ≠ 0 :=
          hcol k k' j hk'_ne.symm hjk.symm hjk'.symm
        have hdet_eq : det2 (V k' - V k) (V j - V k) =
            ((V k').1 - (V k).1) * (((V j).2 - (V k).2) - sl * ((V j).1 - (V k).1)) := by
          dsimp only [sl, slope, det2]
          simp only [Prod.fst_sub, Prod.snd_sub]
          have hne : (V k').1 - (V k).1 ≠ 0 := (sub_pos.mpr hk'_gt).ne'
          field_simp [hne]
        have hle : ((V j).2 - (V k).2) - sl * ((V j).1 - (V k).1) ≤ 0 := by
          rcases lt_or_gt_of_ne (hdx j k hjk) with hleft | hright
          · -- `(V j).1 < (V k).1`: use upper-extremality of `k`.
            have hj1 := hck j hjk
            have hk'1 := hck k' hk'_ne
            have hsl_lt : sl < -ck := by
              dsimp only [sl, slope]
              rw [div_lt_iff₀ (sub_pos.mpr hk'_gt)]
              linarith
            have hxj_pos : 0 < (V k).1 - (V j).1 := sub_pos.mpr hleft
            nlinarith
          · -- `(V k).1 < (V j).1`: `j ∈ Right k`, so `slope j ≤ sl`.
            have hjR : j ∈ Right k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hright⟩
            have hsl_le : slope j ≤ sl := hk'_max j hjR
            dsimp only [slope] at hsl_le
            have h1 := (div_le_iff₀ (sub_pos.mpr hright)).mp hsl_le
            linarith
        have hdet_le : det2 (V k' - V k) (V j - V k) ≤ 0 := by
          rw [hdet_eq]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hk'_gt).le hle
        exact lt_of_le_of_ne hdet_le hdet_ne
      -- Deduce that `k'` is a strict upper-hull extreme point by tilting slightly clockwise.
      have hk'_ext : IsUpperExtreme s π k' := by
        let η : Fin n → ℝ := fun j => (V j).2 - sl * (V j).1
        have hη_eq : η k' = η k := by
          dsimp only [η, sl, slope]
          have hne : (V k').1 - (V k).1 ≠ 0 := (sub_pos.mpr hk'_gt).ne'
          field_simp [hne]; ring
        have hη_lt : ∀ j : Fin n, j ≠ k → j ≠ k' → η j < η k' := fun j hjk hjk' => by
          have hd := hall_below j hjk hjk'
          have hdet_eq : det2 (V k' - V k) (V j - V k) =
              ((V k').1 - (V k).1) * (η j - η k) := by
            dsimp only [η, sl, slope, det2]
            simp only [Prod.fst_sub, Prod.snd_sub]
            have hne : (V k').1 - (V k).1 ≠ 0 := (sub_pos.mpr hk'_gt).ne'
            field_simp [hne]; ring
          rw [hdet_eq] at hd
          have hneg : η j - η k < 0 := by nlinarith
          linarith
        let Others : Finset (Fin n) := (Finset.univ.erase k).erase k'
        by_cases hO : Others.Nonempty
        · let gap : Fin n → ℝ := fun j => (η k' - η j) / (|(V k').1 - (V j).1| + 1)
          let ε : ℝ := (Others.inf' hO gap) / 2
          have hε_pos : 0 < ε := by
            dsimp only [ε]
            apply half_pos
            rw [Finset.lt_inf'_iff hO]
            intro j hj
            have hjk' : j ≠ k' := (Finset.mem_erase.mp hj).1
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            exact div_pos (sub_pos.mpr (hη_lt j hjk hjk')) (by positivity)
          refine ⟨-sl + ε, fun j hjk' => ?_⟩
          by_cases hjk : j = k
          · subst hjk
            have : (V j).2 + (-sl + ε) * (V j).1 = η j + ε * (V j).1 := by dsimp only [η]; ring
            have : (V k').2 + (-sl + ε) * (V k').1 = η k' + ε * (V k').1 := by dsimp only [η]; ring
            nlinarith
          · have hjO : j ∈ Others := Finset.mem_erase.mpr
              ⟨hjk', Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
            have hε_le : 2 * ε ≤ gap j := by
              dsimp only [ε]; linarith [Finset.inf'_le gap hjO]
            have hmul : 2 * ε * (|(V k').1 - (V j).1| + 1) ≤ η k' - η j := by
              dsimp only [gap] at hε_le
              exact (le_div_iff₀ (by positivity)).mp hε_le
            have h1 : ε * ((V j).1 - (V k').1) < η k' - η j := by
              have habs : (V j).1 - (V k').1 ≤ |(V k').1 - (V j).1| := by
                rw [abs_sub_comm]; exact le_abs_self _
              nlinarith [abs_nonneg ((V k').1 - (V j).1)]
            dsimp only [η] at h1
            linarith
        · refine ⟨-sl + 1, fun j hjk' => ?_⟩
          have hjk : j = k := by
            by_contra hne
            exact hO ⟨j, Finset.mem_erase.mpr ⟨hjk', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩⟩⟩
          subst hjk
          dsimp only [η] at hη_eq
          linarith
      -- Classify `k'`: either outgoing step is marked, or `UpperCase` forces incoming step marked.
      have hk'_type : (π k').val < d ∨ IsTypeA d π k' := by
        by_cases hout : (π k').val < d
        · exact Or.inl hout
        · right
          refine ⟨?_, not_lt.mp hout⟩
          by_contra hin
          exact huc k' ⟨not_lt.mp hin, not_lt.mp hout⟩ hk'_ext
      rcases hk'_type with hk'B | hk'A
      · have hsub : Right k' ⊂ Right k := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨k', hk'R, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans hk'_gt (Finset.mem_filter.mp hj).2⟩
        have hlt_card : (Right k').card < (Right k).card := Finset.card_lt_card hsub
        exact ih k' (by omega) hk'B hk'_ext
      · exact ⟨k, k', hkB, hk'A, hk'_gt, hall_below⟩
  exact hstep_ind (Right kL).card kL le_rfl hkL_B.2 hkL_ext

/-- **Supporting Chord with Marked Ends**: every simple general-position walk with `x > 0` on
`i < d` and `x < 0` on `d ≤ i` has a strictly supporting chord joining `V p` to `V q`
(`(V p).1 < (V q).1`) whose forward arc starts and ends with marked (`x > 0`) steps. -/
theorem exists_supporting_chord_marked_ends {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    ∃ p q : Fin n, (π p).val < d ∧ (π ((finRotate n)⁻¹ q)).val < d ∧
      (s.waypoint π p.val).1 < (s.waypoint π q.val).1 ∧
      ((∀ j : Fin n, j ≠ p → j ≠ q →
        det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val) < 0) ∨
       (∀ j : Fin n, j ≠ p → j ≠ q →
        0 < det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val))) := by
  classical
  by_cases huc : UpperCase d s π
  · obtain ⟨p, q, hp, hq, hlt, hsupport⟩ :=
      exists_upperHull_edge_up_A hn s hgp hup hdown π huc
    exact ⟨p, q, hp, hq.1, hlt, Or.inl hsupport⟩
  · let s' := s.mapLinear reflectY
    have hgp' : s'.IsGeneralPosition := isGeneralPosition_reflectY hgp
    have hwp : ∀ j : ℕ, s'.waypoint π j = reflectY (s.waypoint π j) := by
      intro j
      unfold waypoint
      change ∑ i ∈ _, reflectY (s.steps (π i)) = reflectY (∑ i ∈ _, s.steps (π i))
      rw [map_sum]
    have huc' : UpperCase d s' π := by
      intro k hk hext
      obtain ⟨top, htop, c₁, hc₁⟩ : ∃ top, IsDownInterior d π top ∧
          ∃ c₁ : ℝ, ∀ j : Fin n, j ≠ top →
            (s.waypoint π j.val).2 + c₁ * (s.waypoint π j.val).1 <
            (s.waypoint π top.val).2 + c₁ * (s.waypoint π top.val).1 := by
        simpa only [UpperCase, IsUpperExtreme, not_forall, not_not, exists_prop] using huc
      obtain ⟨c₂, hc₂⟩ := hext
      apply not_isSimpleWalk_of_top_bot_left hn s hgp π top k c₁ (-c₂) hc₁
      · intro j hj
        have h := hc₂ j hj
        rw [hwp, hwp] at h
        simp only [reflectY_apply] at h
        linarith
      · exact hdown _ htop.1
      · exact hdown _ htop.2
      · exact hdown _ hk.1
      · exact hdown _ hk.2
      · exact hsimp
    obtain ⟨p, q, hp, hq, hlt, hsupport⟩ :=
      exists_upperHull_edge_up_A hn s' hgp' hup hdown π huc'
    refine ⟨p, q, hp, hq.1, ?_, Or.inr ?_⟩
    · simpa only [hwp, reflectY_apply] using hlt
    · intro j hjp hjq
      have h := hsupport j hjp hjq
      have heq : det2 (s'.waypoint π q.val - s'.waypoint π p.val)
          (s'.waypoint π j.val - s'.waypoint π p.val) =
          -det2 (s.waypoint π q.val - s.waypoint π p.val)
            (s.waypoint π j.val - s.waypoint π p.val) := by
        rw [hwp, hwp, hwp]
        simp only [det2, reflectY_apply, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [heq] at h
      linarith

end StepList

/-! ### Prefix sums, zero-sum cyclic root uniqueness, and the sharp marked-maximum gap-swap lemma -/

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

/-- Cyclic-shift formula for `prefixSum`. -/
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
    have hjne : j ≠ 0 := fun heq ↦ har (sub_eq_zero.mp heq)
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
  linarith [hA b (Ne.symm hab), hB a hab]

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

section SupportingChordBounds

open Classical in
/-- Double-counting cyclic shifts shows that a zero-sum tuple `z : Fin m → ℝ` (`m ≥ 1`) has at
most `(m - 1)!` permutations whose proper prefix sums are all strictly negative. -/
private lemma card_negRoot_le {m : ℕ} (hm : 1 ≤ m) (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      ∀ j : ℕ, 0 < j → j < m → prefixSum z σ j < 0).card ≤ (m - 1).factorial := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  let P : Equiv.Perm (Fin m) → Prop :=
    fun σ ↦ ∀ j : ℕ, 0 < j → j < m → prefixSum z σ j < 0
  have hdouble :
      m * (Finset.univ.filter P).card =
        ∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m ↦ P (σ * Equiv.addRight r)).card := by
    have h1 :
        m * (Finset.univ.filter P).card =
          ∑ r : Fin m, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
            P (σ * Equiv.addRight r)).card := by
      have hconst : ∀ r : Fin m,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
            P (σ * Equiv.addRight r)).card = (Finset.univ.filter P).card := fun r ↦ by
        refine Finset.card_bij (fun σ _ ↦ σ * Equiv.addRight r) ?_ ?_ ?_
        · intro σ hσ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
        · intro σ₁ _ σ₂ _ h
          exact mul_right_cancel h
        · intro τ hτ
          refine ⟨τ * (Equiv.addRight r)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [mul_assoc, inv_mul_cancel, mul_one]
            exact (Finset.mem_filter.mp hτ).2
          · rw [mul_assoc, inv_mul_cancel, mul_one]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h1]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hle : m * (Finset.univ.filter P).card ≤ m.factorial := by
    rw [hdouble]
    calc ∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun r : Fin m ↦ P (σ * Equiv.addRight r)).card
        ≤ ∑ _σ : Equiv.Perm (Fin m), 1 :=
          Finset.sum_le_sum fun σ _ ↦ card_negative_cyclic_roots_le_one z hz σ
      _ = Fintype.card (Equiv.Perm (Fin m)) := by simp
      _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have hfac : m.factorial = m * (m - 1).factorial := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfac] at hle
  exact Nat.le_of_mul_le_mul_left hle hm0

/-- Helper: splitting a list into blocks `(m_i, w_i)` where `m_i ∈ M` and every element of `w_i`
lies outside `M` is uniquely determined by the flattened concatenation. -/
private lemma flatMap_mark_word_inj {α : Type*} (M : Finset α) :
    ∀ (l₁ l₂ : List (α × List α)),
      (∀ p ∈ l₁, p.1 ∈ M ∧ ∀ x ∈ p.2, x ∉ M) →
      (∀ p ∈ l₂, p.1 ∈ M ∧ ∀ x ∈ p.2, x ∉ M) →
      l₁.flatMap (fun p ↦ p.1 :: p.2) = l₂.flatMap (fun p ↦ p.1 :: p.2) →
      l₁ = l₂ := by
  have hhead : ∀ (l : List (α × List α)) (x : α) (xs : List α),
      (∀ p ∈ l, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M) →
      l.flatMap (fun p ↦ p.1 :: p.2) = x :: xs → x ∈ M := by
    intro l x xs hl hEq
    cases l with
    | nil => simp at hEq
    | cons p rest =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hEq
      exact hEq.1 ▸ (hl p (by simp)).1
  have hword : ∀ (w₁ w₂ : List α) (r₁ r₂ : List (α × List α)),
      (∀ x ∈ w₁, x ∉ M) → (∀ x ∈ w₂, x ∉ M) →
      (∀ p ∈ r₁, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M) →
      (∀ p ∈ r₂, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M) →
      w₁ ++ r₁.flatMap (fun p ↦ p.1 :: p.2) = w₂ ++ r₂.flatMap (fun p ↦ p.1 :: p.2) →
      w₁ = w₂ ∧ r₁.flatMap (fun p ↦ p.1 :: p.2) = r₂.flatMap (fun p ↦ p.1 :: p.2) := by
    intro w₁
    induction w₁ with
    | nil =>
      intro w₂ r₁ r₂ _ hw₂ hr₁ _ hEq
      cases w₂ with
      | nil => exact ⟨rfl, hEq⟩
      | cons y ys =>
        simp only [List.nil_append, List.cons_append] at hEq
        exact absurd (hhead r₁ y (ys ++ r₂.flatMap _) hr₁ hEq) (hw₂ y (by simp))
    | cons x xs ih =>
      intro w₂ r₁ r₂ hw₁ hw₂ hr₁ hr₂ hEq
      cases w₂ with
      | nil =>
        simp only [List.nil_append, List.cons_append] at hEq
        exact absurd (hhead r₂ x (xs ++ r₁.flatMap _) hr₂ hEq.symm) (hw₁ x (by simp))
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨hxs, hr⟩ := ih ys r₁ r₂
          (fun a ha ↦ hw₁ a (by simp [ha])) (fun a ha ↦ hw₂ a (by simp [ha])) hr₁ hr₂ hEq.2
        exact ⟨by rw [hEq.1, hxs], hr⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hEq
    cases l₂ with
    | nil => rfl
    | cons p rest => simp at hEq
  | cons p₁ rest₁ ih =>
    intro l₂ hl₁ hl₂ hEq
    cases l₂ with
    | nil => simp at hEq
    | cons p₂ rest₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hEq
      have hp₁ := hl₁ p₁ (by simp)
      have hp₂ := hl₂ p₂ (by simp)
      have hr₁ : ∀ p ∈ rest₁, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M := fun p hp ↦ hl₁ p (by simp [hp])
      have hr₂ : ∀ p ∈ rest₂, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M := fun p hp ↦ hl₂ p (by simp [hp])
      obtain ⟨hw, hrest⟩ := hword p₁.2 p₂.2 rest₁ rest₂ hp₁.2 hp₂.2 hr₁ hr₂ hEq.2
      have hp_eq : p₁ = p₂ := Prod.ext hEq.1 hw
      rw [hp_eq, ih rest₂ hr₁ hr₂ hrest]

/-- Number of permutations of `Fin k` fixing `σ 0 = m₀` and `σ q = a` (`q ≠ 0, a ≠ m₀`). -/
private lemma card_perm_fix2 {k : ℕ} [NeZero k] (m₀ q a : Fin k) (hq : q ≠ 0) (ha : a ≠ m₀) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ q = a).card =
      (k - 2).factorial := by
  let Dom : Finset (Fin k) := (Finset.univ.erase 0).erase q
  let Cod : Finset (Fin k) := (Finset.univ.erase m₀).erase a
  have hDom : Dom.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  have hCod : Cod.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
    omega
  let eD : Fin (k - 2) ≃ Dom :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDom])).symm
  let eC : Fin (k - 2) ≃ Cod :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCod])).symm
  have hbij :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ q = a).card =
        Fintype.card (Equiv.Perm (Fin (k - 2))) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ ↦
        let h0 : σ 0 = m₀ := (Finset.mem_filter.mp hσ).2.1
        let hq' : σ q = a := (Finset.mem_filter.mp hσ).2.2
        let f : Fin (k - 2) → Fin (k - 2) := fun i ↦
          eC.symm ⟨σ (eD i).val, Finset.mem_erase.mpr ⟨fun h ↦
            (Finset.mem_erase.mp (eD i).property).1 (σ.injective (h.trans hq'.symm)),
            Finset.mem_erase.mpr ⟨fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp (eD i).property).2).1
                (σ.injective (h.trans h0.symm)), Finset.mem_univ _⟩⟩⟩
        have hf : Function.Injective f := fun i j hij ↦ by
          have h1 := congrArg (fun t ↦ (eC t).val) hij
          simp only [f, Equiv.apply_symm_apply] at h1
          exact eD.injective (Subtype.ext (σ.injective h1))
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h10 : σ₁ 0 = m₀ := (Finset.mem_filter.mp hσ₁).2.1
      have h20 : σ₂ 0 = m₀ := (Finset.mem_filter.mp hσ₂).2.1
      have h1q : σ₁ q = a := (Finset.mem_filter.mp hσ₁).2.2
      have h2q : σ₂ q = a := (Finset.mem_filter.mp hσ₂).2.2
      apply Equiv.ext; intro x
      by_cases hx0 : x = 0
      · rw [hx0, h10, h20]
      · by_cases hxq : x = q
        · rw [hxq, h1q, h2q]
        · have hxD : x ∈ Dom := Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr
            ⟨hx0, Finset.mem_univ x⟩⟩
          have hi := congrArg (fun τ : Equiv.Perm (Fin (k - 2)) ↦
            (eC (τ (eD.symm ⟨x, hxD⟩))).val) heq
          simpa [Equiv.ofBijective_apply, Equiv.apply_symm_apply] using hi
    · intro τ _
      let g : Fin k → Fin k := fun x ↦
        if hx0 : x = 0 then m₀
        else if hxq : x = q then a
        else (eC (τ (eD.symm ⟨x, Finset.mem_erase.mpr ⟨hxq,
          Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩⟩))).val
      have hg0 : g 0 = m₀ := by simp [g]
      have hgq : g q = a := by simp [g, hq]
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · rw [hx0, hy0]
        · subst hx0; rw [hg0] at hxy
          by_cases hyq : y = q
          · subst hyq; rw [hgq] at hxy; exact absurd hxy.symm ha
          · simp only [g, hy0, hyq, ↓reduceDIte] at hxy
            exact absurd hxy.symm (Finset.mem_erase.mp (Finset.mem_erase.mp (eC _).property).2).1
        · subst hy0; rw [hg0] at hxy
          by_cases hxq : x = q
          · subst hxq; rw [hgq] at hxy; exact absurd hxy ha
          · simp only [g, hx0, hxq, ↓reduceDIte] at hxy
            exact absurd hxy (Finset.mem_erase.mp (Finset.mem_erase.mp (eC _).property).2).1
        · by_cases hxq : x = q <;> by_cases hyq : y = q
          · rw [hxq, hyq]
          · subst hxq; rw [hgq] at hxy; simp only [g, hy0, hyq, ↓reduceDIte] at hxy
            exact absurd hxy.symm (Finset.mem_erase.mp (eC _).property).1
          · subst hyq; rw [hgq] at hxy; simp only [g, hx0, hxq, ↓reduceDIte] at hxy
            exact absurd hxy (Finset.mem_erase.mp (eC _).property).1
          · simp only [g, hx0, hy0, hxq, hyq, ↓reduceDIte] at hxy
            have h1 := eD.symm.injective (τ.injective (eC.injective (Subtype.ext hxy)))
            exact congrArg Subtype.val h1
      let σ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0, hgq⟩, ?_⟩
      apply Equiv.ext; intro i
      have hi0 : (eD i).val ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
        (eD i).property).2).1
      have hiq : (eD i).val ≠ q := (Finset.mem_erase.mp (eD i).property).1
      simp [σ, g, hi0, hiq]
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- Number of permutations of `Fin k` fixing `σ 0 = m₀`, `σ q₁ = a₁`, and `σ q₂ = a₂`. -/
private lemma card_perm_fix3 {k : ℕ} [NeZero k] (m₀ q₁ q₂ a₁ a₂ : Fin k)
    (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hq12 : q₁ ≠ q₂)
    (ha1 : a₁ ≠ m₀) (ha2 : a₂ ≠ m₀) (ha12 : a₁ ≠ a₂) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ q₁ = a₁ ∧ σ q₂ = a₂).card =
      (k - 3).factorial := by
  let Dom : Finset (Fin k) := ((Finset.univ.erase 0).erase q₁).erase q₂
  let Cod : Finset (Fin k) := ((Finset.univ.erase m₀).erase a₁).erase a₂
  have hDom : Dom.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm,
        Finset.mem_erase.mpr ⟨hq2, Finset.mem_univ q₂⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ q₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  have hCod : Cod.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm,
        Finset.mem_erase.mpr ⟨ha2, Finset.mem_univ a₂⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
    omega
  let eD : Fin (k - 3) ≃ Dom :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDom])).symm
  let eC : Fin (k - 3) ≃ Cod :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCod])).symm
  have hbij :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ q₁ = a₁ ∧ σ q₂ = a₂).card =
        Fintype.card (Equiv.Perm (Fin (k - 3))) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ ↦
        let h0 : σ 0 = m₀ := (Finset.mem_filter.mp hσ).2.1
        let h1 : σ q₁ = a₁ := (Finset.mem_filter.mp hσ).2.2.1
        let h2 : σ q₂ = a₂ := (Finset.mem_filter.mp hσ).2.2.2
        let f : Fin (k - 3) → Fin (k - 3) := fun i ↦
          eC.symm ⟨σ (eD i).val, Finset.mem_erase.mpr ⟨fun h ↦
            (Finset.mem_erase.mp (eD i).property).1 (σ.injective (h.trans h2.symm)),
            Finset.mem_erase.mpr ⟨fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp (eD i).property).2).1
                (σ.injective (h.trans h1.symm)),
              Finset.mem_erase.mpr ⟨fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (eD i).property).2).2).1
                  (σ.injective (h.trans h0.symm)), Finset.mem_univ _⟩⟩⟩⟩
        have hf : Function.Injective f := fun i j hij ↦ by
          have h1' := congrArg (fun t ↦ (eC t).val) hij
          simp only [f, Equiv.apply_symm_apply] at h1'
          exact eD.injective (Subtype.ext (σ.injective h1'))
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h10 : σ₁ 0 = m₀ := (Finset.mem_filter.mp hσ₁).2.1
      have h20 : σ₂ 0 = m₀ := (Finset.mem_filter.mp hσ₂).2.1
      have h11 : σ₁ q₁ = a₁ := (Finset.mem_filter.mp hσ₁).2.2.1
      have h21 : σ₂ q₁ = a₁ := (Finset.mem_filter.mp hσ₂).2.2.1
      have h12 : σ₁ q₂ = a₂ := (Finset.mem_filter.mp hσ₁).2.2.2
      have h22 : σ₂ q₂ = a₂ := (Finset.mem_filter.mp hσ₂).2.2.2
      apply Equiv.ext; intro x
      by_cases hx0 : x = 0
      · rw [hx0, h10, h20]
      · by_cases hx1 : x = q₁
        · rw [hx1, h11, h21]
        · by_cases hx2 : x = q₂
          · rw [hx2, h12, h22]
          · have hxD : x ∈ Dom := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr
              ⟨hx1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩⟩
            have hi := congrArg (fun τ : Equiv.Perm (Fin (k - 3)) ↦
              (eC (τ (eD.symm ⟨x, hxD⟩))).val) heq
            simpa [Equiv.ofBijective_apply, Equiv.apply_symm_apply] using hi
    · intro τ _
      let g : Fin k → Fin k := fun x ↦
        if hx0 : x = 0 then m₀
        else if hx1 : x = q₁ then a₁
        else if hx2 : x = q₂ then a₂
        else (eC (τ (eD.symm ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1,
          Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩⟩⟩))).val
      have hg0 : g 0 = m₀ := by simp [g]
      have hg1 : g q₁ = a₁ := by simp [g, hq1]
      have hg2 : g q₂ = a₂ := by simp [g, hq2, hq12.symm]
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · rw [hx0, hy0]
        · subst hx0; rw [hg0] at hxy
          by_cases hy1 : y = q₁
          · subst hy1; rw [hg1] at hxy; exact absurd hxy.symm ha1
          · by_cases hy2 : y = q₂
            · subst hy2; rw [hg2] at hxy; exact absurd hxy.symm ha2
            · simp only [g, hy0, hy1, hy2, ↓reduceDIte] at hxy
              exact absurd hxy.symm (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (eC _).property).2).2).1
        · subst hy0; rw [hg0] at hxy
          by_cases hx1 : x = q₁
          · subst hx1; rw [hg1] at hxy; exact absurd hxy ha1
          · by_cases hx2 : x = q₂
            · subst hx2; rw [hg2] at hxy; exact absurd hxy ha2
            · simp only [g, hx0, hx1, hx2, ↓reduceDIte] at hxy
              exact absurd hxy (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (eC _).property).2).2).1
        · by_cases hx1 : x = q₁ <;> by_cases hy1 : y = q₁
          · rw [hx1, hy1]
          · subst hx1; rw [hg1] at hxy
            by_cases hy2 : y = q₂
            · subst hy2; rw [hg2] at hxy; exact absurd hxy ha12
            · simp only [g, hy0, hy1, hy2, ↓reduceDIte] at hxy
              exact absurd hxy.symm (Finset.mem_erase.mp (Finset.mem_erase.mp
                (eC _).property).2).1
          · subst hy1; rw [hg1] at hxy
            by_cases hx2 : x = q₂
            · subst hx2; rw [hg2] at hxy; exact absurd hxy.symm ha12
            · simp only [g, hx0, hx1, hx2, ↓reduceDIte] at hxy
              exact absurd hxy (Finset.mem_erase.mp (Finset.mem_erase.mp (eC _).property).2).1
          · by_cases hx2 : x = q₂ <;> by_cases hy2 : y = q₂
            · rw [hx2, hy2]
            · subst hx2; rw [hg2] at hxy; simp only [g, hy0, hy1, hy2, ↓reduceDIte] at hxy
              exact absurd hxy.symm (Finset.mem_erase.mp (eC _).property).1
            · subst hy2; rw [hg2] at hxy; simp only [g, hx0, hx1, hx2, ↓reduceDIte] at hxy
              exact absurd hxy (Finset.mem_erase.mp (eC _).property).1
            · simp only [g, hx0, hy0, hx1, hy1, hx2, hy2, ↓reduceDIte] at hxy
              have h1 := eD.symm.injective (τ.injective (eC.injective (Subtype.ext hxy)))
              exact congrArg Subtype.val h1
      let σ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0, hg1, hg2⟩, ?_⟩
      apply Equiv.ext; intro i
      have hi2 : (eD i).val ≠ q₂ := (Finset.mem_erase.mp (eD i).property).1
      have hi1 : (eD i).val ≠ q₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (eD i).property).2).1
      have hi0 : (eD i).val ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp (eD i).property).2).2).1
      simp [σ, g, hi0, hi1, hi2]
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- Exact count of pairs `(σ, p)` with `σ 0 = m₀`, `σ p ∈ M`, and `σ (p + 1) ∈ M`:
equals `|M| * (|M| - 1) * (k - 2)!`. -/
private lemma card_rooted_mark_adj {k : ℕ} [NeZero k] (hk : 2 ≤ k) (M : Finset (Fin k))
    {m₀ : Fin k} (hm₀ : m₀ ∈ M) :
    (Finset.univ.filter fun x : Equiv.Perm (Fin k) × Fin k ↦
      x.1 0 = m₀ ∧ x.1 x.2 ∈ M ∧ x.1 (x.2 + ⟨1, by omega⟩) ∈ M).card =
      M.card * (M.card - 1) * (k - 2).factorial := by
  have hu1 : 1 ≤ M.card := Finset.one_le_card.mpr ⟨m₀, hm₀⟩
  have hfib_p : ∀ p : Fin k,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
        σ 0 = m₀ ∧ σ p ∈ M ∧ σ (p + ⟨1, by omega⟩) ∈ M).card =
        if p = 0 ∨ p + ⟨1, by omega⟩ = 0 then
          (M.card - 1) * (k - 2).factorial
        else
          (M.card - 1) * (M.card - 2) * (k - 3).factorial := by
    intro p
    have hp_ne_succ : p ≠ p + ⟨1, by omega⟩ := by
      intro h
      have h1 : (⟨1, by omega⟩ : Fin k) = 0 := by simpa using congrArg (fun x ↦ x - p) h.symm
      have := congrArg Fin.val h1
      simp at this
    split_ifs with h0
    · rcases h0 with rfl | h0'
      · have hq : (0 + ⟨1, by omega⟩ : Fin k) ≠ 0 := hp_ne_succ.symm
        have hpart :
            (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
              σ 0 = m₀ ∧ σ 0 ∈ M ∧ σ (0 + ⟨1, by omega⟩) ∈ M).card =
            ∑ a ∈ M.erase m₀,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
                σ 0 = m₀ ∧ σ (0 + ⟨1, by omega⟩) = a).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_erase]
            constructor
            · rintro ⟨hσ0, _, ha⟩
              exact ⟨σ (0 + ⟨1, by omega⟩), ⟨fun h ↦ hq (σ.injective (h.trans hσ0.symm)), ha⟩,
                hσ0, rfl⟩
            · rintro ⟨a, ⟨_, ha⟩, hσ0, rfl⟩
              exact ⟨hσ0, hσ0.symm ▸ hm₀, ha⟩
          · intro a₁ _ a₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro σ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        have hsum_eq :
            ∑ a ∈ M.erase m₀,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
                σ 0 = m₀ ∧ σ (0 + ⟨1, by omega⟩) = a).card =
            ∑ _a ∈ M.erase m₀, (k - 2).factorial :=
          Finset.sum_congr rfl fun a ha ↦ card_perm_fix2 m₀ _ a hq (Finset.mem_erase.mp ha).1
        rw [hpart, hsum_eq, Finset.sum_const, Finset.card_erase_of_mem hm₀, smul_eq_mul]
      · have hp0 : p ≠ 0 := fun h ↦ hp_ne_succ (by rw [h0', h])
        have hpart :
            (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
              σ 0 = m₀ ∧ σ p ∈ M ∧ σ (p + ⟨1, by omega⟩) ∈ M).card =
            ∑ a ∈ M.erase m₀,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ p = a).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_erase, h0']
            constructor
            · rintro ⟨hσ0, ha, _⟩
              exact ⟨σ p, ⟨fun h ↦ hp0 (σ.injective (h.trans hσ0.symm)), ha⟩, hσ0, rfl⟩
            · rintro ⟨a, ⟨_, ha⟩, hσ0, rfl⟩
              exact ⟨hσ0, ha, hσ0.symm ▸ hm₀⟩
          · intro a₁ _ a₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro σ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        have hsum_eq :
            ∑ a ∈ M.erase m₀,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ 0 = m₀ ∧ σ p = a).card =
            ∑ _a ∈ M.erase m₀, (k - 2).factorial :=
          Finset.sum_congr rfl fun a ha ↦ card_perm_fix2 m₀ p a hp0 (Finset.mem_erase.mp ha).1
        rw [hpart, hsum_eq, Finset.sum_const, Finset.card_erase_of_mem hm₀, smul_eq_mul]
    · push Not at h0
      have hpart :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
            σ 0 = m₀ ∧ σ p ∈ M ∧ σ (p + ⟨1, by omega⟩) ∈ M).card =
          ∑ ab ∈ (M.erase m₀).offDiag,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
              σ 0 = m₀ ∧ σ p = ab.1 ∧ σ (p + ⟨1, by omega⟩) = ab.2).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_offDiag, Finset.mem_erase]
          constructor
          · rintro ⟨hσ0, h1, h2⟩
            exact ⟨(σ p, σ (p + ⟨1, by omega⟩)),
              ⟨⟨fun h ↦ h0.1 (σ.injective (h.trans hσ0.symm)), h1⟩,
               ⟨fun h ↦ h0.2 (σ.injective (h.trans hσ0.symm)), h2⟩,
               σ.injective.ne hp_ne_succ⟩, hσ0, rfl, rfl⟩
          · rintro ⟨⟨a₁, a₂⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩, _⟩, hσ0, rfl, rfl⟩
            exact ⟨hσ0, h1, h2⟩
        · intro ab₁ _ ab₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro σ h1 h2
          exact hne (Prod.ext
            ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
            ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2))
      have hsum_eq :
          ∑ ab ∈ (M.erase m₀).offDiag,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
              σ 0 = m₀ ∧ σ p = ab.1 ∧ σ (p + ⟨1, by omega⟩) = ab.2).card =
          ∑ _ab ∈ (M.erase m₀).offDiag, (k - 3).factorial :=
        Finset.sum_congr rfl fun ab hab ↦ by
          obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hab
          have h1lt : 1 < k := by omega
          convert card_perm_fix3 m₀ p (p + ⟨1, h1lt⟩) ab.1 ab.2 h0.1 h0.2 hp_ne_succ
            (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1 h12
      rw [hpart, hsum_eq, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
        Finset.card_erase_of_mem hm₀]
      have hoff : (M.card - 1) * (M.card - 1) - (M.card - 1) = (M.card - 1) * (M.card - 2) := by
        cases hM : M.card with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp
          | succ m' => simp [Nat.mul_succ]
      rw [hoff]
  have hsum :
      (Finset.univ.filter fun x : Equiv.Perm (Fin k) × Fin k ↦
        x.1 0 = m₀ ∧ x.1 x.2 ∈ M ∧ x.1 (x.2 + ⟨1, by omega⟩) ∈ M).card =
      ∑ p : Fin k, (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
        σ 0 = m₀ ∧ σ p ∈ M ∧ σ (p + ⟨1, by omega⟩) ∈ M).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum, Finset.sum_congr rfl (fun p _ ↦ hfib_p p)]
  let B : Finset (Fin k) := Finset.univ.filter fun p : Fin k ↦ p = 0 ∨ p + ⟨1, by omega⟩ = 0
  have hB_eq : B = {0, ⟨k - 1, by omega⟩} := by
    ext p
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_add]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        have hp : p.val < k := p.isLt
        by_cases hlast : p.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlast] at h; omega
        · omega
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h, show k - 1 + 1 = k by omega, Nat.mod_self]
  have h0_ne_last : (0 : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hB_card : B.card = 2 := by rw [hB_eq, Finset.card_pair h0_ne_last]
  have hBc_card : (Finset.univ.filter fun p : Fin k ↦ ¬(p = 0 ∨ p + ⟨1, by omega⟩ = 0)).card =
      k - 2 := by
    have hEq : (Finset.univ.filter fun p : Fin k ↦ ¬(p = 0 ∨ p + ⟨1, by omega⟩ = 0)) =
        Finset.univ \ B := by ext p; simp [B]
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hB_card]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  change B.card * ((M.card - 1) * (k - 2).factorial) +
      (Finset.univ.filter fun p : Fin k ↦ ¬(p = 0 ∨ p + ⟨1, by omega⟩ = 0)).card *
        ((M.card - 1) * (M.card - 2) * (k - 3).factorial) =
    M.card * (M.card - 1) * (k - 2).factorial
  rw [hB_card, hBc_card]
  by_cases hk2 : k = 2
  · subst hk2
    have hM2 : M.card ≤ 2 := by
      calc M.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        _ = 2 := by simp
    have hM_cases : M.card = 1 ∨ M.card = 2 := by omega
    rcases hM_cases with h | h <;> simp [h]
  · have hfac : (k - 2) * (k - 3).factorial = (k - 2).factorial := by
      have hk3 : k - 2 = (k - 3) + 1 := by omega
      conv_lhs => rw [hk3]
      conv_rhs => rw [hk3, Nat.factorial_succ]
    have h2 : (k - 2) * ((M.card - 1) * (M.card - 2) * (k - 3).factorial) =
        (M.card - 2) * ((M.card - 1) * (k - 2).factorial) := by
      calc (k - 2) * ((M.card - 1) * (M.card - 2) * (k - 3).factorial)
          = (M.card - 2) * ((M.card - 1) * ((k - 2) * (k - 3).factorial)) := by ring
        _ = (M.card - 2) * ((M.card - 1) * (k - 2).factorial) := by rw [hfac]
    rw [h2, ← Nat.add_mul]
    by_cases hM1 : M.card = 1
    · simp [hM1]
    · have h2M : 2 + (M.card - 2) = M.card := by omega
      rw [h2M, mul_assoc]

/-- Split off the maximal leading prefix of elements outside `M`. -/
private def splitNonMarks {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    List α → List α × List α
  | [] => ([], [])
  | y :: ys =>
    if y ∈ M then ([], y :: ys)
    else
      let r := splitNonMarks M ys
      (y :: r.1, r.2)

private lemma splitNonMarks_append {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, (splitNonMarks M l).1 ++ (splitNonMarks M l).2 = l
  | [] => rfl
  | y :: ys => by
    unfold splitNonMarks
    split_ifs
    · rfl
    · simp only [List.cons_append, splitNonMarks_append M ys]

private lemma splitNonMarks_fst_notMem {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, ∀ z ∈ (splitNonMarks M l).1, z ∉ M
  | [], z, hz => by simp [splitNonMarks] at hz
  | y :: ys, z, hz => by
    unfold splitNonMarks at hz
    split_ifs at hz with hy
    · simp at hz
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hy
      · exact splitNonMarks_fst_notMem M ys z hz

private lemma splitNonMarks_snd_head {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, ∀ y ys, (splitNonMarks M l).2 = y :: ys → y ∈ M
  | [], y, ys, h => by simp [splitNonMarks] at h
  | x :: xs, y, ys, h => by
    unfold splitNonMarks at h
    split_ifs at h with hx
    · simp only [List.cons.injEq] at h
      exact h.1 ▸ hx
    · exact splitNonMarks_snd_head M xs y ys h

private lemma splitNonMarks_snd_length_le {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, (splitNonMarks M l).2.length ≤ l.length := by
  intro l
  have h := congrArg List.length (splitNonMarks_append M l)
  rw [List.length_append] at h
  omega

/-- Split a list into `(mark, gapWord)` blocks starting at each element of `M`. -/
private def splitMarks {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    List α → List (α × List α)
  | [] => []
  | x :: xs => (x, (splitNonMarks M xs).1) :: splitMarks M (splitNonMarks M xs).2
termination_by l => l.length
decreasing_by
  have h := splitNonMarks_snd_length_le M xs
  simp only [List.length_cons]
  omega

private lemma splitMarks_flatMap {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, (splitMarks M l).flatMap (fun p ↦ p.1 :: p.2) = l
  | [] => by simp [splitMarks]
  | x :: xs => by
    rw [splitMarks, List.flatMap_cons, List.cons_append,
      splitMarks_flatMap M (splitNonMarks M xs).2, splitNonMarks_append]
termination_by l => l.length
decreasing_by
  have h := splitNonMarks_snd_length_le M xs
  simp only [List.length_cons]
  omega

private lemma splitMarks_mem {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, (∀ x xs, l = x :: xs → x ∈ M) →
      ∀ p ∈ splitMarks M l, p.1 ∈ M ∧ ∀ y ∈ p.2, y ∉ M
  | [], _, p, hp => by simp [splitMarks] at hp
  | x :: xs, hx, p, hp => by
    rw [splitMarks, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hx x xs rfl, splitNonMarks_fst_notMem M xs⟩
    · exact splitMarks_mem M (splitNonMarks M xs).2 (splitNonMarks_snd_head M xs) p hp
termination_by l => l.length
decreasing_by
  have h := splitNonMarks_snd_length_le M xs
  simp only [List.length_cons]
  omega

private lemma splitMarks_length {α : Type*} (M : Finset α) [DecidablePred (· ∈ M)] :
    ∀ l : List α, (∀ x xs, l = x :: xs → x ∈ M) →
      (splitMarks M l).length = (l.filter (fun y ↦ decide (y ∈ M))).length
  | [], _ => by simp [splitMarks]
  | x :: xs, hx => by
    have hxM : x ∈ M := hx x xs rfl
    rw [splitMarks, List.length_cons,
      List.filter_cons_of_pos (by simpa using hxM), List.length_cons]
    congr 1
    have htw : (splitNonMarks M xs).1.filter (fun y ↦ decide (y ∈ M)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      have := splitNonMarks_fst_notMem M xs y hy
      simp [this]
    have hsplit : xs = (splitNonMarks M xs).1 ++ (splitNonMarks M xs).2 :=
      (splitNonMarks_append M xs).symm
    conv_rhs => rw [hsplit, List.filter_append, htw, List.nil_append]
    exact splitMarks_length M (splitNonMarks M xs).2 (splitNonMarks_snd_head M xs)
termination_by l => l.length
decreasing_by
  have h := splitNonMarks_snd_length_le M xs
  simp only [List.length_cons]
  omega

/-- Swap the gap words of indices `i` and `j` in a mark-word block list `B : Fin u → α × List α`,
leaving all mark elements unchanged. -/
private def swapGapBlocks {α : Type*} {u : ℕ} (B : Fin u → α × List α) (i j : Fin u) :
    Fin u → α × List α :=
  fun t ↦ ((B t).1, (B (Equiv.swap i j t)).2)

private lemma flatMap_swapGapBlocks_perm {α : Type*} {u : ℕ} (B : Fin u → α × List α)
    (i j : Fin u) :
    ((List.finRange u).flatMap fun t ↦ (swapGapBlocks B i j t).1 :: (swapGapBlocks B i j t).2).Perm
      ((List.finRange u).flatMap fun t ↦ (B t).1 :: (B t).2) := by
  have hsplit : ∀ (F : Fin u → α × List α),
      ((List.finRange u).flatMap fun t ↦ (F t).1 :: (F t).2).Perm
        (((List.finRange u).map fun t ↦ (F t).1) ++
          (List.finRange u).flatMap fun t ↦ (F t).2) := by
    intro F
    suffices h : ∀ l : List (Fin u),
        (l.flatMap fun t ↦ (F t).1 :: (F t).2).Perm
          ((l.map fun t ↦ (F t).1) ++ l.flatMap fun t ↦ (F t).2) from h (List.finRange u)
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      refine List.Perm.cons (F a).1 ?_
      refine List.Perm.trans (List.Perm.append_left _ ih) ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  refine (hsplit (swapGapBlocks B i j)).trans (List.Perm.trans ?_ (hsplit B).symm)
  refine List.Perm.append_left _ ?_
  have hperm_fin : ((List.finRange u).map (Equiv.swap i j)).Perm (List.finRange u) := by
    rw [List.perm_iff_count]
    intro x
    have hnodup_r : (List.finRange u).Nodup := List.nodup_finRange u
    have hnodup_l : ((List.finRange u).map (Equiv.swap i j)).Nodup :=
      hnodup_r.map (Equiv.swap i j).injective
    have hx_l : x ∈ (List.finRange u).map (Equiv.swap i j) :=
      List.mem_map.mpr ⟨Equiv.swap i j x, List.mem_finRange _, Equiv.swap_apply_self _ _ _⟩
    rw [List.Nodup.count hnodup_l, List.Nodup.count hnodup_r]
    simp only [hx_l, List.mem_finRange, ↓reduceIte]
  have hperm_flatMap : ∀ {l₁ l₂ : List (Fin u)}, l₁.Perm l₂ →
      (l₁.flatMap fun t ↦ (B t).2).Perm (l₂.flatMap fun t ↦ (B t).2) := by
    intro l₁ l₂ h
    induction h with
    | nil => exact List.Perm.nil
    | cons a _ ih => exact List.Perm.append_left _ ih
    | swap a b l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa [swapGapBlocks, List.flatMap_map] using hperm_flatMap hperm_fin

open Classical in
/-- **Sharp Marked-Maximum Gap-Swap Inequality**: for every `k ≥ 2`, every zero-sum scalar list
`z : Fin k → ℝ`, and every mark set `M : Finset (Fin k)`, the number of permutations `τ ∈ S_k`
having `τ 0 ∈ M`, `τ (k - 1) ∈ M`, and all proper prefix sums strictly negative is at most
`(|M| - 1) * (k - 2)!` (exact, attained by the ternary witness). -/
theorem card_markedEnds_negRoot_le {k : ℕ} (hk : 2 ≤ k) (M : Finset (Fin k))
    (z : Fin k → ℝ) (hz : ∑ i : Fin k, z i = 0) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
      τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M ∧
      ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0).card ≤
      (M.card - 1) * (k - 2).factorial := by
  classical
  have : NeZero k := ⟨by omega⟩
  by_cases hM1 : M.card ≤ 1
  · have hemp : (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M ∧
        ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      have h := (Finset.mem_filter.mp hτ).2
      have hne : τ ⟨0, by omega⟩ ≠ τ ⟨k - 1, by omega⟩ :=
        τ.injective.ne (by simp [Fin.ext_iff]; omega)
      have h2 : 2 ≤ M.card := by
        calc 2 = ({τ ⟨0, by omega⟩, τ ⟨k - 1, by omega⟩} : Finset (Fin k)).card :=
              (Finset.card_pair hne).symm
          _ ≤ M.card := Finset.card_le_card (by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact h.1; exact h.2.1])
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at hM1
    set u : ℕ := M.card
    have hu2 : 2 ≤ u := hM1
    have hu0 : 0 < u := by omega
    obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hu0
    -- Step 1: Cyclic rooting at `m₀` injects our target set into `S_good`.
    let G₀ : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun τ ↦
      τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M ∧
      ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0
    let S : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun σ ↦ σ 0 = m₀
    -- Helper: extract block function `Fin u → Fin k × List (Fin k)` from any `σ ∈ S`.
    have hsplit_len : ∀ σ : Equiv.Perm (Fin k), σ 0 = m₀ →
        (splitMarks M ((List.finRange k).map σ)).length = u := by
      intro σ hσ0
      have hhead : ∀ x xs, (List.finRange k).map σ = x :: xs → x ∈ M := by
        intro x xs hEq
        have h0 : ((List.finRange k).map σ)[0]'(by simp; omega) = x := by simp [hEq]
        simp only [List.getElem_map, List.getElem_finRange] at h0
        have h0' : σ 0 = x := by rw [← h0]; congr 1
        rw [← h0', hσ0]
        exact hm₀
      rw [splitMarks_length M _ hhead]
      have hnd : (((List.finRange k).map σ).filter (fun y ↦ decide (y ∈ M))).Nodup :=
        ((List.nodup_finRange k).map σ.injective).filter _
      have htf : (((List.finRange k).map σ).filter (fun y ↦ decide (y ∈ M))).toFinset = M := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_finRange,
          true_and, decide_eq_true_eq, and_iff_right_iff_imp]
        intro _; exact ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
      rw [← List.toFinset_card_of_nodup hnd, htf]
    -- Helper: block start/end heights of a block function `B : Fin u → Fin k × List (Fin k)`.
    let blkSum (B : Fin u → Fin k × List (Fin k)) (t : Fin u) : ℝ :=
      z (B t).1 + ((B t).2.map z).sum
    let startH (B : Fin u → Fin k × List (Fin k)) (t : Fin u) : ℝ :=
      (∑ s : Fin u with s.val < t.val, blkSum B s) + z (B t).1
    let endH (B : Fin u → Fin k × List (Fin k)) (t : Fin u) : ℝ :=
      ∑ s : Fin u with s.val ≤ t.val, blkSum B s
    let isWinner (B : Fin u → Fin k × List (Fin k)) (i : Fin u) : Prop :=
      ∀ t : Fin u, t ≠ i →
        startH B t < max (startH B i) (endH B i) ∧ endH B t < max (startH B i) (endH B i)
    have hwinner_unique : ∀ B i₁ i₂, isWinner B i₁ → isWinner B i₂ → i₁ = i₂ := by
      intro B i₁ i₂ h1 h2
      by_contra hne
      have ha := h1 i₂ (Ne.symm hne)
      have hb := h2 i₁ hne
      have hm1 : max (startH B i₂) (endH B i₂) < max (startH B i₁) (endH B i₁) :=
        max_lt ha.1 ha.2
      have hm2 : max (startH B i₁) (endH B i₁) < max (startH B i₂) (endH B i₂) :=
        max_lt hb.1 hb.2
      linarith
    -- Core swap invariance: if `i` is an empty winner of `B`, then `i` remains the unique winner
    -- of `swapGapBlocks B i j` for every `j : Fin u`!
    have hswap_winner : ∀ (B : Fin u → Fin k × List (Fin k)) (i j : Fin u),
        (B i).2 = [] → isWinner B i → isWinner (swapGapBlocks B i j) i := by
      intro B i j hi_empty hwin
      let B' := swapGapBlocks B i j
      have hwi_sum : ((B i).2.map z).sum = 0 := by simp [hi_empty]
      have hstart_eq_end : startH B i = endH B i := by
        dsimp only [startH, endH, blkSum]
        have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
            insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hle_eq, Finset.sum_insert (by simp), hwi_sum, add_zero, add_comm]
      have hmax_B : max (startH B i) (endH B i) = startH B i := by rw [hstart_eq_end, max_self]
      set h : ℝ := startH B i
      set y : ℝ := ((B j).2.map z).sum
      by_cases hij_eq : i = j
      · subst hij_eq
        have hB' : B' = B := by funext t; simp [B', swapGapBlocks]
        change isWinner B' i
        rw [hB']
        exact hwin
      · have hblk' : ∀ s : Fin u,
            blkSum B' s = blkSum B s + (if s = i then y else 0) - (if s = j then y else 0) := by
          intro s
          dsimp only [blkSum, B', swapGapBlocks]
          by_cases hsi : s = i
          · subst hsi; simp [hij_eq, hwi_sum, y]
          · by_cases hsj : s = j
            · subst hsj; simp [Ne.symm hij_eq, hwi_sum, y]
            · simp [hsi, hsj, Equiv.swap_apply_of_ne_of_ne hsi hsj]
        have hsum_lt' : ∀ t : Fin u,
            (∑ s : Fin u with s.val < t.val, blkSum B' s) =
              (∑ s : Fin u with s.val < t.val, blkSum B s) +
              (if i.val < t.val then y else 0) - (if j.val < t.val then y else 0) := by
          intro t
          simp_rw [hblk', Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hi_s : (∑ s : Fin u with s.val < t.val, if s = i then y else 0) =
              if i.val < t.val then y else 0 := by simp
          have hj_s : (∑ s : Fin u with s.val < t.val, if s = j then y else 0) =
              if j.val < t.val then y else 0 := by simp
          rw [hi_s, hj_s]
        have hsum_le' : ∀ t : Fin u,
            (∑ s : Fin u with s.val ≤ t.val, blkSum B' s) =
              (∑ s : Fin u with s.val ≤ t.val, blkSum B s) +
              (if i.val ≤ t.val then y else 0) - (if j.val ≤ t.val then y else 0) := by
          intro t
          simp_rw [hblk', Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hi_s : (∑ s : Fin u with s.val ≤ t.val, if s = i then y else 0) =
              if i.val ≤ t.val then y else 0 := by simp
          have hj_s : (∑ s : Fin u with s.val ≤ t.val, if s = j then y else 0) =
              if j.val ≤ t.val then y else 0 := by simp
          rw [hi_s, hj_s]
        have hst' : ∀ t : Fin u,
            startH B' t = startH B t + (if i.val < t.val then y else 0) -
              (if j.val < t.val then y else 0) := by
          intro t
          dsimp only [startH, B', swapGapBlocks]
          rw [hsum_lt' t]
          ring
        have hen' : ∀ t : Fin u,
            endH B' t = endH B t + (if i.val ≤ t.val then y else 0) -
              (if j.val ≤ t.val then y else 0) := by
          intro t
          dsimp only [endH]
          exact hsum_le' t
        have hend_j : endH B j = startH B j + y := by
          dsimp only [startH, endH, blkSum]
          have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ j.val) =
              insert j (Finset.univ.filter fun s : Fin u ↦ s.val < j.val) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hle_eq, Finset.sum_insert (by simp)]
          ring
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_eq) with hij | hji
        · -- Case `i < j`: gap `i` now has endpoints `h` and `h + y`.
          have hsi' : startH B' i = h := by
            have hji_not : ¬ j.val < i.val := by omega
            simp only [hst' i, lt_irrefl, hji_not, ↓reduceIte, add_zero, sub_zero, h]
          have hei' : endH B' i = h + y := by
            have hji_not : ¬ j.val ≤ i.val := by omega
            simp only [hen' i, le_rfl, hji_not, ↓reduceIte, sub_zero, ← hstart_eq_end, h]
          intro t hti
          have ht_win := hwin t hti
          rw [hmax_B] at ht_win
          rw [hsi', hei']
          by_cases hti_lt : t.val < i.val
          · have h1 : ¬ i.val < t.val := by omega
            have h2 : ¬ j.val < t.val := by omega
            have h3 : ¬ i.val ≤ t.val := by omega
            have h4 : ¬ j.val ≤ t.val := by omega
            rw [hst' t, hen' t]
            simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, sub_zero]
            exact ⟨by linarith [le_max_left h (h + y)], by linarith [le_max_left h (h + y)]⟩
          · by_cases htj_lt : t.val < j.val
            · have hit : i.val < t.val := by
                have : t.val ≠ i.val := Fin.val_ne_of_ne hti
                omega
              have h2 : ¬ j.val < t.val := by omega
              have h4 : ¬ j.val ≤ t.val := by omega
              rw [hst' t, hen' t]
              simp only [hit, hit.le, h2, h4, ↓reduceIte, sub_zero]
              exact ⟨by linarith [le_max_right h (h + y)], by linarith [le_max_right h (h + y)]⟩
            · by_cases htj_eq : t = j
              · subst htj_eq
                rw [hst' t, hen' t]
                simp only [hij, hij.le, lt_irrefl, le_rfl, ↓reduceIte, sub_zero]
                exact ⟨by linarith [le_max_left h (h + y)], by linarith [le_max_left h (h + y)]⟩
              · have hjt : j.val < t.val := by
                  have : t.val ≠ j.val := Fin.val_ne_of_ne htj_eq
                  omega
                have hit : i.val < t.val := by omega
                rw [hst' t, hen' t]
                simp only [hit, hit.le, hjt, hjt.le, ↓reduceIte]
                exact ⟨by linarith [le_max_left h (h + y)], by linarith [le_max_left h (h + y)]⟩
        · -- Case `j < i`: gap `i` now has endpoints `h - y` and `h`.
          have hsi' : startH B' i = h - y := by
            simp only [hst' i, lt_irrefl, hji, ↓reduceIte, add_zero, h]
          have hei' : endH B' i = h := by
            simp only [hen' i, le_rfl, hji.le, ↓reduceIte, ← hstart_eq_end, h]
            ring
          intro t hti
          have ht_win := hwin t hti
          rw [hmax_B] at ht_win
          rw [hsi', hei']
          by_cases htj_lt : t.val < j.val
          · have h1 : ¬ i.val < t.val := by omega
            have h2 : ¬ j.val < t.val := by omega
            have h3 : ¬ i.val ≤ t.val := by omega
            have h4 : ¬ j.val ≤ t.val := by omega
            rw [hst' t, hen' t]
            simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, sub_zero]
            exact ⟨by linarith [le_max_right (h - y) h], by linarith [le_max_right (h - y) h]⟩
          · by_cases htj_eq : t = j
            · subst htj_eq
              have h1 : ¬ i.val < t.val := by omega
              have h3 : ¬ i.val ≤ t.val := by omega
              rw [hst' t, hen' t]
              simp only [h1, h3, lt_irrefl, le_rfl, ↓reduceIte, add_zero, sub_zero]
              exact ⟨by linarith [le_max_right (h - y) h], by linarith [le_max_right (h - y) h]⟩
            · have hjt : j.val < t.val := by
                have : t.val ≠ j.val := Fin.val_ne_of_ne htj_eq
                omega
              by_cases hti_lt : t.val < i.val
              · have h1 : ¬ i.val < t.val := by omega
                have h3 : ¬ i.val ≤ t.val := by omega
                rw [hst' t, hen' t]
                simp only [h1, h3, hjt, hjt.le, ↓reduceIte, add_zero]
                exact ⟨by linarith [le_max_left (h - y) h], by linarith [le_max_left (h - y) h]⟩
              · have hit : i.val < t.val := by
                  have : t.val ≠ i.val := Fin.val_ne_of_ne hti
                  omega
                rw [hst' t, hen' t]
                simp only [hit, hit.le, hjt, hjt.le, ↓reduceIte]
                exact ⟨by linarith [le_max_right (h - y) h], by linarith [le_max_right (h - y) h]⟩
    -- Define the finite set `S_win` of `σ ∈ S` admitting an empty winning gap.
    let toBlocks (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) : Fin u → Fin k × List (Fin k) :=
      fun t ↦ (splitMarks M ((List.finRange k).map σ))[t.val]'(by
        rw [hsplit_len σ hσ0]; exact t.isLt)
    -- Prefix-sum correspondence between `σ` and `toBlocks σ`.
    have hblocks_flat : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀),
        ((List.finRange u).flatMap fun t ↦ (toBlocks σ hσ0 t).1 :: (toBlocks σ hσ0 t).2) =
          (List.finRange k).map σ := by
      intro σ hσ0
      have hlist_eq : (List.finRange u).map (toBlocks σ hσ0) =
          splitMarks M ((List.finRange k).map σ) := by
        apply List.ext_getElem
        · simp [hsplit_len σ hσ0]
        · intro idx h1 h2
          simp [toBlocks]
      calc ((List.finRange u).flatMap fun t ↦ (toBlocks σ hσ0 t).1 :: (toBlocks σ hσ0 t).2)
          = ((List.finRange u).map (toBlocks σ hσ0)).flatMap (fun p ↦ p.1 :: p.2) := by
              rw [List.flatMap_map]
        _ = (splitMarks M ((List.finRange k).map σ)).flatMap (fun p ↦ p.1 :: p.2) := by
              rw [hlist_eq]
        _ = (List.finRange k).map σ := splitMarks_flatMap M _
    have hblocks_mem : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (t : Fin u),
        (toBlocks σ hσ0 t).1 ∈ M ∧ ∀ y ∈ (toBlocks σ hσ0 t).2, y ∉ M := by
      intro σ hσ0 t
      have hhead : ∀ x xs, (List.finRange k).map σ = x :: xs → x ∈ M := by
        intro x xs hEq
        have h0 : ((List.finRange k).map σ)[0]'(by simp; omega) = x := by simp [hEq]
        simp only [List.getElem_map, List.getElem_finRange] at h0
        have h0' : σ 0 = x := by rw [← h0]; congr 1
        rw [← h0', hσ0]
        exact hm₀
      exact splitMarks_mem M _ hhead _ (List.getElem_mem _)
    -- Position of block `t`'s mark in `σ` is `posOf B t = ∑_{s < t} (1 + (B s).2.length)`.
    let posOf (B : Fin u → Fin k × List (Fin k)) (t : Fin u) : ℕ :=
      ∑ s : Fin u with s.val < t.val, (1 + (B s).2.length)
    let endOf (B : Fin u → Fin k × List (Fin k)) (t : Fin u) : ℕ :=
      ∑ s : Fin u with s.val ≤ t.val, (1 + (B s).2.length)
    have hflat_take : ∀ (B : Fin u → Fin k × List (Fin k)) (m : ℕ) (hm : m ≤ u),
        (((List.finRange u).take m).flatMap fun s ↦ (B s).1 :: (B s).2).length =
          ∑ s : Fin u with s.val < m, (1 + (B s).2.length) := by
      intro B m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have htake : (List.finRange u).take (m + 1) =
            (List.finRange u).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
        have hfilt : (Finset.univ.filter fun s : Fin u ↦ s.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter fun s : Fin u ↦ s.val < m) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        simp [add_comm]
    have hflat_sum_z : ∀ (B : Fin u → Fin k × List (Fin k)) (m : ℕ) (hm : m ≤ u),
        ((((List.finRange u).take m).flatMap fun s ↦ (B s).1 :: (B s).2).map z).sum =
          ∑ s : Fin u with s.val < m, blkSum B s := by
      intro B m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have htake : (List.finRange u).take (m + 1) =
            (List.finRange u).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [htake, List.flatMap_append, List.map_append, List.sum_append, ih (by omega)]
        have hfilt : (Finset.univ.filter fun s : Fin u ↦ s.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter fun s : Fin u ↦ s.val < m) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        simp [blkSum, add_comm]
    have hprefix_take : ∀ (σ : Equiv.Perm (Fin k)) (j : ℕ) (hj : j ≤ k),
        prefixSum z σ j = ((((List.finRange k).map σ).take j).map z).sum := by
      intro σ j hj
      induction j with
      | zero => simp [prefixSum_zero]
      | succ j ih =>
        rw [prefixSum_succ z σ (by omega), ih (by omega)]
        have htake : ((List.finRange k).map σ).take (j + 1) =
            ((List.finRange k).map σ).take j ++ [σ ⟨j, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp
        rw [htake, List.map_append, List.sum_append]
        simp
    have hblocks_len_total : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀),
        ∑ s : Fin u, (1 + (toBlocks σ hσ0 s).2.length) = k := by
      intro σ hσ0
      have h1 := hflat_take (toBlocks σ hσ0) u le_rfl
      rw [List.take_of_length_le (by simp), hblocks_flat σ hσ0] at h1
      simp only [List.length_map, List.length_finRange] at h1
      have hfilt : (Finset.univ.filter fun s : Fin u ↦ s.val < u) = Finset.univ := by
        ext s; simp
      rw [hfilt] at h1
      exact h1.symm
    have hposOf_lt : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (t : Fin u),
        posOf (toBlocks σ hσ0) t < k ∧ endOf (toBlocks σ hσ0) t ≤ k ∧
        posOf (toBlocks σ hσ0) t + 1 ≤ endOf (toBlocks σ hσ0) t := by
      intro σ hσ0 t
      have htot := hblocks_len_total σ hσ0
      have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ t.val) =
          insert t (Finset.univ.filter fun s : Fin u ↦ s.val < t.val) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hstep : endOf (toBlocks σ hσ0) t =
          posOf (toBlocks σ hσ0) t + (1 + (toBlocks σ hσ0 t).2.length) := by
        dsimp only [endOf, posOf]
        rw [hle_eq, Finset.sum_insert (by simp), add_comm]
      have hend_le : endOf (toBlocks σ hσ0) t ≤ k := by
        rw [← htot]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      refine ⟨by omega, hend_le, by omega⟩
    have hblocks_elem : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (t : Fin u),
        σ ⟨posOf (toBlocks σ hσ0) t, (hposOf_lt σ hσ0 t).1⟩ = (toBlocks σ hσ0 t).1 ∧
        prefixSum z σ (posOf (toBlocks σ hσ0) t + 1) = startH (toBlocks σ hσ0) t ∧
        prefixSum z σ (endOf (toBlocks σ hσ0) t) = endH (toBlocks σ hσ0) t := by
      intro σ hσ0 t
      let B := toBlocks σ hσ0
      have hsplit_u : List.finRange u =
          (List.finRange u).take t.val ++ [t] ++ (List.finRange u).drop (t.val + 1) := by
        have h1 : (List.finRange u).take (t.val + 1) ++ (List.finRange u).drop (t.val + 1) =
            List.finRange u := List.take_append_drop _ _
        have h2 : (List.finRange u).take (t.val + 1) = (List.finRange u).take t.val ++ [t] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [t.isLt])]
          simp
        rw [← h2, h1]
      have hflat : (List.finRange k).map σ =
          (((List.finRange u).take t.val).flatMap fun s ↦ (B s).1 :: (B s).2) ++
          ((B t).1 :: (B t).2) ++
          (((List.finRange u).drop (t.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2) := by
        rw [← hblocks_flat σ hσ0]
        conv_lhs => rw [hsplit_u]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rfl
      have hlen_pre : (((List.finRange u).take t.val).flatMap fun s ↦ (B s).1 :: (B s).2).length =
          posOf B t := hflat_take B t.val t.isLt.le
      have hlt_all := hposOf_lt σ hσ0 t
      have hget : σ ⟨posOf B t, hlt_all.1⟩ = (B t).1 := by
        have hidx : ((List.finRange k).map σ)[posOf B t]'(by
            rw [List.length_map, List.length_finRange]; exact hlt_all.1) =
            σ ⟨posOf B t, hlt_all.1⟩ := by simp [List.getElem_map, List.getElem_finRange]
        rw [← hidx]
        simp only [hflat, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hlen_pre]
      have htake_pos : ((List.finRange k).map σ).take (posOf B t) =
          ((List.finRange u).take t.val).flatMap fun s ↦ (B s).1 :: (B s).2 := by
        rw [hflat, List.append_assoc, List.take_left' hlen_pre]
      have hps_pos : prefixSum z σ (posOf B t) = ∑ s : Fin u with s.val < t.val, blkSum B s := by
        rw [hprefix_take σ (posOf B t) hlt_all.1.le, htake_pos, hflat_sum_z B t.val t.isLt.le]
      have hps_start : prefixSum z σ (posOf B t + 1) = startH B t := by
        rw [prefixSum_succ z σ hlt_all.1, hps_pos, hget]
      have htake_end : ((List.finRange k).map σ).take (endOf B t) =
          ((List.finRange u).take (t.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2 := by
        have h1 : (List.finRange u).take (t.val + 1) ++ (List.finRange u).drop (t.val + 1) =
            List.finRange u := List.take_append_drop _ _
        have hflat2 : (List.finRange k).map σ =
            (((List.finRange u).take (t.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2) ++
            (((List.finRange u).drop (t.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2) := by
          rw [← hblocks_flat σ hσ0]
          conv_lhs => rw [← h1]
          rw [List.flatMap_append]
        have hlen_end :
            (((List.finRange u).take (t.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2).length =
              endOf B t := by
          rw [hflat_take B (t.val + 1) t.isLt]
          refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
        rw [hflat2, List.take_left' hlen_end]
      have hps_end : prefixSum z σ (endOf B t) = endH B t := by
        rw [hprefix_take σ (endOf B t) hlt_all.2.1, htake_end, hflat_sum_z B (t.val + 1) t.isLt]
        dsimp only [endH]
        refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
      exact ⟨hget, hps_start, hps_end⟩
    -- Build `swapPerm σ hσ0 i j : Equiv.Perm (Fin k)` from `swapGapBlocks`.
    let swapPerm (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (i j : Fin u) : Equiv.Perm (Fin k) :=
      let B' := swapGapBlocks (toBlocks σ hσ0) i j
      let L' := (List.finRange u).flatMap fun t ↦ (B' t).1 :: (B' t).2
      have hperm : L'.Perm ((List.finRange k).map σ) := by
        rw [← hblocks_flat σ hσ0]
        exact flatMap_swapGapBlocks_perm (toBlocks σ hσ0) i j
      have hlen : L'.length = k := by rw [hperm.length_eq]; simp
      have hnd : L'.Nodup := hperm.nodup_iff.mpr ((List.nodup_finRange k).map σ.injective)
      let f : Fin k → Fin k := fun idx ↦ L'[idx.val]'(by omega)
      have hf_inj : Function.Injective f := fun x y hxy ↦
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hxy)
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hswapPerm_list : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (i j : Fin u),
        (List.finRange k).map (swapPerm σ hσ0 i j) =
          (List.finRange u).flatMap fun t ↦
            (swapGapBlocks (toBlocks σ hσ0) i j t).1 ::
              (swapGapBlocks (toBlocks σ hσ0) i j t).2 := by
      intro σ hσ0 i j
      let B' := swapGapBlocks (toBlocks σ hσ0) i j
      let L' := (List.finRange u).flatMap fun t ↦ (B' t).1 :: (B' t).2
      have hperm : L'.Perm ((List.finRange k).map σ) := by
        rw [← hblocks_flat σ hσ0]
        exact flatMap_swapGapBlocks_perm (toBlocks σ hσ0) i j
      have hlen : L'.length = k := by rw [hperm.length_eq]; simp
      apply List.ext_getElem
      · rw [List.length_map, List.length_finRange]; exact hlen.symm
      · intro idx h1 h2
        simp [swapPerm]
    have hswapPerm_zero : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (i j : Fin u),
        swapPerm σ hσ0 i j 0 = m₀ := by
      intro σ hσ0 i j
      have h0_B : (toBlocks σ hσ0 ⟨0, hu0⟩).1 = m₀ := by
        have h := (hblocks_elem σ hσ0 ⟨0, hu0⟩).1
        have hpos0 : posOf (toBlocks σ hσ0) ⟨0, hu0⟩ = 0 := by
          dsimp only [posOf]
          have : (Finset.univ.filter fun s : Fin u ↦ s.val < 0) = ∅ := by ext s; simp
          rw [this, Finset.sum_empty]
        have heq : (⟨posOf (toBlocks σ hσ0) ⟨0, hu0⟩, (hposOf_lt σ hσ0 ⟨0, hu0⟩).1⟩ : Fin k) = 0 :=
          Fin.ext hpos0
        rw [heq, hσ0] at h
        exact h.symm
      have hlist := hswapPerm_list σ hσ0 i j
      have hfr : List.finRange u = ⟨0, hu0⟩ :: (List.finRange u).tail := by
        cases h : List.finRange u with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons a as =>
          have ha : a = ⟨0, hu0⟩ := by
            have := congrArg (fun l ↦ l[0]?) h
            rw [List.getElem?_eq_getElem (by simp [hu0])] at this
            simp only [List.getElem_finRange, List.getElem?_cons_zero, Option.some.injEq] at this
            exact this.symm
          simp [ha]
      have hget : ((List.finRange k).map (swapPerm σ hσ0 i j))[0]? = some m₀ := by
        rw [hlist, hfr]
        simp [swapGapBlocks, h0_B]
      rw [List.getElem?_eq_getElem (by simp; omega)] at hget
      have hget' : swapPerm σ hσ0 i j ⟨0, by omega⟩ = m₀ := by
        simpa [List.getElem_map, List.getElem_finRange] using hget
      rw [← hget']; congr 1
    have hswapPerm_blocks : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (i j : Fin u),
        toBlocks (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j) =
          swapGapBlocks (toBlocks σ hσ0) i j := by
      intro σ hσ0 i j
      let σ' := swapPerm σ hσ0 i j
      have hσ'0 := hswapPerm_zero σ hσ0 i j
      have hflat_eq :
          ((List.finRange u).map (toBlocks σ' hσ'0)).flatMap (fun p ↦ p.1 :: p.2) =
          ((List.finRange u).map (swapGapBlocks (toBlocks σ hσ0) i j)).flatMap
            (fun p ↦ p.1 :: p.2) := by
        rw [List.flatMap_map, List.flatMap_map, hblocks_flat σ' hσ'0, hswapPerm_list σ hσ0 i j]
      have hlist_eq := flatMap_mark_word_inj M _ _
        (fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
          exact hblocks_mem σ' hσ'0 t)
        (fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
          exact ⟨(hblocks_mem σ hσ0 t).1, (hblocks_mem σ hσ0 (Equiv.swap i j t)).2⟩)
        hflat_eq
      funext t
      have hget := congrArg (fun l ↦ l[t.val]?) hlist_eq
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
      simpa [List.getElem_map, List.getElem_finRange] using hget
    have hswapPerm_inv : ∀ (σ : Equiv.Perm (Fin k)) (hσ0 : σ 0 = m₀) (i j : Fin u),
        swapPerm (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j) i j = σ := by
      intro σ hσ0 i j
      have hlist : (List.finRange k).map
          (swapPerm (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j) i j) =
          (List.finRange k).map σ := by
        calc (List.finRange k).map
              (swapPerm (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j) i j)
            = (List.finRange u).flatMap fun t ↦
                (swapGapBlocks (toBlocks (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j)) i j t).1
                  :: (swapGapBlocks (toBlocks (swapPerm σ hσ0 i j)
                    (hswapPerm_zero σ hσ0 i j)) i j t).2 :=
                  hswapPerm_list (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j) i j
          _ = (List.finRange u).flatMap fun t ↦ (toBlocks σ hσ0 t).1 :: (toBlocks σ hσ0 t).2 := by
              have hfun :
                  (fun t : Fin u ↦
                    (swapGapBlocks (toBlocks (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j))
                      i j t).1 ::
                    (swapGapBlocks (toBlocks (swapPerm σ hσ0 i j) (hswapPerm_zero σ hσ0 i j))
                      i j t).2) =
                  (fun t : Fin u ↦ (toBlocks σ hσ0 t).1 :: (toBlocks σ hσ0 t).2) := by
                funext t
                rw [hswapPerm_blocks σ hσ0 i j]
                dsimp only [swapGapBlocks]
                have hsw : Equiv.swap i j (Equiv.swap i j t) = t := by
                  conv_lhs => arg 1; rw [← Equiv.symm_swap]
                  exact Equiv.symm_apply_apply (Equiv.swap i j) t
                rw [hsw]
              rw [hfun]
          _ = (List.finRange k).map σ := hblocks_flat σ hσ0
      apply Equiv.ext; intro x
      have hget := congrArg (fun l ↦ l[x.val]?) hlist
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
      simpa [List.getElem_map, List.getElem_finRange] using hget
    -- Step 2: Inject `G₀` into `S_good` (rooted permutations with an empty winning gap).
    let S_good : Finset (Equiv.Perm (Fin k)) :=
      S.filter fun σ ↦ ∃ hσ0 : σ 0 = m₀, ∃ i : Fin u,
        (toBlocks σ hσ0 i).2 = [] ∧ isWinner (toBlocks σ hσ0) i
    have hG0_le : G₀.card ≤ S_good.card := by
      refine Finset.card_le_card_of_injOn
        (fun τ ↦ τ * Equiv.addRight (τ.symm m₀)) ?_ ?_
      · intro τ hτ
        have hτm : τ ∈ G₀ := Finset.mem_coe.mp hτ
        obtain ⟨hτ0, hτlast, hneg⟩ := (Finset.mem_filter.mp hτm).2
        let σ : Equiv.Perm (Fin k) := τ * Equiv.addRight (τ.symm m₀)
        have hσ0 : σ 0 = m₀ := by simp [σ]
        let r : Fin k := -τ.symm m₀
        have hσr_eq : σ * Equiv.addRight r = τ := by
          ext x; simp [σ, r]
        have hmax : ∀ a : Fin k, a ≠ r → prefixSum z σ a.val < prefixSum z σ r.val :=
          (negative_root_iff_strict_max z hz σ r).mp (by simpa [hσr_eq] using hneg)
        have hσ_r : σ r ∈ M := by
          have : σ r = τ ⟨0, by omega⟩ := by
            have := congrArg (fun f : Equiv.Perm (Fin k) ↦ f 0) hσr_eq
            simpa using this
          rwa [this]
        have hσ_prev : σ (r - ⟨1, by omega⟩) ∈ M := by
          have : σ (r - ⟨1, by omega⟩) = τ ⟨k - 1, by omega⟩ := by
            have := congrArg (fun f : Equiv.Perm (Fin k) ↦ f ⟨k - 1, by omega⟩) hσr_eq
            have hadd : (⟨k - 1, by omega⟩ : Fin k) + r = r - ⟨1, by omega⟩ := by
              rw [add_comm, sub_eq_add_neg]; congr 1
              apply Fin.ext
              have : ((⟨k - 1, by omega⟩ : Fin k) + ⟨1, by omega⟩) = 0 := by
                apply Fin.ext; rw [Fin.val_add]; dsimp; rw [show k - 1 + 1 = k by omega]; simp
              have hneg1 := eq_neg_of_add_eq_zero_left this
              rw [hneg1]
            simpa [hadd] using this
          rwa [this]
        -- Locate the block `i : Fin u` whose mark sits at `r - 1`.
        let prev : Fin k := r - ⟨1, by omega⟩
        have hprev_in_flat : prev.val < k := prev.isLt
        have hmem_mark : ∃ i : Fin u, posOf (toBlocks σ hσ0) i = prev.val := by
          -- Every position `p` with `σ p ∈ M` is `posOf (toBlocks σ hσ0) i` for some `i`.
          have hall : ∀ p : Fin k, σ p ∈ M → ∃ i : Fin u, posOf (toBlocks σ hσ0) i = p.val := by
            intro p hp
            by_contra hnone
            push Not at hnone
            -- `p.val` must lie in the gap word of the largest `i` with `posOf i ≤ p.val`,
            -- contradicting `hblocks_mem` (all gap-word entries are `∉ M`).
            have hex : ∃ i : Fin u, posOf (toBlocks σ hσ0) i ≤ p.val ∧
                p.val < endOf (toBlocks σ hσ0) i := by
              let T := Finset.univ.filter fun i : Fin u ↦ posOf (toBlocks σ hσ0) i ≤ p.val
              have h0T : ⟨0, hu0⟩ ∈ T := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [posOf]
                have : (Finset.univ.filter fun s : Fin u ↦ s.val < 0) = ∅ := by ext s; simp
                rw [this, Finset.sum_empty]; exact Nat.zero_le _
              obtain ⟨i, hiT, hi_max⟩ := Finset.exists_max_image T Fin.val ⟨_, h0T⟩
              refine ⟨i, (Finset.mem_filter.mp hiT).2, ?_⟩
              by_cases hilast : i.val + 1 < u
              · let i' : Fin u := ⟨i.val + 1, hilast⟩
                have hend_eq : endOf (toBlocks σ hσ0) i = posOf (toBlocks σ hσ0) i' := by
                  dsimp only [endOf, posOf, i']
                  refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
                rw [hend_eq]
                by_contra hge
                push Not at hge
                have hi'T : i' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
                have := hi_max i' hi'T
                dsimp only [i'] at this; omega
              · have hend_k : endOf (toBlocks σ hσ0) i = k := by
                  rw [← hblocks_len_total σ hσ0]
                  dsimp only [endOf]
                  refine Finset.sum_congr (by ext s; have := s.isLt; simp; omega) (fun _ _ ↦ rfl)
                rw [hend_k]; exact p.isLt
            obtain ⟨i, hle_p, hlt_p⟩ := hex
            have hlt_strict : posOf (toBlocks σ hσ0) i < p.val :=
              lt_of_le_of_ne hle_p (hnone i)
            let B := toBlocks σ hσ0
            have hsplit_u : List.finRange u =
                (List.finRange u).take i.val ++ [i] ++ (List.finRange u).drop (i.val + 1) := by
              have h1 := List.take_append_drop (i.val + 1) (List.finRange u)
              have h2 : (List.finRange u).take (i.val + 1) =
                  (List.finRange u).take i.val ++ [i] := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by simp [i.isLt])]; simp
              rw [← h2, h1]
            have hflat : (List.finRange k).map σ =
                (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2) ++
                ((B i).1 :: (B i).2) ++
                (((List.finRange u).drop (i.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2) := by
              rw [← hblocks_flat σ hσ0]
              conv_lhs => rw [hsplit_u]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rfl
            have hlen_pre :
                (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2).length =
                  posOf B i := hflat_take B i.val i.isLt.le
            have hstep : endOf B i = posOf B i + (1 + (B i).2.length) := by
              dsimp only [endOf, posOf]
              have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
                  insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              rw [hle_eq, Finset.sum_insert (by simp), add_comm]
            have hidx : σ p = (B i).2[p.val - posOf B i - 1]'(by
                change posOf B i < p.val at hlt_strict
                change p.val < endOf B i at hlt_p
                omega) := by
              have h0 : ((List.finRange k).map σ)[p.val]'(by simp) = σ p := by
                simp [List.getElem_map, List.getElem_finRange]
              rw [← h0]
              have hlt_s : posOf B i < p.val := hlt_strict
              have hlt_e : p.val < endOf B i := hlt_p
              simp only [hflat, List.append_assoc]
              rw [List.getElem_append_right (by rw [hlen_pre]; omega),
                List.getElem_append_left (by simp only [List.length_cons, hlen_pre]; omega)]
              have hsub : p.val -
                  (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2).length =
                  (p.val - posOf B i - 1) + 1 := by rw [hlen_pre]; omega
              simp only [hsub, List.getElem_cons_succ]
            exact (hblocks_mem σ hσ0 i).2 (σ p) (hidx ▸ List.getElem_mem _) hp
          exact hall prev hσ_prev
        obtain ⟨i, hi_pos⟩ := hmem_mark
        have hi_empty : (toBlocks σ hσ0 i).2 = [] := by
          by_contra hne
          have hlen_pos : 0 < (toBlocks σ hσ0 i).2.length := List.length_pos_of_ne_nil hne
          have hpos_r : prev.val + 1 < k := by
            have hstep : endOf (toBlocks σ hσ0) i =
                posOf (toBlocks σ hσ0) i + (1 + (toBlocks σ hσ0 i).2.length) := by
              dsimp only [endOf, posOf]
              have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
                  insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              rw [hle_eq, Finset.sum_insert (by simp), add_comm]
            have := (hposOf_lt σ hσ0 i).2.1
            omega
          have hr_val : r.val = prev.val + 1 := by
            have h1 : prev + ⟨1, by omega⟩ = r := sub_add_cancel r ⟨1, by omega⟩
            rw [← h1, Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt hpos_r]
          let B := toBlocks σ hσ0
          have hsplit_u : List.finRange u =
              (List.finRange u).take i.val ++ [i] ++ (List.finRange u).drop (i.val + 1) := by
            have h1 := List.take_append_drop (i.val + 1) (List.finRange u)
            have h2 : (List.finRange u).take (i.val + 1) = (List.finRange u).take i.val ++ [i] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp [i.isLt])]; simp
            rw [← h2, h1]
          have hflat : (List.finRange k).map σ =
              (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2) ++
              ((B i).1 :: (B i).2) ++
              (((List.finRange u).drop (i.val + 1)).flatMap fun s ↦ (B s).1 :: (B s).2) := by
            rw [← hblocks_flat σ hσ0]
            conv_lhs => rw [hsplit_u]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rfl
          have hlen_pre :
              (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2).length =
                posOf B i := hflat_take B i.val i.isLt.le
          have hidx : σ r = (B i).2[0]'hlen_pos := by
            have h0 : ((List.finRange k).map σ)[r.val]'(by simp) = σ r := by
              simp [List.getElem_map, List.getElem_finRange]
            rw [← h0]
            have hi_pos' : posOf B i = prev.val := hi_pos
            have hlen_pos' : 0 < (B i).2.length := hlen_pos
            simp only [hflat, List.append_assoc]
            rw [List.getElem_append_right (by rw [hlen_pre]; omega),
              List.getElem_append_left (by simp only [List.length_cons, hlen_pre]; omega)]
            have hsub : r.val -
                (((List.finRange u).take i.val).flatMap fun s ↦ (B s).1 :: (B s).2).length = 1 := by
              rw [hlen_pre]; omega
            simp only [hsub, List.getElem_cons_succ]
          exact (hblocks_mem σ hσ0 i).2 (σ r) (hidx ▸ List.getElem_mem _) hσ_r
        have hps_mod : ∀ m : ℕ, m ≤ k → prefixSum z σ m = prefixSum z σ (m % k) := by
          intro m hm
          rcases lt_or_eq_of_le hm with hlt | rfl
          · rw [Nat.mod_eq_of_lt hlt]
          · rw [Nat.mod_self, prefixSum_self, Equiv.sum_comp σ z, hz, prefixSum_zero]
        have hi_start_eq : startH (toBlocks σ hσ0) i = prefixSum z σ r.val := by
          rw [← (hblocks_elem σ hσ0 i).2.1, hi_pos]
          rw [hps_mod (prev.val + 1) (by omega)]
          have hr_mod : (prev.val + 1) % k = r.val := by
            have h1 : prev + ⟨1, by omega⟩ = r := sub_add_cancel r ⟨1, by omega⟩
            simpa [Fin.val_add] using congrArg Fin.val h1
          rw [hr_mod]
        have hi_end_eq : endH (toBlocks σ hσ0) i = prefixSum z σ r.val := by
          rw [← (hblocks_elem σ hσ0 i).2.2]
          have hstep : endOf (toBlocks σ hσ0) i = posOf (toBlocks σ hσ0) i + 1 := by
            dsimp only [endOf, posOf]
            have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
                insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hle_eq, Finset.sum_insert (by simp), hi_empty]
            simp [add_comm]
          rw [hstep, (hblocks_elem σ hσ0 i).2.1, hi_start_eq]
        have hpos_inj : Function.Injective (posOf (toBlocks σ hσ0)) := by
          have hmono : StrictMono (posOf (toBlocks σ hσ0)) := by
            intro a b hab
            have hsub : (Finset.univ.filter fun s : Fin u ↦ s.val < a.val) ⊂
                (Finset.univ.filter fun s : Fin u ↦ s.val < b.val) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by simp⟩
              · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
            dsimp only [posOf]
            exact Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hab⟩) (by simp) (by omega) (fun _ _ _ ↦ Nat.zero_le _)
          exact hmono.injective
        have hi_win : isWinner (toBlocks σ hσ0) i := by
          intro t hti
          rw [hi_start_eq, hi_end_eq, max_self]
          have hst_lt : startH (toBlocks σ hσ0) t < prefixSum z σ r.val := by
            rw [← (hblocks_elem σ hσ0 t).2.1,
              hps_mod (posOf (toBlocks σ hσ0) t + 1) (by have := (hposOf_lt σ hσ0 t).1; omega)]
            exact hmax ⟨(posOf (toBlocks σ hσ0) t + 1) % k, Nat.mod_lt _ (by omega)⟩ (by
              intro hEq
              have h1 : (⟨posOf (toBlocks σ hσ0) t, (hposOf_lt σ hσ0 t).1⟩ : Fin k) +
                  ⟨1, by omega⟩ = r := by
                apply Fin.ext; simpa [Fin.val_add] using congrArg Fin.val hEq
              have h2 : (⟨posOf (toBlocks σ hσ0) t, (hposOf_lt σ hσ0 t).1⟩ : Fin k) = prev := by
                dsimp only [prev]; rw [← h1, add_sub_cancel_right]
              exact hti (hpos_inj (by rw [hi_pos]; exact congrArg Fin.val h2)))
          have hen_lt : endH (toBlocks σ hσ0) t < prefixSum z σ r.val := by
            rw [← (hblocks_elem σ hσ0 t).2.2,
              hps_mod (endOf (toBlocks σ hσ0) t) (hposOf_lt σ hσ0 t).2.1]
            exact hmax ⟨endOf (toBlocks σ hσ0) t % k, Nat.mod_lt _ (by omega)⟩ (by
              intro hEq
              by_cases htlast : t.val + 1 < u
              · let t' : Fin u := ⟨t.val + 1, htlast⟩
                have hend_eq : endOf (toBlocks σ hσ0) t = posOf (toBlocks σ hσ0) t' := by
                  dsimp only [endOf, posOf, t']
                  refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
                have ht'_lt := (hposOf_lt σ hσ0 t').1
                have hval : posOf (toBlocks σ hσ0) t' = r.val := by
                  have := congrArg Fin.val hEq
                  dsimp only at this
                  rw [hend_eq, Nat.mod_eq_of_lt ht'_lt] at this
                  exact this
                have hi_next : ∃ hil : i.val + 1 < u,
                    posOf (toBlocks σ hσ0) ⟨i.val + 1, hil⟩ = r.val := by
                  by_cases hil : i.val + 1 < u
                  · refine ⟨hil, ?_⟩
                    have h1 : endOf (toBlocks σ hσ0) i =
                        posOf (toBlocks σ hσ0) ⟨i.val + 1, hil⟩ := by
                      dsimp only [endOf, posOf]
                      refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
                    have h2 : endOf (toBlocks σ hσ0) i = posOf (toBlocks σ hσ0) i + 1 := by
                      dsimp only [endOf, posOf]
                      have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
                          insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
                        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_insert, Fin.ext_iff]; omega
                      rw [hle_eq, Finset.sum_insert (by simp), hi_empty]; simp [add_comm]
                    have hlt_k : prev.val + 1 < k := by
                      have := (hposOf_lt σ hσ0 ⟨i.val + 1, hil⟩).1; omega
                    have h3 : r.val = prev.val + 1 := by
                      have hadd : prev + ⟨1, by omega⟩ = r := sub_add_cancel r ⟨1, by omega⟩
                      rw [← hadd, Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt hlt_k]
                    omega
                  · exfalso
                    have htot : endOf (toBlocks σ hσ0) i = k := by
                      rw [← hblocks_len_total σ hσ0]
                      dsimp only [endOf]
                      refine Finset.sum_congr
                        (by ext s; have := s.isLt; simp; omega) (fun _ _ ↦ rfl)
                    have h2 : endOf (toBlocks σ hσ0) i = posOf (toBlocks σ hσ0) i + 1 := by
                      dsimp only [endOf, posOf]
                      have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ i.val) =
                          insert i (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) := by
                        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_insert, Fin.ext_iff]; omega
                      rw [hle_eq, Finset.sum_insert (by simp), hi_empty]; simp [add_comm]
                    have hr0 : r.val = 0 := by
                      have hadd : prev + ⟨1, by omega⟩ = r := sub_add_cancel r ⟨1, by omega⟩
                      rw [← hadd, Fin.val_add]; dsimp; rw [show prev.val + 1 = k by omega]; simp
                    have hpos0 : posOf (toBlocks σ hσ0) ⟨0, hu0⟩ = 0 := by
                      dsimp only [posOf]
                      have : (Finset.univ.filter fun s : Fin u ↦ s.val < 0) = ∅ := by ext s; simp
                      rw [this, Finset.sum_empty]
                    have : t' = ⟨0, hu0⟩ := hpos_inj (by rw [hval, hr0, hpos0])
                    have := congrArg Fin.val this; dsimp [t'] at this; omega
                obtain ⟨hil, hi_next_eq⟩ := hi_next
                have : t' = ⟨i.val + 1, hil⟩ := hpos_inj (hval.trans hi_next_eq.symm)
                have := congrArg Fin.val this; dsimp [t'] at this
                exact hti (Fin.ext (by omega))
              · have htot : endOf (toBlocks σ hσ0) t = k := by
                  rw [← hblocks_len_total σ hσ0]
                  dsimp only [endOf]
                  refine Finset.sum_congr (by ext s; have := s.isLt; simp; omega) (fun _ _ ↦ rfl)
                have hr0 : r.val = 0 := by
                  have := congrArg Fin.val hEq
                  simpa [htot] using this.symm
                have hprev_last : prev.val = k - 1 := by
                  have hadd : prev + ⟨1, by omega⟩ = r := sub_add_cancel r ⟨1, by omega⟩
                  have := congrArg Fin.val hadd
                  rw [hr0, Fin.val_add] at this; dsimp at this
                  have hp : prev.val < k := prev.isLt
                  by_cases hlt1 : prev.val + 1 < k
                  · rw [Nat.mod_eq_of_lt hlt1] at this; omega
                  · omega
                have hi_last : i.val + 1 = u := by
                  by_contra hlt_i
                  have hil : i.val + 1 < u := by have := i.isLt; omega
                  have h1 : posOf (toBlocks σ hσ0) i < posOf (toBlocks σ hσ0) ⟨i.val + 1, hil⟩ := by
                    have hsub : (Finset.univ.filter fun s : Fin u ↦ s.val < i.val) ⊂
                        (Finset.univ.filter fun s : Fin u ↦ s.val < i.val + 1) := by
                      rw [Finset.ssubset_iff_of_subset]
                      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp⟩
                      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                        omega
                    dsimp only [posOf]
                    exact Finset.sum_lt_sum_of_subset hsub.subset
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i.val⟩) (by simp)
                      (Nat.add_pos_left Nat.one_pos _) (fun _ _ _ ↦ Nat.zero_le _)
                  have h2 := (hposOf_lt σ hσ0 ⟨i.val + 1, hil⟩).1
                  omega
                have htu : t.val < u := t.isLt
                exact hti (Fin.ext (by omega)))
          exact ⟨hst_lt, hen_lt⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0⟩, hσ0, i, hi_empty, hi_win⟩)
      · intro τ₁ hτ₁ τ₂ hτ₂ hEq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ₁)).2.2.2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ₂)).2.2.2
        let σ := τ₁ * Equiv.addRight (τ₁.symm m₀)
        have hσ1 : σ * Equiv.addRight (-τ₁.symm m₀) = τ₁ := by ext x; simp [σ]
        have hσ2 : σ * Equiv.addRight (-τ₂.symm m₀) = τ₂ := by ext x; simp [σ, hEq]
        have hr_eq : -τ₁.symm m₀ = -τ₂.symm m₀ :=
          negative_cyclic_root_unique z hz σ _ _ (by simpa [hσ1] using h1) (by simpa [hσ2] using h2)
        have hm_eq : τ₁.symm m₀ = τ₂.symm m₀ := neg_inj.mp hr_eq
        have hEq' : τ₁ * Equiv.addRight (τ₁.symm m₀) = τ₂ * Equiv.addRight (τ₂.symm m₀) := hEq
        rw [hm_eq] at hEq'
        exact mul_right_cancel hEq'
    -- Step 3: Double counting via `swapPerm`: `S_good.card * u ≤ T.card = u * (u - 1) * (k - 2)!`.
    let T : Finset (Equiv.Perm (Fin k) × Fin k) := Finset.univ.filter fun x ↦
      x.1 0 = m₀ ∧ x.1 x.2 ∈ M ∧ x.1 (x.2 + ⟨1, by omega⟩) ∈ M
    have hdouble : (S_good ×ˢ (Finset.univ : Finset (Fin u))).card ≤ T.card := by
      let mapPair : Equiv.Perm (Fin k) × Fin u → Equiv.Perm (Fin k) × Fin k := fun ⟨σ, j⟩ ↦
        if h : σ ∈ S_good then
          let hσ0 : σ 0 = m₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          let i : Fin u := Classical.choose ((Finset.mem_filter.mp h).2.2)
          let σ' := swapPerm σ hσ0 i j
          let hσ'0 := hswapPerm_zero σ hσ0 i j
          (σ', ⟨posOf (toBlocks σ' hσ'0) j, (hposOf_lt σ' hσ'0 j).1⟩)
        else (1, 0)
      refine Finset.card_le_card_of_injOn mapPair ?_ ?_
      · rintro ⟨σ, j⟩ hmem
        have hσ : σ ∈ S_good := (Finset.mem_product.mp (Finset.mem_coe.mp hmem)).1
        have hσ0 : σ 0 = m₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        let i : Fin u := Classical.choose ((Finset.mem_filter.mp hσ).2.2)
        have hi_spec : (toBlocks σ hσ0 i).2 = [] ∧ isWinner (toBlocks σ hσ0) i :=
          Classical.choose_spec ((Finset.mem_filter.mp hσ).2.2)
        let σ' := swapPerm σ hσ0 i j
        have hσ'0 := hswapPerm_zero σ hσ0 i j
        have hB' : toBlocks σ' hσ'0 = swapGapBlocks (toBlocks σ hσ0) i j :=
          hswapPerm_blocks σ hσ0 i j
        have hj_empty : (toBlocks σ' hσ'0 j).2 = [] := by
          rw [hB']; simp [swapGapBlocks, hi_spec.1]
        let p : Fin k := ⟨posOf (toBlocks σ' hσ'0) j, (hposOf_lt σ' hσ'0 j).1⟩
        have hmp : mapPair (σ, j) = (σ', p) := by simp [mapPair, hσ, i, σ', p]
        rw [Finset.mem_coe, hmp]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'0, ?_, ?_⟩
        · rw [(hblocks_elem σ' hσ'0 j).1]
          exact (hblocks_mem σ' hσ'0 j).1
        · have hend_j : endOf (toBlocks σ' hσ'0) j = p.val + 1 := by
            dsimp only [endOf, p, posOf]
            have hle_eq : (Finset.univ.filter fun s : Fin u ↦ s.val ≤ j.val) =
                insert j (Finset.univ.filter fun s : Fin u ↦ s.val < j.val) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hle_eq, Finset.sum_insert (by simp), hj_empty]; simp [add_comm]
          by_cases hjlast : j.val + 1 < u
          · let j' : Fin u := ⟨j.val + 1, hjlast⟩
            have hpos_j' : posOf (toBlocks σ' hσ'0) j' = p.val + 1 := by
              rw [← hend_j]
              dsimp only [endOf, posOf, j']
              refine Finset.sum_congr (by ext s; simp) (fun _ _ ↦ rfl)
            have hp1_lt : p.val + 1 < k := by rw [← hpos_j']; exact (hposOf_lt σ' hσ'0 j').1
            have hp_succ : p + ⟨1, by omega⟩ =
                ⟨posOf (toBlocks σ' hσ'0) j', (hposOf_lt σ' hσ'0 j').1⟩ := by
              apply Fin.ext; rw [Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt hp1_lt, hpos_j']
            rw [hp_succ, (hblocks_elem σ' hσ'0 j').1]
            exact (hblocks_mem σ' hσ'0 j').1
          · have htot : endOf (toBlocks σ' hσ'0) j = k := by
              rw [← hblocks_len_total σ' hσ'0]
              dsimp only [endOf]
              refine Finset.sum_congr (by ext s; have := s.isLt; simp; omega) (fun _ _ ↦ rfl)
            have hp_succ : p + ⟨1, by omega⟩ = 0 := by
              apply Fin.ext; rw [Fin.val_add]; dsimp; rw [show p.val + 1 = k by omega]; simp
            rw [hp_succ, hσ'0]
            exact hm₀
      · rintro ⟨σ₁, j₁⟩ h1 ⟨σ₂, j₂⟩ h2 hEq
        have hσ₁ : σ₁ ∈ S_good := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
        have hσ₂ : σ₂ ∈ S_good := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1
        have hσ₁0 : σ₁ 0 = m₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₁).1).2
        have hσ₂0 : σ₂ 0 = m₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₂).1).2
        let i₁ : Fin u := Classical.choose ((Finset.mem_filter.mp hσ₁).2.2)
        let i₂ : Fin u := Classical.choose ((Finset.mem_filter.mp hσ₂).2.2)
        have hi₁ := Classical.choose_spec ((Finset.mem_filter.mp hσ₁).2.2)
        have hi₂ := Classical.choose_spec ((Finset.mem_filter.mp hσ₂).2.2)
        simp only [mapPair, hσ₁, hσ₂, ↓reduceDIte, Prod.mk.injEq] at hEq
        obtain ⟨hσ', hp'⟩ := hEq
        have hσ'0 := hswapPerm_zero σ₁ hσ₁0 i₁ j₁
        have htoBlocks_congr : ∀ {a b : Equiv.Perm (Fin k)} (ha : a 0 = m₀) (hb : b 0 = m₀),
            a = b → toBlocks a ha = toBlocks b hb := by
          intro a b ha hb hab; subst hab; rfl
        have hB_eq : toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0 =
            toBlocks (swapPerm σ₂ hσ₂0 i₂ j₂) (hswapPerm_zero σ₂ hσ₂0 i₂ j₂) :=
          htoBlocks_congr hσ'0 (hswapPerm_zero σ₂ hσ₂0 i₂ j₂) hσ'
        -- Recover `j₁ = j₂` from strict monotonicity of `posOf` on `σ'`.
        have hj_eq : j₁ = j₂ := by
          have hpos_eq : posOf (toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0) j₁ =
              posOf (toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0) j₂ := by
            have hv := congrArg Fin.val hp'
            dsimp only at hv
            rw [← hB_eq] at hv
            exact hv
          have hmono : StrictMono (posOf (toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0)) := by
            intro a b hab
            have hsub : (Finset.univ.filter fun s : Fin u ↦ s.val < a.val) ⊂
                (Finset.univ.filter fun s : Fin u ↦ s.val < b.val) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by simp⟩
              · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
            dsimp only [posOf]
            exact Finset.sum_lt_sum_of_subset hsub.subset
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) (by simp)
              (Nat.add_pos_left Nat.one_pos _) (fun _ _ _ ↦ Nat.zero_le _)
          exact hmono.injective hpos_eq
        -- Recover `i₁ = i₂` from uniqueness of the winning gap of `σ'`.
        have hi_eq : i₁ = i₂ := by
          have hw1 : isWinner (toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0) i₁ := by
            rw [hswapPerm_blocks σ₁ hσ₁0 i₁ j₁]
            exact hswap_winner (toBlocks σ₁ hσ₁0) i₁ j₁ hi₁.1 hi₁.2
          have hw2 : isWinner (toBlocks (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0) i₂ := by
            rw [hB_eq, hswapPerm_blocks σ₂ hσ₂0 i₂ j₂]
            exact hswap_winner (toBlocks σ₂ hσ₂0) i₂ j₂ hi₂.1 hi₂.2
          exact hwinner_unique _ i₁ i₂ hw1 hw2
        -- Invert `swapPerm` to recover `σ₁ = σ₂`.
        have hσ_eq : σ₁ = σ₂ := by
          rw [← hswapPerm_inv σ₁ hσ₁0 i₁ j₁, ← hswapPerm_inv σ₂ hσ₂0 i₂ j₂]
          have h1' := hswapPerm_list (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0 i₁ j₁
          have h2' :=
            hswapPerm_list (swapPerm σ₂ hσ₂0 i₂ j₂) (hswapPerm_zero σ₂ hσ₂0 i₂ j₂) i₂ j₂
          have hlist_eq :
              (List.finRange k).map (swapPerm (swapPerm σ₁ hσ₁0 i₁ j₁) hσ'0 i₁ j₁) =
              (List.finRange k).map
                (swapPerm (swapPerm σ₂ hσ₂0 i₂ j₂) (hswapPerm_zero σ₂ hσ₂0 i₂ j₂) i₂ j₂) := by
            rw [h1', h2', hB_eq, hi_eq, hj_eq]
          apply Equiv.ext; intro x
          have hget := congrArg (fun l ↦ l[x.val]?) hlist_eq
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
          simpa [List.getElem_map, List.getElem_finRange] using hget
        exact Prod.ext hσ_eq hj_eq
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hdouble
    have hT_card : T.card = u * (u - 1) * (k - 2).factorial := card_rooted_mark_adj hk M hm₀
    rw [hT_card, mul_assoc] at hdouble
    have hS_le : S_good.card ≤ (u - 1) * (k - 2).factorial := by
      have : u * S_good.card ≤ u * ((u - 1) * (k - 2).factorial) := by
        simpa [mul_comm] using hdouble
      exact Nat.le_of_mul_le_mul_left this hu0
    exact le_trans hG0_le hS_le

/-- Cardinality of `S.offDiag` as `S.card * (S.card - 1)`. -/
private lemma offDiag_card_eq_mul_pred {α : Type*} (S : Finset α) :
    S.offDiag.card = S.card * (S.card - 1) := by
  rw [Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ m =>
    simp [Nat.mul_succ]

/-- Subset-intersection first moment:
`∑_{|S|=k} |S ∩ M₀| = |M₀| * C(n - 1, k - 1)`. -/
lemma sum_powersetCard_inter_card {n k : ℕ} (hk1 : 1 ≤ k) (M₀ : Finset (Fin n)) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (S ∩ M₀).card =
      M₀.card * (n - 1).choose (k - 1) := by
  classical
  have h1 :
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (S ∩ M₀).card =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ a ∈ M₀, if a ∈ S then 1 else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp [Finset.mem_inter, and_comm]
  rw [h1, Finset.sum_comm]
  have hfiber : ∀ a ∈ M₀,
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        if a ∈ S then 1 else 0) = (n - 1).choose (k - 1) := by
    intro a _
    rw [← Finset.card_filter]
    have hbij :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S ↦ a ∈ S)).card =
          (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin n)).erase a)).card := by
      refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, haS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSp
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem haS, hScard]
      · intro S₁ hS₁ S₂ hS₂ heq
        have ha₁ := (Finset.mem_filter.mp hS₁).2
        have ha₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self a T⟩, Finset.erase_insert haT⟩
        rw [Finset.card_insert_of_notMem haT, hTcard]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Subset-intersection falling second moment:
`∑_{|S|=k} |S ∩ M₀| (|S ∩ M₀| - 1) = |M₀| (|M₀| - 1) C(n - 2, k - 2)`. -/
lemma sum_powersetCard_inter_card_falling2 {n k : ℕ} (hk2 : 2 ≤ k) (M₀ : Finset (Fin n)) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (S ∩ M₀).card * ((S ∩ M₀).card - 1) =
      M₀.card * (M₀.card - 1) * (n - 2).choose (k - 2) := by
  classical
  have h1 :
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (S ∩ M₀).card * ((S ∩ M₀).card - 1) =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ ab ∈ M₀.offDiag, if ab.1 ∈ S ∧ ab.2 ∈ S then 1 else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.card_filter]
    have heq : (M₀.offDiag.filter fun ab ↦ ab.1 ∈ S ∧ ab.2 ∈ S) = (S ∩ M₀).offDiag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]
      tauto
    rw [heq, offDiag_card_eq_mul_pred]
  rw [h1, Finset.sum_comm]
  have hfiber : ∀ ab ∈ M₀.offDiag,
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        if ab.1 ∈ S ∧ ab.2 ∈ S then 1 else 0) = (n - 2).choose (k - 2) := by
    intro ab hab
    have hab_ne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
    rw [← Finset.card_filter]
    let Rem : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase ab.1).erase ab.2
    have hbij :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
          (fun S ↦ ab.1 ∈ S ∧ ab.2 ∈ S)).card =
          (Finset.powersetCard (k - 2) Rem).card := by
      refine Finset.card_bij (fun S _ ↦ (S.erase ab.1).erase ab.2) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, haS, hbS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSp
        have hbS' : ab.2 ∈ S.erase ab.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, Finset.mem_univ _⟩⟩
        · rw [Finset.card_erase_of_mem hbS', Finset.card_erase_of_mem haS, hScard]
          omega
      · intro S₁ hS₁ S₂ hS₂ heq
        obtain ⟨_, ha₁, hb₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨_, ha₂, hb₂⟩ := Finset.mem_filter.mp hS₂
        have hb₁' : ab.2 ∈ S₁.erase ab.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hb₁⟩
        have hb₂' : ab.2 ∈ S₂.erase ab.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hb₂⟩
        have h2 : S₁.erase ab.1 = S₂.erase ab.1 := by
          rw [← Finset.insert_erase hb₁', ← Finset.insert_erase hb₂', heq]
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, h2]
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have hbT : ab.2 ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        have haT : ab.1 ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
        have haT' : ab.1 ∉ insert ab.2 T := by
          simp [Finset.mem_insert, hab_ne, haT]
        refine ⟨insert ab.1 (insert ab.2 T), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem haT', Finset.card_insert_of_notMem hbT, hTcard]
          omega
        · rw [Finset.erase_insert haT', Finset.erase_insert hbT]
    have hb_in : ab.2 ∈ (Finset.univ : Finset (Fin n)).erase ab.1 :=
      Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ _⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hb_in,
      Finset.card_erase_of_mem (Finset.mem_univ ab.1), Finset.card_univ, Fintype.card_fin]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, offDiag_card_eq_mul_pred]

/-- Shifted harmonic sum `∑_{k=2}^{n-1} 1 / (n - k) = H_{n - 2}`. -/
private lemma sum_Ico_inv_sub_eq_harmonicSum {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) = harmonicSum (n - 2) := by
  unfold harmonicSum
  refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := Finset.mem_Ico.mp hk₁
    have h2 := Finset.mem_Ico.mp hk₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    congr 1
    have : n - k = (n - k - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast
    ring

/-- Partial-fraction sum `∑_{k=2}^{n-1} 1 / ((k - 1)(n - k)) = 2 H_{n - 2} / (n - 1)`. -/
private lemma sum_Ico_inv_prod_eq_harmonicSum {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Ico 2 n,
        (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) =
      2 * harmonicSum (n - 2) / ((n : ℝ) - 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpf : ∀ k ∈ Finset.Ico 2 n,
      (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) =
        (1 / ((n : ℝ) - 1)) *
          ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + (1 : ℝ) / ((n - k : ℕ) : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    have hsum : ((k - 1 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1 : (k - 1) + (n - k) + 1 = n := by omega
      have h2 : (((k - 1) + (n - k) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    field_simp [hn1.ne', hk1_pos.ne', hnk_pos.ne']
    linarith
  rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Ico_inv_sub_eq_harmonicSum hn]
  have hleft : ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) = harmonicSum (n - 2) := by
    unfold harmonicSum
    refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      congr 1
      have : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [this]
      push_cast
      ring
  rw [hleft]
  ring

/-- `finRotate n x = x + 1` in `Fin n` for `n ≥ 2`. -/
lemma finRotate_eq_add_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    finRotate n x = x + ⟨1, by omega⟩ := by
  rcases n with _ | m
  · omega
  · ext
    rw [coe_finRotate, Fin.val_add]
    split_ifs with hlast
    · rw [hlast, Fin.val_last]; simp
    · have hx : x.val < m := by
        have := x.isLt
        have : x.val ≠ m := fun h ↦ hlast (Fin.ext h)
        omega
      exact (Nat.mod_eq_of_lt (show x.val + 1 < m + 1 by omega)).symm

/-- Shifted waypoint displacement along a cyclically shifted walk. -/
lemma waypoint_shift_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (p : Fin n) (j : ℕ) (hj : j < n) :
    s.waypoint π ((p + ⟨j, hj⟩ : Fin n).val) - s.waypoint π p.val =
      s.waypoint (π * Equiv.addRight p) j := by
  have hstep_fwd : ∀ x : Fin n,
      s.waypoint π (finRotate n x).val - s.waypoint π x.val = s.steps (π x) := fun x ↦ by
    rcases n with _ | m
    · omega
    · rw [coe_finRotate]
      split_ifs with hlast
      · have h1 := s.waypoint_succ π x
        rw [hlast, Fin.val_last] at h1 ⊢
        rw [s.waypoint_zero, ← s.waypoint_self π, h1, add_sub_cancel_left]
      · exact s.waypoint_succ_sub π x
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin n) = 0 := rfl
    rw [h0, add_zero, sub_self, s.waypoint_zero]
  | succ j ih =>
    have h1 : p + ⟨j + 1, hj⟩ = finRotate n (p + ⟨j, by omega⟩) := by
      rw [finRotate_eq_add_one hn, add_assoc]
      congr 1
      ext
      rw [Fin.val_add]
      exact (Nat.mod_eq_of_lt hj).symm
    have h2 := hstep_fwd (p + ⟨j, by omega⟩)
    rw [← h1] at h2
    have h3 := ih (by omega)
    have h4 := s.waypoint_succ (π * Equiv.addRight p) ⟨j, by omega⟩
    have h5 : (π * Equiv.addRight p) ⟨j, by omega⟩ = π (p + ⟨j, by omega⟩) := by
      simp [Equiv.Perm.mul_apply, add_comm]
    rw [h5] at h4
    rw [h4, ← h3, ← h2]
    abel

/-- Supporting chord predicate at start vertex `p`, forward arc shift `k : Fin n`, and side. -/
def HasSupportingChordAt {n : ℕ} (s : StepList n) (d' : ℕ) (side : Bool)
    (p k : Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
  (π p).val < d' ∧
  (π ((finRotate n)⁻¹ (p + k))).val < d' ∧
  ∀ j : Fin n, j ≠ p → j ≠ p + k →
    (if side then (-1 : ℝ) else 1) *
      det2 (s.waypoint π (p + k).val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val) < 0

/-- Cyclic shift invariance of `HasSupportingChordAt` in the starting vertex `p`. -/
lemma hasSupportingChordAt_iff_shift {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : StepList n)
    (d' : ℕ) (side : Bool) (p k : Fin n) (π : Equiv.Perm (Fin n)) :
    HasSupportingChordAt s d' side p k π ↔
      HasSupportingChordAt s d' side 0 k (π * Equiv.addRight p) := by
  have hrot_inv : ∀ x : Fin n, (finRotate n)⁻¹ x = x - ⟨1, by omega⟩ := fun x ↦ by
    apply (finRotate n).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one hn, sub_add_cancel]
  have hwp_k : s.waypoint π (p + k).val - s.waypoint π p.val =
      s.waypoint (π * Equiv.addRight p) (0 + k).val -
        s.waypoint (π * Equiv.addRight p) (0 : Fin n).val := by
    rw [zero_add, Fin.val_zero, s.waypoint_zero, sub_zero]
    exact waypoint_shift_sub hn s π p k.val k.isLt
  have hfirst : (π * Equiv.addRight p) 0 = π p := by
    simp [Equiv.Perm.mul_apply]
  have hlast : (π * Equiv.addRight p) ((finRotate n)⁻¹ (0 + k)) =
      π ((finRotate n)⁻¹ (p + k)) := by
    change π ((finRotate n)⁻¹ (0 + k) + p) = π ((finRotate n)⁻¹ (p + k))
    rw [hrot_inv, hrot_inv, zero_add]
    congr 1
    abel
  unfold HasSupportingChordAt
  rw [hfirst, hlast, ← hwp_k]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h j hj0 hjk
    have hwp_j :
        s.waypoint (π * Equiv.addRight p) j.val -
          s.waypoint (π * Equiv.addRight p) (0 : Fin n).val =
        s.waypoint π (p + j).val - s.waypoint π p.val := by
      rw [Fin.val_zero, s.waypoint_zero, sub_zero]
      exact (waypoint_shift_sub hn s π p j.val j.isLt).symm
    rw [hwp_j]
    refine h (p + j) ?_ ?_
    · intro heq; apply hj0; exact add_left_cancel (heq.trans (add_zero p).symm)
    · intro heq; apply hjk; rw [zero_add]; exact add_left_cancel heq
  · intro h j hjp hjpk
    let t : Fin n := j - p
    have htj : p + t = j := add_sub_cancel p j
    have ht0 : t ≠ 0 := fun heq ↦ hjp (by rw [← htj, heq, add_zero])
    have htk : t ≠ 0 + k := fun heq ↦ hjpk (by rw [← htj, heq, zero_add])
    have hwp_t :
        s.waypoint π j.val - s.waypoint π p.val =
          s.waypoint (π * Equiv.addRight p) t.val -
            s.waypoint (π * Equiv.addRight p) (0 : Fin n).val := by
      rw [Fin.val_zero, s.waypoint_zero, sub_zero, ← htj]
      exact waypoint_shift_sub hn s π p t.val t.isLt
    rw [hwp_t]
    exact h t ht0 htk

open Classical in
/-- Counting `k = 1` supporting-chord permutations at start vertex `0`. -/
lemma card_supportingChord_one_le {n d' : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n)
    (side : Bool) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      HasSupportingChordAt s d' side 0 ⟨1, by omega⟩ π).card ≤
      d' * (n - 2).factorial := by
  classical
  let sgn : ℝ := if side then -1 else 1
  let M₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hM₀_le : M₀.card ≤ d' := by
    have : M₀.card ≤ (Finset.range d').card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val) ?_ ?_
      · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp
          (Finset.mem_coe.mp hi)).2)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
    simpa using this
  let F : Fin n → Finset (Equiv.Perm (Fin n)) := fun a ↦
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      π 0 = a ∧ HasSupportingChordAt s d' side 0 ⟨1, by omega⟩ π
  have hpart :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        HasSupportingChordAt s d' side 0 ⟨1, by omega⟩ π).card =
      ∑ a ∈ M₀, (F a).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [F, M₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨π 0, h.1, rfl, h⟩
      · rintro ⟨a, _, _, h⟩; exact h
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hpart]
  have hfiber : ∀ a ∈ M₀, (F a).card ≤ (n - 2).factorial := by
    intro a _
    let Rem : Finset (Fin n) := Finset.univ.erase a
    have hRem_card : Rem.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    let eR : Fin (n - 1) ≃ Rem :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRem_card])).symm
    let w : Plane := s.steps a
    let uVec : Fin (n - 1) → ℝ := fun i ↦ sgn * det2 w (s.steps (eR i).val)
    have hu_sum : ∑ i : Fin (n - 1), uVec i = 0 := by
      have h1 : ∑ i : Fin (n - 1), uVec i =
          sgn * det2 w (∑ i : Fin (n - 1), s.steps (eR i).val) := by
        simp only [uVec, ← Finset.mul_sum]
        congr 1
        change ∑ i : Fin (n - 1), det2Linear w (s.steps (eR i).val) =
          det2Linear w (∑ i : Fin (n - 1), s.steps (eR i).val)
        rw [map_sum]
      have h2 : ∑ i : Fin (n - 1), s.steps (eR i).val = -w := by
        have hs1 : ∑ i : Fin (n - 1), s.steps (eR i).val = ∑ j ∈ Rem, s.steps j := by
          rw [← Finset.sum_coe_sort Rem]
          exact Fintype.sum_equiv eR (fun i ↦ s.steps (eR i).val)
            (fun j : Rem ↦ s.steps j.val) (fun _ ↦ rfl)
        rw [hs1]
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) s.steps
          (Finset.mem_univ a)
        rw [s.sum_eq_zero] at hadd
        exact eq_neg_of_add_eq_zero_right hadd
      have hdet0 : det2 w (-w) = 0 := by simp [det2]; ring
      rw [h1, h2, hdet0, mul_zero]
    let toPerm : (π : Equiv.Perm (Fin n)) → π ∈ F a → Equiv.Perm (Fin (n - 1)) := fun π hπ ↦
      let hπa : π 0 = a := (Finset.mem_filter.mp hπ).2.1
      let f : Fin (n - 1) → Fin (n - 1) := fun i ↦
        eR.symm ⟨π ⟨i.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have h' := π.injective (h.trans hπa.symm)
          have := congrArg Fin.val h'; simp at this, Finset.mem_univ _⟩⟩
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        have h1 := congrArg (fun t ↦ (eR t).val) hij
        simp only [f, Equiv.apply_symm_apply] at h1
        have h2 := π.injective h1
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hcard_le : (F a).card ≤
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n - 1)) ↦
          ∀ j : ℕ, 0 < j → j < n - 1 → prefixSum uVec σ j < 0).card := by
      refine Finset.card_le_card_of_injOn
        (fun π ↦ if h : π ∈ F a then toPerm π h else 1) ?_ ?_
      · intro π hπ
        have hπm : π ∈ F a := Finset.mem_coe.mp hπ
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [hπm, dite_true]
        have hπa : π 0 = a := (Finset.mem_filter.mp hπm).2.1
        have hsc := (Finset.mem_filter.mp hπm).2.2.2.2
        have hwp1 : s.waypoint π (0 + ⟨1, by omega⟩ : Fin n).val -
            s.waypoint π (0 : Fin n).val = w := by
          rw [zero_add, Fin.val_zero, s.waypoint_zero, sub_zero]
          have := s.waypoint_succ π 0
          simp only [Fin.val_zero, s.waypoint_zero, zero_add, hπa] at this
          exact this
        intro j hj0 hjn
        have hps_eq : ∀ t : ℕ, t ≤ n - 1 →
            prefixSum uVec (toPerm π hπm) t =
              sgn * det2 w (s.waypoint π (t + 1) - w) := by
          intro t
          induction t with
          | zero =>
            intro _
            rw [prefixSum_zero]
            have h1 := s.waypoint_succ π 0
            simp only [Fin.val_zero, s.waypoint_zero, zero_add, hπa] at h1
            rw [h1, sub_self]
            simp [det2]
          | succ t ih =>
            intro ht
            rw [prefixSum_succ uVec (toPerm π hπm) (j := t) (by omega), ih (by omega)]
            have hstep : uVec (toPerm π hπm ⟨t, by omega⟩) =
                sgn * det2 w (s.steps (π ⟨t + 1, by omega⟩)) := by
              change sgn * det2 w (s.steps (eR (eR.symm ⟨π ⟨t + 1, by omega⟩, _⟩)).val) = _
              rw [Equiv.apply_symm_apply]
            have hwp_s := s.waypoint_succ π ⟨t + 1, by omega⟩
            rw [hstep, hwp_s]
            have hlin : det2 w (s.waypoint π (t + 1) - w) +
                det2 w (s.steps (π ⟨t + 1, by omega⟩)) =
                det2 w (s.waypoint π (t + 1) + s.steps (π ⟨t + 1, by omega⟩) - w) := by
              change det2Linear w (s.waypoint π (t + 1) - w) +
                det2Linear w (s.steps (π ⟨t + 1, by omega⟩)) =
                det2Linear w (s.waypoint π (t + 1) + s.steps (π ⟨t + 1, by omega⟩) - w)
              rw [← map_add]
              congr 1; abel
            rw [← mul_add, hlin]
        rw [hps_eq j (by omega)]
        have hdetw : det2 w (s.waypoint π (j + 1) - w) = det2 w (s.waypoint π (j + 1)) := by
          change det2Linear w (s.waypoint π (j + 1) - w) = det2Linear w (s.waypoint π (j + 1))
          rw [map_sub]
          have : det2Linear w w = 0 := by simp [det2Linear, det2]; ring
          linarith
        rw [hdetw]
        let v : Fin n := ⟨j + 1, by omega⟩
        have hv0 : v ≠ 0 := by intro h; have := congrArg Fin.val h; simp [v] at this
        have hv1 : v ≠ 0 + ⟨1, by omega⟩ := by
          intro h; rw [zero_add] at h
          have := congrArg Fin.val h; dsimp [v] at this; omega
        have hlt := hsc v hv0 hv1
        rw [hwp1, Fin.val_zero, s.waypoint_zero, sub_zero] at hlt
        exact hlt
      · intro π₁ hπ₁ π₂ hπ₂ heq
        have hπ₁m : π₁ ∈ F a := Finset.mem_coe.mp hπ₁
        have hπ₂m : π₂ ∈ F a := Finset.mem_coe.mp hπ₂
        simp only [hπ₁m, hπ₂m, dite_true] at heq
        have h1 := (Finset.mem_filter.mp hπ₁m).2.1
        have h2 := (Finset.mem_filter.mp hπ₂m).2.1
        ext j
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          rw [hj, h1, h2]
        · let i : Fin (n - 1) := ⟨j.val - 1, by omega⟩
          have hi := congrArg (fun σ : Equiv.Perm (Fin (n - 1)) ↦ (eR (σ i)).val) heq
          have hto1 : (eR (toPerm π₁ hπ₁m i)).val = π₁ ⟨i.val + 1, by omega⟩ := by
            change (eR (eR.symm ⟨π₁ ⟨i.val + 1, by omega⟩, _⟩)).val = _
            rw [Equiv.apply_symm_apply]
          have hto2 : (eR (toPerm π₂ hπ₂m i)).val = π₂ ⟨i.val + 1, by omega⟩ := by
            change (eR (eR.symm ⟨π₂ ⟨i.val + 1, by omega⟩, _⟩)).val = _
            rw [Equiv.apply_symm_apply]
          rw [hto1, hto2] at hi
          have hj_eq : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [i]; omega)
          rw [hj_eq] at hi
          exact congrArg Fin.val hi
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [← hsub]
    exact le_trans hcard_le (card_negRoot_le (by omega : 1 ≤ n - 1) uVec hu_sum)
  calc ∑ a ∈ M₀, (F a).card
      ≤ ∑ _a ∈ M₀, (n - 2).factorial := Finset.sum_le_sum hfiber
    _ = M₀.card * (n - 2).factorial := by simp
    _ ≤ d' * (n - 2).factorial := Nat.mul_le_mul_right _ hM₀_le

open Classical in
/-- Counting `2 ≤ k < n` supporting-chord permutations at start vertex `0` with first-arc step
set `S`: factors into the first-arc marked-ends negative-root count times `(n - k - 1)!`. -/
lemma card_supportingChord_subset_le {n : ℕ} (d' : ℕ) [NeZero n] (hn : 3 ≤ n)
    (k : Fin n) (hk2 : 2 ≤ k.val) (s : StepList n) (side : Bool)
    (S : Finset (Fin n)) (hS : S.card = k.val) :
    let e₁ : Fin k.val ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
    let w : Plane := ∑ i ∈ S, s.steps i
    let z : Fin k.val → ℝ :=
      fun j ↦ (if side then (-1 : ℝ) else 1) * det2 w (s.steps (e₁ j).val)
    let M : Finset (Fin k.val) := Finset.univ.filter fun j : Fin k.val ↦ (e₁ j).val.val < d'
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
      HasSupportingChordAt s d' side 0 k π).card ≤
      (Finset.univ.filter fun τ : Equiv.Perm (Fin k.val) ↦
        τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k.val - 1, by omega⟩ ∈ M ∧
        ∀ j : ℕ, 0 < j → j < k.val → prefixSum z τ j < 0).card *
      (n - k.val - 1).factorial := by
  classical
  intro e₁ w z M
  have hkn : k.val < n := k.isLt
  let sgn : ℝ := if side then -1 else 1
  let Sc : Finset (Fin n) := Sᶜ
  have hSc_card : Sc.card = n - k.val := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e₂ : Fin (n - k.val) ≃ Sc :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card])).symm
  let uVec : Fin (n - k.val) → ℝ := fun j ↦ sgn * det2 w (s.steps (e₂ j).val)
  have hu_sum : ∑ j : Fin (n - k.val), uVec j = 0 := by
    have h1 : ∑ j : Fin (n - k.val), uVec j =
        sgn * det2 w (∑ j : Fin (n - k.val), s.steps (e₂ j).val) := by
      simp only [uVec, ← Finset.mul_sum]
      congr 1
      change ∑ j : Fin (n - k.val), det2Linear w (s.steps (e₂ j).val) =
        det2Linear w (∑ j : Fin (n - k.val), s.steps (e₂ j).val)
      rw [map_sum]
    have h2 : ∑ j : Fin (n - k.val), s.steps (e₂ j).val = -w := by
      have hs1 : ∑ j : Fin (n - k.val), s.steps (e₂ j).val = ∑ i ∈ Sc, s.steps i := by
        rw [← Finset.sum_coe_sort Sc]
        exact Fintype.sum_equiv e₂ (fun j ↦ s.steps (e₂ j).val)
          (fun i : Sc ↦ s.steps i.val) (fun _ ↦ rfl)
      rw [hs1]
      have hadd : ∑ i ∈ S, s.steps i + ∑ i ∈ Sc, s.steps i = ∑ i : Fin n, s.steps i :=
        Finset.sum_add_sum_compl S s.steps
      rw [s.sum_eq_zero] at hadd
      exact eq_neg_of_add_eq_zero_right hadd
    have hdet0 : det2 w (-w) = 0 := by simp [det2]; ring
    rw [h1, h2, hdet0, mul_zero]
  let LHS : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
      HasSupportingChordAt s d' side 0 k π
  let T : Finset (Equiv.Perm (Fin k.val)) :=
    Finset.univ.filter fun τ : Equiv.Perm (Fin k.val) ↦
      τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k.val - 1, by omega⟩ ∈ M ∧
      ∀ j : ℕ, 0 < j → j < k.val → prefixSum z τ j < 0
  let U : Finset (Equiv.Perm (Fin (n - k.val))) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (n - k.val)) ↦
      ∀ j : ℕ, 0 < j → j < n - k.val → prefixSum uVec σ j < 0
  have hrot_inv : (finRotate n)⁻¹ (0 + k) = ⟨k.val - 1, by omega⟩ := by
    rw [zero_add]
    apply (finRotate n).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega)]
    ext
    rw [Fin.val_add]
    have h1 : k.val - 1 + 1 = k.val := by omega
    dsimp
    rw [h1, Nat.mod_eq_of_lt hkn]
  let splitPerm : (π : Equiv.Perm (Fin n)) → π ∈ LHS →
      Equiv.Perm (Fin k.val) × Equiv.Perm (Fin (n - k.val)) := fun π hπ ↦
    have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S :=
      (Finset.mem_filter.mp hπ).2.1
    have hmemS : ∀ i : Fin k.val, π ⟨i.val, by omega⟩ ∈ S := fun i ↦ by
      have : π ⟨i.val, by omega⟩ ∈ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).image π :=
        Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      rwa [himg] at this
    have hmemSc : ∀ i : Fin (n - k.val), π ⟨k.val + i.val, by omega⟩ ∈ Sc := fun i ↦ by
      rw [Finset.mem_compl]
      intro hmem
      have hmem' : π ⟨k.val + i.val, by omega⟩ ∈
          (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).image π :=
        Eq.mp (congrArg (π ⟨k.val + i.val, by omega⟩ ∈ ·) himg.symm) hmem
      rcases Finset.mem_image.mp hmem' with ⟨j, hj, hjeq⟩
      have hjlt : j.val < k.val := (Finset.mem_filter.mp hj).2
      have := congrArg Fin.val (π.injective hjeq)
      dsimp at this; omega
    let f1 : Fin k.val → Fin k.val := fun i ↦ e₁.symm ⟨π ⟨i.val, by omega⟩, hmemS i⟩
    let f2 : Fin (n - k.val) → Fin (n - k.val) :=
      fun i ↦ e₂.symm ⟨π ⟨k.val + i.val, by omega⟩, hmemSc i⟩
    have hf1 : Function.Injective f1 := fun i j h ↦ by
      have h1 := congrArg (fun t ↦ (e₁ t).val) h
      simp only [f1, Equiv.apply_symm_apply] at h1
      exact Fin.ext (by have := congrArg Fin.val (π.injective h1); dsimp at this; omega)
    have hf2 : Function.Injective f2 := fun i j h ↦ by
      have h1 := congrArg (fun t ↦ (e₂ t).val) h
      simp only [f2, Equiv.apply_symm_apply] at h1
      exact Fin.ext (by have := congrArg Fin.val (π.injective h1); dsimp at this; omega)
    (Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1),
      Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2))
  have hcard_le : LHS.card ≤ (T ×ˢ U).card := by
    refine Finset.card_le_card_of_injOn
      (fun π ↦ if h : π ∈ LHS then splitPerm π h else (1, 1)) ?_ ?_
    · intro π hπ
      have hπm : π ∈ LHS := Finset.mem_coe.mp hπ
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ?_)
      simp only [hπm, dite_true]
      have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S :=
        (Finset.mem_filter.mp hπm).2.1
      have hsc := (Finset.mem_filter.mp hπm).2.2
      have hwp_k : s.waypoint π k.val = w := by
        unfold StepList.waypoint
        have hsum := Finset.sum_image (f := s.steps) (g := π)
          (s := Finset.univ.filter fun i : Fin n ↦ i.val < k.val)
          (fun a _ b _ h ↦ π.injective h)
        rw [himg] at hsum
        exact hsum.symm
      have hwp_diff : s.waypoint π (0 + k).val - s.waypoint π (0 : Fin n).val = w := by
        rw [zero_add, Fin.val_zero, s.waypoint_zero, sub_zero]
        exact hwp_k
      let τ := (splitPerm π hπm).1
      let σ := (splitPerm π hπm).2
      have hτ_val : ∀ i : Fin k.val, (e₁ (τ i)).val = π ⟨i.val, by omega⟩ := fun i ↦ by
        simp [τ, splitPerm]
      have hσ_val : ∀ i : Fin (n - k.val), (e₂ (σ i)).val = π ⟨k.val + i.val, by omega⟩ :=
        fun i ↦ by simp [σ, splitPerm]
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hτ_val]
          exact hsc.1
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hτ_val]
          have := hsc.2.1
          rwa [hrot_inv] at this
        · intro j hj0 hjk
          have hps : ∀ t : ℕ, t ≤ k.val →
              prefixSum z τ t = sgn * det2 w (s.waypoint π t) := by
            intro t
            induction t with
            | zero =>
              intro _; rw [prefixSum_zero, s.waypoint_zero]; simp [det2]
            | succ t ih =>
              intro ht
              rw [prefixSum_succ z τ (j := t) (by omega), ih (by omega),
                s.waypoint_succ π ⟨t, by omega⟩]
              have hz_step : z (τ ⟨t, by omega⟩) = sgn * det2 w (s.steps (π ⟨t, by omega⟩)) := by
                simp only [z, sgn, hτ_val]
              rw [hz_step]
              change sgn * det2Linear w (s.waypoint π t) +
                  sgn * det2Linear w (s.steps (π ⟨t, by omega⟩)) =
                sgn * det2Linear w (s.waypoint π t + s.steps (π ⟨t, by omega⟩))
              rw [map_add, mul_add]
          rw [hps j hjk.le]
          let v : Fin n := ⟨j, by omega⟩
          have hv0 : v ≠ 0 := by intro h; have := congrArg Fin.val h; simp [v] at this; omega
          have hvk : v ≠ 0 + k := by
            intro h; rw [zero_add] at h
            have := congrArg Fin.val h; dsimp [v] at this; omega
          have hlt := hsc.2.2 v hv0 hvk
          rw [hwp_diff, Fin.val_zero, s.waypoint_zero, sub_zero] at hlt
          exact hlt
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro j hj0 hjnk
        have hps : ∀ t : ℕ, t ≤ n - k.val →
            prefixSum uVec σ t = sgn * det2 w (s.waypoint π (k.val + t) - w) := by
          intro t
          induction t with
          | zero =>
            intro _; rw [prefixSum_zero, add_zero, hwp_k, sub_self]; simp [det2]
          | succ t ih =>
            intro ht
            rw [prefixSum_succ uVec σ (j := t) (by omega), ih (by omega)]
            have hu_step : uVec (σ ⟨t, by omega⟩) =
                sgn * det2 w (s.steps (π ⟨k.val + t, by omega⟩)) := by
              simp only [uVec, hσ_val]
            have hwp_s := s.waypoint_succ π ⟨k.val + t, by omega⟩
            have hkt : k.val + (t + 1) = k.val + t + 1 := by omega
            rw [hu_step, hkt, hwp_s]
            change sgn * det2Linear w (s.waypoint π (k.val + t) - w) +
                sgn * det2Linear w (s.steps (π ⟨k.val + t, by omega⟩)) =
              sgn * det2Linear w (s.waypoint π (k.val + t) + s.steps (π ⟨k.val + t, by omega⟩) - w)
            rw [← mul_add, ← map_add]
            congr 2; abel
        rw [hps j hjnk.le]
        have hdetw : det2 w (s.waypoint π (k.val + j) - w) = det2 w (s.waypoint π (k.val + j)) := by
          change det2Linear w (s.waypoint π (k.val + j) - w) =
            det2Linear w (s.waypoint π (k.val + j))
          rw [map_sub]
          have : det2Linear w w = 0 := by simp [det2Linear, det2]; ring
          linarith
        rw [hdetw]
        let v : Fin n := ⟨k.val + j, by omega⟩
        have hv0 : v ≠ 0 := by intro h; have := congrArg Fin.val h; simp [v] at this; omega
        have hvk : v ≠ 0 + k := by
          intro h; rw [zero_add] at h
          have := congrArg Fin.val h; dsimp [v] at this; omega
        have hlt := hsc.2.2 v hv0 hvk
        rw [hwp_diff, Fin.val_zero, s.waypoint_zero, sub_zero] at hlt
        exact hlt
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have hπ₁m : π₁ ∈ LHS := Finset.mem_coe.mp hπ₁
      have hπ₂m : π₂ ∈ LHS := Finset.mem_coe.mp hπ₂
      simp only [hπ₁m, hπ₂m, dite_true] at heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      ext i
      by_cases hik : i.val < k.val
      · have hi := congrArg (fun τ : Equiv.Perm (Fin k.val) ↦ (e₁ (τ ⟨i.val, hik⟩)).val) h1
        simp only [splitPerm, Equiv.ofBijective_apply, Equiv.apply_symm_apply] at hi
        exact congrArg Fin.val hi
      · have hi := congrArg
          (fun σ : Equiv.Perm (Fin (n - k.val)) ↦ (e₂ (σ ⟨i.val - k.val, by omega⟩)).val) h2
        simp only [splitPerm, Equiv.ofBijective_apply, Equiv.apply_symm_apply] at hi
        have hkeq : (⟨k.val + (i.val - k.val), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        exact congrArg Fin.val (by simpa [hkeq] using hi)
  rw [Finset.card_product] at hcard_le
  exact le_trans hcard_le
    (Nat.mul_le_mul_left _ (card_negRoot_le (by omega : 1 ≤ n - k.val) uVec hu_sum))

/-- Reduce any closed Tukey-depth-`d` list (`3 ≤ n`) to a general-position list with `d'`
(`1 ≤ d' ≤ d`, `d' < n`) strictly positive `x`-steps and `n - d'` strictly negative `x`-steps,
without decreasing `treatProb`. -/
lemma exists_generalPosition_openDepth_of_hasClosedDepth {n d : ℕ} (hn : 3 ≤ n)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    ∃ (d' : ℕ) (s' : StepList n),
      1 ≤ d' ∧ d' ≤ d ∧ d' < n ∧ s.treatProb ≤ s'.treatProb ∧
      s'.IsGeneralPosition ∧
      (∀ i : Fin n, i.val < d' → 0 < (s'.steps i).1) ∧
      (∀ i : Fin n, d' ≤ i.val → (s'.steps i).1 < 0) := by
  classical
  obtain ⟨U, ℓ, hUcard, ⟨a, haU, ha_pos⟩, hle⟩ := hdepth
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < ℓ (s.steps i)
  have hPU : P ⊆ U := fun i hi ↦ by
    by_contra hiU
    linarith [(Finset.mem_filter.mp hi).2, hle i hiU]
  have hd'_pos : 1 ≤ P.card := Finset.one_le_card.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩⟩
  have hd'_le : P.card ≤ d := le_trans (Finset.card_le_card hPU) hUcard
  have hd'_lt : P.card < n := by
    by_contra hge
    have hPle : P.card ≤ n := by simpa using Finset.card_le_univ P
    have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by rw [Fintype.card_fin]; omega)
    have hsum_pos : 0 < ∑ i : Fin n, ℓ (s.steps i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨a, Finset.mem_univ _⟩
      have hiP : i ∈ P := by rw [hPuniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hiP).2
    have hsum_zero : ∑ i : Fin n, ℓ (s.steps i) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    linarith
  obtain ⟨A, hA⟩ := StepList.exists_linearEquiv_fst_eq ℓ ⟨s.steps a, ha_pos.ne'⟩
  let s1 : StepList n := s.mapLinear A
  have hs1_prob : s1.treatProb = s.treatProb := s.treatProb_mapLinear A
  let d' : ℕ := P.card
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hI_card : I.card = P.card := by
    have : I.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  let Ic : Finset (Fin n) := Iᶜ
  let Pc : Finset (Fin n) := Pᶜ
  have hIc_card : Ic.card = Pc.card := by
    rw [Finset.card_compl, Finset.card_compl, hI_card]
  let ePos : I ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hI_card])
  let eNeg : Ic ≃ Pc := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hIc_card])
  let eSplitI : Fin n ≃ I ⊕ Ic :=
    { toFun := fun i ↦ if hi : i ∈ I then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ I := Finset.mem_compl.mp hi
          simp [hni] }
  let eSplitP : Fin n ≃ P ⊕ Pc :=
    { toFun := fun i ↦ if hi : i ∈ P then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ P <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hnp : i ∉ P := Finset.mem_compl.mp hi
          simp [hnp] }
  let σ : Equiv.Perm (Fin n) := eSplitI.trans ((Equiv.sumCongr ePos eNeg).trans eSplitP.symm)
  have hσ_mem : ∀ i : Fin n, i.val < d' ↔ σ i ∈ P := fun i ↦ by
    by_cases hi : i ∈ I
    · have hi' : i.val < d' := (Finset.mem_filter.mp hi).2
      have h1 : σ i = (ePos ⟨i, hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      exact ⟨fun _ ↦ (ePos ⟨i, hi⟩).property, fun _ ↦ hi'⟩
    · have hi' : ¬ i.val < d' := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h1 : σ i = (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      have hnot : (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ P :=
        Finset.mem_compl.mp (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).property
      exact ⟨fun h ↦ absurd h hi', fun h ↦ absurd h hnot⟩
  let s2 : StepList n := s1.relabel σ
  have hs2_prob : s2.treatProb = s.treatProb := by
    rw [s1.treatProb_relabel σ, hs1_prob]
  have hup2 : ∀ i : Fin n, i.val < d' → 0 < (s2.steps i).1 := fun i hi ↦ by
    change 0 < (A (s.steps (σ i))).1
    rw [hA]
    exact (Finset.mem_filter.mp ((hσ_mem i).mp hi)).2
  have hdown2 : ∀ i : Fin n, d' ≤ i.val → (s2.steps i).1 ≤ 0 := fun i hi ↦ by
    change (A (s.steps (σ i))).1 ≤ 0
    rw [hA]
    have hnot : σ i ∉ P := fun h ↦ (not_lt.mpr hi) ((hσ_mem i).mpr h)
    exact not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
  obtain ⟨δ, hδ, hclose⟩ := s2.exists_pos_treatProb_le_of_close hn
  obtain ⟨s', hs'_close, hup', hdown', hgp'⟩ :=
    StepList.exists_perturb_openDepth_generalPosition hn hd'_pos hd'_lt s2 hup2 hdown2 hδ
  refine ⟨d', s', hd'_pos, hd'_le, hd'_lt, ?_, hgp', hup', hdown'⟩
  rw [← hs2_prob]
  exact hclose s' hs'_close

open Classical in
/-- Supporting-chord decomposition for any step list `s : StepList n` (`n ≥ 3`) and any mark
cutoff `d' : ℕ`: decomposes permutations admitting a marked-end supporting chord by chord side,
starting vertex, forward arc length `k`, and forward-arc step set `S`. -/
private lemma card_exists_supportingChord_sum_le {n d' : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : StepList n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      ∃ (side : Bool) (p k : Fin n), 1 ≤ k.val ∧ HasSupportingChordAt s d' side p k π).card ≤
      2 * n * d' * (n - 2).factorial +
      n * ∑ side ∈ ({false, true} : Finset Bool),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
              HasSupportingChordAt s d' side 0 k π).card := by
  classical
  let Cover (side : Bool) (p k : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ HasSupportingChordAt s d' side p k π
  let NonZero : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val
  have hsub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∃ (side : Bool) (p k : Fin n), 1 ≤ k.val ∧ HasSupportingChordAt s d' side p k π) ⊆
        Finset.biUnion ({false, true} : Finset Bool) fun side ↦
          Finset.biUnion (Finset.univ : Finset (Fin n)) fun p ↦
            Finset.biUnion NonZero fun k ↦ Cover side p k := by
    intro π hπ
    obtain ⟨side, p, k, hk1, hsc⟩ := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_biUnion.mpr ⟨side, by cases side <;> simp,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩⟩⟩⟩
  have hcover_shift : ∀ (side : Bool) (p k : Fin n),
      (Cover side p k).card = (Cover side 0 k).card := fun side p k ↦ by
    refine Finset.card_bij (fun π _ ↦ π * Equiv.addRight p) ?_ ?_ ?_
    · intro π hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hasSupportingChordAt_iff_shift (by omega) s d' side p k π).mp
          (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * (Equiv.addRight p)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hasSupportingChordAt_iff_shift (by omega) s d' side p k,
          mul_assoc, inv_mul_cancel, mul_one]
        exact (Finset.mem_filter.mp hτ).2
      · rw [mul_assoc, inv_mul_cancel, mul_one]
  have hle1 :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∃ (side : Bool) (p k : Fin n), 1 ≤ k.val ∧ HasSupportingChordAt s d' side p k π).card ≤
        ∑ side ∈ ({false, true} : Finset Bool),
          n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
    calc _ ≤ (Finset.biUnion ({false, true} : Finset Bool) fun side ↦
              Finset.biUnion (Finset.univ : Finset (Fin n)) fun p ↦
                Finset.biUnion NonZero fun k ↦ Cover side p k).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
            (Finset.biUnion (Finset.univ : Finset (Fin n)) fun p ↦
              Finset.biUnion NonZero fun k ↦ Cover side p k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
            ∑ p : Fin n, (Finset.biUnion NonZero fun k ↦ Cover side p k).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
            ∑ p : Fin n, ∑ k ∈ NonZero, (Cover side p k).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ side ∈ ({false, true} : Finset Bool),
            n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
          refine Finset.sum_congr rfl fun side _ ↦ ?_
          simp_rw [hcover_shift side]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let GeTwo : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val
  let kOne : Fin n := ⟨1, by omega⟩
  have hsplit : NonZero = insert kOne GeTwo := by
    ext k
    simp only [NonZero, GeTwo, kOne, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]
    omega
  have hkOne_not : kOne ∉ GeTwo := by simp [GeTwo, kOne]
  have hpart_k : ∀ (side : Bool) (k : Fin n),
      (Cover side 0 k).card =
        ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s d' side 0 k π).card := by
    intro side k
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [Cover, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · intro hsc
        refine ⟨(Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π,
          ⟨Finset.subset_univ _, ?_⟩, rfl, hsc⟩
        rw [Finset.card_image_of_injective _ π.injective]
        have : (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).card =
            (Finset.range k.val).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
        rw [this, Finset.card_range]
      · rintro ⟨_, _, _, hsc⟩; exact hsc
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have h1_le : ∀ side : Bool, (Cover side 0 kOne).card ≤ d' * (n - 2).factorial := fun side ↦
    card_supportingChord_one_le hn s side
  calc _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
            n * ∑ k ∈ NonZero, (Cover side 0 k).card := hle1
    _ = ∑ side ∈ ({false, true} : Finset Bool),
          (n * (Cover side 0 kOne).card +
            n * ∑ k ∈ GeTwo, (Cover side 0 k).card) := by
        refine Finset.sum_congr rfl fun side _ ↦ ?_
        rw [hsplit, Finset.sum_insert hkOne_not, mul_add]
    _ = (∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card) +
          n * ∑ side ∈ ({false, true} : Finset Bool),
            ∑ k ∈ GeTwo, (Cover side 0 k).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * n * d' * (n - 2).factorial +
          n * ∑ side ∈ ({false, true} : Finset Bool),
            ∑ k ∈ GeTwo,
              ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                  (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
                  HasSupportingChordAt s d' side 0 k π).card := by
        refine add_le_add ?_ ?_
        · calc ∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card
              ≤ ∑ _side ∈ ({false, true} : Finset Bool), n * (d' * (n - 2).factorial) :=
                Finset.sum_le_sum fun side _ ↦ Nat.mul_le_mul_left n (h1_le side)
            _ = 2 * n * d' * (n - 2).factorial := by simp [mul_assoc]
        · refine Nat.mul_le_mul_left n (le_of_eq (Finset.sum_congr rfl fun side _ ↦
            Finset.sum_congr rfl fun k _ ↦ hpart_k side k))

/-- Reindexing a sum over `{k : Fin n | 2 ≤ k.val}` to `Finset.Ico 2 n`. -/
private lemma sum_fin_ge_two_eq_Ico {n : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val), f k.val =
      ∑ k ∈ Finset.Ico 2 n, f k := by
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
  · intro k₁ _ k₂ _ h; exact Fin.ext h
  · intro j hj
    have hj' := Finset.mem_Ico.mp hj
    exact ⟨⟨j, hj'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.1⟩, rfl⟩
  · intro _ _; rfl

open Classical in
/-- Universal supporting-chord count for any `N ≥ 3`, any `s : StepList N`, and any mark cutoff
`d' : ℕ`: at most `N! * (2 d' + 4 d' H_{N - 2}) / (N - 1)` permutations admit a supporting chord
whose forward arc starts and ends with indices `< d'`. -/
private lemma card_exists_supportingChord_le {N : ℕ} (hN : 3 ≤ N) (s : StepList N) (d' : ℕ) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
      ∃ (side : Bool) (p k : Fin N), 1 ≤ k.val ∧ HasSupportingChordAt s d' side p k π).card : ℝ) ≤
      (N.factorial : ℝ) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let M₀ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < d'
  have hM₀_le : M₀.card ≤ d' := by
    have : M₀.card ≤ (Finset.range d').card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val) ?_ ?_
      · intro i hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
    simpa using this
  have hcount := card_exists_supportingChord_sum_le (d' := d') hN s
  have hinner : ∀ (side : Bool) (k : Fin N), 2 ≤ k.val →
      (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
          (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s d' side 0 k π).card : ℝ)) ≤
      (d' : ℝ) * ((N - 1).factorial : ℝ) / (((k.val - 1 : ℕ) : ℝ) * ((N - k.val : ℕ) : ℝ)) := by
    intro side k hk2
    have hkn : k.val < N := k.isLt
    have hS_le : ∀ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
        (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
          (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s d' side 0 k π).card ≤
        (S ∩ M₀).card * ((k.val - 2).factorial * (N - k.val - 1).factorial) := by
      intro S hS
      have hScard : S.card = k.val := (Finset.mem_powersetCard.mp hS).2
      have h1 := card_supportingChord_subset_le d' hN k hk2 s side S hScard
      dsimp only at h1
      let e₁ : Fin k.val ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let w : Plane := ∑ i ∈ S, s.steps i
      let z : Fin k.val → ℝ :=
        fun j ↦ (if side then (-1 : ℝ) else 1) * det2 w (s.steps (e₁ j).val)
      let M : Finset (Fin k.val) := Finset.univ.filter fun j : Fin k.val ↦ (e₁ j).val.val < d'
      have hz_sum : ∑ j : Fin k.val, z j = 0 := by
        have hsum1 : ∑ j : Fin k.val, z j =
            (if side then (-1 : ℝ) else 1) * det2 w (∑ j : Fin k.val, s.steps (e₁ j).val) := by
          simp only [z, ← Finset.mul_sum]
          congr 1
          change ∑ j : Fin k.val, det2Linear w (s.steps (e₁ j).val) =
            det2Linear w (∑ j : Fin k.val, s.steps (e₁ j).val)
          rw [map_sum]
        have hsum2 : ∑ j : Fin k.val, s.steps (e₁ j).val = w := by
          dsimp only [w]
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv e₁ (fun j ↦ s.steps (e₁ j).val)
            (fun i : S ↦ s.steps i.val) (fun _ ↦ rfl)
        have hdet0 : det2 w w = 0 := by simp [det2]; ring
        rw [hsum1, hsum2, hdet0, mul_zero]
      have hM_card : M.card = (S ∩ M₀).card := by
        refine Finset.card_bij (fun j _ ↦ (e₁ j).val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_inter.mpr ⟨(e₁ j).property,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
        · intro j₁ _ j₂ _ h; exact e₁.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiM⟩ := Finset.mem_inter.mp hi
          refine ⟨e₁.symm ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [(Finset.mem_filter.mp hiM).2]
          · simp
      have hgap := card_markedEnds_negRoot_le hk2 M z hz_sum
      rw [hM_card] at hgap
      calc _ ≤ ((S ∩ M₀).card - 1) * (k.val - 2).factorial * (N - k.val - 1).factorial :=
            le_trans h1 (Nat.mul_le_mul_right _ hgap)
        _ ≤ (S ∩ M₀).card * (k.val - 2).factorial * (N - k.val - 1).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
        _ = (S ∩ M₀).card * ((k.val - 2).factorial * (N - k.val - 1).factorial) := by ring
    have hchoose : (N - 1).choose (k.val - 1) * (k.val - 1).factorial * (N - k.val).factorial =
        (N - 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ N - 1 by omega)
      have hsub : N - 1 - (k.val - 1) = N - k.val := by omega
      rwa [hsub] at h
    have hfac_k1 : (k.val - 1).factorial = (k.val - 1) * (k.val - 2).factorial := by
      have h1 : k.val - 1 = (k.val - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_nk : (N - k.val).factorial = (N - k.val) * (N - k.val - 1).factorial := by
      have h1 : N - k.val = (N - k.val - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hk1_pos : (0 : ℝ) < ((k.val - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k.val - 1)
    have hnk_pos : (0 : ℝ) < ((N - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k.val)
    have hchooseR :
        (((N - 1).choose (k.val - 1) : ℝ) * ((k.val - 2).factorial : ℝ) *
          ((N - k.val - 1).factorial : ℝ)) =
        ((N - 1).factorial : ℝ) / (((k.val - 1 : ℕ) : ℝ) * ((N - k.val : ℕ) : ℝ)) := by
      rw [eq_div_iff (mul_pos hk1_pos hnk_pos).ne']
      have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (hfac_nk ▸ hfac_k1 ▸ hchoose)
      push_cast at h
      linarith
    have hnat :
        (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
          (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
            (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s d' side 0 k π).card) ≤
        d' * (N - 1).choose (k.val - 1) * ((k.val - 2).factorial * (N - k.val - 1).factorial) := by
      calc _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
                (S ∩ M₀).card * ((k.val - 2).factorial * (N - k.val - 1).factorial) :=
            Finset.sum_le_sum hS_le
        _ = (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)), (S ∩ M₀).card) *
              ((k.val - 2).factorial * (N - k.val - 1).factorial) := by rw [Finset.sum_mul]
        _ = M₀.card * (N - 1).choose (k.val - 1) *
              ((k.val - 2).factorial * (N - k.val - 1).factorial) := by
            rw [sum_powersetCard_inter_card (by omega : 1 ≤ k.val) M₀]
        _ ≤ d' * (N - 1).choose (k.val - 1) *
              ((k.val - 2).factorial * (N - k.val - 1).factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM₀_le)
    have hnatR :
        (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
            (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s d' side 0 k π).card : ℝ)) ≤
        (d' : ℝ) * (((N - 1).choose (k.val - 1) : ℝ) * ((k.val - 2).factorial : ℝ) *
          ((N - k.val - 1).factorial : ℝ)) := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at h1
      calc _ ≤ (d' : ℝ) * ((N - 1).choose (k.val - 1) : ℝ) *
              (((k.val - 2).factorial : ℝ) * ((N - k.val - 1).factorial : ℝ)) := h1
        _ = _ := by ring
    rw [hchooseR] at hnatR
    exact le_trans hnatR (le_of_eq (by ring))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNfac1 : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    have h1 : N.factorial = N * (N - 1).factorial := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Nat.factorial_succ]
      rw [← hN1]
    exact_mod_cast h1
  have hNfac2 : ((N - 1).factorial : ℝ) = ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by
    have h1 : (N - 1).factorial = (N - 1) * (N - 2).factorial := by
      have hN2 : N - 1 = (N - 2) + 1 := by omega
      conv_lhs => rw [hN2, Nat.factorial_succ]
      rw [← hN2]
    have h2 := congrArg (fun t : ℕ ↦ (t : ℝ)) h1
    push_cast at h2
    have hN1sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
    rwa [hN1sub] at h2
  have hR :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
        ∃ (side : Bool) (p k : Fin N), 1 ≤ k.val ∧ HasSupportingChordAt s d' side p k π).card : ℝ) ≤
      2 * (N : ℝ) * (d' : ℝ) * ((N - 2).factorial : ℝ) +
      (N : ℝ) * ∑ side ∈ ({false, true} : Finset Bool),
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ k.val),
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
            ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
              (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
              HasSupportingChordAt s d' side 0 k π).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast at this
    exact this
  have hsum_le :
      ∑ side ∈ ({false, true} : Finset Bool),
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ k.val),
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin N)),
            ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
              (Finset.univ.filter fun i : Fin N ↦ i.val < k.val).image π = S ∧
              HasSupportingChordAt s d' side 0 k π).card : ℝ) ≤
      4 * (d' : ℝ) * ((N - 1).factorial : ℝ) * harmonicSum (N - 2) / ((N : ℝ) - 1) := by
    calc _ ≤ ∑ _side ∈ ({false, true} : Finset Bool),
              ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 2 ≤ k.val),
                (d' : ℝ) * ((N - 1).factorial : ℝ) /
                  (((k.val - 1 : ℕ) : ℝ) * ((N - k.val : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun side _ ↦ Finset.sum_le_sum fun k hk ↦
            hinner side k (Finset.mem_filter.mp hk).2
      _ = 2 * ((d' : ℝ) * ((N - 1).factorial : ℝ) *
            ∑ k ∈ Finset.Ico 2 N, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((N - k : ℕ) : ℝ))) := by
          simp only [Finset.sum_pair (by decide : false ≠ true), two_mul]
          rw [sum_fin_ge_two_eq_Ico
            (fun k ↦ (d' : ℝ) * ((N - 1).factorial : ℝ) /
              (((k - 1 : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)))]
          have hpull :
              ∑ k ∈ Finset.Ico 2 N,
                (d' : ℝ) * ((N - 1).factorial : ℝ) / (((k - 1 : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)) =
              (d' : ℝ) * ((N - 1).factorial : ℝ) *
                ∑ k ∈ Finset.Ico 2 N, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hpull]
      _ = 4 * (d' : ℝ) * ((N - 1).factorial : ℝ) * harmonicSum (N - 2) / ((N : ℝ) - 1) := by
          rw [sum_Ico_inv_prod_eq_harmonicSum hN]; ring
  have htot := le_trans hR (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hN_pos.le))
  have hrhs :
      (N.factorial : ℝ) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) =
      2 * (N : ℝ) * (d' : ℝ) * ((N - 2).factorial : ℝ) +
        (N : ℝ) * (4 * (d' : ℝ) * ((N - 1).factorial : ℝ) * harmonicSum (N - 2) /
          ((N : ℝ) - 1)) := by
    rw [hNfac1, hNfac2]
    field_simp [hN1_pos.ne']
  rw [hrhs]
  exact htot

namespace StepList

/-- **Sharp Linear-in-Depth Low-Tukey-Depth Bound**: for all `n ≥ 3` and every step list `s` of
closed Tukey depth at most `d`,
`s.treatProb ≤ (2 d + 4 d H_{n - 2}) / (n - 1)`. -/
theorem treatProb_le_of_closedDepth {n d : ℕ} (hn : 3 ≤ n)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤ (2 * (d : ℝ) + 4 * (d : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d', s', _, hd'd, _, hprob, hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn s hdepth
  have hsub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π) ⊆
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          ∃ (side : Bool) (p k : Fin n), 1 ≤ k.val ∧ HasSupportingChordAt s' d' side p k π := by
    intro π hπ
    have hsimp : s'.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
    obtain ⟨p, q, hp, hq, hlt, hsup⟩ :=
      s'.exists_supporting_chord_marked_ends hn hgp hup hdown π hsimp
    have hpq : p ≠ q := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    let k : Fin n := q - p
    have hk1 : 1 ≤ k.val := by
      by_contra h0
      have hk0 : (q - p).val = 0 := by omega
      exact hpq (sub_eq_zero.mp (Fin.ext hk0)).symm
    have hp_add_k : p + k = q := add_sub_cancel p q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hsup with hneg | hpos
    · refine ⟨false, p, k, hk1, ?_⟩
      simp only [HasSupportingChordAt, hp_add_k, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ⟨hp, hq, hneg⟩
    · refine ⟨true, p, k, hk1, ?_⟩
      simp only [HasSupportingChordAt, hp_add_k, ↓reduceIte]
      exact ⟨hp, hq, fun j hjp hjq ↦ by linarith [hpos j hjp hjq]⟩
  have hcard_le :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        (n.factorial : ℝ) *
          ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1)) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (card_exists_supportingChord_le hn s' d')
  have hs'_le :
      s'.treatProb ≤ (2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
    unfold treatProb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos, mul_comm]
    exact hcard_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd'_real : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'd
  have hmono :
      (2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) ≤
      (2 * (d : ℝ) + 4 * (d : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ hn1_pos.le
    have hharm : 0 ≤ harmonicSum (n - 2) := harmonicSum_nonneg _
    nlinarith
  exact le_trans hprob (le_trans hs'_le hmono)

end StepList

/-! ### Random disjoint triple contraction and the `O((1 + log n) / √n)` uniform bound -/

/-- Cyclic-shift invariance of `IsSimpleWalk` for arbitrary `Equiv.addRight r`. -/
lemma isSimpleWalk_comp_addRight {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (r : Fin n) :
    s.IsSimpleWalk (π * Equiv.addRight r) ↔ s.IsSimpleWalk π := by
  have hpow : ∀ m : ℕ,
      (cyclicShift n) ^ m = Equiv.addRight (⟨m % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) := by
    intro m
    induction m with
    | zero =>
      apply Equiv.ext; intro x
      have h0 : (⟨0 % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = 0 := Fin.ext (Nat.zero_mod n)
      rw [pow_zero, h0]; simp
    | succ m ih =>
      apply Equiv.ext; intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      simp only [cyclicShift_apply]
      change (x + (1 : Fin n)) + ⟨m % n, Nat.mod_lt _ (NeZero.pos n)⟩ =
        x + ⟨(m + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Fin.val_add]
      have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
      rw [h1]
      dsimp only
      have hmod1 : ((x.val + 1 % n) % n + m % n) % n = (x.val + 1 + m) % n := by
        simp [Nat.add_mod]
      have hmod2 : (x.val + (m + 1) % n) % n = (x.val + (m + 1)) % n := by
        simp [Nat.add_mod]
      rw [hmod1, hmod2]
      exact congrArg (· % n) (by omega)
  have hr_eq : Equiv.addRight r = (cyclicShift n) ^ r.val := by
    rw [hpow r.val]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  rw [hr_eq]
  have hiter : ∀ m : ℕ, s.IsSimpleWalk (π * (cyclicShift n) ^ m) ↔ s.IsSimpleWalk π := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, s.isSimpleWalk_comp_cyclicShift, ih]
  exact hiter r.val

/-- Non-collinearity + `¬ s.HasClosedDepth k` persists under sufficiently small perturbations. -/
private lemma exists_pos_not_hasClosedDepth_of_close {n k : ℕ} (hk : k < n)
    (s : StepList n) (hnc : ¬ ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0)
    (hnd : ¬ s.HasClosedDepth k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList n,
      (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧ |(s'.steps i).2 - (s.steps i).2| < δ) →
        ¬ s'.HasClosedDepth k := by
  classical
  let K : Set Plane := {v : Plane | |v.1| + |v.2| = 1}
  have hK_closed : IsClosed K :=
    isClosed_eq ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
      continuous_const
  have hK_sub : K ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro v hv
    have h1 : |v.1| ≤ 1 := by linarith [abs_nonneg v.2, show |v.1| + |v.2| = 1 from hv]
    have h2 : |v.2| ≤ 1 := by linarith [abs_nonneg v.1, show |v.1| + |v.2| = 1 from hv]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨(1, 0), by norm_num [K]⟩
  let Psets : Finset (Finset (Fin n)) := Finset.powersetCard (k + 1) Finset.univ
  have hP_ne : Psets.Nonempty := by
    obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq
      (show k + 1 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hk)
    exact ⟨A, Finset.mem_powersetCard.mpr hA⟩
  let g (A : Finset (Fin n)) (v : Plane) : ℝ :=
    if hA : A.Nonempty then A.inf' hA fun i ↦ v.1 * (s.steps i).1 + v.2 * (s.steps i).2 else 0
  have hg_cont : ∀ A : Finset (Fin n), Continuous (g A) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have hEq : g ∅ = fun _ ↦ 0 := by funext v; simp [g]
      rw [hEq]; exact continuous_const
    | @insert a B ha ih =>
      by_cases hB : B.Nonempty
      · have hEq : g (insert a B) = fun v ↦
            min (v.1 * (s.steps a).1 + v.2 * (s.steps a).2) (g B v) := by
          funext v
          simp only [g, Finset.insert_nonempty, hB, ↓reduceDIte]
          exact Finset.inf'_insert hB _
        rw [hEq]
        exact ((continuous_fst.mul continuous_const).add
          (continuous_snd.mul continuous_const)).min ih
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        subst hB
        have hEq : g (insert a ∅) = fun v ↦ v.1 * (s.steps a).1 + v.2 * (s.steps a).2 := by
          funext v; simp [g]
        rw [hEq]
        exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  let f (v : Plane) : ℝ := Psets.sup' hP_ne fun A ↦ g A v
  have hf_cont : Continuous f := by
    have hsup_cont : ∀ (S : Finset (Finset (Fin n))) (hS : S.Nonempty),
        Continuous (fun v ↦ S.sup' hS fun A ↦ g A v) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | @insert A B _ ih =>
        intro _
        by_cases hB : B.Nonempty
        · have hEq : (fun v ↦ (insert A B).sup' (Finset.insert_nonempty A B) fun X ↦ g X v) =
              fun v ↦ max (g A v) (B.sup' hB fun X ↦ g X v) := by
            funext v; exact Finset.sup'_insert hB _
          rw [hEq]
          exact (hg_cont A).max (ih hB)
        · rw [Finset.not_nonempty_iff_eq_empty] at hB
          subst hB
          have hEq : (fun v ↦ (insert A (∅ : Finset (Finset (Fin n)))).sup'
              (Finset.insert_nonempty A ∅) fun X ↦ g X v) = g A := by
            funext v; simp
          rw [hEq]; exact hg_cont A
    exact hsup_cont Psets hP_ne
  have hf_pos : ∀ v ∈ K, 0 < f v := by
    intro v hv
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ v.1 * p.1 + v.2 * p.2
        map_add' := fun p q ↦ by simp; ring
        map_smul' := fun r p ↦ by simp; ring }
    let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < ℓ (s.steps i)
    have hU_ne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ i : Fin n, ℓ (s.steps i) ≤ 0 := fun i ↦ by
        by_contra hpos; push Not at hpos
        have : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      have hsum0 : ∑ i : Fin n, ℓ (s.steps i) = 0 := by
        rw [← map_sum, s.sum_eq_zero, map_zero]
      have heq0 : ∀ i : Fin n, ℓ (s.steps i) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hle0 j).mp hsum0 i (Finset.mem_univ _)
      apply hnc
      intro i j
      have hi := heq0 i
      have hj := heq0 j
      change v.1 * (s.steps i).1 + v.2 * (s.steps i).2 = 0 at hi
      change v.1 * (s.steps j).1 + v.2 * (s.steps j).2 = 0 at hj
      have hv12 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
        by_contra h0; push Not at h0
        have : |v.1| + |v.2| = 0 := by simp [h0.1, h0.2]
        have hv1 : |v.1| + |v.2| = 1 := hv
        linarith
      rcases hv12 with hv1 | hv2
      · have : v.1 * det2 (s.steps i) (s.steps j) = 0 := by
          unfold det2; linear_combination (s.steps j).2 * hi - (s.steps i).2 * hj
        exact (mul_eq_zero.mp this).resolve_left hv1
      · have : v.2 * det2 (s.steps i) (s.steps j) = 0 := by
          unfold det2; linear_combination -(s.steps j).1 * hi + (s.steps i).1 * hj
        exact (mul_eq_zero.mp this).resolve_left hv2
    have hU_card : k + 1 ≤ U.card := by
      by_contra hlt; push Not at hlt
      apply hnd
      refine ⟨U, ℓ, by omega, ?_, fun j hj ↦ ?_⟩
      · obtain ⟨a, ha⟩ := hU_ne
        exact ⟨a, ha, (Finset.mem_filter.mp ha).2⟩
      · by_contra hpos; push Not at hpos
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq hU_card
    have hAP : A ∈ Psets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hgA_pos : 0 < g A v := by
      simp only [g, hAne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp (hAU hi)).2
    exact lt_of_lt_of_le hgA_pos (Finset.le_sup' (fun X ↦ g X v) hAP)
  obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
  have hm_pos : 0 < f v₀ := hf_pos v₀ hv₀K
  refine ⟨f v₀ / 2, by linarith, fun s' hclose hdep' ↦ ?_⟩
  obtain ⟨U, ℓ, hUcard, ⟨a, haU, ha_pos⟩, hle⟩ := hdep'
  let α : ℝ := ℓ (1, 0)
  let β : ℝ := ℓ (0, 1)
  have hℓ_eq : ∀ p : Plane, ℓ p = α * p.1 + β * p.2 := fun p ↦ by
    have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    simp [α, β, smul_eq_mul, mul_comm]
  have hr_pos : 0 < |α| + |β| := by
    by_contra hle0; push Not at hle0
    have hα : α = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg β]) (abs_nonneg α))
    have hβ : β = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg α]) (abs_nonneg β))
    have : ℓ (s'.steps a) = 0 := by rw [hℓ_eq, hα, hβ]; ring
    linarith
  let r : ℝ := |α| + |β|
  let v : Plane := (α / r, β / r)
  have hvK : v ∈ K := by
    change |α / r| + |β / r| = 1
    rw [abs_div, abs_div, abs_of_pos hr_pos, ← add_div]
    exact div_self hr_pos.ne'
  have hfv : f v₀ ≤ f v := hv₀_min hvK
  obtain ⟨A, hAP, hA_eq⟩ := Finset.exists_mem_eq_sup' hP_ne (fun X ↦ g X v)
  have hAcard : A.card = k + 1 := (Finset.mem_powersetCard.mp hAP).2
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAU : A ⊆ U := by
    intro i hi
    by_contra hiU
    have hle_i : ℓ (s'.steps i) ≤ 0 := hle i hiU
    have hvi_le : v.1 * (s'.steps i).1 + v.2 * (s'.steps i).2 ≤ 0 := by
      have h1 : v.1 * (s'.steps i).1 + v.2 * (s'.steps i).2 = ℓ (s'.steps i) / r := by
        rw [hℓ_eq]; dsimp only [v]; ring
      rw [h1]
      exact div_nonpos_of_nonpos_of_nonneg hle_i hr_pos.le
    have hvi_ge : f v₀ ≤ v.1 * (s.steps i).1 + v.2 * (s.steps i).2 := by
      have h1 : g A v ≤ v.1 * (s.steps i).1 + v.2 * (s.steps i).2 := by
        simp only [g, hAne, ↓reduceDIte]
        exact Finset.inf'_le _ hi
      linarith
    have hdiff : |(v.1 * (s'.steps i).1 + v.2 * (s'.steps i).2) -
        (v.1 * (s.steps i).1 + v.2 * (s.steps i).2)| < f v₀ / 2 := by
      have hrew : (v.1 * (s'.steps i).1 + v.2 * (s'.steps i).2) -
          (v.1 * (s.steps i).1 + v.2 * (s.steps i).2) =
          v.1 * ((s'.steps i).1 - (s.steps i).1) + v.2 * ((s'.steps i).2 - (s.steps i).2) := by ring
      rw [hrew]
      have h1 := abs_add_le (v.1 * ((s'.steps i).1 - (s.steps i).1))
        (v.2 * ((s'.steps i).2 - (s.steps i).2))
      rw [abs_mul, abs_mul] at h1
      have hci := hclose i
      have hvsum : |v.1| + |v.2| = 1 := hvK
      have hlt1 : |v.1| * |(s'.steps i).1 - (s.steps i).1| +
          |v.2| * |(s'.steps i).2 - (s.steps i).2| < (|v.1| + |v.2|) * (f v₀ / 2) := by
        have hpos_v : 0 < |v.1| ∨ 0 < |v.2| := by
          rcases lt_or_eq_of_le (abs_nonneg v.1) with h | h
          · exact Or.inl h
          · right; linarith
        rcases hpos_v with h | h
        · have ha1 : |v.1| * |(s'.steps i).1 - (s.steps i).1| < |v.1| * (f v₀ / 2) :=
            mul_lt_mul_of_pos_left hci.1 h
          have ha2 : |v.2| * |(s'.steps i).2 - (s.steps i).2| ≤ |v.2| * (f v₀ / 2) :=
            mul_le_mul_of_nonneg_left hci.2.le (abs_nonneg _)
          linarith
        · have ha1 : |v.1| * |(s'.steps i).1 - (s.steps i).1| ≤ |v.1| * (f v₀ / 2) :=
            mul_le_mul_of_nonneg_left hci.1.le (abs_nonneg _)
          have ha2 : |v.2| * |(s'.steps i).2 - (s.steps i).2| < |v.2| * (f v₀ / 2) :=
            mul_lt_mul_of_pos_left hci.2 h
          linarith
      rw [hvsum, one_mul] at hlt1
      linarith
    have hlt_abs := (abs_lt.mp hdiff).1
    linarith
  have := Finset.card_le_card hAU
  omega

/-- Reduce any non-collinear step list with `s.HasClosedDepth d` and `¬ s.HasClosedDepth (d - 1)`
(`3 ≤ n`, `1 ≤ d`, `d ≤ n`) to a general-position list preserving `¬ HasClosedDepth (d - 1)` and
not decreasing `treatProb`. -/
private lemma exists_generalPosition_exactDepth {n d : ℕ} (hn : 3 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (s : StepList n) (hnc : ¬ ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0)
    (hdepth : s.HasClosedDepth d) (hnd : ¬ s.HasClosedDepth (d - 1)) :
    ∃ (d' : ℕ) (s' : StepList n),
      1 ≤ d' ∧ d' ≤ d ∧ d' < n ∧ s.treatProb ≤ s'.treatProb ∧
      s'.IsGeneralPosition ∧ ¬ s'.HasClosedDepth (d - 1) ∧
      (∀ i : Fin n, i.val < d' → 0 < (s'.steps i).1) ∧
      (∀ i : Fin n, d' ≤ i.val → (s'.steps i).1 < 0) := by
  classical
  obtain ⟨U, ℓ, hUcard, ⟨a, haU, ha_pos⟩, hle⟩ := hdepth
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < ℓ (s.steps i)
  have hPU : P ⊆ U := fun i hi ↦ by
    by_contra hiU
    linarith [(Finset.mem_filter.mp hi).2, hle i hiU]
  have hd'_pos : 1 ≤ P.card := Finset.one_le_card.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩⟩
  have hd'_le : P.card ≤ d := le_trans (Finset.card_le_card hPU) hUcard
  have hd'_lt : P.card < n := by
    by_contra hge
    have hPle : P.card ≤ n := by simpa using Finset.card_le_univ P
    have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by rw [Fintype.card_fin]; omega)
    have hsum_pos : 0 < ∑ i : Fin n, ℓ (s.steps i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨a, Finset.mem_univ _⟩
      have hiP : i ∈ P := by rw [hPuniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hiP).2
    have hsum_zero : ∑ i : Fin n, ℓ (s.steps i) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    linarith
  obtain ⟨A, hA⟩ := StepList.exists_linearEquiv_fst_eq ℓ ⟨s.steps a, ha_pos.ne'⟩
  let s1 : StepList n := s.mapLinear A
  have hs1_prob : s1.treatProb = s.treatProb := s.treatProb_mapLinear A
  let d' : ℕ := P.card
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hI_card : I.card = P.card := by
    have : I.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  let Ic : Finset (Fin n) := Iᶜ
  let Pc : Finset (Fin n) := Pᶜ
  have hIc_card : Ic.card = Pc.card := by
    rw [Finset.card_compl, Finset.card_compl, hI_card]
  let ePos : I ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hI_card])
  let eNeg : Ic ≃ Pc := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hIc_card])
  let eSplitI : Fin n ≃ I ⊕ Ic :=
    { toFun := fun i ↦ if hi : i ∈ I then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ I := Finset.mem_compl.mp hi
          simp [hni] }
  let eSplitP : Fin n ≃ P ⊕ Pc :=
    { toFun := fun i ↦ if hi : i ∈ P then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by by_cases hi : i ∈ P <;> simp [hi]
      right_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hnp : i ∉ P := Finset.mem_compl.mp hi
          simp [hnp] }
  let σ : Equiv.Perm (Fin n) := eSplitI.trans ((Equiv.sumCongr ePos eNeg).trans eSplitP.symm)
  have hσ_mem : ∀ i : Fin n, i.val < d' ↔ σ i ∈ P := fun i ↦ by
    by_cases hi : i ∈ I
    · have hi' : i.val < d' := (Finset.mem_filter.mp hi).2
      have h1 : σ i = (ePos ⟨i, hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      exact ⟨fun _ ↦ (ePos ⟨i, hi⟩).property, fun _ ↦ hi'⟩
    · have hi' : ¬ i.val < d' := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h1 : σ i = (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val := by simp [σ, eSplitI, eSplitP, hi]
      rw [h1]
      have hnot : (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ P :=
        Finset.mem_compl.mp (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).property
      exact ⟨fun h ↦ absurd h hi', fun h ↦ absurd h hnot⟩
  let s2 : StepList n := s1.relabel σ
  have hs2_prob : s2.treatProb = s.treatProb := by
    rw [s1.treatProb_relabel σ, hs1_prob]
  have hnd2 : ¬ s2.HasClosedDepth (d - 1) := fun h ↦
    hnd ((s.hasClosedDepth_mapLinear (d - 1) A).mp ((s1.hasClosedDepth_relabel (d - 1) σ).mp h))
  have hnc2 : ¬ ∀ i j : Fin n, det2 (s2.steps i) (s2.steps j) = 0 := by
    intro hcol
    apply hnc
    have hdetA : ∀ u v : Plane, det2 (A u) (A v) = det2 (A (1, 0)) (A (0, 1)) * det2 u v := by
      intro u v
      have hu : u = u.1 • ((1, 0) : Plane) + u.2 • ((0, 1) : Plane) := by ext <;> simp
      have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
      conv_lhs => rw [hu, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdetA_ne : det2 (A (1, 0)) (A (0, 1)) ≠ 0 := by
      intro h0
      have h10 : A (1, 0) ≠ 0 := fun h ↦ by
        have := A.injective (h.trans (map_zero A).symm); simp at this
      have h01 : A (0, 1) ≠ 0 := fun h ↦ by
        have := A.injective (h.trans (map_zero A).symm); simp at this
      have hcomb : A ((A (0, 1)).1 • ((1, 0) : Plane) - (A (1, 0)).1 • ((0, 1) : Plane)) = 0 := by
        rw [map_sub, map_smul, map_smul]
        ext
        · simp; ring
        · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
          unfold det2 at h0; linarith
      have hcomb2 : A ((A (0, 1)).2 • ((1, 0) : Plane) - (A (1, 0)).2 • ((0, 1) : Plane)) = 0 := by
        rw [map_sub, map_smul, map_smul]
        ext
        · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
          unfold det2 at h0; linarith
        · simp; ring
      have hz1 := A.injective (hcomb.trans (map_zero A).symm)
      have hz2 := A.injective (hcomb2.trans (map_zero A).symm)
      have hx1 : (A (0, 1)).1 = 0 := by simpa using congrArg Prod.fst hz1
      have hx2 : (A (0, 1)).2 = 0 := by simpa using congrArg Prod.fst hz2
      exact h01 (Prod.ext hx1 hx2)
    intro i j
    have h := hcol (σ.symm i) (σ.symm j)
    change det2 (A (s.steps (σ (σ.symm i)))) (A (s.steps (σ (σ.symm j)))) = 0 at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdetA] at h
    exact (mul_eq_zero.mp h).resolve_left hdetA_ne
  have hup2 : ∀ i : Fin n, i.val < d' → 0 < (s2.steps i).1 := fun i hi ↦ by
    change 0 < (A (s.steps (σ i))).1
    rw [hA]
    exact (Finset.mem_filter.mp ((hσ_mem i).mp hi)).2
  have hdown2 : ∀ i : Fin n, d' ≤ i.val → (s2.steps i).1 ≤ 0 := fun i hi ↦ by
    change (A (s.steps (σ i))).1 ≤ 0
    rw [hA]
    have hnot : σ i ∉ P := fun h ↦ (not_lt.mpr hi) ((hσ_mem i).mpr h)
    exact not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
  obtain ⟨δ₀, hδ₀, hclose₀⟩ := s2.exists_pos_treatProb_le_of_close hn
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    exists_pos_not_hasClosedDepth_of_close (by omega : d - 1 < n) s2 hnc2 hnd2
  let δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨s', hs'_close, hup', hdown', hgp'⟩ :=
    StepList.exists_perturb_openDepth_generalPosition hn hd'_pos hd'_lt s2 hup2 hdown2 hδ
  refine ⟨d', s', hd'_pos, hd'_le, hd'_lt, ?_, hgp', ?_, hup', hdown'⟩
  · rw [← hs2_prob]
    exact hclose₀ s' fun i ↦
      ⟨lt_of_lt_of_le (hs'_close i).1 (min_le_left _ _),
       lt_of_lt_of_le (hs'_close i).2 (min_le_left _ _)⟩
  · exact hclose₁ s' fun i ↦
      ⟨lt_of_lt_of_le (hs'_close i).1 (min_le_right _ _),
       lt_of_lt_of_le (hs'_close i).2 (min_le_right _ _)⟩

/-- Contracted `N = n - 2t` step list obtained from a general-position `StepList n` by summing the
first `t` disjoint triples of `π` and leaving the remaining `n - 3t` steps as singletons. -/
noncomputable def contractStepList {n t : ℕ} (ht : 3 * t ≤ n) (hn4 : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) :
    StepList (n - 2 * t) where
  steps u :=
    if hu : u.val < t then
      s.steps (π ⟨3 * u.val, by omega⟩) +
      s.steps (π ⟨3 * u.val + 1, by omega⟩) +
      s.steps (π ⟨3 * u.val + 2, by omega⟩)
    else
      s.steps (π ⟨2 * t + u.val, by have := u.isLt; omega⟩)
  nonzero u := by
    split_ifs with hu
    · let i₀ : Fin n := π ⟨3 * u.val, by omega⟩
      let i₁ : Fin n := π ⟨3 * u.val + 1, by omega⟩
      let i₂ : Fin n := π ⟨3 * u.val + 2, by omega⟩
      have h01 : i₀ ≠ i₁ := π.injective.ne (by simp [Fin.ext_iff])
      have h02 : i₀ ≠ i₂ := π.injective.ne (by simp [Fin.ext_iff])
      have h12 : i₁ ≠ i₂ := π.injective.ne (by simp [Fin.ext_iff])
      let A : Finset (Fin n) := {i₀, i₁, i₂}
      have hAcard : A.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAu : A ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h
        rw [hAcard, Finset.card_univ, Fintype.card_fin] at this
        omega
      have hsum : ∑ i ∈ A, s.steps i = s.steps i₀ + s.steps i₁ + s.steps i₂ := by
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]
      intro h0
      have h1 := (hgp.1 A hAne hAu).1
      rw [hsum, h0] at h1
      exact h1 rfl
    · exact s.nonzero _
  sum_eq_zero := by
    have hsplit :
        (∑ u : Fin (n - 2 * t),
          if hu : u.val < t then
            s.steps (π ⟨3 * u.val, by omega⟩) +
            s.steps (π ⟨3 * u.val + 1, by omega⟩) +
            s.steps (π ⟨3 * u.val + 2, by omega⟩)
          else s.steps (π ⟨2 * t + u.val, by have := u.isLt; omega⟩)) =
        (∑ r : Fin t, (s.steps (π ⟨3 * r.val, by omega⟩) +
            s.steps (π ⟨3 * r.val + 1, by omega⟩) +
            s.steps (π ⟨3 * r.val + 2, by omega⟩))) +
        (∑ i : Fin n with 3 * t ≤ i.val, s.steps (π i)) := by
      have hpart : (Finset.univ : Finset (Fin (n - 2 * t))) =
          (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ u.val < t) ∪
          (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ ¬ u.val < t) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ u.val < t)
          (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ ¬ u.val < t) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_bij (fun u hu ↦ (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin t))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
        · intro r _
          exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
        · intro u hu
          have hlt : u.val < t := (Finset.mem_filter.mp hu).2
          simp [hlt]
      · refine Finset.sum_bij
          (fun u _ ↦ (⟨2 * t + u.val, by have := u.isLt; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro u hu
          have hge : ¬ u.val < t := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro u₁ _ u₂ _ h
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi
          have hge : 3 * t ≤ i.val := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val < n := i.isLt
          refine ⟨⟨i.val - 2 * t, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro u hu
          have hge : ¬ u.val < t := (Finset.mem_filter.mp hu).2
          simp [hge]
    have htriples :
        (∑ r : Fin t, (s.steps (π ⟨3 * r.val, by omega⟩) +
            s.steps (π ⟨3 * r.val + 1, by omega⟩) +
            s.steps (π ⟨3 * r.val + 2, by omega⟩))) =
        ∑ i : Fin n with i.val < 3 * t, s.steps (π i) := by
      have h1 : ∀ r : Fin t,
          s.steps (π ⟨3 * r.val, by omega⟩) +
          s.steps (π ⟨3 * r.val + 1, by omega⟩) +
          s.steps (π ⟨3 * r.val + 2, by omega⟩) =
          ∑ c : Fin 3, s.steps (π ⟨3 * r.val + c.val, by have := c.isLt; omega⟩) := by
        intro r; simp [Fin.sum_univ_three]
      simp_rw [h1, ← Fintype.sum_prod_type']
      refine Finset.sum_bij
        (fun rc _ ↦ (⟨3 * rc.1.val + rc.2.val,
          by have := rc.1.isLt; have := rc.2.isLt; omega⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro rc _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; have := rc.1.isLt; have := rc.2.isLt; omega⟩
      · intro rc₁ _ rc₂ _ h
        have hv := congrArg Fin.val h
        have h1 := rc₁.2.isLt; have h2 := rc₂.2.isLt
        dsimp at hv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro i hi
        have hilt : i.val < 3 * t := (Finset.mem_filter.mp hi).2
        refine ⟨(⟨i.val / 3, by omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩),
          Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp; omega
      · intro _ _; rfl
    rw [hsplit, htriples]
    have hpart2 : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < 3 * t) ∪
        (Finset.univ.filter fun i : Fin n ↦ 3 * t ≤ i.val) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj2 : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < 3 * t)
        (Finset.univ.filter fun i : Fin n ↦ 3 * t ≤ i.val) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    rw [← Finset.sum_union hdisj2, ← hpart2, Equiv.sum_comp π s.steps, s.sum_eq_zero]

/-- Unit-width helper: triple units (`u < t`) have width 3, singleton units have width 1. -/
def unitWidth (t : ℕ) {N : ℕ} (u : Fin N) : ℕ :=
  if u.val < t then 3 else 1

/-- Starting slot index of unit `j` under contracted ordering `τ : Equiv.Perm (Fin (n - 2 * t))`. -/
def unitPos {n t : ℕ} (τ : Equiv.Perm (Fin (n - 2 * t))) (j : ℕ) : ℕ :=
  ∑ i : Fin (n - 2 * t) with i.val < j, unitWidth t (τ i)

/-- Flattened list of `n` slot indices produced by expanding unit ordering `τ` with identity
internal triple orders. -/
def expandListBase {n t : ℕ} (ht : 3 * t ≤ n) (τ : Equiv.Perm (Fin (n - 2 * t))) :
    List (Fin n) :=
  (List.finRange (n - 2 * t)).flatMap fun j ↦
    if hj : (τ j).val < t then
      [⟨3 * (τ j).val, by omega⟩, ⟨3 * (τ j).val + 1, by omega⟩, ⟨3 * (τ j).val + 2, by omega⟩]
    else
      [⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩]

lemma expandListBase_take_length {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) :
    ∀ m : ℕ, m ≤ n - 2 * t →
      (((List.finRange (n - 2 * t)).take m).flatMap fun j ↦
        if hj : (τ j).val < t then
          [⟨3 * (τ j).val, by omega⟩, ⟨3 * (τ j).val + 1, by omega⟩,
           ⟨3 * (τ j).val + 2, by omega⟩]
        else
          ([⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩] : List (Fin n))).length =
      unitPos τ m := by
  intro m hm
  induction m with
  | zero => simp [unitPos]
  | succ m ih =>
    have htake : (List.finRange (n - 2 * t)).take (m + 1) =
        (List.finRange (n - 2 * t)).take m ++ [⟨m, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
    rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
    have hfilt : (Finset.univ.filter fun i : Fin (n - 2 * t) ↦ i.val < m + 1) =
        insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin (n - 2 * t) ↦ i.val < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    unfold unitPos
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unitWidth]
    split_ifs <;> simp

lemma expandListBase_length {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) :
    (expandListBase ht τ).length = n := by
  have h1 := expandListBase_take_length ht τ (n - 2 * t) le_rfl
  rw [List.take_of_length_le (by simp)] at h1
  change (expandListBase ht τ).length = unitPos τ (n - 2 * t) at h1
  rw [h1]
  unfold unitPos
  have huniv : (Finset.univ.filter fun i : Fin (n - 2 * t) ↦ i.val < n - 2 * t) = Finset.univ := by
    ext i; simp
  rw [huniv, Equiv.sum_comp τ (unitWidth t)]
  unfold unitWidth
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have hlt_card : (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ u.val < t).card = t := by
    have : (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ u.val < t).card =
        (Finset.range t).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  have hge_card : (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ ¬ u.val < t).card = n - 3 * t := by
    have hEq : (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ ¬ u.val < t) =
        Finset.univ \ (Finset.univ.filter fun u : Fin (n - 2 * t) ↦ u.val < t) := by
      ext u; simp
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hlt_card]
    omega
  rw [hlt_card, hge_card]
  omega

private lemma mem_expandListBase {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) (x : Fin n) :
    x ∈ expandListBase ht τ := by
  unfold expandListBase
  rw [List.mem_flatMap]
  by_cases hx : x.val < 3 * t
  · let u : Fin (n - 2 * t) := ⟨x.val / 3, by omega⟩
    let j : Fin (n - 2 * t) := τ.symm u
    refine ⟨j, List.mem_finRange j, ?_⟩
    have hτj : τ j = u := Equiv.apply_symm_apply τ u
    have hu_lt : (τ j).val < t := by rw [hτj]; dsimp [u]; omega
    simp only [hu_lt, ↓reduceDIte]
    rw [List.mem_cons, List.mem_cons, List.mem_singleton]
    have hτv : (τ j).val = x.val / 3 := by rw [hτj]
    have hmod : x.val = 3 * (x.val / 3) ∨ x.val = 3 * (x.val / 3) + 1 ∨
        x.val = 3 * (x.val / 3) + 2 := by omega
    rcases hmod with h | h | h
    · exact Or.inl (Fin.ext (by dsimp only; omega))
    · exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))
    · exact Or.inr (Or.inr (Fin.ext (by dsimp only; omega)))
  · let u : Fin (n - 2 * t) := ⟨x.val - 2 * t, by have := x.isLt; omega⟩
    let j : Fin (n - 2 * t) := τ.symm u
    refine ⟨j, List.mem_finRange j, ?_⟩
    have hτj : τ j = u := Equiv.apply_symm_apply τ u
    have hu_ge : ¬ (τ j).val < t := by rw [hτj]; dsimp [u]; omega
    simp only [hu_ge, ↓reduceDIte, List.mem_singleton]
    have hτv : (τ j).val = x.val - 2 * t := by rw [hτj]
    exact Fin.ext (by dsimp only; omega)

/-- Expansion permutation `layoutBase ht τ : Equiv.Perm (Fin n)` corresponding to contracted
unit ordering `τ` with identity internal triple orderings. -/
noncomputable def layoutBase {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) : Equiv.Perm (Fin n) :=
  let L := expandListBase ht τ
  have hlen : L.length = n := expandListBase_length ht τ
  let f : Fin n → Fin n := fun i ↦ L[i.val]'(by omega)
  have hf_surj : Function.Surjective f := fun x ↦ by
    obtain ⟨idx, hidx, hx⟩ := List.mem_iff_getElem.mp (mem_expandListBase ht τ x)
    have hidx_n : idx < n := by change idx < L.length at hidx; omega
    exact ⟨⟨idx, hidx_n⟩, hx⟩
  Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)

lemma unitPos_succ {n t : ℕ} (τ : Equiv.Perm (Fin (n - 2 * t)))
    {m : ℕ} (hm : m < n - 2 * t) :
    unitPos τ (m + 1) = unitPos τ m + unitWidth t (τ ⟨m, hm⟩) := by
  unfold unitPos
  have hfilt : (Finset.univ.filter fun i : Fin (n - 2 * t) ↦ i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin (n - 2 * t) ↦ i.val < m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

lemma unitPos_le_n {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) {m : ℕ} (hm : m ≤ n - 2 * t) :
    unitPos τ m ≤ n := by
  have h1 := expandListBase_take_length ht τ m hm
  have h2 := expandListBase_length ht τ
  have hsub := List.take_append_drop m (List.finRange (n - 2 * t))
  have hle : (((List.finRange (n - 2 * t)).take m).flatMap fun j ↦
        if hj : (τ j).val < t then
          [⟨3 * (τ j).val, by omega⟩, ⟨3 * (τ j).val + 1, by omega⟩,
           ⟨3 * (τ j).val + 2, by omega⟩]
        else
          ([⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩] : List (Fin n))).length ≤
      (expandListBase ht τ).length := by
    unfold expandListBase
    conv_rhs => rw [← hsub, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  omega

lemma unitPos_strictMono {n t : ℕ} (τ : Equiv.Perm (Fin (n - 2 * t))) :
    StrictMono (fun j : Fin (n - 2 * t) ↦ unitPos τ j.val) := by
  intro a b hab
  have hsub : (Finset.univ.filter fun s : Fin (n - 2 * t) ↦ s.val < a.val) ⊂
      (Finset.univ.filter fun s : Fin (n - 2 * t) ↦ s.val < b.val) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by simp⟩
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
  unfold unitPos
  refine Finset.sum_lt_sum_of_subset hsub.subset
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) (by simp) ?_ (fun _ _ _ ↦ Nat.zero_le _)
  unfold unitWidth; split_ifs <;> omega

private lemma expandListBase_split {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) (j : Fin (n - 2 * t)) :
    expandListBase ht τ =
      (((List.finRange (n - 2 * t)).take j.val).flatMap fun i ↦
        if hi : (τ i).val < t then
          [⟨3 * (τ i).val, by omega⟩, ⟨3 * (τ i).val + 1, by omega⟩,
           ⟨3 * (τ i).val + 2, by omega⟩]
        else
          ([⟨2 * t + (τ i).val, by have := (τ i).isLt; omega⟩] : List (Fin n))) ++
      (if hj : (τ j).val < t then
          [⟨3 * (τ j).val, by omega⟩, ⟨3 * (τ j).val + 1, by omega⟩,
           ⟨3 * (τ j).val + 2, by omega⟩]
        else
          [⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩]) ++
      (((List.finRange (n - 2 * t)).drop (j.val + 1)).flatMap fun i ↦
        if hi : (τ i).val < t then
          [⟨3 * (τ i).val, by omega⟩, ⟨3 * (τ i).val + 1, by omega⟩,
           ⟨3 * (τ i).val + 2, by omega⟩]
        else
          ([⟨2 * t + (τ i).val, by have := (τ i).isLt; omega⟩] : List (Fin n))) := by
  have hsplit : List.finRange (n - 2 * t) =
      (List.finRange (n - 2 * t)).take j.val ++ [j] ++
        (List.finRange (n - 2 * t)).drop (j.val + 1) := by
    have h1 := List.take_append_drop (j.val + 1) (List.finRange (n - 2 * t))
    have h2 : (List.finRange (n - 2 * t)).take (j.val + 1) =
        (List.finRange (n - 2 * t)).take j.val ++ [j] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [j.isLt])]; simp
    rw [← h2, h1]
  unfold expandListBase
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

lemma unitPos_succ_fin {n t : ℕ} (τ : Equiv.Perm (Fin (n - 2 * t)))
    (j : Fin (n - 2 * t)) :
    unitPos τ (j.val + 1) = unitPos τ j.val + unitWidth t (τ j) := by
  simpa using unitPos_succ τ j.isLt

lemma layoutBase_triple {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) (j : Fin (n - 2 * t)) (hj : (τ j).val < t) :
    unitPos τ j.val + 2 < n ∧
    layoutBase ht τ ⟨unitPos τ j.val, by
      have hstep := unitPos_succ_fin τ j
      have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
      simp only [unitWidth, hj, ↓reduceIte] at hstep; omega⟩ = ⟨3 * (τ j).val, by omega⟩ ∧
    layoutBase ht τ ⟨unitPos τ j.val + 1, by
      have hstep := unitPos_succ_fin τ j
      have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
      simp only [unitWidth, hj, ↓reduceIte] at hstep; omega⟩ = ⟨3 * (τ j).val + 1, by omega⟩ ∧
    layoutBase ht τ ⟨unitPos τ j.val + 2, by
      have hstep := unitPos_succ_fin τ j
      have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
      simp only [unitWidth, hj, ↓reduceIte] at hstep; omega⟩ = ⟨3 * (τ j).val + 2, by omega⟩ := by
  have hstep := unitPos_succ_fin τ j
  have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
  simp only [unitWidth, hj, ↓reduceIte] at hstep
  have hlt2 : unitPos τ j.val + 2 < n := by omega
  have hsplit := expandListBase_split ht τ j
  have hpre := expandListBase_take_length ht τ j.val j.isLt.le
  refine ⟨hlt2, ?_, ?_, ?_⟩
  · change (expandListBase ht τ)[unitPos τ j.val]'_ = _
    simp only [hsplit, List.append_assoc]
    rw [List.getElem_append_right (by rw [hpre]), List.getElem_append_left (by simp [hj, hpre])]
    simp [hj, hpre]
  · change (expandListBase ht τ)[unitPos τ j.val + 1]'_ = _
    simp only [hsplit, List.append_assoc]
    rw [List.getElem_append_right (by rw [hpre]; omega),
      List.getElem_append_left (by simp [hj, hpre])]
    simp [hj, hpre]
  · change (expandListBase ht τ)[unitPos τ j.val + 2]'_ = _
    simp only [hsplit, List.append_assoc]
    rw [List.getElem_append_right (by rw [hpre]; omega),
      List.getElem_append_left (by simp [hj, hpre])]
    simp [hj, hpre]

lemma layoutBase_singleton {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) (j : Fin (n - 2 * t)) (hj : ¬ (τ j).val < t) :
    unitPos τ j.val < n ∧
    layoutBase ht τ ⟨unitPos τ j.val, by
      have hstep := unitPos_succ_fin τ j
      have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
      simp only [unitWidth, hj, ↓reduceIte] at hstep; omega⟩ =
      ⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩ := by
  have hstep := unitPos_succ_fin τ j
  have hle := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
  simp only [unitWidth, hj, ↓reduceIte] at hstep
  have hsplit := expandListBase_split ht τ j
  have hpre := expandListBase_take_length ht τ j.val j.isLt.le
  refine ⟨by omega, ?_⟩
  change (expandListBase ht τ)[unitPos τ j.val]'_ = _
  simp only [hsplit, List.append_assoc]
  rw [List.getElem_append_right (by rw [hpre]), List.getElem_append_left (by simp [hj, hpre])]
  simp [hj, hpre]

lemma layoutBase_singleton_of_ge {n t : ℕ} (ht : 3 * t ≤ n)
    (τ : Equiv.Perm (Fin (n - 2 * t))) (x : Fin n) (hx : 3 * t ≤ (layoutBase ht τ x).val) :
    ∃ j : Fin (n - 2 * t), ¬ (τ j).val < t ∧ x.val = unitPos τ j.val := by
  let u : Fin (n - 2 * t) := ⟨(layoutBase ht τ x).val - 2 * t, by
    have := (layoutBase ht τ x).isLt; omega⟩
  let j : Fin (n - 2 * t) := τ.symm u
  have hτj : τ j = u := Equiv.apply_symm_apply τ u
  have hj_ge : ¬ (τ j).val < t := by rw [hτj]; dsimp [u]; omega
  obtain ⟨hpos_lt, hval⟩ := layoutBase_singleton ht τ j hj_ge
  have hEq : layoutBase ht τ ⟨unitPos τ j.val, hpos_lt⟩ = layoutBase ht τ x := by
    rw [hval]
    apply Fin.ext
    have hτv : (τ j).val = (layoutBase ht τ x).val - 2 * t := by rw [hτj]
    dsimp only
    omega
  exact ⟨j, hj_ge, congrArg Fin.val ((layoutBase ht τ).injective hEq).symm⟩

/-- Waypoint correspondence between `π * StepList.permBlock ht g * layoutBase ht τ`
and the contracted walk `τ` on `contractStepList`. -/
lemma waypoint_contract_eq {n t : ℕ} (ht : 3 * t ≤ n) (hn4 : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 2 * t)))
    (g : Fin t → Equiv.Perm (Fin 3)) :
    ∀ m : ℕ, m ≤ n - 2 * t →
      s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (unitPos τ m) =
        (contractStepList ht hn4 s hgp π).waypoint τ m := by
  intro m hm
  induction m with
  | zero => simp [unitPos, StepList.waypoint_zero]
  | succ m ih =>
    let j : Fin (n - 2 * t) := ⟨m, hm⟩
    have hstep_pos := unitPos_succ τ j.isLt
    have hwp_con := (contractStepList ht hn4 s hgp π).waypoint_succ τ j
    rw [hstep_pos, hwp_con, ← ih (by omega)]
    by_cases hj : (τ j).val < t
    · simp only [unitWidth, hj, ↓reduceIte]
      obtain ⟨hlt2, h0, h1, h2⟩ := layoutBase_triple ht τ j hj
      have hlt2' : unitPos τ m + 2 < n := hlt2
      let p0 : Fin n := ⟨unitPos τ m, by omega⟩
      let p1 : Fin n := ⟨unitPos τ m + 1, by omega⟩
      let p2 : Fin n := ⟨unitPos τ m + 2, by omega⟩
      have hws0 := s.waypoint_succ (π * StepList.permBlock ht g * layoutBase ht τ) p0
      have hws1 := s.waypoint_succ (π * StepList.permBlock ht g * layoutBase ht τ) p1
      have hws2 := s.waypoint_succ (π * StepList.permBlock ht g * layoutBase ht τ) p2
      have hwp3 : s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (unitPos τ m + 3) =
          s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (unitPos τ m) +
            s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p0) +
            s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p1) +
            s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p2) := by
        calc s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (unitPos τ m + 3)
            = s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (p2.val + 1) := rfl
          _ = s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (p1.val + 1) +
                s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p2) := hws2
          _ = s.waypoint (π * StepList.permBlock ht g * layoutBase ht τ) (p0.val + 1) +
                s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p1) +
                s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p2) := by rw [hws1]
          _ = _ := by rw [hws0]
      rw [hwp3]
      let r : Fin t := ⟨(τ j).val, hj⟩
      have ha0 : (π * StepList.permBlock ht g * layoutBase ht τ) p0 =
          π ⟨3 * r.val + (g r 0).val, by have := (g r 0).isLt; omega⟩ := by
        simp only [Equiv.Perm.mul_apply]
        change π (StepList.permBlock ht g (layoutBase ht τ ⟨unitPos τ j.val, _⟩)) = _
        rw [h0]
        have hb := StepList.permBlock_apply_block ht g r 0
        simpa [r] using congrArg π hb
      have ha1 : (π * StepList.permBlock ht g * layoutBase ht τ) p1 =
          π ⟨3 * r.val + (g r 1).val, by have := (g r 1).isLt; omega⟩ := by
        simp only [Equiv.Perm.mul_apply]
        change π (StepList.permBlock ht g (layoutBase ht τ ⟨unitPos τ j.val + 1, _⟩)) = _
        rw [h1]
        have hb := StepList.permBlock_apply_block ht g r 1
        simpa [r] using congrArg π hb
      have ha2 : (π * StepList.permBlock ht g * layoutBase ht τ) p2 =
          π ⟨3 * r.val + (g r 2).val, by have := (g r 2).isLt; omega⟩ := by
        simp only [Equiv.Perm.mul_apply]
        change π (StepList.permBlock ht g (layoutBase ht τ ⟨unitPos τ j.val + 2, _⟩)) = _
        rw [h2]
        have hb := StepList.permBlock_apply_block ht g r 2
        simpa [r] using congrArg π hb
      have hsum3 :
          s.steps (π ⟨3 * r.val + (g r 0).val, by have := (g r 0).isLt; omega⟩) +
          s.steps (π ⟨3 * r.val + (g r 1).val, by have := (g r 1).isLt; omega⟩) +
          s.steps (π ⟨3 * r.val + (g r 2).val, by have := (g r 2).isLt; omega⟩) =
          s.steps (π ⟨3 * r.val, by omega⟩) +
          s.steps (π ⟨3 * r.val + 1, by omega⟩) +
          s.steps (π ⟨3 * r.val + 2, by omega⟩) := by
        have hcomp := Equiv.sum_comp (g r)
          (fun c : Fin 3 ↦ s.steps (π ⟨3 * r.val + c.val, by have := c.isLt; omega⟩))
        simp only [Fin.sum_univ_three, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at hcomp
        exact hcomp
      change _ + s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p0) +
          s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p1) +
          s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p2) =
        _ + (if h : (τ j).val < t then
            s.steps (π ⟨3 * (τ j).val, by omega⟩) +
            s.steps (π ⟨3 * (τ j).val + 1, by omega⟩) +
            s.steps (π ⟨3 * (τ j).val + 2, by omega⟩)
          else _)
      simp only [hj, ↓reduceDIte, ha0, ha1, ha2]
      have hreassoc : ∀ w a b c : Plane, w + a + b + c = w + (a + b + c) := fun w a b c ↦ by abel
      rw [hreassoc, hsum3]
    · simp only [unitWidth, hj, ↓reduceIte]
      obtain ⟨hlt, h0⟩ := layoutBase_singleton ht τ j hj
      let p0 : Fin n := ⟨unitPos τ m, hlt⟩
      have hws0 := s.waypoint_succ (π * StepList.permBlock ht g * layoutBase ht τ) p0
      dsimp only [p0] at hws0
      rw [hws0]
      have ha0 : (π * StepList.permBlock ht g * layoutBase ht τ) p0 =
          π ⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩ := by
        simp only [Equiv.Perm.mul_apply]
        change π (StepList.permBlock ht g (layoutBase ht τ ⟨unitPos τ j.val, _⟩)) = _
        rw [h0]
        rw [StepList.permBlock_apply_ge ht g ⟨2 * t + (τ j).val, by have := (τ j).isLt; omega⟩
          (by dsimp; omega)]
      change _ + s.steps ((π * StepList.permBlock ht g * layoutBase ht τ) p0) =
        _ + (if h : (τ j).val < t then _ else s.steps (π ⟨2 * t + (τ j).val, _⟩))
      simp only [hj, ↓reduceDIte, ha0]

/-- **Random Disjoint Triple-Contraction Multiplication**: for `n ≥ 24`, `3 ≤ d`, and any
general-position `s : StepList n` with `d' ≤ d` positive `x`-steps and `¬ s.HasClosedDepth (d - 1)`,
`s.treatProb ≤ 16 (1 + log n) d exp(-d² / (120 n)) / n`. -/
private lemma treatProb_le_of_exactDepth_mul_exp {n d d' : ℕ} (hn : 24 ≤ n) (hd : 3 ≤ d)
    (hd'd : d' ≤ d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d' → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d' ≤ i.val → (s.steps i).1 < 0)
    (hnd : ¬ s.HasClosedDepth (d - 1)) :
    s.treatProb ≤ 16 * (1 + Real.log (n : ℝ)) * (d : ℝ) *
      Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) / (n : ℝ) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let t : ℕ := n / 12
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have ht : 3 * t ≤ n := by dsimp [t]; omega
  have h6t : 6 * t < n := by dsimp [t]; omega
  let N : ℕ := n - 2 * t
  have hN3 : 3 ≤ N := by dsimp [N, t]; omega
  have : NeZero N := ⟨by omega⟩
  -- For each `π`, choose a relabeling `ρ π : Equiv.Perm (Fin N)` mapping marked singleton units
  -- `Mcon π` to `{0, ..., |Mcon π| - 1}`.
  let Mcon (π : Equiv.Perm (Fin n)) : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N ↦
      t ≤ u.val ∧ (π ⟨2 * t + u.val, by have := u.isLt; omega⟩).val < d'
  have hMcon_le : ∀ π : Equiv.Perm (Fin n), (Mcon π).card ≤ d' := fun π ↦ by
    have : (Mcon π).card ≤ (Finset.range d').card := by
      refine Finset.card_le_card_of_injOn
        (fun u : Fin N ↦ (π ⟨2 * t + u.val, by have := u.isLt; omega⟩).val) ?_ ?_
      · intro u hu
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.2)
      · intro u₁ _ u₂ _ h
        have h1 := π.injective (Fin.ext h)
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    simpa using this
  have hrelabel_Mcon : ∀ π : Equiv.Perm (Fin n), ∃ ρ : Equiv.Perm (Fin N),
      ∀ u : Fin N, u ∈ Mcon π ↔ (ρ.symm u).val < (Mcon π).card := fun π ↦ by
    let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < (Mcon π).card
    have hI_card : I.card = (Mcon π).card := by
      have hMc_leN : (Mcon π).card ≤ N := by simpa using Finset.card_le_univ (Mcon π)
      have : I.card = (Finset.range (Mcon π).card).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
      rw [this, Finset.card_range]
    let ePos : I ≃ Mcon π :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hI_card])
    let eNeg : (Iᶜ : Finset (Fin N)) ≃ ((Mcon π)ᶜ : Finset (Fin N)) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hI_card])
    let eSplitI : Fin N ≃ I ⊕ (Iᶜ : Finset (Fin N)) :=
      { toFun := fun i ↦
          if hi : i ∈ I then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
        right_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ I := Finset.mem_compl.mp hi; simp [hni] }
    let eSplitM : Fin N ≃ Mcon π ⊕ ((Mcon π)ᶜ : Finset (Fin N)) :=
      { toFun := fun i ↦ if hi : i ∈ Mcon π then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i ↦ by by_cases hi : i ∈ Mcon π <;> simp [hi]
        right_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ Mcon π := Finset.mem_compl.mp hi; simp [hni] }
    let ρ : Equiv.Perm (Fin N) := eSplitI.trans ((Equiv.sumCongr ePos eNeg).trans eSplitM.symm)
    refine ⟨ρ, fun u ↦ ?_⟩
    have hρ_mem : ∀ i : Fin N, i.val < (Mcon π).card ↔ ρ i ∈ Mcon π := fun i ↦ by
      by_cases hi : i ∈ I
      · have hi' : i.val < (Mcon π).card := (Finset.mem_filter.mp hi).2
        have h1 : ρ i = (ePos ⟨i, hi⟩).val := by simp [ρ, eSplitI, eSplitM, hi]
        rw [h1]
        exact ⟨fun _ ↦ (ePos ⟨i, hi⟩).property, fun _ ↦ hi'⟩
      · have hi' : ¬ i.val < (Mcon π).card :=
          fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h1 : ρ i = (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val := by simp [ρ, eSplitI, eSplitM, hi]
        rw [h1]
        have hnot : (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ Mcon π :=
          Finset.mem_compl.mp (eNeg ⟨i, Finset.mem_compl.mpr hi⟩).property
        exact ⟨fun h ↦ absurd h hi', fun h ↦ absurd h hnot⟩
    simpa [Equiv.apply_symm_apply] using (hρ_mem (ρ.symm u)).symm
  -- Define the "good quadruple" predicate on `(π, τ, g, r)`.
  let GoodQuad (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin N))
      (g : Fin t → Equiv.Perm (Fin 3)) (r : Fin n) : Prop :=
    let σ := π * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r
    s.IsSimpleWalk σ ∧
    ∃ (side : Bool) (p q : Fin n),
      p ≠ q ∧
      (σ p).val < d' ∧ (σ ((finRotate n)⁻¹ q)).val < d' ∧
      3 * t ≤ (layoutBase ht τ (p + r)).val ∧
      3 * t ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val ∧
      ∀ j : Fin n, j ≠ p → j ≠ q →
        (if side then (-1 : ℝ) else 1) *
          det2 (s.waypoint σ q.val - s.waypoint σ p.val)
            (s.waypoint σ j.val - s.waypoint σ p.val) < 0
  -- Double-count `GoodQuad` over `Equiv.Perm (Fin n) × Equiv.Perm (Fin N) × (Fin t → S_3) × Fin n`.
  -- Lower bound: fix `(τ, g)`, count `(π, r)` via unique `π` per simple `σ` and ≥ `n - 6t` shifts.
  have hLHS :
      (n - 6 * t) * N.factorial * 6 ^ t * (Finset.univ.filter s.IsSimpleWalk).card ≤
        ∑ π : Equiv.Perm (Fin n),
          ∑ τ : Equiv.Perm (Fin N),
            ∑ g : Fin t → Equiv.Perm (Fin 3),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
    have hreidx : ∀ (τ : Equiv.Perm (Fin N)) (g : Fin t → Equiv.Perm (Fin 3)),
        (n - 6 * t) * (Finset.univ.filter s.IsSimpleWalk).card ≤
          ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
      intro τ g
      let e (r : Fin n) : Equiv.Perm (Fin n) :=
        StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r
      have hswap_r :
          ∑ π : Equiv.Perm (Fin n), (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card =
          ∑ σ : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hinner_r : ∀ r : Fin n,
            ∑ π : Equiv.Perm (Fin n), (if GoodQuad π τ g r then 1 else 0) =
            ∑ σ : Equiv.Perm (Fin n), (if GoodQuad (σ * (e r)⁻¹) τ g r then 1 else 0) := fun r ↦ by
          refine Fintype.sum_equiv (Equiv.mulRight (e r)) _ _ fun π ↦ ?_
          simp [mul_assoc]
        simp_rw [hinner_r]
        exact Finset.sum_comm
      rw [hswap_r]
      have hper_σ : ∀ σ ∈ Finset.univ.filter s.IsSimpleWalk,
          n - 6 * t ≤ (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card := by
        intro σ hσ
        have hsimp : s.IsSimpleWalk σ := (Finset.mem_filter.mp hσ).2
        obtain ⟨p, q, hp, hq, hlt, hsup⟩ :=
          s.exists_supporting_chord_marked_ends (by omega) hgp hup hdown σ hsimp
        have hpq : p ≠ q := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        obtain ⟨side, hside⟩ : ∃ side : Bool, ∀ j : Fin n, j ≠ p → j ≠ q →
            (if side then (-1 : ℝ) else 1) *
              det2 (s.waypoint σ q.val - s.waypoint σ p.val)
                (s.waypoint σ j.val - s.waypoint σ p.val) < 0 := by
          rcases hsup with hneg | hpos
          · exact ⟨false, fun j hjp hjq ↦ by simpa using hneg j hjp hjq⟩
          · exact ⟨true, fun j hjp hjq ↦ by simp only [↓reduceIte]; linarith [hpos j hjp hjq]⟩
        let TripleSlots : Finset (Fin n) :=
          Finset.univ.filter fun x : Fin n ↦ (layoutBase ht τ x).val < 3 * t
        have hTS_card : TripleSlots.card = 3 * t := by
          have : TripleSlots.card = (Finset.range (3 * t)).card := by
            refine Finset.card_bij (fun x _ ↦ (layoutBase ht τ x).val) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
            · intro x₁ _ x₂ _ h; exact (layoutBase ht τ).injective (Fin.ext h)
            · intro m hm
              have hm' := Finset.mem_range.mp hm
              refine ⟨(layoutBase ht τ).symm ⟨m, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp [hm']
              · simp
          rw [this, Finset.card_range]
        let e₁ : Fin n := p
        let e₂ : Fin n := (finRotate n)⁻¹ q
        let BadR : Finset (Fin n) :=
          TripleSlots.image (fun x ↦ x - e₁) ∪ TripleSlots.image (fun x ↦ x - e₂)
        have hBadR_le : BadR.card ≤ 6 * t := by
          calc BadR.card
              ≤ (TripleSlots.image (fun x ↦ x - e₁)).card +
                  (TripleSlots.image (fun x ↦ x - e₂)).card := Finset.card_union_le _ _
            _ ≤ TripleSlots.card + TripleSlots.card :=
                add_le_add Finset.card_image_le Finset.card_image_le
            _ = 6 * t := by omega
        have hGood_sub : Finset.univ \ BadR ⊆
            Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r := by
          intro r hr
          have hr_not : r ∉ BadR := (Finset.mem_sdiff.mp hr).2
          have h1 : 3 * t ≤ (layoutBase ht τ (p + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨p + r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)
            dsimp [e₁]; abel
          have h2 : 3 * t ≤ (layoutBase ht τ ((finRotate n)⁻¹ q + r)).val := by
            by_contra hlt_3t; push Not at hlt_3t
            apply hr_not
            refine Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(finRotate n)⁻¹ q + r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_3t⟩, ?_⟩)
            dsimp [e₂]; abel
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hσ_eq :
              σ * (e r)⁻¹ * StepList.permBlock ht g * layoutBase ht τ * Equiv.addRight r = σ := by
            dsimp only [e]
            group
          dsimp only [GoodQuad]
          rw [hσ_eq]
          exact ⟨hsimp, side, p, q, hpq, hp, hq, h1, h2, hside⟩
        calc n - 6 * t ≤ n - BadR.card := Nat.sub_le_sub_left hBadR_le n
          _ = (Finset.univ \ BadR).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hGood_sub
      calc (n - 6 * t) * (Finset.univ.filter s.IsSimpleWalk).card
          = ∑ _σ ∈ Finset.univ.filter s.IsSimpleWalk, (n - 6 * t) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ Finset.univ.filter s.IsSimpleWalk,
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_sum hper_σ
        _ ≤ ∑ σ : Equiv.Perm (Fin n),
              (Finset.univ.filter fun r : Fin n ↦ GoodQuad (σ * (e r)⁻¹) τ g r).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hcard_G : Fintype.card (Fin t → Equiv.Perm (Fin 3)) = 6 ^ t := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; norm_num
    have hcard_N : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hsum_comm :
        (∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card) =
        ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_comm
    rw [hsum_comm]
    calc (n - 6 * t) * N.factorial * 6 ^ t * (Finset.univ.filter s.IsSimpleWalk).card
        = ∑ _τ : Equiv.Perm (Fin N), ∑ _g : Fin t → Equiv.Perm (Fin 3),
            (n - 6 * t) * (Finset.univ.filter s.IsSimpleWalk).card := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_G, hcard_N, smul_eq_mul]
            ring
      _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card :=
          Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hreidx τ g
  -- Upper bound for fixed `π`: `τ` must have a supporting chord on relabeled `contractStepList`,
  -- `g` must avoid all bad triples on `π`, and `r` has at most `n` choices.
  have hRHS_per_π : ∀ π : Equiv.Perm (Fin n),
      ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) *
      ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
    intro π
    obtain ⟨ρ, hρ⟩ := hrelabel_Mcon π
    let sCon : StepList N := (contractStepList ht (by omega) s hgp π).relabel ρ
    let GoodTau : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun τ ↦
      ∃ (side : Bool) (p' k' : Fin N), 1 ≤ k'.val ∧
        HasSupportingChordAt sCon (Mcon π).card side p' k' (ρ⁻¹ * τ)
    let GoodG : Finset (Fin t → Equiv.Perm (Fin 3)) := Finset.univ.filter fun g ↦
      ∀ rb : Fin t, ¬ s.IsBadTripleOrder
        ((π * StepList.permBlock ht g) ⟨3 * rb.val, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 1, by omega⟩)
        ((π * StepList.permBlock ht g) ⟨3 * rb.val + 2, by omega⟩)
    have hQuad_imp : ∀ τ g r, GoodQuad π τ g r → τ ∈ GoodTau ∧ g ∈ GoodG := by
      intro τ g r hq
      obtain ⟨hsimp, side, p, q, hpq, hp_mark, hq_mark, hp_sing, hq_sing, hsup⟩ := hq
      let σ₀ : Equiv.Perm (Fin n) := π * StepList.permBlock ht g * layoutBase ht τ
      let σ : Equiv.Perm (Fin n) := σ₀ * Equiv.addRight r
      have hsimp₀ : s.IsSimpleWalk σ₀ := (isSimpleWalk_comp_addRight s σ₀ r).mp hsimp
      constructor
      · -- Supporting chord descends to `ρ⁻¹ * τ` on `sCon`.
        obtain ⟨a, ha_ge, ha_pos⟩ := layoutBase_singleton_of_ge ht τ (p + r) hp_sing
        obtain ⟨b, hb_ge, hb_pos⟩ := layoutBase_singleton_of_ge ht τ ((finRotate n)⁻¹ q + r) hq_sing
        let c : Fin N := finRotate N b
        have hrot_inv_n : ∀ x : Fin n, (finRotate n)⁻¹ x = x - ⟨1, by omega⟩ := fun x ↦ by
          apply (finRotate n).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega),
            sub_add_cancel]
        have hq_pos : (q + r).val = unitPos τ c.val := by
          have hb_step := unitPos_succ_fin τ b
          simp only [unitWidth, hb_ge, ↓reduceIte] at hb_step
          have hqr_eq : q + r = ((finRotate n)⁻¹ q + r) + ⟨1, by omega⟩ := by
            rw [hrot_inv_n]; abel
          have hval_add : (q + r).val = (unitPos τ b.val + 1) % n := by
            rw [hqr_eq, Fin.val_add, hb_pos]
          by_cases hblast : b.val + 1 < N
          · have hc_val : c.val = b.val + 1 := by
              dsimp only [c]; rw [finRotate_eq_add_one (by omega), Fin.val_add]
              exact Nat.mod_eq_of_lt hblast
            have hlt_n : unitPos τ b.val + 1 < n := by
              have h1 := unitPos_strictMono τ (show b < c by rw [Fin.lt_def]; omega)
              dsimp only at h1
              have h2 := unitPos_le_n ht τ (show c.val + 1 ≤ n - 2 * t by omega)
              have h3 := unitPos_succ_fin τ c
              have hw : 1 ≤ unitWidth t (τ c) := by unfold unitWidth; split_ifs <;> omega
              omega
            rw [hval_add, Nat.mod_eq_of_lt hlt_n, hc_val, hb_step]
          · have hbe : b.val + 1 = N := by have := b.isLt; omega
            have hc0 : c.val = 0 := by
              dsimp only [c]; rw [finRotate_eq_add_one (by omega), Fin.val_add]
              change (b.val + 1) % N = 0; rw [hbe, Nat.mod_self]
            have htot : unitPos τ N = n := by
              have h1 := expandListBase_take_length ht τ N le_rfl
              rw [List.take_of_length_le (by simp [N])] at h1
              exact h1.symm.trans (expandListBase_length ht τ)
            rw [hval_add, ← hb_step, hbe, htot, Nat.mod_self, hc0]
            unfold unitPos
            have : (Finset.univ.filter fun i : Fin N ↦ i.val < 0) = ∅ := by ext i; simp
            rw [this, Finset.sum_empty]
        have hac : a ≠ c := by
          intro hEq
          apply hpq
          have h1 : p + r = q + r := Fin.ext (by rw [ha_pos, hq_pos, hEq])
          exact add_right_cancel h1
        let k' : Fin N := c - a
        have hk'1 : 1 ≤ k'.val := by
          by_contra h0
          have hk0 : (c - a).val = 0 := by omega
          exact hac (sub_eq_zero.mp (Fin.ext hk0)).symm
        have ha_add_k : a + k' = c := add_sub_cancel a c
        have hpos_lt : ∀ j : Fin N, unitPos τ j.val < n := fun j ↦ by
          have h1 := unitPos_succ_fin τ j
          have h2 := unitPos_le_n ht τ (show j.val + 1 ≤ n - 2 * t by omega)
          have hw : 1 ≤ unitWidth t (τ j) := by unfold unitWidth; split_ifs <;> omega
          omega
        have hwp_rel : ∀ j : Fin N,
            sCon.waypoint (ρ⁻¹ * τ) j.val =
              s.waypoint σ (-r + ⟨unitPos τ j.val, hpos_lt j⟩ : Fin n).val -
                s.waypoint σ (-r).val := by
          intro j
          have h1 : sCon.waypoint (ρ⁻¹ * τ) j.val =
              (contractStepList ht (by omega) s hgp π).waypoint τ j.val := by
            dsimp only [sCon]
            rw [StepList.waypoint_relabel, mul_inv_cancel_left]
          rw [h1, ← waypoint_contract_eq ht (by omega) s hgp π τ g j.val j.isLt.le]
          change s.waypoint σ₀ (unitPos τ j.val) = _
          have hσ0_eq : σ₀ = σ * Equiv.addRight (-r) := by
            apply Equiv.ext; intro x; simp [σ]
          rw [hσ0_eq]
          exact (waypoint_shift_sub (by omega) s σ (-r) (unitPos τ j.val) (hpos_lt j)).symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, side, a, k', hk'1, ?_, ?_, ?_⟩
        · -- Marked first step `(ρ⁻¹ * τ) a`.
          have hτa_mem : τ a ∈ Mcon π := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
            have h1 := (layoutBase_singleton ht τ a ha_ge).2
            have ha_fin : (⟨unitPos τ a.val, (layoutBase_singleton ht τ a ha_ge).1⟩ : Fin n) =
                p + r := Fin.ext ha_pos.symm
            have h2 : σ p = π ⟨2 * t + (τ a).val, by have := (τ a).isLt; omega⟩ := by
              change π (StepList.permBlock ht g (layoutBase ht τ (p + r))) = _
              rw [← ha_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
            rwa [← h2]
          exact (hρ (τ a)).mp hτa_mem
        · -- Marked last step `(ρ⁻¹ * τ) ((finRotate N)⁻¹ (a + k'))`.
          rw [ha_add_k]
          have hcb : (finRotate N)⁻¹ c = b := by
            dsimp only [c]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [hcb]
          have hτb_mem : τ b ∈ Mcon π := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
            have h1 := (layoutBase_singleton ht τ b hb_ge).2
            have hb_fin : (⟨unitPos τ b.val, (layoutBase_singleton ht τ b hb_ge).1⟩ : Fin n) =
                (finRotate n)⁻¹ q + r := Fin.ext hb_pos.symm
            have h2 : σ ((finRotate n)⁻¹ q) =
                π ⟨2 * t + (τ b).val, by have := (τ b).isLt; omega⟩ := by
              change π (StepList.permBlock ht g (layoutBase ht τ ((finRotate n)⁻¹ q + r))) = _
              rw [← hb_fin, h1, StepList.permBlock_apply_ge ht g _ (by dsimp; omega)]
            rwa [← h2]
          exact (hρ (τ b)).mp hτb_mem
        · -- Strictly supporting side inequality on every `j ≠ a, a + k'`.
          intro j hja hjak
          rw [ha_add_k] at hjak ⊢
          rw [hwp_rel c, hwp_rel a, hwp_rel j]
          have hpa : (-r + ⟨unitPos τ a.val, hpos_lt a⟩ : Fin n) = p := by
            have h1 : (⟨unitPos τ a.val, hpos_lt a⟩ : Fin n) = p + r := Fin.ext ha_pos.symm
            rw [h1]; abel
          have hqc : (-r + ⟨unitPos τ c.val, hpos_lt c⟩ : Fin n) = q := by
            have h1 : (⟨unitPos τ c.val, hpos_lt c⟩ : Fin n) = q + r := Fin.ext hq_pos.symm
            rw [h1]; abel
          rw [hpa, hqc, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
          let j' : Fin n := -r + ⟨unitPos τ j.val, hpos_lt j⟩
          have hj'p : j' ≠ p := fun h ↦ hja ((unitPos_strictMono τ).injective (by
            have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                ⟨unitPos τ a.val, hpos_lt a⟩ := by
              have := congrArg (fun x : Fin n ↦ x + r) (h.trans hpa.symm)
              simpa [j'] using this
            exact congrArg Fin.val h1))
          have hj'q : j' ≠ q := fun h ↦ hjak ((unitPos_strictMono τ).injective (by
            have h1 : (⟨unitPos τ j.val, hpos_lt j⟩ : Fin n) =
                ⟨unitPos τ c.val, hpos_lt c⟩ := by
              have := congrArg (fun x : Fin n ↦ x + r) (h.trans hqc.symm)
              simpa [j'] using this
            exact congrArg Fin.val h1))
          exact hsup j' hj'p hj'q
      · -- Bad-triple avoidance on every block `rb : Fin t`.
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun rb ↦ ?_⟩
        let j : Fin N := τ.symm ⟨rb.val, by omega⟩
        have hτj : τ j = ⟨rb.val, by omega⟩ := Equiv.apply_symm_apply τ _
        have hj_lt : (τ j).val < t := by rw [hτj]; exact rb.isLt
        obtain ⟨hlt2, h0, h1, h2⟩ := layoutBase_triple ht τ j hj_lt
        intro hbad
        apply s.not_isSimpleWalk_of_isBadTripleOrder (by omega) σ₀ (unitPos τ j.val) hlt2 _ hsimp₀
        have heq0 : σ₀ ⟨unitPos τ j.val, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h0]; simp [hτj]
        have heq1 : σ₀ ⟨unitPos τ j.val + 1, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val + 1, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h1]; simp [hτj]
        have heq2 : σ₀ ⟨unitPos τ j.val + 2, by omega⟩ =
            (π * StepList.permBlock ht g) ⟨3 * rb.val + 2, by omega⟩ := by
          simp only [σ₀, Equiv.Perm.mul_apply]; rw [h2]; simp [hτj]
        rwa [heq0, heq1, heq2]
    have hnat_bound :
        (∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card) ≤
        n * GoodTau.card * GoodG.card := by
      have hterm : ∀ τ g,
          (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card ≤
            if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0 := fun τ g ↦ by
        split_ifs with h
        · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        · have hemp : (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro r hr
            exact h (hQuad_imp τ g r (Finset.mem_filter.mp hr).2)
          rw [hemp, Finset.card_empty]
      calc _ ≤ ∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
                if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0 :=
            Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun g _ ↦ hterm τ g
        _ = ∑ τ ∈ GoodTau, ∑ _g ∈ GoodG, n := by
            have h1 : ∀ τ : Equiv.Perm (Fin N),
                (∑ g : Fin t → Equiv.Perm (Fin 3),
                  if τ ∈ GoodTau ∧ g ∈ GoodG then n else 0) =
                if τ ∈ GoodTau then ∑ _g ∈ GoodG, n else 0 := fun τ ↦ by
              by_cases hτ : τ ∈ GoodTau
              · simp [hτ]
              · simp [hτ]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1
            ext τ; simp
        _ = n * GoodTau.card * GoodG.card := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hharm : 0 ≤ harmonicSum (N - 2) := harmonicSum_nonneg _
    have hTau_card : (GoodTau.card : ℝ) ≤
        (N.factorial : ℝ) *
          ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) := by
      have hbij : GoodTau.card =
          (Finset.univ.filter fun τ' : Equiv.Perm (Fin N) ↦
            ∃ (side : Bool) (p' k' : Fin N), 1 ≤ k'.val ∧
              HasSupportingChordAt sCon (Mcon π).card side p' k' τ').card := by
        refine Finset.card_bij (fun τ _ ↦ ρ⁻¹ * τ) ?_ ?_ ?_
        · intro τ hτ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩
        · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
        · intro τ' hτ'
          refine ⟨ρ * τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [inv_mul_cancel_left]; exact (Finset.mem_filter.mp hτ').2
          · rw [inv_mul_cancel_left]
      rw [hbij]
      have hsc := card_exists_supportingChord_le hN3 sCon (Mcon π).card
      have hM_real : ((Mcon π).card : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hMcon_le π
      refine le_trans hsc (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      nlinarith
    have hG_card : (GoodG.card : ℝ) ≤ (6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
      s.card_block_avoid_le ht π
    calc ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ)
        ≤ (n : ℝ) * (GoodTau.card : ℝ) * (GoodG.card : ℝ) := by exact_mod_cast hnat_bound
      _ ≤ (n : ℝ) * ((N.factorial : ℝ) *
            ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) *
            ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hTau_card (by positivity)) hG_card
            (by positivity) (by positivity)
  -- Sum over `π` using `sum_two_thirds_pow_badBlockCount_le` and simplify constants.
  let bCard : ℕ := Nat.card {u : Finset (Fin n) //
    u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u}
  have hsum_exp :
      ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) ≤
        (n.factorial : ℝ) *
          Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) :=
    s.sum_two_thirds_pow_badBlockCount_le (by omega) ht
  have hcomb :
      ((n - 6 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
        ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      (n : ℝ) * ((N.factorial : ℝ) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) *
      ((6 : ℝ) ^ t * ((n.factorial : ℝ) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))))) := by
    have hLHS_R :
        ((n - 6 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
          ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        ∑ π : Equiv.Perm (Fin n),
          ((∑ τ : Equiv.Perm (Fin N), ∑ g : Fin t → Equiv.Perm (Fin 3),
            (Finset.univ.filter fun r : Fin n ↦ GoodQuad π τ g r).card : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hLHS
      push_cast at h
      simpa [Nat.cast_sum] using h
    calc _ ≤ ∑ π : Equiv.Perm (Fin n),
              (n : ℝ) * ((N.factorial : ℝ) *
                ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) *
              ((6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) :=
          le_trans hLHS_R (Finset.sum_le_sum fun π _ ↦ hRHS_per_π π)
      _ = (n : ℝ) * ((N.factorial : ℝ) *
            ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) *
          ((6 : ℝ) ^ t * ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ _ := by
          have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            linarith
          have hharm : 0 ≤ harmonicSum (N - 2) := harmonicSum_nonneg _
          have hcoeff_nonneg : 0 ≤ (n : ℝ) * ((N.factorial : ℝ) *
              ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1))) := by
            positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_exp (by positivity)) hcoeff_nonneg
  have hprob_raw :
      s.treatProb ≤
        ((n : ℝ) / ((n - 6 * t : ℕ) : ℝ)) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) *
        Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
    unfold StepList.treatProb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
    have h6t_pos : (0 : ℝ) < (6 : ℝ) ^ t := by positivity
    have hn6t_pos : (0 : ℝ) < ((n - 6 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 6 * t)
    rw [div_le_iff₀ hfac_pos]
    have h1 :
        ((n - 6 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
          ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        ((n - 6 * t : ℕ) : ℝ) * (N.factorial : ℝ) * (6 : ℝ) ^ t *
          (((n : ℝ) / ((n - 6 * t : ℕ) : ℝ)) *
            ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) *
            Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
              (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * (n.factorial : ℝ)) := by
      refine le_trans hcomb (le_of_eq ?_)
      field_simp [hn6t_pos.ne']
    exact le_of_mul_le_mul_left h1 (by positivity)
  -- Simplify prefactor and exponent for `n ≥ 24, t = n / 12, N = n - 2 * t`.
  have hn_real : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hratio_le2 : (n : ℝ) / ((n - 6 * t : ℕ) : ℝ) ≤ 2 := by
    have hn6t_pos : (0 : ℝ) < ((n - 6 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 6 * t)
    rw [div_le_iff₀ hn6t_pos]
    have hnat_ineq : n ≤ 2 * (n - 6 * t) := by dsimp [t]; omega
    exact_mod_cast hnat_ineq
  have hharm_le : harmonicSum (N - 2) ≤ 1 + Real.log (n : ℝ) := by
    have h1 := harmonicSum_le_one_add_log (by omega : 1 ≤ N - 2)
    have h2 : Real.log ((N - 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 2))
        (by exact_mod_cast (by omega : N - 2 ≤ n))
    linarith
  have hN1_ge : (3 : ℝ) * (n : ℝ) ≤ 4 * ((N : ℝ) - 1) := by
    have hnat_ineq : 3 * n + 4 ≤ 4 * N := by dsimp [N, t]; omega
    have hcast : (3 : ℝ) * (n : ℝ) + 4 ≤ 4 * (N : ℝ) := by exact_mod_cast hnat_ineq
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hpref_le :
      ((n : ℝ) / ((n - 6 * t : ℕ) : ℝ)) *
        ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) ≤
      16 * (1 + Real.log (n : ℝ)) * (d : ℝ) / (n : ℝ) := by
    have hd'_real : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'd
    have hnum_le : 2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2) ≤
        6 * (1 + Real.log (n : ℝ)) * (d : ℝ) := by
      have h1 : 0 ≤ 2 + 4 * harmonicSum (N - 2) := by linarith [harmonicSum_nonneg (N - 2)]
      nlinarith
    have hpart2 :
        (2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1) ≤
        8 * (1 + Real.log (n : ℝ)) * (d : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hN1_pos hn_pos]
      have hprod_nonneg : 0 ≤ (1 + Real.log (n : ℝ)) * (d : ℝ) := by positivity
      nlinarith
    have hnonneg2 : 0 ≤ (2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1) := by
      have hharm : 0 ≤ harmonicSum (N - 2) := harmonicSum_nonneg _
      positivity
    calc _ ≤ 2 * (8 * (1 + Real.log (n : ℝ)) * (d : ℝ) / (n : ℝ)) :=
          mul_le_mul hratio_le2 hpart2 hnonneg2 (by norm_num)
      _ = 16 * (1 + Real.log (n : ℝ)) * (d : ℝ) / (n : ℝ) := by ring
  have hnc_s : ¬ ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0 := by
    intro hcol
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hne := hgp.2 {i0} {i1} (Finset.disjoint_singleton.mpr h01)
      (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) (fun h ↦ by
        have := congrArg Finset.card h
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr h01),
          Finset.card_singleton, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
        omega)
    simp only [Finset.sum_singleton] at hne
    exact hne (hcol i0 i1)
  have hB_ge : (d : ℝ) ^ 2 * ((n : ℝ) - 2) ≤ 6 * (bCard : ℝ) := by
    have hnat := StepList.six_mul_card_badTriples_ge s Finset.univ d
      (fun i _ ↦ by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using
          StepList.card_pos_det2_ge_of_not_hasClosedDepth s hnc_s hnd i)
    rw [Finset.card_univ, Fintype.card_fin] at hnat
    have hcast : (n : ℝ) * ((d : ℝ) * ((d : ℝ) + 1)) ≤ 6 * (bCard : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hexp_le :
      Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤
      Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have ht_ge : (n : ℝ) - 1 ≤ 17 * (t : ℝ) := by
      have hnat_ineq : n - 1 ≤ 17 * t := by dsimp [t]; omega
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((17 * t : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      push_cast at hcast
      linarith
    have hden1 : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
    have hden2 : (0 : ℝ) < 120 * (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hstep1 : (d : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤
        17 * (t : ℝ) * (6 * (bCard : ℝ)) := by
      have h1 : (d : ℝ) ^ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) ≤
          (6 * (bCard : ℝ)) * (17 * (t : ℝ)) :=
        mul_le_mul hB_ge ht_ge hn1_pos.le (by positivity)
      linarith
    nlinarith
  calc s.treatProb
      ≤ ((n : ℝ) / ((n - 6 * t : ℕ) : ℝ)) *
          ((2 * (d' : ℝ) + 4 * (d' : ℝ) * harmonicSum (N - 2)) / ((N : ℝ) - 1)) *
          Real.exp (-(65 : ℝ) * (t : ℝ) * (bCard : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := hprob_raw
    _ ≤ (16 * (1 + Real.log (n : ℝ)) * (d : ℝ) / (n : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) :=
        mul_le_mul hpref_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 16 * (1 + Real.log (n : ℝ)) * (d : ℝ) *
          Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) / (n : ℝ) := by ring

namespace StepList

/-- **Sharp Unconditional Uniform Upper Bound**: for every `n ≥ 3` and every admissible step list
`s : StepList n`,
`s.treatProb ≤ 80 (1 + log n) / √n`. -/
theorem treatProb_le_uniform {n : ℕ} (hn : 3 ≤ n) (s : StepList n) :
    s.treatProb ≤ 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hn24 : n < 24
  · have hsqrt_le : Real.sqrt (n : ℝ) ≤ 5 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by exact_mod_cast (by omega : n ≤ 25)⟩
    calc s.treatProb ≤ 1 := s.treatProb_le_one
      _ ≤ 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
          rw [le_div_iff₀ hsqrt_pos]; nlinarith
  · push Not at hn24
    by_cases hcol : ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0
    · rw [s.treatProb_eq_zero_of_collinear (by omega) hcol]
      positivity
    · by_cases hdep2 : s.HasClosedDepth 2
      · have h2 := s.treatProb_le_of_closedDepthTwo hn ((s.hasClosedDepth_two_iff).mp hdep2)
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
          linarith
        have hsqrt_le_n1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by
          rw [Real.sqrt_le_iff]
          exact ⟨hn1_pos.le, by
            have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
            nlinarith⟩
        calc s.treatProb ≤ 2 / ((n : ℝ) - 1) := h2
          _ ≤ 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
              rw [div_le_div_iff₀ hn1_pos hsqrt_pos]; nlinarith
      · -- Exact closed depth `d := Nat.find (∃ k, s.HasClosedDepth k)` satisfies `3 ≤ d ≤ n`.
        have hex_depth : ∃ k : ℕ, s.HasClosedDepth k := by
          have ⟨i₀, hi₀⟩ : ∃ i : Fin n, (s.steps i).1 ≠ 0 ∨ (s.steps i).2 ≠ 0 :=
            ⟨⟨0, by omega⟩, by
              by_contra h0; push Not at h0
              exact s.nonzero ⟨0, by omega⟩ (Prod.ext h0.1 h0.2)⟩
          let ℓ₀ : Plane →ₗ[ℝ] ℝ :=
            if (s.steps i₀).1 ≠ 0 then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ
          have hne0 : ℓ₀ (s.steps i₀) ≠ 0 := by
            dsimp only [ℓ₀]; split_ifs with h1
            · exact h1
            · exact hi₀.resolve_left h1
          let ℓ : Plane →ₗ[ℝ] ℝ := if 0 < ℓ₀ (s.steps i₀) then ℓ₀ else -ℓ₀
          have hpos0 : 0 < ℓ (s.steps i₀) := by
            dsimp only [ℓ]; split_ifs with h
            · exact h
            · simp only [LinearMap.neg_apply, neg_pos]
              exact lt_of_le_of_ne (not_lt.mp h) hne0
          exact ⟨n, Finset.univ, ℓ, by simp, ⟨i₀, Finset.mem_univ _, hpos0⟩,
            fun j hj ↦ absurd (Finset.mem_univ j) hj⟩
        let d : ℕ := Nat.find hex_depth
        have hd_has : s.HasClosedDepth d := Nat.find_spec hex_depth
        have hd_ge3 : 3 ≤ d := by
          by_contra hlt; push Not at hlt
          exact hdep2 (hd_has.mono (by omega))
        have hd_le_n : d ≤ n := by
          have hex_n : s.HasClosedDepth n := by
            obtain ⟨k, hk⟩ := hex_depth
            obtain ⟨U, ℓ, _, hpos, hle⟩ := hk
            exact ⟨U, ℓ, by simpa using Finset.card_le_univ U, hpos, hle⟩
          exact Nat.find_min' hex_depth hex_n
        have hnd : ¬ s.HasClosedDepth (d - 1) := Nat.find_min hex_depth (by omega)
        obtain ⟨d', s', _, hd'd, _, hprob, hgp', hnd', hup', hdown'⟩ :=
          exists_generalPosition_exactDepth (by omega) (by omega) hd_le_n s hcol hd_has hnd
        have hmul := treatProb_le_of_exactDepth_mul_exp hn24 hd_ge3 hd'd s' hgp' hup' hdown' hnd'
        -- Elementary maximization: `d * exp(-d² / (120 n)) ≤ 5 √n`.
        have hmax : (d : ℝ) * Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) ≤
            5 * Real.sqrt (n : ℝ) := by
          let x : ℝ := (d : ℝ) ^ 2 / (120 * (n : ℝ))
          have hx : 0 ≤ x := by positivity
          have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
            have h3 := Real.sum_le_exp_of_nonneg hx 3
            simp [Finset.sum_range_succ, Nat.factorial] at h3
            linarith
          have hsq : (24 : ℝ) / 5 * x ≤ (1 + x + x ^ 2 / 2) ^ 2 := by
            have h1 : 0 ≤ 2 * (x - 7 / 10) ^ 2 + 1 / 50 + x ^ 3 + x ^ 4 / 4 := by positivity
            linarith
          have hsq_exp : (d : ℝ) ^ 2 ≤ (5 * Real.sqrt (n : ℝ) * Real.exp x) ^ 2 := by
            have hx_eq : (d : ℝ) ^ 2 = 25 * (n : ℝ) * ((24 : ℝ) / 5 * x) := by
              dsimp only [x]; field_simp [hn_pos.ne']; ring
            have hsq_n : (5 * Real.sqrt (n : ℝ) * Real.exp x) ^ 2 =
                25 * (n : ℝ) * (Real.exp x) ^ 2 := by
              calc _ = 25 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.exp x) ^ 2 := by ring
                _ = 25 * (n : ℝ) * (Real.exp x) ^ 2 := by rw [Real.mul_self_sqrt hn_pos.le]
            rw [hx_eq, hsq_n]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_trans hsq (pow_le_pow_left₀ (by positivity) hexp_ge 2)
          have hd_le : (d : ℝ) ≤ 5 * Real.sqrt (n : ℝ) * Real.exp x :=
            le_of_sq_le_sq hsq_exp (by positivity)
          have hneg : -((d : ℝ) ^ 2) / (120 * (n : ℝ)) = -x := by dsimp only [x]; ring
          rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
          exact hd_le
        have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        calc s.treatProb ≤ s'.treatProb := hprob
          _ ≤ 16 * (1 + Real.log (n : ℝ)) * (d : ℝ) *
                Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ))) / (n : ℝ) := hmul
          _ ≤ 16 * (1 + Real.log (n : ℝ)) * (5 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
              apply div_le_div_of_nonneg_right _ hn_pos.le
              have h1 : 0 ≤ 16 * (1 + Real.log (n : ℝ)) := by positivity
              calc 16 * (1 + Real.log (n : ℝ)) * (d : ℝ) *
                    Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ)))
                  = 16 * (1 + Real.log (n : ℝ)) *
                      ((d : ℝ) * Real.exp (-((d : ℝ) ^ 2) / (120 * (n : ℝ)))) := by ring
                _ ≤ 16 * (1 + Real.log (n : ℝ)) * (5 * Real.sqrt (n : ℝ)) :=
                    mul_le_mul_of_nonneg_left hmax h1
          _ = 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
              rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne']
              calc 16 * (1 + Real.log (n : ℝ)) * (5 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)
                  = 80 * (1 + Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
                _ = 80 * (1 + Real.log (n : ℝ)) * (n : ℝ) := by rw [hsqrt_sq]

end StepList

/-- **Sharp Unconditional Uniform Upper Bound on `maxTreatProb`**: for every `n ≥ 3`,
`maxTreatProb n ≤ 80 (1 + log n) / √n`. -/
theorem maxTreatProb_le_uniform {n : ℕ} (hn : 3 ≤ n) :
    maxTreatProb n ≤ 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
  obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb hn).1
  rw [← hs]
  exact s.treatProb_le_uniform hn

/-- **Unconditional Vanishing of `maxTreatProb`**: `maxTreatProb n → 0` as `n → ∞`. -/
theorem tendsto_maxTreatProb_zero :
    Filter.Tendsto maxTreatProb Filter.atTop (nhds 0) := by
  have hzero :
      Filter.Tendsto (fun n : ℕ ↦ 80 * (1 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) := by
    have hlog_tend :
        Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).tendsto_div_nhds_zero
    have hinv_tend :
        Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ ((1 : ℝ) / 2)) Filter.atTop (nhds 0) := by
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx.le, ← one_div]
    have hreal :
        Filter.Tendsto (fun x : ℝ ↦ 80 * (1 + Real.log x) / Real.sqrt x) Filter.atTop (nhds 0) := by
      have h := (hinv_tend.add hlog_tend).const_mul (80 : ℝ)
      simp only [add_zero, mul_zero] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.sqrt_eq_rpow]
      ring
    exact hreal.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb hn).1
    rw [← hs]
    exact s.treatProb_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact maxTreatProb_le_uniform hn

/-! ### Elementary Polygon Orientation and Hull-Carrying Supporting Chords -/

namespace StepList

/-- XOR fold of `f k` over `0 ≤ k < m`. -/
private def xorRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => xor (xorRange f m) (f m)

private lemma xorRange_eq_arcCross (V : ℕ → Plane) (q : Plane) (m : ℕ) :
    xorRange (fun k ↦ segCross (V k) (V (k + 1)) q) m = arcCross V 0 q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange, arcCross, Nat.zero_le, ↓reduceIte, ih]

private lemma xorRange_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    xorRange f m = xorRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange, ih (fun k hk ↦ h k (by omega)), h m (Nat.lt_succ_self m)]

private lemma xorRange_false (m : ℕ) : xorRange (fun _ ↦ false) m = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xorRange, ih]

private lemma xorRange_pull_out (f : ℕ → Bool) {m k : ℕ} (hk : k < m) :
    xorRange f m = xor (f k) (xorRange (fun i ↦ if i = k then false else f i) m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [xorRange]
    by_cases hkm : k = m
    · subst hkm
      have heq : xorRange (fun i ↦ if i = k then false else f i) k = xorRange f k :=
        xorRange_congr fun i hi ↦ by simp [Nat.ne_of_lt hi]
      rw [heq]
      simp only [↓reduceIte, Bool.xor_false]
      exact Bool.xor_comm _ _
    · have hk' : k < m := by omega
      rw [ih hk']
      simp only [Ne.symm hkm, ↓reduceIte]
      cases f k <;> cases xorRange (fun i ↦ if i = k then false else f i) m <;>
        cases f m <;> rfl

/-- Tube lemma for a closed segment: if `f s ∉ closedSeg a b` on `[0, 1]`, then `f s + δ • g s`
stays off `closedSeg a b` on `[0, 1]` for all sufficiently small `|δ|`. -/
private lemma closedSeg_tube {a b : Plane} {f g : ℝ → Plane}
    (hf : Continuous f) (hg : Continuous g)
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ∉ closedSeg a b) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ → ∀ s ∈ Set.Icc (0 : ℝ) 1, f s + δ • g s ∉ closedSeg a b := by
  have hclosed : IsClosed (closedSeg a b) := by
    have hcont : Continuous (fun t : ℝ ↦ a + t • (b - a)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (isCompact_Icc.image hcont).isClosed
  have hcont : Continuous (fun p : ℝ × ℝ ↦ f p.1 + p.2 • g p.1) :=
    (hf.comp continuous_fst).add (continuous_snd.smul (hg.comp continuous_fst))
  have hopen : IsOpen ((fun p : ℝ × ℝ ↦ f p.1 + p.2 • g p.1) ⁻¹' (closedSeg a b)ᶜ) :=
    hclosed.isOpen_compl.preimage hcont
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
      (fun p : ℝ × ℝ ↦ f p.1 + p.2 • g p.1) ⁻¹' (closedSeg a b)ᶜ := by
    rintro ⟨s, δ⟩ ⟨hs, hδ⟩
    simp only [Set.mem_singleton_iff] at hδ
    subst hδ
    simpa [Set.mem_preimage, Set.mem_compl_iff] using hdisj s hs
  obtain ⟨U, V, _, hVopen, hIccU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hVopen 0 (h0V (Set.mem_singleton 0))
  refine ⟨δ₀, hδ₀, fun δ hδ s hs ↦ ?_⟩
  have hδV : δ ∈ V := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hδ)
  exact @hUV (s, δ) ⟨hIccU hs, hδV⟩

/-- A simple closed polygon of `m ≥ 3` vertices in general vertical/collinearity position. -/
private structure SimplePoly (m : ℕ) where
  V : ℕ → Plane
  hm : 3 ≤ m
  hVm : V m = V 0
  hdy : ∀ j k : ℕ, j < k → k < m → (V j).2 ≠ (V k).2
  hcol : ∀ a b c : ℕ, a < m → b < m → c < m → a ≠ b → a ≠ c → b ≠ c →
    det2 (V b - V a) (V c - V a) ≠ 0
  hinter : ∀ j k : ℕ, j < k → k < m → ∀ x : Plane,
    x ∈ closedSeg (V j) (V (j + 1)) → x ∈ closedSeg (V k) (V (k + 1)) →
    (k = j + 1 ∧ x = V k) ∨ (j = 0 ∧ k + 1 = m ∧ x = V 0)

namespace SimplePoly

/-- Horizontal ray-crossing parity of `q` with respect to the closed polygon `P`. -/
private noncomputable def polyParity {m : ℕ} (P : SimplePoly m) (q : Plane) : Bool :=
  arcCross P.V 0 q m

private lemma V_dy_ne {m : ℕ} (P : SimplePoly m) {j k : ℕ} (hj : j < m) (hk : k < m) (hne : j ≠ k) :
    (P.V j).2 ≠ (P.V k).2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact P.hdy j k hlt hk
  · exact (P.hdy k j hgt hj).symm

private lemma V_edge_dy {m : ℕ} (P : SimplePoly m) {k : ℕ} (hk : k < m) :
    (P.V k).2 ≠ (P.V (k + 1)).2 := by
  have := P.hm
  by_cases hlast : k + 1 = m
  · rw [hlast, P.hVm]
    exact (P.hdy 0 k (by omega) hk).symm
  · exact P.hdy k (k + 1) (by omega) (by omega)

private lemma V_edge_ne_zero {m : ℕ} (P : SimplePoly m) {k : ℕ} (hk : k < m) :
    P.V (k + 1) - P.V k ≠ 0 := by
  intro h
  have hy := congrArg Prod.snd h
  simp only [Prod.snd_sub, Prod.snd_zero, sub_eq_zero] at hy
  exact P.V_edge_dy hk hy.symm

private lemma V_not_mem_other_edge {m : ℕ} (P : SimplePoly m) {j k : ℕ} (hj : j < m) (hk : k < m)
    (h1 : k ≠ j) (h2 : k + 1 ≠ j) (h3 : ¬ (j = 0 ∧ k + 1 = m)) :
    P.V j ∉ closedSeg (P.V k) (P.V (k + 1)) := by
  have := P.hm
  intro hmem
  have hmem_j : P.V j ∈ closedSeg (P.V j) (P.V (j + 1)) := left_mem_closedSeg _ _
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rcases P.hinter k j hlt hj (P.V j) hmem hmem_j with ⟨h, _⟩ | ⟨_, _, hV0⟩
    · exact h2 h.symm
    · exact P.V_dy_ne hj (by omega) (by omega) (congrArg Prod.snd hV0)
  · rcases P.hinter j k hgt hk (P.V j) hmem_j hmem with ⟨h, hV⟩ | ⟨hj0, hkm, _⟩
    · have : (P.V j).2 = (P.V k).2 := congrArg Prod.snd hV
      exact P.V_dy_ne hj hk (Ne.symm h1) this
    · exact h3 ⟨hj0, hkm⟩

private lemma openSeg_not_mem_other_edge {m : ℕ} (P : SimplePoly m) {k j : ℕ}
    (hk : k < m) (hj : j < m) (hne : j ≠ k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.V k + t • (P.V (k + 1) - P.V k) ∉ closedSeg (P.V j) (P.V (j + 1)) := by
  intro hmem
  let x := P.V k + t • (P.V (k + 1) - P.V k)
  have hmem_k : x ∈ closedSeg (P.V k) (P.V (k + 1)) := ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hx_ne_left : x ≠ P.V k := by
    intro hx
    have hsm : t • (P.V (k + 1) - P.V k) = 0 := by
      have := congrArg (fun p ↦ p - P.V k) hx
      simpa [x] using this
    rcases smul_eq_zero.mp hsm with ht | hv
    · linarith
    · exact P.V_edge_ne_zero hk hv
  have hx_ne_right : x ≠ P.V (k + 1) := by
    intro hx
    have hsm : (1 - t) • (P.V (k + 1) - P.V k) = 0 := by
      have h1 : P.V k + t • (P.V (k + 1) - P.V k) = P.V (k + 1) := hx
      have h2 : (1 - t) • (P.V (k + 1) - P.V k) =
          P.V (k + 1) - (P.V k + t • (P.V (k + 1) - P.V k)) := by
        rw [sub_smul, one_smul]; abel
      rw [h2, h1, sub_self]
    rcases smul_eq_zero.mp hsm with ht | hv
    · linarith
    · exact P.V_edge_ne_zero hk hv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases P.hinter j k hlt hk x hmem hmem_k with ⟨_, hx⟩ | ⟨_, hkm, hx⟩
    · exact hx_ne_left hx
    · exact hx_ne_right (by rw [hkm, P.hVm]; exact hx)
  · rcases P.hinter k j hgt hj x hmem_k hmem with ⟨hjk, hx⟩ | ⟨hk0, _, hx⟩
    · exact hx_ne_right (by rw [← hjk]; exact hx)
    · exact hx_ne_left (by rw [hk0]; exact hx)

/-- `polyParity` is locally constant at any point not lying on any edge of `P`. -/
private lemma polyParity_locally_const {m : ℕ} (P : SimplePoly m) {q : Plane}
    (hnot : ∀ k < m, q ∉ closedSeg (P.V k) (P.V (k + 1))) :
    ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
      P.polyParity q' = P.polyParity q := by
  have := P.hm
  have hnotV : ∀ k < m, q ≠ P.V k := fun k hk hq ↦
    hnot k hk (hq ▸ left_mem_closedSeg _ _)
  have hSegConst : ∀ S : Finset ℕ,
      (∀ k ∈ S, k < m ∧ q.2 ≠ (P.V k).2 ∧ q.2 ≠ (P.V (k + 1)).2) →
      ∃ r > 0, ∀ q' : Plane, |q'.1 - q.1| < r → |q'.2 - q.2| < r →
        ∀ k ∈ S, segCross (P.V k) (P.V (k + 1)) q' = segCross (P.V k) (P.V (k + 1)) q := by
    intro S
    classical
    refine Finset.induction_on S ?_ ?_
    · intro _; exact ⟨1, zero_lt_one, fun _ _ _ _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
    · intro a s _ ih hcond
      have ha := hcond a (Finset.mem_insert_self a s)
      obtain ⟨r₁, hr₁, h1⟩ := segCross_locally_const ha.2.1 ha.2.2 (hnot a ha.1)
      obtain ⟨r₂, hr₂, h2⟩ := ih fun k hk ↦ hcond k (Finset.mem_insert_of_mem hk)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q' hx hy k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact h1 q' (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _))
      · exact h2 q' (lt_of_lt_of_le hx (min_le_right _ _))
          (lt_of_lt_of_le hy (min_le_right _ _)) k hks
  by_cases hy : ∀ k < m, q.2 ≠ (P.V k).2
  · obtain ⟨r, hr, hconst⟩ := hSegConst (Finset.range m) fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      refine ⟨hkm, hy k hkm, ?_⟩
      by_cases hlast : k + 1 = m
      · rw [hlast, P.hVm]; exact hy 0 (by omega)
      · exact hy (k + 1) (by omega)
    refine ⟨r, hr, fun q' hx hy' ↦ ?_⟩
    unfold polyParity
    rw [← xorRange_eq_arcCross, ← xorRange_eq_arcCross]
    exact xorRange_congr fun k hk ↦ hconst q' hx hy' k (Finset.mem_range.mpr hk)
  · push Not at hy
    obtain ⟨j, hjm, hqy⟩ := hy
    let k₁ : ℕ := if j = 0 then m - 1 else j - 1
    have hk₁ : k₁ < m := by dsimp [k₁]; split_ifs <;> omega
    have hk₁_ne : k₁ ≠ j := by dsimp [k₁]; split_ifs <;> omega
    have hVk₁ : P.V (k₁ + 1) = P.V j := by
      dsimp [k₁]; split_ifs with hj0
      · subst hj0; rw [show m - 1 + 1 = m by omega, P.hVm]
      · congr 1; omega
    have hqx : q.1 ≠ (P.V j).1 := fun hx ↦ hnotV j hjm (Prod.ext hx hqy)
    have hwy₁ : (P.V k₁).2 ≠ (P.V j).2 := P.V_dy_ne hk₁ hjm hk₁_ne
    have hwy₂ : (P.V (j + 1)).2 ≠ (P.V j).2 := (P.V_edge_dy hjm).symm
    obtain ⟨r₁, hr₁, hnear₁⟩ := segCross_near_endpoint hqy hqx hwy₁
    obtain ⟨r₂, hr₂, hnear₂⟩ := segCross_near_endpoint hqy hqx hwy₂
    classical
    let S := ((Finset.range m).erase j).erase k₁
    obtain ⟨r₃, hr₃, hconst⟩ := hSegConst S fun k hk ↦ by
      have hk_ne_k₁ : k ≠ k₁ := (Finset.mem_erase.mp hk).1
      have hk_ne_j : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkm : k < m := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      refine ⟨hkm, ?_, ?_⟩
      · rw [hqy]; exact (P.V_dy_ne hkm hjm hk_ne_j).symm
      · by_cases hlast : k + 1 = m
        · rw [hlast, P.hVm, hqy]
          have hj0 : j ≠ 0 := by
            intro h0; apply hk_ne_k₁; dsimp [k₁]; simp only [h0, ↓reduceIte]; omega
          exact (P.V_dy_ne (by omega) hjm hj0.symm).symm
        · have hk1_ne_j : k + 1 ≠ j := by
            intro h; apply hk_ne_k₁; dsimp [k₁]
            have hjne : j ≠ 0 := by omega
            simp only [hjne, ↓reduceIte]; omega
          rw [hqy]; exact (P.V_dy_ne (by omega) hjm hk1_ne_j).symm
    let r := min (min r₁ r₂) r₃
    refine ⟨r, lt_min (lt_min hr₁ hr₂) hr₃, fun q' hx hy' ↦ ?_⟩
    have hx₁ : |q'.1 - q.1| < r₁ :=
      lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hy₁ : |q'.2 - q.2| < r₁ :=
      lt_of_lt_of_le hy' (le_trans (min_le_left _ _) (min_le_left _ _))
    have hx₂ : |q'.1 - q.1| < r₂ :=
      lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hy₂ : |q'.2 - q.2| < r₂ :=
      lt_of_lt_of_le hy' (le_trans (min_le_left _ _) (min_le_right _ _))
    have hx₃ : |q'.1 - q.1| < r₃ := lt_of_lt_of_le hx (min_le_right _ _)
    have hy₃ : |q'.2 - q.2| < r₃ := lt_of_lt_of_le hy' (min_le_right _ _)
    have hpair_eq :
        xor (segCross (P.V k₁) (P.V (k₁ + 1)) q') (segCross (P.V j) (P.V (j + 1)) q') =
        xor (segCross (P.V k₁) (P.V (k₁ + 1)) q) (segCross (P.V j) (P.V (j + 1)) q) := by
      rw [hVk₁, segCross_comm (P.V k₁) (P.V j) q', segCross_comm (P.V k₁) (P.V j) q]
      rw [hnear₁ q' hx₁ hy₁, hnear₂ q' hx₂ hy₂,
        hnear₁ q (by simpa using hr₁) (by simpa using hr₁),
        hnear₂ q (by simpa using hr₂) (by simpa using hr₂)]
      by_cases hlt_x : q.1 < (P.V j).1
      · rcases lt_or_gt_of_ne hwy₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hwy₂ with h2 | h2
        · by_cases hq'y : (P.V j).2 < q'.2
          · simp [hlt_x, h1, h2, hqy, hq'y, not_le_of_gt hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
          · simp [hlt_x, h1, h2, hqy, hq'y, not_lt.mp hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
        · by_cases hq'y : (P.V j).2 < q'.2
          · simp [hlt_x, h1, h2, hqy, hq'y, not_le_of_gt hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
          · simp [hlt_x, h1, h2, hqy, hq'y, not_lt.mp hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
        · by_cases hq'y : (P.V j).2 < q'.2
          · simp [hlt_x, h1, h2, hqy, hq'y, not_le_of_gt hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
          · simp [hlt_x, h1, h2, hqy, hq'y, not_lt.mp hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
        · by_cases hq'y : (P.V j).2 < q'.2
          · simp [hlt_x, h1, h2, hqy, hq'y, not_le_of_gt hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
          · simp [hlt_x, h1, h2, hqy, hq'y, not_lt.mp hq'y, not_lt_of_gt h1, not_lt_of_gt h2]
      · simp [hlt_x]
    unfold polyParity
    rw [← xorRange_eq_arcCross, ← xorRange_eq_arcCross]
    rw [xorRange_pull_out _ hk₁, xorRange_pull_out (fun k ↦ segCross (P.V k) (P.V (k + 1)) q) hk₁]
    rw [xorRange_pull_out _ hjm,
      xorRange_pull_out (fun i ↦ if i = k₁ then false else segCross (P.V i) (P.V (i + 1)) q) hjm]
    simp only [hk₁_ne.symm, ↓reduceIte]
    have hrest :
        xorRange (fun i ↦ if i = j then false else if i = k₁ then false
          else segCross (P.V i) (P.V (i + 1)) q') m =
        xorRange (fun i ↦ if i = j then false else if i = k₁ then false
          else segCross (P.V i) (P.V (i + 1)) q) m := by
      refine xorRange_congr fun k hkm ↦ ?_
      split_ifs with hkj hkk₁
      · rfl
      · rfl
      · exact hconst q' hx₃ hy₃ k (Finset.mem_erase.mpr ⟨hkk₁,
          Finset.mem_erase.mpr ⟨hkj, Finset.mem_range.mpr hkm⟩⟩)
    rw [hrest, ← Bool.xor_assoc, ← Bool.xor_assoc, hpair_eq]

/-- `polyParity` is constant along any closed segment disjoint from every edge of `P`. -/
private lemma polyParity_eq_of_seg_disjoint {m : ℕ} (P : SimplePoly m) {a b : Plane}
    (hdisj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k < m,
      a + t • (b - a) ∉ closedSeg (P.V k) (P.V (k + 1))) :
    P.polyParity a = P.polyParity b := by
  have hconst := bool_const_on_Icc (f := fun t : ℝ ↦ P.polyParity (a + t • (b - a))) fun t ht ↦ by
    obtain ⟨r, hr, hloc⟩ := P.polyParity_locally_const (hdisj t ht)
    let M : ℝ := |b.1 - a.1| + |b.2 - a.2| + 1
    have hM : 0 < M := by positivity
    refine ⟨r / M, div_pos hr hM, fun s hs ↦ ?_⟩
    apply hloc
    · have h1 : (a + s • (b - a)).1 - (a + t • (b - a)).1 = (s - t) * (b.1 - a.1) := by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; ring
      rw [h1, abs_mul]
      calc |s - t| * |b.1 - a.1| ≤ |s - t| * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [abs_nonneg (b.2 - a.2)])
              (abs_nonneg _)
        _ < (r / M) * M := mul_lt_mul_of_pos_right hs hM
        _ = r := div_mul_cancel₀ r hM.ne'
    · have h2 : (a + s • (b - a)).2 - (a + t • (b - a)).2 = (s - t) * (b.2 - a.2) := by
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; ring
      rw [h2, abs_mul]
      calc |s - t| * |b.2 - a.2| ≤ |s - t| * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [abs_nonneg (b.1 - a.1)])
              (abs_nonneg _)
        _ < (r / M) * M := mul_lt_mul_of_pos_right hs hM
        _ = r := div_mul_cancel₀ r hM.ne'
  simpa using hconst

/-- Any point strictly above or strictly below all vertices of `P` has `polyParity = false`. -/
private lemma polyParity_eq_false_of_above_or_below {m : ℕ} (P : SimplePoly m) {q : Plane}
    (h : (∀ k < m, (P.V k).2 < q.2) ∨ (∀ k < m, q.2 < (P.V k).2)) :
    P.polyParity q = false := by
  have := P.hm
  unfold polyParity
  rw [← xorRange_eq_arcCross]
  rw [xorRange_congr (g := fun _ ↦ false) fun k hk ↦ ?_, xorRange_false]
  have h1 : ∀ j ≤ m, (∀ t < m, (P.V t).2 < q.2) → (P.V j).2 < q.2 := fun j hj hall ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [P.hVm]; exact hall 0 (by omega)
    · exact hall j hlt
  have h2 : ∀ j ≤ m, (∀ t < m, q.2 < (P.V t).2) → q.2 < (P.V j).2 := fun j hj hall ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [P.hVm]; exact hall 0 (by omega)
    · exact hall j hlt
  unfold segCross
  rcases h with habove | hbelow
  · have ha := h1 k hk.le habove
    have hb := h1 (k + 1) hk habove
    simp [not_le_of_gt ha, not_le_of_gt hb]
  · have ha := h2 k hk.le hbelow
    have hb := h2 (k + 1) hk hbelow
    simp [not_lt_of_gt ha, not_lt_of_gt hb]

/-- Any point separated from all vertices of `P` by a linear functional `ℓ` has `polyParity = false`
(verified by sliding vertically in the non-decreasing direction of `ℓ`). -/
private lemma polyParity_eq_false_of_linear_sep {m : ℕ} (P : SimplePoly m) {q : Plane}
    (ℓ : Plane →ₗ[ℝ] ℝ)
    (hsep : ∀ k < m, ℓ (P.V k) < ℓ q) :
    P.polyParity q = false := by
  have := P.hm
  have hsep_le : ∀ k ≤ m, ℓ (P.V k) < ℓ q := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [P.hVm]; exact hsep 0 (by omega)
    · exact hsep k hlt
  let M : ℝ := ∑ k ∈ Finset.range m, |(P.V k).2| + |q.2| + 1
  have hM_bound : ∀ k < m, |(P.V k).2| < M := fun k hk ↦ by
    have hle : |(P.V k).2| ≤ ∑ i ∈ Finset.range m, |(P.V i).2| :=
      Finset.single_le_sum (f := fun i ↦ |(P.V i).2|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hk)
    dsimp [M]; linarith [abs_nonneg q.2]
  let sgn : ℝ := if 0 ≤ ℓ (0, 1) then 1 else -1
  have hℓ_dir : 0 ≤ ℓ (0, sgn) := by
    dsimp [sgn]
    split_ifs with h0
    · exact h0
    · have : (0, (-1 : ℝ)) = (-1 : ℝ) • ((0, 1) : Plane) := by ext <;> simp
      rw [this, map_smul, smul_eq_mul]; linarith
  let R : ℝ := 2 * M + 1
  have hR_pos : 0 < R := by
    have hM0 : 0 < M := by
      have : 0 ≤ ∑ i ∈ Finset.range m, |(P.V i).2| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [M]; linarith [abs_nonneg q.2]
    dsimp [R]; linarith
  let q_far : Plane := q + R • (0, sgn)
  have heq : P.polyParity q = P.polyParity q_far := by
    apply P.polyParity_eq_of_seg_disjoint
    intro t ht k hk hmem
    rcases hmem with ⟨u, hu, hu_eq⟩
    dsimp only at hu_eq
    have hsub : q_far - q = R • (0, sgn) := by dsimp [q_far]; abel
    have hℓ_lhs : ℓ (q + t • (q_far - q)) ≥ ℓ q := by
      rw [hsub, smul_smul, map_add, map_smul, smul_eq_mul]
      have : 0 ≤ (t * R) * ℓ (0, sgn) := mul_nonneg (mul_nonneg ht.1 hR_pos.le) hℓ_dir
      linarith
    have hℓ_rhs : ℓ (P.V k + u • (P.V (k + 1) - P.V k)) < ℓ q := by
      rw [map_add, map_smul, map_sub, smul_eq_mul]
      have h1 := hsep_le k hk.le
      have h2 := hsep_le (k + 1) hk
      have hcomb : ℓ (P.V k) + u * (ℓ (P.V (k + 1)) - ℓ (P.V k)) - ℓ q =
          (1 - u) * (ℓ (P.V k) - ℓ q) + u * (ℓ (P.V (k + 1)) - ℓ q) := by ring
      have hneg : (1 - u) * (ℓ (P.V k) - ℓ q) + u * (ℓ (P.V (k + 1)) - ℓ q) < 0 := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · linarith
        · nlinarith [hu.2]
      linarith
    rw [hu_eq] at hℓ_rhs
    linarith
  rw [heq]
  apply P.polyParity_eq_false_of_above_or_below
  by_cases h0 : 0 ≤ ℓ (0, 1)
  · left
    intro k hk
    have hkM := (abs_lt.mp (hM_bound k hk)).2
    have hqM : -M < q.2 := by
      have h1 : |q.2| < M := by
        have : 0 ≤ ∑ i ∈ Finset.range m, |(P.V i).2| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [M]; linarith
      exact (abs_lt.mp h1).1
    have hfar_y : q_far.2 = q.2 + R := by simp [q_far, sgn, h0]
    dsimp [R] at hfar_y
    linarith
  · right
    intro k hk
    have hkM := (abs_lt.mp (hM_bound k hk)).1
    have hqM : q.2 < M := by
      have h1 : |q.2| < M := by
        have : 0 ≤ ∑ i ∈ Finset.range m, |(P.V i).2| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [M]; linarith
      exact (abs_lt.mp h1).2
    have hfar_y : q_far.2 = q.2 - R := by simp [q_far, sgn, h0]; ring
    dsimp [R] at hfar_y
    linarith

/-- Tube lemma over all edges `j ∈ Finset.range m` satisfying a predicate `keep j`. -/
private lemma closedSeg_tube_edges {m : ℕ} (P : SimplePoly m) (S : Finset ℕ) {f g : ℝ → Plane}
    (hf : Continuous f) (hg : Continuous g)
    (hdisj : ∀ j ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ∉ closedSeg (P.V j) (P.V (j + 1))) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ → ∀ j ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      f s + δ • g s ∉ closedSeg (P.V j) (P.V (j + 1)) := by
  classical
  refine Finset.induction_on S ?_ ?_ hdisj
  · intro _; exact ⟨1, zero_lt_one, fun _ _ _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
  · intro a s _ ih hcond
    obtain ⟨δ₁, hδ₁, h1⟩ := closedSeg_tube hf hg (hcond a (Finset.mem_insert_self a s))
    obtain ⟨δ₂, hδ₂, h2⟩ := ih fun j hj ↦ hcond j (Finset.mem_insert_of_mem hj)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ j hj s hs ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact h1 δ (lt_of_lt_of_le hδ (min_le_left _ _)) s hs
    · exact h2 δ (lt_of_lt_of_le hδ (min_le_right _ _)) j hjs s hs

/-- Each edge `k < m` has a well-defined left-side parity `b`: moving from its midpoint in any
direction `v` with `det2 u v ≠ 0` by a small step `δ > 0` yields `b` on the left (`det2 u v > 0`)
and `!b` on the right (`det2 u v < 0`). -/
private lemma exists_edge_leftParity {m : ℕ} (P : SimplePoly m) {k : ℕ} (hk : k < m) :
    ∃ b : Bool, ∀ v : Plane, det2 (P.V (k + 1) - P.V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V k + ((1 : ℝ) / 2) • (P.V (k + 1) - P.V k) + δ • v) =
          if 0 < det2 (P.V (k + 1) - P.V k) v then b else !b := by
  have := P.hm
  let u : Plane := P.V (k + 1) - P.V k
  have hu_dy : u.2 ≠ 0 := sub_ne_zero.mpr (P.V_edge_dy hk).symm
  let nvec : Plane := (-u.2, u.1)
  have hdet_n : 0 < det2 u nvec := by
    have : det2 u nvec = u.1 ^ 2 + u.2 ^ 2 := by simp [det2, nvec]; ring
    rw [this]
    have h2 : 0 < u.2 ^ 2 := sq_pos_of_ne_zero hu_dy
    nlinarith [sq_nonneg u.1]
  -- Pick `t₀ ∈ (0, 1)` such that `(P.V k + t₀ • u).2 ∉ {(P.V j).2 | j < m}` by pigeonhole.
  obtain ⟨t₀, ht₀_pos, ht₀_lt, ht₀_avoid⟩ :
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ j < m, (P.V k + t₀ • u).2 ≠ (P.V j).2 := by
    classical
    let pts : Finset (Fin (m + 1)) := Finset.univ
    let vals : Finset ℝ := (Finset.range m).image fun j ↦ (P.V j).2
    let f : Fin (m + 1) → ℝ := fun i ↦ (P.V k + (((i.val : ℝ) + 1) / ((m : ℝ) + 2)) • u).2
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      simp only [f, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
      have h1 : (((i₁.val : ℝ) + 1) / ((m : ℝ) + 2)) * u.2 =
          (((i₂.val : ℝ) + 1) / ((m : ℝ) + 2)) * u.2 := by linarith
      have h2 := mul_right_cancel₀ hu_dy h1
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h3 : (i₁.val : ℝ) + 1 = (i₂.val : ℝ) + 1 := by
        have := congrArg (· * ((m : ℝ) + 2)) h2
        simpa [div_mul_cancel₀ _ hm2.ne'] using this
      exact Fin.ext (by exact_mod_cast (show (i₁.val : ℝ) = (i₂.val : ℝ) by linarith))
    have hcard_lt : vals.card < (pts.image f).card := by
      rw [Finset.card_image_of_injective pts hf_inj, Finset.card_univ, Fintype.card_fin]
      calc vals.card ≤ (Finset.range m).card := Finset.card_image_le
        _ = m := Finset.card_range m
        _ < m + 1 := Nat.lt_succ_self m
    have hnot_sub : ¬ pts.image f ⊆ vals := fun hsub ↦
      not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy_img
    refine ⟨((i.val : ℝ) + 1) / ((m : ℝ) + 2), by positivity, ?_, fun j hj hEq ↦ ?_⟩
    · rw [div_lt_one (by positivity)]
      have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      linarith
    · apply hy_not
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hEq.symm⟩
  let p₀ : Plane := P.V k + t₀ • u
  -- On every edge `j ≠ k`, `segCross` is locally constant at `p₀`.
  have hother_const :
      ∃ r > 0, ∀ q' : Plane, |q'.1 - p₀.1| < r → |q'.2 - p₀.2| < r →
        ∀ j < m, j ≠ k → segCross (P.V j) (P.V (j + 1)) q' = segCross (P.V j) (P.V (j + 1)) p₀ := by
    classical
    let S := (Finset.range m).erase k
    have hS : ∀ S' : Finset ℕ, S' ⊆ S →
        ∃ r > 0, ∀ q' : Plane, |q'.1 - p₀.1| < r → |q'.2 - p₀.2| < r →
          ∀ j ∈ S', segCross (P.V j) (P.V (j + 1)) q' = segCross (P.V j) (P.V (j + 1)) p₀ := by
      intro S'
      refine Finset.induction_on S' ?_ ?_
      · intro _; exact ⟨1, zero_lt_one, fun _ _ _ _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
      · intro a s _ ih hsub
        have haS := hsub (Finset.mem_insert_self a s)
        have ha_ne : a ≠ k := (Finset.mem_erase.mp haS).1
        have ham : a < m := Finset.mem_range.mp (Finset.mem_erase.mp haS).2
        have hya : p₀.2 ≠ (P.V a).2 := ht₀_avoid a ham
        have hya1 : p₀.2 ≠ (P.V (a + 1)).2 := by
          by_cases hlast : a + 1 = m
          · rw [hlast, P.hVm]; exact ht₀_avoid 0 (by omega)
          · exact ht₀_avoid (a + 1) (by omega)
        have hnot_a : p₀ ∉ closedSeg (P.V a) (P.V (a + 1)) :=
          P.openSeg_not_mem_other_edge hk ham ha_ne ht₀_pos ht₀_lt
        obtain ⟨r₁, hr₁, h1⟩ := segCross_locally_const hya hya1 hnot_a
        obtain ⟨r₂, hr₂, h2⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q' hx hy j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact h1 q' (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _))
        · exact h2 q' (lt_of_lt_of_le hx (min_le_right _ _))
            (lt_of_lt_of_le hy (min_le_right _ _)) j hjs
    obtain ⟨r, hr, h⟩ := hS S Finset.Subset.rfl
    exact ⟨r, hr, fun q' hx hy j hjm hjk ↦
      h q' hx hy j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjm⟩)⟩
  obtain ⟨r_other, hr_other, hother⟩ := hother_const
  -- Choose `ε₁ > 0` so both `p₀ ± ε • nvec` stay inside the `r_other` box and strictly between
  -- `(P.V k).2` and `(P.V (k + 1)).2`.
  let M_n : ℝ := |nvec.1| + |nvec.2| + 1
  have hM_n : 0 < M_n := by positivity
  let dy_min : ℝ := min |p₀.2 - (P.V k).2| |p₀.2 - (P.V (k + 1)).2|
  have hdy_min : 0 < dy_min := lt_min
    (abs_pos.mpr (sub_ne_zero.mpr (ht₀_avoid k hk)))
    (abs_pos.mpr (sub_ne_zero.mpr (by
      by_cases hlast : k + 1 = m
      · rw [hlast, P.hVm]; exact ht₀_avoid 0 (by omega)
      · exact ht₀_avoid (k + 1) (by omega))))
  let ε₁ : ℝ := min (r_other / (2 * M_n)) (dy_min / (2 * M_n))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hflip : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      P.polyParity (p₀ + ε • nvec) = !(P.polyParity (p₀ - ε • nvec)) := by
    intro ε hε hε_le
    have hbox : ∀ sgn : ℝ, |sgn| = 1 →
        |(p₀ + (sgn * ε) • nvec).1 - p₀.1| < r_other ∧
        |(p₀ + (sgn * ε) • nvec).2 - p₀.2| < r_other ∧
        |(p₀ + (sgn * ε) • nvec).2 - p₀.2| < dy_min := by
      intro sgn hsgn
      have h1 : (p₀ + (sgn * ε) • nvec).1 - p₀.1 = sgn * ε * nvec.1 := by simp
      have h2 : (p₀ + (sgn * ε) • nvec).2 - p₀.2 = sgn * ε * nvec.2 := by simp
      have hεM_r : ε * M_n < r_other := by
        have hle : ε ≤ r_other / (2 * M_n) := le_trans hε_le (min_le_left _ _)
        have hmul : ε * (2 * M_n) ≤ r_other := (le_div_iff₀ (by positivity)).mp hle
        nlinarith [mul_pos hε hM_n]
      have hεM_d : ε * M_n < dy_min := by
        have hle : ε ≤ dy_min / (2 * M_n) := le_trans hε_le (min_le_right _ _)
        have hmul : ε * (2 * M_n) ≤ dy_min := (le_div_iff₀ (by positivity)).mp hle
        nlinarith [mul_pos hε hM_n]
      have h1' : |sgn * ε * nvec.1| ≤ ε * M_n := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg nvec.2]) hε.le
      have h2' : |sgn * ε * nvec.2| ≤ ε * M_n := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg nvec.1]) hε.le
      rw [h1, h2]
      exact ⟨lt_of_le_of_lt h1' hεM_r, lt_of_le_of_lt h2' hεM_r, lt_of_le_of_lt h2' hεM_d⟩
    have hbp := hbox 1 (by simp)
    have hbm := hbox (-1) (by simp)
    simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at hbp hbm
    have hseg_flip : segCross (P.V k) (P.V (k + 1)) (p₀ + ε • nvec) =
        !(segCross (P.V k) (P.V (k + 1)) (p₀ - ε • nvec)) := by
      have hd_plus : 0 < det2 u ((p₀ + ε • nvec) - P.V k) := by
        have hrew : (p₀ + ε • nvec) - P.V k = t₀ • u + ε • nvec := by dsimp [p₀]; abel
        rw [hrew]
        have hlin : det2 u (t₀ • u + ε • nvec) = ε * det2 u nvec := by
          simp [det2]; ring
        rw [hlin]; exact mul_pos hε hdet_n
      have hd_minus : det2 u ((p₀ - ε • nvec) - P.V k) < 0 := by
        have hrew : (p₀ - ε • nvec) - P.V k = t₀ • u - ε • nvec := by dsimp [p₀]; abel
        rw [hrew]
        have hlin : det2 u (t₀ • u - ε • nvec) = -(ε * det2 u nvec) := by
          simp [det2]; ring
        rw [hlin]; linarith [mul_pos hε hdet_n]
      have hswap : ∀ q' : Plane, det2 (P.V k - P.V (k + 1)) (q' - P.V (k + 1)) =
          -det2 u (q' - P.V k) := fun q' ↦ by
        simp only [u, det2, Prod.fst_sub, Prod.snd_sub]; ring
      have hp₀_y : p₀.2 = (P.V k).2 + t₀ * ((P.V (k + 1)).2 - (P.V k).2) := by
        simp [p₀, u]
      rcases lt_or_gt_of_ne (P.V_edge_dy hk) with hlt | hgt
      · have hp1 : (P.V k).2 < p₀.2 := by rw [hp₀_y]; nlinarith [ht₀_pos, hlt]
        have hp2 : p₀.2 < (P.V (k + 1)).2 := by rw [hp₀_y]; nlinarith [ht₀_lt, hlt]
        have hd1 : dy_min ≤ p₀.2 - (P.V k).2 := by
          calc dy_min ≤ |p₀.2 - (P.V k).2| := min_le_left _ _
            _ = p₀.2 - (P.V k).2 := abs_of_pos (by linarith)
        have hd2 : dy_min ≤ (P.V (k + 1)).2 - p₀.2 := by
          calc dy_min ≤ |p₀.2 - (P.V (k + 1)).2| := min_le_right _ _
            _ = (P.V (k + 1)).2 - p₀.2 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
        have hqp1 : (P.V k).2 < (p₀ + ε • nvec).2 := by linarith [(abs_lt.mp hbp.2.2).1]
        have hqp2 : (p₀ + ε • nvec).2 < (P.V (k + 1)).2 := by linarith [(abs_lt.mp hbp.2.2).2]
        have hqm1 : (P.V k).2 < (p₀ - ε • nvec).2 := by linarith [(abs_lt.mp hbm.2.2).1]
        have hqm2 : (p₀ - ε • nvec).2 < (P.V (k + 1)).2 := by linarith [(abs_lt.mp hbm.2.2).2]
        unfold segCross
        have htrue : ((P.V k).2 < (p₀ + ε • nvec).2 ∧ (p₀ + ε • nvec).2 ≤ (P.V (k + 1)).2 ∧
            0 < det2 (P.V (k + 1) - P.V k) (p₀ + ε • nvec - P.V k)) := ⟨hqp1, hqp2.le, hd_plus⟩
        have hfalse : ¬ (((P.V k).2 < (p₀ - ε • nvec).2 ∧ (p₀ - ε • nvec).2 ≤ (P.V (k + 1)).2 ∧
            0 < det2 (P.V (k + 1) - P.V k) (p₀ - ε • nvec - P.V k)) ∨
            ((P.V (k + 1)).2 < (p₀ - ε • nvec).2 ∧ (p₀ - ε • nvec).2 ≤ (P.V k).2 ∧
            0 < det2 (P.V k - P.V (k + 1)) (p₀ - ε • nvec - P.V (k + 1)))) := by
          rintro (⟨_, _, h⟩ | ⟨h, _, _⟩) <;> linarith
        rw [decide_eq_true (Or.inl htrue), decide_eq_false hfalse]; rfl
      · have hp1 : (P.V (k + 1)).2 < p₀.2 := by rw [hp₀_y]; nlinarith [ht₀_lt, hgt]
        have hp2 : p₀.2 < (P.V k).2 := by rw [hp₀_y]; nlinarith [ht₀_pos, hgt]
        have hd1 : dy_min ≤ (P.V k).2 - p₀.2 := by
          calc dy_min ≤ |p₀.2 - (P.V k).2| := min_le_left _ _
            _ = (P.V k).2 - p₀.2 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
        have hd2 : dy_min ≤ p₀.2 - (P.V (k + 1)).2 := by
          calc dy_min ≤ |p₀.2 - (P.V (k + 1)).2| := min_le_right _ _
            _ = p₀.2 - (P.V (k + 1)).2 := abs_of_pos (by linarith)
        have hqp1 : (P.V (k + 1)).2 < (p₀ + ε • nvec).2 := by linarith [(abs_lt.mp hbp.2.2).1]
        have hqp2 : (p₀ + ε • nvec).2 < (P.V k).2 := by linarith [(abs_lt.mp hbp.2.2).2]
        have hqm1 : (P.V (k + 1)).2 < (p₀ - ε • nvec).2 := by linarith [(abs_lt.mp hbm.2.2).1]
        have hqm2 : (p₀ - ε • nvec).2 < (P.V k).2 := by linarith [(abs_lt.mp hbm.2.2).2]
        unfold segCross
        have htrue : ((P.V (k + 1)).2 < (p₀ - ε • nvec).2 ∧ (p₀ - ε • nvec).2 ≤ (P.V k).2 ∧
            0 < det2 (P.V k - P.V (k + 1)) (p₀ - ε • nvec - P.V (k + 1))) :=
          ⟨hqm1, hqm2.le, by rw [hswap]; linarith⟩
        have hfalse : ¬ (((P.V k).2 < (p₀ + ε • nvec).2 ∧ (p₀ + ε • nvec).2 ≤ (P.V (k + 1)).2 ∧
            0 < det2 (P.V (k + 1) - P.V k) (p₀ + ε • nvec - P.V k)) ∨
            ((P.V (k + 1)).2 < (p₀ + ε • nvec).2 ∧ (p₀ + ε • nvec).2 ≤ (P.V k).2 ∧
            0 < det2 (P.V k - P.V (k + 1)) (p₀ + ε • nvec - P.V (k + 1)))) := by
          rintro (⟨h, _, _⟩ | ⟨_, _, h⟩)
          · linarith
          · rw [hswap] at h; linarith
        rw [decide_eq_false hfalse, decide_eq_true (Or.inr htrue)]; rfl
    unfold polyParity
    rw [← xorRange_eq_arcCross, ← xorRange_eq_arcCross]
    rw [xorRange_pull_out _ hk, xorRange_pull_out (fun j ↦ segCross (P.V j) (P.V (j + 1))
      (p₀ - ε • nvec)) hk]
    have hrest :
        xorRange (fun i ↦ if i = k then false
          else segCross (P.V i) (P.V (i + 1)) (p₀ + ε • nvec)) m =
        xorRange (fun i ↦ if i = k then false
          else segCross (P.V i) (P.V (i + 1)) (p₀ - ε • nvec)) m := by
      refine xorRange_congr fun i hi ↦ ?_
      split_ifs with hik
      · rfl
      · rw [hother _ hbp.1 hbp.2.1 i hi hik, hother _ hbm.1 hbm.2.1 i hi hik]
    rw [hrest, hseg_flip]
    cases segCross (P.V k) (P.V (k + 1)) (p₀ - ε • nvec) <;>
      cases xorRange (fun i ↦ if i = k then false else
        segCross (P.V i) (P.V (i + 1)) (p₀ - ε • nvec)) m <;> rfl
  -- Use `closedSeg_tube_edges` around `p₀` to keep `p₀ + t • nvec` off every other edge `j ≠ k`.
  classical
  obtain ⟨ε₂, hε₂, htube_p₀⟩ := P.closedSeg_tube_edges ((Finset.range m).erase k)
    (f := fun _ : ℝ ↦ p₀) (g := fun _ : ℝ ↦ nvec) continuous_const continuous_const
    fun j hj _ _ ↦ P.openSeg_not_mem_other_edge hk
      (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      (Finset.mem_erase.mp hj).1 ht₀_pos ht₀_lt
  let ε₀ : ℝ := min ε₁ (ε₂ / 2)
  have hε₀ : 0 < ε₀ := lt_min hε₁ (half_pos hε₂)
  let b : Bool := P.polyParity (p₀ + ε₀ • nvec)
  have hconst_pos : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → P.polyParity (p₀ + ε • nvec) = b := by
    intro ε hε hε_le
    dsimp [b]
    apply P.polyParity_eq_of_seg_disjoint
    intro s hs j hjm hmem
    let t := (1 - s) * ε + s * ε₀
    have ht_pos : 0 < t := by nlinarith [hs.1, hs.2]
    have ht_le : t ≤ ε₀ := by nlinarith [hs.1, hs.2]
    have hpt : (p₀ + ε • nvec) + s • ((p₀ + ε₀ • nvec) - (p₀ + ε • nvec)) = p₀ + t • nvec := by
      ext <;> simp [t] <;> ring
    rw [hpt] at hmem
    by_cases hjk : j = k
    · rw [hjk] at hmem
      rcases hmem with ⟨α, _, hα⟩
      dsimp only at hα
      have h1 : det2 u ((p₀ + t • nvec) - P.V k) = t * det2 u nvec := by
        have hrew : (p₀ + t • nvec) - P.V k = t₀ • u + t • nvec := by dsimp [p₀]; abel
        rw [hrew]; simp [det2]; ring
      have h2 : det2 u ((p₀ + t • nvec) - P.V k) = 0 := by
        rw [← hα]; simp [u, det2]; ring
      linarith [mul_pos ht_pos hdet_n]
    · have ht_abs : |t| < ε₂ := by
        rw [abs_of_pos ht_pos]
        have : ε₀ ≤ ε₂ / 2 := min_le_right _ _
        linarith
      exact htube_p₀ t ht_abs j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjm⟩)
        0 ⟨le_rfl, zero_le_one⟩ hmem
  -- Now connect `mid + δ • v` to `p₀ ± δ • nvec` for any `v` with `det2 u v ≠ 0`.
  refine ⟨b, fun v hv ↦ ?_⟩
  let w_ref : Plane := if 0 < det2 u v then nvec else -nvec
  have hdet_same : 0 < det2 u v * det2 u w_ref := by
    dsimp [w_ref]
    split_ifs with hpos
    · exact mul_pos hpos hdet_n
    · have hneg : det2 u v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
      have hdet_neg : det2 u (-nvec) < 0 := by
        have : det2 u (-nvec) = -det2 u nvec := by simp [det2]; ring
        linarith
      exact mul_pos_of_neg_of_neg hneg hdet_neg
  let f_seg : ℝ → Plane := fun s ↦ P.V k + ((1 - s) * ((1 : ℝ) / 2) + s * t₀) • u
  let g_seg : ℝ → Plane := fun s ↦ (1 - s) • v + s • w_ref
  have hf_cont : Continuous f_seg :=
    continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)).smul continuous_const)
  have hg_cont : Continuous g_seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨δ_tube, hδ_tube, htube⟩ := P.closedSeg_tube_edges ((Finset.range m).erase k)
    hf_cont hg_cont fun j hj s hs ↦ by
      have hparam0 : 0 < (1 - s) * ((1 : ℝ) / 2) + s * t₀ := by nlinarith [hs.1, hs.2]
      have hparam1 : (1 - s) * ((1 : ℝ) / 2) + s * t₀ < 1 := by nlinarith [hs.1, hs.2]
      exact P.openSeg_not_mem_other_edge hk
        (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
        (Finset.mem_erase.mp hj).1 hparam0 hparam1
  let δ₀ : ℝ := min ε₀ (δ_tube / 2)
  refine ⟨δ₀, lt_min hε₀ (half_pos hδ_tube), fun δ hδ hδ_le ↦ ?_⟩
  have hδ_ε₀ : δ ≤ ε₀ := le_trans hδ_le (min_le_left _ _)
  have hδ_tube' : |δ| < δ_tube := by
    rw [abs_of_pos hδ]
    have : δ₀ ≤ δ_tube / 2 := min_le_right _ _
    linarith
  have hconn : P.polyParity (P.V k + ((1 : ℝ) / 2) • u + δ • v) =
      P.polyParity (p₀ + δ • w_ref) := by
    apply P.polyParity_eq_of_seg_disjoint
    intro s hs j hjm hmem
    have hpt : (P.V k + ((1 : ℝ) / 2) • u + δ • v) +
        s • ((p₀ + δ • w_ref) - (P.V k + ((1 : ℝ) / 2) • u + δ • v)) =
        f_seg s + δ • g_seg s := by
      ext <;> simp [f_seg, g_seg, p₀] <;> ring
    rw [hpt] at hmem
    by_cases hjk : j = k
    · rw [hjk] at hmem
      rcases hmem with ⟨α, _, hα⟩
      dsimp only at hα
      have h1 : det2 u ((f_seg s + δ • g_seg s) - P.V k) =
          δ * ((1 - s) * det2 u v + s * det2 u w_ref) := by
        simp [f_seg, g_seg, det2]; ring
      have h2 : det2 u ((f_seg s + δ • g_seg s) - P.V k) = 0 := by
        rw [← hα]; simp [u, det2]; ring
      rw [h1] at h2
      have hcombo : (1 - s) * det2 u v + s * det2 u w_ref = 0 :=
        (mul_eq_zero.mp h2).resolve_left hδ.ne'
      rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
      · have hw_neg : det2 u w_ref < 0 := by nlinarith
        have : (1 - s) * det2 u v + s * det2 u w_ref < 0 := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · linarith
          · nlinarith [hs.2]
        linarith
      · have hw_pos : 0 < det2 u w_ref := by nlinarith
        have : 0 < (1 - s) * det2 u v + s * det2 u w_ref := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · linarith
          · nlinarith [hs.2]
        linarith
    · exact htube δ hδ_tube' j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjm⟩) s hs hmem
  rw [hconn]
  dsimp [w_ref]
  split_ifs with hpos
  · exact hconst_pos δ hδ hδ_ε₀
  · have hε₁' : δ ≤ ε₁ := le_trans hδ_ε₀ (min_le_left _ _)
    have hfl := hflip δ hδ hε₁'
    rw [hconst_pos δ hδ hδ_ε₀] at hfl
    have hneg : p₀ + δ • (-nvec) = p₀ - δ • nvec := by rw [smul_neg, sub_eq_add_neg]
    rw [hneg]
    cases h : P.polyParity (p₀ - δ • nvec) <;> rw [h] at hfl <;> rw [hfl] <;> rfl

/-- Adjacent edges of `P` share the same left-side parity. -/
private lemma leftParity_adj {m : ℕ} (P : SimplePoly m) {k : ℕ} (hk : k + 1 < m) {b₁ b₂ : Bool}
    (hb₁ : ∀ v : Plane, det2 (P.V (k + 1) - P.V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V k + ((1 : ℝ) / 2) • (P.V (k + 1) - P.V k) + δ • v) =
          if 0 < det2 (P.V (k + 1) - P.V k) v then b₁ else !b₁)
    (hb₂ : ∀ v : Plane, det2 (P.V (k + 2) - P.V (k + 1)) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V (k + 1) + ((1 : ℝ) / 2) • (P.V (k + 2) - P.V (k + 1)) + δ • v) =
          if 0 < det2 (P.V (k + 2) - P.V (k + 1)) v then b₂ else !b₂) :
    b₁ = b₂ := by
  have := P.hm
  let u : Plane := P.V (k + 1) - P.V k
  let w : Plane := P.V (k + 2) - P.V (k + 1)
  have hdet_ne : det2 u w ≠ 0 := by
    have hV2 : P.V (k + 2) = P.V ((k + 2) % m) := by
      by_cases hlast : k + 2 = m
      · rw [hlast, Nat.mod_self, P.hVm]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have hne1 : k + 1 ≠ (k + 2) % m := by
      by_cases hlast : k + 2 = m
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hne2 : k ≠ (k + 2) % m := by
      by_cases hlast : k + 2 = m
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcol := P.hcol (k + 1) k ((k + 2) % m) (by omega) (by omega)
      (Nat.mod_lt _ (by omega)) (by omega) hne1 hne2
    rw [← hV2] at hcol
    have heq : det2 (P.V k - P.V (k + 1)) (P.V (k + 2) - P.V (k + 1)) = -det2 u w := by
      simp [u, w, det2]; ring
    rw [heq] at hcol
    exact neg_ne_zero.mp hcol
  let v : Plane := w - u
  have hdet_uv : det2 u v = det2 u w := by simp [v, det2]; ring
  have hdet_wv : det2 w v = det2 u w := by simp [v, det2]; ring
  obtain ⟨δ₁, hδ₁, h1⟩ := hb₁ v (by rw [hdet_uv]; exact hdet_ne)
  obtain ⟨δ₂, hδ₂, h2⟩ := hb₂ v (by rw [hdet_wv]; exact hdet_ne)
  classical
  let S := ((Finset.range m).erase k).erase (k + 1)
  have hmid1_disj : ∀ j ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      P.V (k + 1) - ((1 - s) / 2) • u ∉ closedSeg (P.V j) (P.V (j + 1)) := by
    intro j hj s hs
    have hj_ne2 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
    have hj_ne1 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    by_cases hs1 : s = 1
    · subst hs1
      simp only [sub_self, zero_div, zero_smul, sub_zero]
      exact P.V_not_mem_other_edge hk hjm hj_ne2 (by omega) (by omega)
    · have hparam0 : 0 < 1 - (1 - s) / 2 := by linarith [hs.1, hs.2]
      have hparam1 : 1 - (1 - s) / 2 < 1 := by
        have : s < 1 := lt_of_le_of_ne hs.2 hs1
        linarith
      have hrew : P.V (k + 1) - ((1 - s) / 2) • u = P.V k + (1 - (1 - s) / 2) • u := by
        ext <;> simp [u] <;> ring
      rw [hrew]
      exact P.openSeg_not_mem_other_edge (by omega) hjm hj_ne1 hparam0 hparam1
  have hmid2_disj : ∀ j ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      P.V (k + 1) + (s / 2) • w ∉ closedSeg (P.V j) (P.V (j + 1)) := by
    intro j hj s hs
    have hj_ne2 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
    have hj_ne1 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_div, zero_smul, add_zero]
      exact P.V_not_mem_other_edge hk hjm hj_ne2 (by omega) (by omega)
    · have hparam0 : 0 < s / 2 := by
        have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        linarith
      have hparam1 : s / 2 < 1 := by linarith [hs.2]
      exact P.openSeg_not_mem_other_edge hk hjm hj_ne2 hparam0 hparam1
  obtain ⟨δ₃, hδ₃, htube1⟩ := P.closedSeg_tube_edges S
    (f := fun s : ℝ ↦ P.V (k + 1) - ((1 - s) / 2) • u) (g := fun _ : ℝ ↦ v)
    (continuous_const.sub
      (((continuous_const.sub continuous_id).div_const 2).smul continuous_const))
    continuous_const hmid1_disj
  obtain ⟨δ₄, hδ₄, htube2⟩ := P.closedSeg_tube_edges S
    (f := fun s : ℝ ↦ P.V (k + 1) + (s / 2) • w) (g := fun _ : ℝ ↦ v)
    (continuous_const.add ((continuous_id.div_const 2).smul continuous_const))
    continuous_const hmid2_disj
  let δ : ℝ := min (min δ₁ δ₂) (min (δ₃ / 2) (δ₄ / 2))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (half_pos hδ₃) (half_pos hδ₄))
  have hδ₁' : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ₃' : |δ| < δ₃ := by
    rw [abs_of_pos hδ]
    have : δ ≤ δ₃ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ₄' : |δ| < δ₄ := by
    rw [abs_of_pos hδ]
    have : δ ≤ δ₄ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hseg1 : P.polyParity (P.V k + ((1 : ℝ) / 2) • u + δ • v) =
      P.polyParity (P.V (k + 1) + δ • v) := by
    apply P.polyParity_eq_of_seg_disjoint
    intro s hs j hjm hmem
    have hpt : (P.V k + ((1 : ℝ) / 2) • u + δ • v) +
        s • ((P.V (k + 1) + δ • v) - (P.V k + ((1 : ℝ) / 2) • u + δ • v)) =
        (P.V (k + 1) - ((1 - s) / 2) • u) + δ • v := by
      ext <;> simp [u] <;> ring
    rw [hpt] at hmem
    by_cases hjk : j = k
    · rw [hjk] at hmem
      rcases hmem with ⟨α, _, hα⟩
      dsimp only at hα
      have hd1 : det2 u (((P.V (k + 1) - ((1 - s) / 2) • u) + δ • v) - P.V k) =
          δ * det2 u w := by
        simp [u, v, det2]; ring
      have hd2 : det2 u (((P.V (k + 1) - ((1 - s) / 2) • u) + δ • v) - P.V k) = 0 := by
        rw [← hα]; simp [u, det2]; ring
      rw [hd1] at hd2
      exact hdet_ne ((mul_eq_zero.mp hd2).resolve_left hδ.ne')
    · by_cases hjk1 : j = k + 1
      · rw [hjk1] at hmem
        rcases hmem with ⟨α, _, hα⟩
        dsimp only at hα
        have hd1 : det2 (((P.V (k + 1) - ((1 - s) / 2) • u) + δ • v) - P.V (k + 1)) w =
            -(((1 - s) / 2 + δ) * det2 u w) := by
          simp [v, det2]; ring
        have hd2 : det2 (((P.V (k + 1) - ((1 - s) / 2) • u) + δ • v) - P.V (k + 1)) w = 0 := by
          rw [← hα]; simp [w, det2]; ring
        rw [hd1] at hd2
        have hpos : 0 < (1 - s) / 2 + δ := by linarith [hs.2]
        have := neg_eq_zero.mp hd2
        exact hdet_ne ((mul_eq_zero.mp this).resolve_left hpos.ne')
      · exact htube1 δ hδ₃' j (Finset.mem_erase.mpr ⟨hjk1,
          Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjm⟩⟩) s hs hmem
  have hseg2 : P.polyParity (P.V (k + 1) + δ • v) =
      P.polyParity (P.V (k + 1) + ((1 : ℝ) / 2) • w + δ • v) := by
    apply P.polyParity_eq_of_seg_disjoint
    intro s hs j hjm hmem
    have hpt : (P.V (k + 1) + δ • v) +
        s • ((P.V (k + 1) + ((1 : ℝ) / 2) • w + δ • v) - (P.V (k + 1) + δ • v)) =
        (P.V (k + 1) + (s / 2) • w) + δ • v := by
      ext <;> simp [w] <;> ring
    rw [hpt] at hmem
    by_cases hjk : j = k
    · rw [hjk] at hmem
      rcases hmem with ⟨α, _, hα⟩
      dsimp only at hα
      have hd1 : det2 u (((P.V (k + 1) + (s / 2) • w) + δ • v) - P.V k) =
          (s / 2 + δ) * det2 u w := by
        simp [u, v, det2]; ring
      have hd2 : det2 u (((P.V (k + 1) + (s / 2) • w) + δ • v) - P.V k) = 0 := by
        rw [← hα]; simp [u, det2]; ring
      rw [hd1] at hd2
      have hpos : 0 < s / 2 + δ := by linarith [hs.1]
      exact hdet_ne ((mul_eq_zero.mp hd2).resolve_left hpos.ne')
    · by_cases hjk1 : j = k + 1
      · rw [hjk1] at hmem
        rcases hmem with ⟨α, _, hα⟩
        dsimp only at hα
        have hd1 : det2 w (((P.V (k + 1) + (s / 2) • w) + δ • v) - P.V (k + 1)) =
            δ * det2 u w := by
          simp [v, det2]; ring
        have hd2 : det2 w (((P.V (k + 1) + (s / 2) • w) + δ • v) - P.V (k + 1)) = 0 := by
          rw [← hα]; simp [w, det2]; ring
        rw [hd1] at hd2
        exact hdet_ne ((mul_eq_zero.mp hd2).resolve_left hδ.ne')
      · exact htube2 δ hδ₄' j (Finset.mem_erase.mpr ⟨hjk1,
          Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hjm⟩⟩) s hs hmem
  have heq := (h1 δ hδ hδ₁').symm.trans ((hseg1.trans hseg2).trans (h2 δ hδ hδ₂'))
  rw [hdet_uv, hdet_wv] at heq
  split_ifs at heq
  · exact heq
  · cases b₁ <;> cases b₂ <;> simp_all

/-- Every simple polygon `P` has a single global left-side parity `oddLeft : Bool` common to
all `m` edges. -/
private lemma exists_oddLeft {m : ℕ} (P : SimplePoly m) :
    ∃ oddLeft : Bool, ∀ k < m, ∀ v : Plane, det2 (P.V (k + 1) - P.V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V k + ((1 : ℝ) / 2) • (P.V (k + 1) - P.V k) + δ • v) =
          if 0 < det2 (P.V (k + 1) - P.V k) v then oddLeft else !oddLeft := by
  have := P.hm
  obtain ⟨b₀, hb₀⟩ := P.exists_edge_leftParity (show 0 < m by omega)
  refine ⟨b₀, ?_⟩
  intro k hk
  induction k with
  | zero => exact hb₀
  | succ k ih =>
    obtain ⟨b', hb'⟩ := P.exists_edge_leftParity hk
    have heq : b₀ = b' := P.leftParity_adj hk (ih (by omega)) hb'
    rwa [heq]

/-- **Exposed Vertex Turn Sign**: at any strictly exposed vertex `k < m` of `P`, the turn
determinant `det2 u w` has sign matching `oddLeft` (`> 0` if `oddLeft = true`, `< 0` if
`oddLeft = false`). -/
private lemma exposed_turn_of_oddLeft {m : ℕ} (P : SimplePoly m) {oddLeft : Bool}
    (hodd : ∀ k < m, ∀ v : Plane, det2 (P.V (k + 1) - P.V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V k + ((1 : ℝ) / 2) • (P.V (k + 1) - P.V k) + δ • v) =
          if 0 < det2 (P.V (k + 1) - P.V k) v then oddLeft else !oddLeft)
    {k : ℕ} (hk : k < m) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hexp : ∀ j < m, j ≠ k → ℓ (P.V j) < ℓ (P.V k)) :
    let prev := if k = 0 then m - 1 else k - 1
    let u := P.V k - P.V prev
    let w := P.V (k + 1) - P.V k
    if oddLeft then 0 < det2 u w else det2 u w < 0 := by
  have := P.hm
  intro prev u w
  have hprev : prev < m := by dsimp [prev]; split_ifs <;> omega
  have hprev_ne : prev ≠ k := by dsimp [prev]; split_ifs <;> omega
  have hVprev : P.V (prev + 1) = P.V k := by
    dsimp [prev]; split_ifs with hk0
    · subst hk0; rw [show m - 1 + 1 = m by omega, P.hVm]
    · congr 1; omega
  have hu_eq : P.V (prev + 1) - P.V prev = u := by rw [hVprev]
  have hnext_lt : ℓ (P.V (k + 1)) < ℓ (P.V k) := by
    by_cases hlast : k + 1 = m
    · rw [hlast, P.hVm]; exact hexp 0 (by omega) (by omega)
    · exact hexp (k + 1) (by omega) (by omega)
  have hprev_lt : ℓ (P.V prev) < ℓ (P.V k) := hexp prev hprev hprev_ne
  have hdet_ne : det2 u w ≠ 0 := by
    have hVnext : P.V (k + 1) = P.V ((k + 1) % m) := by
      by_cases hlast : k + 1 = m
      · rw [hlast, Nat.mod_self, P.hVm]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have hnext_ne_k : (k + 1) % m ≠ k := by
      by_cases hlast : k + 1 = m
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hnext_ne_prev : (k + 1) % m ≠ prev := by
      dsimp [prev]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [hk0, ↓reduceIte]
        by_cases hlast : k + 1 = m
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcol := P.hcol k prev ((k + 1) % m) hk hprev (Nat.mod_lt _ (by omega))
      hprev_ne.symm hnext_ne_k.symm hnext_ne_prev.symm
    rw [← hVnext] at hcol
    have heq : det2 (P.V prev - P.V k) (P.V (k + 1) - P.V k) = -det2 u w := by
      simp [u, w, det2]; ring
    rw [heq] at hcol
    exact neg_ne_zero.mp hcol
  have hdet_negw : det2 (P.V (prev + 1) - P.V prev) (-w) = -det2 u w := by
    rw [hu_eq]; simp [det2]; ring
  obtain ⟨δ₁, hδ₁, hpar⟩ := hodd prev hprev (-w) (by rw [hdet_negw]; exact neg_ne_zero.mpr hdet_ne)
  classical
  let S := ((Finset.range m).erase prev).erase k
  have hdisj_S : ∀ j ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      P.V k - (s / 2) • u ∉ closedSeg (P.V j) (P.V (j + 1)) := by
    intro j hj s hs
    have hj_ne_k : j ≠ k := (Finset.mem_erase.mp hj).1
    have hj_ne_prev : j ≠ prev := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_div, zero_smul, sub_zero]
      have h2 : j + 1 ≠ k := by
        intro h; apply hj_ne_prev; dsimp [prev]
        have hkne : k ≠ 0 := by omega
        simp only [hkne, ↓reduceIte]; omega
      have h3 : ¬ (k = 0 ∧ j + 1 = m) := by
        rintro ⟨hk0, hjm1⟩; apply hj_ne_prev; dsimp [prev]; simp only [hk0, ↓reduceIte]; omega
      exact P.V_not_mem_other_edge hk hjm hj_ne_k h2 h3
    · have hparam0 : 0 < 1 - s / 2 := by linarith [hs.2]
      have hparam1 : 1 - s / 2 < 1 := by
        have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        linarith
      have hrew : P.V k - (s / 2) • u = P.V prev + (1 - s / 2) • (P.V (prev + 1) - P.V prev) := by
        rw [hu_eq]; ext <;> simp [u] <;> ring
      rw [hrew]
      exact P.openSeg_not_mem_other_edge hprev hjm hj_ne_prev hparam0 hparam1
  obtain ⟨δ₂, hδ₂, htube⟩ := P.closedSeg_tube_edges S
    (f := fun s : ℝ ↦ P.V k - (s / 2) • u)
    (g := fun s : ℝ ↦ (1 - s) • u - w)
    (continuous_const.sub ((continuous_id.div_const 2).smul continuous_const))
    (((continuous_const.sub continuous_id).smul continuous_const).sub continuous_const)
    hdisj_S
  let δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₂)
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _
  have hδ₂' : |δ| < δ₂ := by
    rw [abs_of_pos hδ]; have : δ ≤ δ₂ / 2 := min_le_right _ _; linarith
  -- Outside point `q_out := P.V k + δ • (u - w)` has `polyParity = false`.
  have hqout_false : P.polyParity (P.V k + δ • (u - w)) = false := by
    apply P.polyParity_eq_false_of_linear_sep ℓ
    intro j hj
    have hℓuw : 0 < ℓ (u - w) := by
      have : ℓ (u - w) = (ℓ (P.V k) - ℓ (P.V prev)) + (ℓ (P.V k) - ℓ (P.V (k + 1))) := by
        simp [u, w, map_sub]; ring
      linarith
    have hjle : ℓ (P.V j) ≤ ℓ (P.V k) := by
      by_cases hjk : j = k
      · rw [hjk]
      · exact (hexp j hj hjk).le
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith [mul_pos hδ hℓuw]
  -- Connect `q_out` to `mid(prev) + δ • (-w)`.
  have hconn : P.polyParity (P.V k + δ • (u - w)) =
      P.polyParity (P.V prev + ((1 : ℝ) / 2) • (P.V (prev + 1) - P.V prev) + δ • (-w)) := by
    apply P.polyParity_eq_of_seg_disjoint
    intro s hs j hjm hmem
    have hpt : (P.V k + δ • (u - w)) +
        s • ((P.V prev + ((1 : ℝ) / 2) • (P.V (prev + 1) - P.V prev) + δ • (-w)) -
          (P.V k + δ • (u - w))) =
        (P.V k - (s / 2) • u) + δ • ((1 - s) • u - w) := by
      rw [hu_eq]; ext <;> simp [u] <;> ring
    rw [hpt] at hmem
    by_cases hjp : j = prev
    · rw [hjp] at hmem
      rcases hmem with ⟨α, _, hα⟩
      dsimp only at hα
      have hd1 : det2 u (((P.V k - (s / 2) • u) + δ • ((1 - s) • u - w)) - P.V prev) =
          -(δ * det2 u w) := by
        simp [u, det2]; ring
      have hd2 : det2 u (((P.V k - (s / 2) • u) + δ • ((1 - s) • u - w)) - P.V prev) = 0 := by
        rw [← hα, hu_eq]; simp [det2]; ring
      rw [hd1] at hd2
      exact hdet_ne ((mul_eq_zero.mp (neg_eq_zero.mp hd2)).resolve_left hδ.ne')
    · by_cases hjk : j = k
      · rw [hjk] at hmem
        rcases hmem with ⟨α, hαI, hα⟩
        dsimp only at hα
        have hd1 : det2 (((P.V k - (s / 2) • u) + δ • ((1 - s) • u - w)) - P.V k) w =
            (δ * (1 - s) - s / 2) * det2 u w := by
          simp [det2]; ring
        have hd2 : det2 (((P.V k - (s / 2) • u) + δ • ((1 - s) • u - w)) - P.V k) w = 0 := by
          rw [← hα]; simp [w, det2]; ring
        rw [hd1] at hd2
        have hcoef : δ * (1 - s) - s / 2 = 0 := (mul_eq_zero.mp hd2).resolve_right hdet_ne
        have hvec : (α + δ) • w = 0 := by
          have hsub : ((P.V k - (s / 2) • u) + δ • ((1 - s) • u - w)) - P.V k =
              (δ * (1 - s) - s / 2) • u - δ • w := by
            ext <;> simp <;> ring
          have hsub' : (P.V k + α • w) - P.V k = α • w := by abel
          have heq' : α • w = -(δ • w) := by
            have := congrArg (fun p ↦ p - P.V k) hα
            rw [hsub, hcoef, zero_smul, zero_sub, hsub'] at this
            exact this
          calc (α + δ) • w = α • w + δ • w := add_smul _ _ _
            _ = -(δ • w) + δ • w := by rw [heq']
            _ = 0 := neg_add_cancel _
        rcases smul_eq_zero.mp hvec with h0 | hw0
        · linarith [hαI.1]
        · exact P.V_edge_ne_zero hk hw0
      · exact htube δ hδ₂' j (Finset.mem_erase.mpr ⟨hjk,
          Finset.mem_erase.mpr ⟨hjp, Finset.mem_range.mpr hjm⟩⟩) s hs hmem
  have hval := hqout_false.symm.trans (hconn.trans (hpar δ hδ hδ₁'))
  rw [hdet_negw] at hval
  cases oddLeft
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hval ⊢
    by_contra hnot
    have hpos : 0 < det2 u w := lt_of_le_of_ne (not_lt.mp hnot) hdet_ne.symm
    have : ¬ (0 < -det2 u w) := by linarith
    simp [this] at hval
  · simp only [↓reduceIte, Bool.not_true] at hval ⊢
    by_contra hnot
    have hneg : det2 u w < 0 := lt_of_le_of_ne (not_lt.mp hnot) hdet_ne
    have : 0 < -det2 u w := by linarith
    simp [this] at hval

/-- If every vertex of `P` lies strictly to the left of edge `k` (`det2 e (V j - V k) > 0` for
`j ∉ {k, (k + 1) % m}`), then `oddLeft = true`. -/
private lemma oddLeft_eq_true_of_all_left {m : ℕ} (P : SimplePoly m) {oddLeft : Bool}
    (hodd : ∀ k < m, ∀ v : Plane, det2 (P.V (k + 1) - P.V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        P.polyParity (P.V k + ((1 : ℝ) / 2) • (P.V (k + 1) - P.V k) + δ • v) =
          if 0 < det2 (P.V (k + 1) - P.V k) v then oddLeft else !oddLeft)
    {k : ℕ} (hk : k < m)
    (hall : ∀ j < m, j ≠ k → j ≠ (k + 1) % m →
      0 < det2 (P.V (k + 1) - P.V k) (P.V j - P.V k)) :
    oddLeft = true := by
  have := P.hm
  let e : Plane := P.V (k + 1) - P.V k
  let v : Plane := (e.2, -e.1)
  have he_dy : e.2 ≠ 0 := sub_ne_zero.mpr (P.V_edge_dy hk).symm
  have hdet_v : det2 e v < 0 := by
    have : det2 e v = -(e.1 ^ 2 + e.2 ^ 2) := by simp [v, det2]; ring
    rw [this]
    have h2 : 0 < e.2 ^ 2 := sq_pos_of_ne_zero he_dy
    nlinarith [sq_nonneg e.1]
  obtain ⟨δ₀, hδ₀, hpar⟩ := hodd k hk v hdet_v.ne
  let q : Plane := P.V k + ((1 : ℝ) / 2) • e + δ₀ • v
  have hq_false : P.polyParity q = false := by
    let ℓ : Plane →ₗ[ℝ] ℝ := -det2Linear e
    apply P.polyParity_eq_false_of_linear_sep ℓ
    intro j hj
    have hdiff : ℓ q - ℓ (P.V j) = -det2 e (q - P.V k) + det2 e (P.V j - P.V k) := by
      simp [ℓ, det2Linear, det2]; ring
    have hq_det : det2 e (q - P.V k) = δ₀ * det2 e v := by
      simp [q, det2]; ring
    have hj_ge : 0 ≤ det2 e (P.V j - P.V k) := by
      by_cases hjk : j = k
      · rw [hjk, sub_self]; simp [det2]
      · by_cases hjk1 : j = (k + 1) % m
        · have hV : P.V j = P.V (k + 1) := by
            rw [hjk1]
            by_cases hlast : k + 1 = m
            · rw [hlast, Nat.mod_self, P.hVm]
            · rw [Nat.mod_eq_of_lt (by omega)]
          have hdet0 : det2 e (P.V (k + 1) - P.V k) = 0 := by simp [e, det2]; ring
          rw [hV, hdet0]
        · exact (hall j hj hjk hjk1).le
    have hneg : δ₀ * det2 e v < 0 := mul_neg_of_pos_of_neg hδ₀ hdet_v
    linarith
  have hval := hq_false.symm.trans (hpar δ₀ hδ₀ le_rfl)
  have hnot : ¬ (0 < det2 (P.V (k + 1) - P.V k) v) := not_lt_of_gt hdet_v
  simp only [hnot, ↓reduceIte] at hval
  cases oddLeft
  · simp at hval
  · rfl

end SimplePoly

lemma fin_val_sub_eq_mod {n : ℕ} [NeZero n] (a b : Fin n) :
    (a - b).val = (a.val + n - b.val) % n := by
  rw [Fin.val_sub]
  congr 1; omega

/-- Build a `SimplePoly n` from a simple general-position walk `(s, π)`. -/
private noncomputable def toSimplePoly {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    SimplePoly n where
  V := fun k ↦ s.waypoint π k
  hm := hn
  hVm := by rw [s.waypoint_self, s.waypoint_zero]
  hdy := fun j k hjk hkn ↦ by
    let fj : Fin n := ⟨j, by omega⟩
    let fk : Fin n := ⟨k, hkn⟩
    have hne : fj ≠ fk := fun h ↦ Nat.ne_of_lt hjk (congrArg Fin.val h)
    exact (waypoint_distinct_xy_of_generalPosition hgp π hne).2
  hcol := fun a b c ha hb hc hab hac hbc ↦ by
    have hres := waypoint_not_collinear_of_generalPosition hgp π
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩)
      (fun h ↦ hab (congrArg Fin.val h))
      (fun h ↦ hac (congrArg Fin.val h))
      (fun h ↦ hbc (congrArg Fin.val h))
    dsimp only at hres
    exact hres
  hinter := fun j k hjk hkn x hxj hxk ↦ by
    have hiff := (s.isSimpleWalk_iff_closedStepSeg_inter hn π).mp hsimp
      ⟨j, by omega⟩ ⟨k, hkn⟩ (Fin.mk_lt_mk.mpr hjk)
    have hmem : x ∈ s.closedStepSeg π ⟨j, by omega⟩ ∩ s.closedStepSeg π ⟨k, hkn⟩ := ⟨hxj, hxk⟩
    rw [hiff] at hmem
    split_ifs at hmem with h1 h2
    · left; exact ⟨h1, Set.mem_singleton_iff.mp hmem⟩
    · right; refine ⟨h2.1, h2.2, ?_⟩
      rw [s.waypoint_zero]; exact Set.mem_singleton_iff.mp hmem
    · exact absurd hmem (Set.notMem_empty _)

/-- Step 1 of `exists_supporting_chord_marked_ends_hull_cw`: clockwise polygon orientation
(`oddLeft = false`) rules out leftward-entering-and-exiting upper-hull vertices (`UpperCase`). -/
private lemma upperCase_of_oddLeft_false {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π)
    (hodd_false : ∀ k < n, ∀ v : Plane,
      det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
        (s.toSimplePoly hn hgp π hsimp).V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (s.toSimplePoly hn hgp π hsimp).polyParity
          ((s.toSimplePoly hn hgp π hsimp).V k +
            ((1 : ℝ) / 2) • ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
              (s.toSimplePoly hn hgp π hsimp).V k) + δ • v) =
          if 0 < det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
            (s.toSimplePoly hn hgp π hsimp).V k) v then false else true) :
    UpperCase d s π := by
  have : NeZero n := ⟨by omega⟩
  let P := s.toSimplePoly hn hgp π hsimp
  have hstep_fwd : ∀ k : Fin n, P.V (k.val + 1) - P.V k.val = s.steps (π k) := fun k ↦ by
    change s.waypoint π (k.val + 1) - s.waypoint π k.val = s.steps (π k)
    rw [s.waypoint_succ π k, add_sub_cancel_left]
  have hstep_prev : ∀ k : Fin n,
      P.V k.val - P.V (if k.val = 0 then n - 1 else k.val - 1) =
        s.steps (π ((finRotate n)⁻¹ k)) := fun k ↦ by
    have hrot_inv : (finRotate n)⁻¹ k = k - ⟨1, by omega⟩ := by
      apply (finRotate n).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega),
        sub_add_cancel]
    have hprev_eq : (if k.val = 0 then n - 1 else k.val - 1) = ((finRotate n)⁻¹ k).val := by
      rw [hrot_inv]
      split_ifs with hk0
      · have hk' : k = 0 := Fin.ext hk0
        rw [hk', zero_sub]
        change n - 1 = (-(⟨1, by omega⟩ : Fin n)).val
        rw [Fin.val_neg]
        simp
      · rw [fin_val_sub_eq_mod]
        have : k.val + n - 1 = (k.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev_eq]
    have hsucc := hstep_fwd ((finRotate n)⁻¹ k)
    have hV : P.V (((finRotate n)⁻¹ k).val + 1) = P.V k.val := by
      rw [← hprev_eq]
      split_ifs with hk0
      · rw [show n - 1 + 1 = n by omega, P.hVm, hk0]
      · congr 1; omega
    rwa [hV] at hsucc
  intro k hk ⟨c, hc⟩
  let ℓ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.2 + c * p.1
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun r a ↦ by simp; ring }
  have hexp : ∀ j < n, j ≠ k.val → ℓ (P.V j) < ℓ (P.V k.val) := fun j hj hjk ↦
    hc ⟨j, hj⟩ (fun h ↦ hjk (congrArg Fin.val h))
  have hturn := P.exposed_turn_of_oddLeft hodd_false k.isLt ℓ hexp
  simp only [Bool.false_eq_true, ↓reduceIte] at hturn
  rw [hstep_prev k, hstep_fwd k] at hturn
  let u := s.steps (π ((finRotate n)⁻¹ k))
  let w := s.steps (π k)
  have hu1 : u.1 < 0 := hdown _ hk.1
  have hw1 : w.1 < 0 := hdown _ hk.2
  have hℓu : 0 < u.2 + c * u.1 := by
    have h1 := hexp (if k.val = 0 then n - 1 else k.val - 1) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    have hsub : ℓ u = ℓ (P.V k.val) - ℓ (P.V (if k.val = 0 then n - 1 else k.val - 1)) := by
      dsimp only [u]; rw [← hstep_prev k, map_sub]
    dsimp [ℓ] at h1 hsub
    linarith
  have hℓw : w.2 + c * w.1 < 0 := by
    have h1 : ℓ (P.V (k.val + 1)) < ℓ (P.V k.val) := by
      by_cases hlast : k.val + 1 = n
      · rw [hlast, P.hVm]; exact hexp 0 (by omega) (by omega)
      · exact hexp (k.val + 1) (by omega) (by omega)
    have hsub : ℓ w = ℓ (P.V (k.val + 1)) - ℓ (P.V k.val) := by
      dsimp only [w]; rw [← hstep_fwd k, map_sub]
    dsimp [ℓ] at h1 hsub
    linarith
  have hdet_pos : 0 < det2 u w := by
    have hid : det2 u w = u.1 * (w.2 + c * w.1) - w.1 * (u.2 + c * u.1) := by
      simp [det2]; ring
    rw [hid]
    nlinarith
  linarith

/-- Step 3 of `exists_supporting_chord_marked_ends_hull_cw`: for a clockwise simple polygon
(`oddLeft = false`) and an upper-hull chord `(p, q)` (`det2 (V q - V p) (V j - V p) < 0` for all
`j ∉ {p, q}`), no strictly exposed vertex `x` lies strictly inside the forward arc `p → q`. -/
private lemma not_exposed_interior_of_upperHull_edge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π)
    (hodd_false : ∀ k < n, ∀ v : Plane,
      det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
        (s.toSimplePoly hn hgp π hsimp).V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (s.toSimplePoly hn hgp π hsimp).polyParity
          ((s.toSimplePoly hn hgp π hsimp).V k +
            ((1 : ℝ) / 2) • ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
              (s.toSimplePoly hn hgp π hsimp).V k) + δ • v) =
          if 0 < det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
            (s.toSimplePoly hn hgp π hsimp).V k) v then false else true)
    {p q : Fin n}
    (hsupp : ∀ j : Fin n, j ≠ p → j ≠ q →
      det2 (s.waypoint π q.val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val) < 0)
    (x : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hℓx : ∀ j : Fin n, j ≠ x → ℓ (s.waypoint π j.val) < ℓ (s.waypoint π x.val)) :
    (x - p).val = 0 ∨ (q - p).val ≤ (x - p).val := by
  let P := s.toSimplePoly hn hgp π hsimp
  let k_arc : Fin n := q - p
  have hstep_fwd : ∀ k : Fin n, P.V (k.val + 1) - P.V k.val = s.steps (π k) := fun k ↦ by
    change s.waypoint π (k.val + 1) - s.waypoint π k.val = s.steps (π k)
    rw [s.waypoint_succ π k, add_sub_cancel_left]
  have hstep_prev : ∀ k : Fin n,
      P.V k.val - P.V (if k.val = 0 then n - 1 else k.val - 1) =
        s.steps (π ((finRotate n)⁻¹ k)) := fun k ↦ by
    have hrot_inv : (finRotate n)⁻¹ k = k - ⟨1, by omega⟩ := by
      apply (finRotate n).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega),
        sub_add_cancel]
    have hprev_eq : (if k.val = 0 then n - 1 else k.val - 1) = ((finRotate n)⁻¹ k).val := by
      rw [hrot_inv]
      split_ifs with hk0
      · have hk' : k = 0 := Fin.ext hk0
        rw [hk', zero_sub]
        change n - 1 = (-(⟨1, by omega⟩ : Fin n)).val
        rw [Fin.val_neg]; simp
      · rw [fin_val_sub_eq_mod]
        have : k.val + n - 1 = (k.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev_eq]
    have hsucc := hstep_fwd ((finRotate n)⁻¹ k)
    have hV : P.V (((finRotate n)⁻¹ k).val + 1) = P.V k.val := by
      rw [← hprev_eq]
      split_ifs with hk0
      · rw [show n - 1 + 1 = n by omega, P.hVm, hk0]
      · congr 1; omega
    rwa [hV] at hsucc
  by_contra hnot
  push Not at hnot
  obtain ⟨hx_pos_ne, hx_lt⟩ := hnot
  have hx_pos : 0 < (x - p).val := Nat.pos_of_ne_zero hx_pos_ne
  have hk_ge2 : 2 ≤ k_arc.val := by omega
  let π' : Equiv.Perm (Fin n) := π * Equiv.addRight p
  have hsimp' : s.IsSimpleWalk π' := (isSimpleWalk_comp_addRight s π p).mpr hsimp
  have hwp' : ∀ t : Fin n, s.waypoint π' t.val = s.waypoint π (p + t).val - s.waypoint π p.val :=
    fun t ↦ (waypoint_shift_sub (by omega) s π p t.val t.isLt).symm
  have hpk : p + k_arc = q := add_sub_cancel p q
  have hsupp' : ∀ t : ℕ, 0 < t → t < k_arc.val →
      det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
        (s.waypoint π' t - s.waypoint π' 0) < 0 := fun t ht0 htk ↦ by
    have ht_lt : t < n := by omega
    let ft : Fin n := ⟨t, ht_lt⟩
    have h1 : s.waypoint π' k_arc.val = s.waypoint π q.val - s.waypoint π p.val := by
      have := hwp' k_arc; rwa [hpk] at this
    have h2 : s.waypoint π' t = s.waypoint π (p + ft).val - s.waypoint π p.val := hwp' ft
    rw [s.waypoint_zero, sub_zero, sub_zero, h1, h2]
    have hne1 : p + ft ≠ p := fun h ↦ by
      have : ft = 0 := add_left_cancel (h.trans (add_zero p).symm)
      have := congrArg Fin.val this; simp [ft] at this; omega
    have hne2 : p + ft ≠ q := fun h ↦ by
      have : ft = k_arc := add_left_cancel (h.trans hpk.symm)
      have := congrArg Fin.val this; dsimp [ft] at this; omega
    exact hsupp (p + ft) hne1 hne2
  -- Build the closed sub-polygon `W` of length `m' = k_arc.val + 1 ≥ 3`.
  let m' : ℕ := k_arc.val + 1
  have hm'_le : m' ≤ n := by omega
  let W : SimplePoly m' :=
    { V := fun t ↦ if t ≤ k_arc.val then s.waypoint π' t else s.waypoint π' 0
      hm := by omega
      hVm := by simp [m']
      hdy := fun a b hab hbm ↦ by
        have ha : a ≤ k_arc.val := by omega
        have hb : b ≤ k_arc.val := by omega
        have ha_lt : a < n := by omega
        have hb_lt : b < n := by omega
        simp only [ha, hb, ↓reduceIte]
        have hres := waypoint_distinct_xy_of_generalPosition hgp π'
          (j := ⟨a, ha_lt⟩) (k := ⟨b, hb_lt⟩) (fun h ↦ Nat.ne_of_lt hab (congrArg Fin.val h))
        exact hres.2
      hcol := fun a b c ha hb hc hab hac hbc ↦ by
        have ha' : a ≤ k_arc.val := by omega
        have hb' : b ≤ k_arc.val := by omega
        have hc' : c ≤ k_arc.val := by omega
        simp only [ha', hb', hc', ↓reduceIte]
        have hres := waypoint_not_collinear_of_generalPosition hgp π'
          (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩) (c := ⟨c, by omega⟩)
          (fun h ↦ hab (congrArg Fin.val h))
          (fun h ↦ hac (congrArg Fin.val h))
          (fun h ↦ hbc (congrArg Fin.val h))
        dsimp only at hres
        exact hres
      hinter := fun a b hab hbm z hza hzb ↦ by
        by_cases hbk : b < k_arc.val
        · have ha1 : a ≤ k_arc.val := by omega
          have ha2 : a + 1 ≤ k_arc.val := by omega
          have hb1 : b ≤ k_arc.val := by omega
          have hb2 : b + 1 ≤ k_arc.val := by omega
          simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at hza hzb
          have hiff := (s.isSimpleWalk_iff_closedStepSeg_inter hn π').mp hsimp'
            ⟨a, by omega⟩ ⟨b, by omega⟩ (Fin.mk_lt_mk.mpr hab)
          have hmem : z ∈ s.closedStepSeg π' ⟨a, by omega⟩ ∩ s.closedStepSeg π' ⟨b, by omega⟩ :=
            ⟨hza, hzb⟩
          rw [hiff] at hmem
          split_ifs at hmem with h1 h2
          · left; refine ⟨h1, ?_⟩
            simp only [hb1, ↓reduceIte]
            exact Set.mem_singleton_iff.mp hmem
          · dsimp only at h2; omega
          · exact absurd hmem (Set.notMem_empty _)
        · have hbeq : b = k_arc.val := by omega
          subst hbeq
          have ha1 : a ≤ k_arc.val := by omega
          have ha2 : a + 1 ≤ k_arc.val := by omega
          have hb1 : k_arc.val ≤ k_arc.val := le_rfl
          have hb2 : ¬ (k_arc.val + 1 ≤ k_arc.val) := by omega
          simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at hza hzb
          rcases hza with ⟨ta, hta, hza_eq⟩
          rcases hzb with ⟨tb, htb, hzb_eq⟩
          dsimp only at hza_eq hzb_eq
          have hdet_z : det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
              (z - s.waypoint π' 0) = 0 := by
            rw [← hzb_eq]
            simp [det2]; ring
          have hdet_lin : det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
              (z - s.waypoint π' 0) =
              (1 - ta) * det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
                (s.waypoint π' a - s.waypoint π' 0) +
              ta * det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
                (s.waypoint π' (a + 1) - s.waypoint π' 0) := by
            rw [← hza_eq]; simp [det2]; ring
          rw [hdet_z] at hdet_lin
          by_cases ha0 : a = 0
          · subst ha0
            have hlt1 := hsupp' 1 (by omega) (by omega)
            have h0 : det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
                (s.waypoint π' 0 - s.waypoint π' 0) = 0 := by simp [det2]
            rw [h0, mul_zero, zero_add] at hdet_lin
            have hta0 : ta = 0 := by nlinarith [hta.1]
            right; refine ⟨rfl, rfl, ?_⟩
            simp only [Nat.zero_le, ↓reduceIte]
            rw [← hza_eq, hta0, zero_smul, add_zero]
          · by_cases ha1k : a + 1 = k_arc.val
            · have hlt0 := hsupp' a (by omega) (by omega)
              have h1 : det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
                  (s.waypoint π' (a + 1) - s.waypoint π' 0) = 0 := by
                rw [ha1k]; simp [det2]; ring
              rw [h1, mul_zero, add_zero] at hdet_lin
              have hta1 : ta = 1 := by nlinarith [hta.2]
              left; refine ⟨ha1k.symm, ?_⟩
              simp only [le_rfl, ↓reduceIte]
              rw [← hza_eq, hta1, one_smul, ← ha1k]; abel
            · have hlt0 := hsupp' a (by omega) (by omega)
              have hlt1 := hsupp' (a + 1) (by omega) (by omega)
              rcases eq_or_lt_of_le hta.1 with rfl | hta0
              · linarith
              · nlinarith [hta.2] }
  obtain ⟨oddW, hoddW⟩ := W.exists_oddLeft
  have hoddW_true : oddW = true := by
    apply W.oddLeft_eq_true_of_all_left hoddW (k := k_arc.val) (by omega)
    intro j hj hjk hjk1
    have hj0 : 0 < j := by
      have hmod : (k_arc.val + 1) % m' = 0 := Nat.mod_self m'
      rw [hmod] at hjk1; omega
    have hjk' : j < k_arc.val := by omega
    have hV_k : W.V k_arc.val = s.waypoint π' k_arc.val := by simp [W]
    have hV_k1 : W.V (k_arc.val + 1) = s.waypoint π' 0 := by simp [W]
    have hV_j : W.V j = s.waypoint π' j := by simp [W, hjk'.le]
    rw [hV_k, hV_k1, hV_j]
    have hflip : det2 (s.waypoint π' 0 - s.waypoint π' k_arc.val)
        (s.waypoint π' j - s.waypoint π' k_arc.val) =
        -det2 (s.waypoint π' k_arc.val - s.waypoint π' 0)
          (s.waypoint π' j - s.waypoint π' 0) := by
      simp [det2]; ring
    rw [hflip]
    linarith [hsupp' j hj0 hjk']
  let jx : ℕ := (x - p).val
  have hjx_lt : jx < m' := by omega
  have hturnW := W.exposed_turn_of_oddLeft hoddW hjx_lt ℓ fun j hj hjjx ↦ by
    have hjle : j ≤ k_arc.val := by omega
    have hV_j : W.V j = s.waypoint π (p + ⟨j, by omega⟩).val - s.waypoint π p.val := by
      simp only [W, hjle, ↓reduceIte]; exact hwp' ⟨j, by omega⟩
    have hV_x : W.V jx = s.waypoint π x.val - s.waypoint π p.val := by
      have h1 : jx ≤ k_arc.val := by omega
      simp only [W, h1, ↓reduceIte]
      have h2 := hwp' (x - p)
      rwa [add_sub_cancel] at h2
    rw [hV_j, hV_x, map_sub, map_sub]
    have hne : p + ⟨j, by omega⟩ ≠ x := by
      intro h
      have hsub : (⟨j, by omega⟩ : Fin n) = x - p := eq_sub_of_add_eq' h
      exact hjjx (congrArg Fin.val hsub)
    linarith [hℓx (p + ⟨j, by omega⟩) hne]
  rw [hoddW_true] at hturnW
  simp only [↓reduceIte] at hturnW
  have hturnP := P.exposed_turn_of_oddLeft hodd_false x.isLt ℓ fun j hj hjx' ↦
    hℓx ⟨j, hj⟩ (fun h ↦ hjx' (congrArg Fin.val h))
  simp only [Bool.false_eq_true, ↓reduceIte] at hturnP
  have hu_W : W.V jx - W.V (if jx = 0 then m' - 1 else jx - 1) =
      s.steps (π ((finRotate n)⁻¹ x)) := by
    have hjx_ne : jx ≠ 0 := by omega
    simp only [hjx_ne, ↓reduceIte]
    have h1 : jx ≤ k_arc.val := by omega
    have h2 : jx - 1 ≤ k_arc.val := by omega
    simp only [W, h1, h2, ↓reduceIte]
    have hsucc := s.waypoint_succ π' ⟨jx - 1, by omega⟩
    have hadd : jx - 1 + 1 = jx := by omega
    rw [hadd] at hsucc
    rw [hsucc, add_sub_cancel_left]
    change s.steps (π (⟨jx - 1, by omega⟩ + p)) = s.steps (π ((finRotate n)⁻¹ x))
    congr 2
    have hrot_inv : (finRotate n)⁻¹ x = x - ⟨1, by omega⟩ := by
      apply (finRotate n).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_eq_add_one (by omega),
        sub_add_cancel]
    rw [hrot_inv]
    have hfin : (⟨jx - 1, by omega⟩ : Fin n) = (x - p) - ⟨1, by omega⟩ := by
      apply Fin.ext
      rw [fin_val_sub_eq_mod]
      have : jx + n - 1 = (jx - 1) + n := by omega
      change jx - 1 = (jx + n - 1) % n
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hfin]; abel
  have hw_W : W.V (jx + 1) - W.V jx = s.steps (π x) := by
    have h1 : jx ≤ k_arc.val := by omega
    have h2 : jx + 1 ≤ k_arc.val := by omega
    simp only [W, h1, h2, ↓reduceIte]
    rw [s.waypoint_succ π' ⟨jx, by omega⟩, add_sub_cancel_left]
    change s.steps (π ((x - p) + p)) = s.steps (π x)
    rw [sub_add_cancel]
  rw [hu_W, hw_W] at hturnW
  rw [hstep_prev x, hstep_fwd x] at hturnP
  linarith

/-- Clockwise (`oddLeft = false`) case of `exists_supporting_chord_marked_ends_hull`: produces an
upper-hull supporting chord `(p, q)` with marked forward-arc ends whose complementary arc carries
both the `x`-minimum and `x`-maximum vertices, giving `∑_{i < d} x_i ≤ d ∑_{comp} |x_i|`. -/
private lemma exists_supporting_chord_marked_ends_hull_cw {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π)
    (hodd_false : ∀ k < n, ∀ v : Plane,
      det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
        (s.toSimplePoly hn hgp π hsimp).V k) v ≠ 0 →
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (s.toSimplePoly hn hgp π hsimp).polyParity
          ((s.toSimplePoly hn hgp π hsimp).V k +
            ((1 : ℝ) / 2) • ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
              (s.toSimplePoly hn hgp π hsimp).V k) + δ • v) =
          if 0 < det2 ((s.toSimplePoly hn hgp π hsimp).V (k + 1) -
            (s.toSimplePoly hn hgp π hsimp).V k) v then false else true) :
    ∃ p q kL kR : Fin n, p ≠ q ∧ (π p).val < d ∧ (π ((finRotate n)⁻¹ q)).val < d ∧
      (s.waypoint π p.val).1 < (s.waypoint π q.val).1 ∧
      (∀ j : Fin n, j ≠ p → j ≠ q →
        det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val) < 0) ∧
      (∀ j : Fin n, (s.waypoint π kL.val).1 ≤ (s.waypoint π j.val).1) ∧
      (∀ j : Fin n, (s.waypoint π j.val).1 ≤ (s.waypoint π kR.val).1) ∧
      ((kL - p).val = 0 ∨ (q - p).val ≤ (kL - p).val) ∧
      ((kR - p).val = 0 ∨ (q - p).val ≤ (kR - p).val) ∧
      (∑ i : Fin n with i.val < d, (s.steps i).1) ≤
        (d : ℝ) * ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
          |(s.steps (π i)).1| := by
  classical
  have : NeZero n := ⟨by omega⟩
  let P := s.toSimplePoly hn hgp π hsimp
  have hstep_fwd : ∀ k : Fin n, P.V (k.val + 1) - P.V k.val = s.steps (π k) := fun k ↦ by
    change s.waypoint π (k.val + 1) - s.waypoint π k.val = s.steps (π k)
    rw [s.waypoint_succ π k, add_sub_cancel_left]
  have huc : UpperCase d s π := upperCase_of_oddLeft_false hn s hgp hdown π hsimp hodd_false
  obtain ⟨p, q, hp, hqA, hlt_pq, hsupp⟩ := exists_upperHull_edge_up_A hn s hgp hup hdown π huc
  have hpq : p ≠ q := fun h ↦ by rw [h] at hlt_pq; exact lt_irrefl _ hlt_pq
  let k_arc : Fin n := q - p
  have hk_val : k_arc.val = (q.val + n - p.val) % n := fin_val_sub_eq_mod q p
  -- Both `kL` (x-min) and `kR` (x-max) lie on the complementary arc.
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨kL, -, hkL_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin n ↦ (P.V j.val).1)
    hne_univ
  obtain ⟨kR, -, hkR_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ (P.V j.val).1)
    hne_univ
  have hkL_comp : (kL - p).val = 0 ∨ k_arc.val ≤ (kL - p).val := by
    refine not_exposed_interior_of_upperHull_edge hn s hgp π hsimp hodd_false hsupp kL
      { toFun := fun v ↦ -v.1
        map_add' := fun a b ↦ by simp; ring
        map_smul' := fun r a ↦ by simp } fun j hjkL ↦ ?_
    have hne := (waypoint_distinct_xy_of_generalPosition hgp π hjkL).1
    have hle := hkL_min j (Finset.mem_univ j)
    have : (P.V kL.val).1 < (P.V j.val).1 := lt_of_le_of_ne hle (Ne.symm hne)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    change -(s.waypoint π j.val).1 < -(s.waypoint π kL.val).1
    exact neg_lt_neg this
  have hkR_comp : (kR - p).val = 0 ∨ k_arc.val ≤ (kR - p).val := by
    refine not_exposed_interior_of_upperHull_edge hn s hgp π hsimp hodd_false hsupp kR
      { toFun := fun v ↦ v.1
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by simp } fun j hjkR ↦ ?_
    have hne := (waypoint_distinct_xy_of_generalPosition hgp π hjkR).1
    have hle := hkR_max j (Finset.mem_univ j)
    exact lt_of_le_of_ne hle hne
  let π' : Equiv.Perm (Fin n) := π * Equiv.addRight p
  let a : ℕ := if (kL - p).val = 0 then n else (kL - p).val
  let b : ℕ := if (kR - p).val = 0 then n else (kR - p).val
  have ha_ge : k_arc.val ≤ a := by
    dsimp [a]; split_ifs with h0
    · omega
    · exact hkL_comp.resolve_left h0
  have ha_le : a ≤ n := by dsimp [a]; split_ifs <;> omega
  have hb_ge : k_arc.val ≤ b := by
    dsimp [b]; split_ifs with h0
    · omega
    · exact hkR_comp.resolve_left h0
  have hb_le : b ≤ n := by dsimp [b]; split_ifs <;> omega
  have hwp_a : s.waypoint π' a = P.V kL.val - P.V p.val := by
    dsimp [a]; split_ifs with h0
    · rw [s.waypoint_self, ← s.waypoint_zero (π := π')]
      have h1 : kL = p := sub_eq_zero.mp (Fin.ext h0)
      rw [h1, sub_self, s.waypoint_zero]
    · have := (waypoint_shift_sub (by omega) s π p (kL - p).val (kL - p).isLt).symm
      rwa [add_sub_cancel] at this
  have hwp_b : s.waypoint π' b = P.V kR.val - P.V p.val := by
    dsimp [b]; split_ifs with h0
    · rw [s.waypoint_self, ← s.waypoint_zero (π := π')]
      have h1 : kR = p := sub_eq_zero.mp (Fin.ext h0)
      rw [h1, sub_self, s.waypoint_zero]
    · have := (waypoint_shift_sub (by omega) s π p (kR - p).val (kR - p).isLt).symm
      rwa [add_sub_cancel] at this
  have hspan_le : (P.V kR.val).1 - (P.V kL.val).1 ≤
      ∑ j : Fin n with k_arc.val ≤ j.val, |(s.steps (π' j)).1| := by
    have hdiff : (P.V kR.val).1 - (P.V kL.val).1 = (s.waypoint π' b).1 - (s.waypoint π' a).1 := by
      rw [hwp_a, hwp_b]; simp
    have hwp_x : ∀ t : ℕ, (s.waypoint π' t).1 = ∑ j : Fin n with j.val < t, (s.steps (π' j)).1 :=
      fun t ↦ by unfold waypoint; rw [Prod.fst_sum]
    rw [hdiff, hwp_x b, hwp_x a]
    rcases le_total a b with hab | hba
    · have hsub : (∑ j : Fin n with j.val < b, (s.steps (π' j)).1) -
          (∑ j : Fin n with j.val < a, (s.steps (π' j)).1) =
          ∑ j : Fin n with a ≤ j.val ∧ j.val < b, (s.steps (π' j)).1 := by
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < a)
            (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hunion : (Finset.univ.filter fun j : Fin n ↦ j.val < b) =
            (Finset.univ.filter fun j : Fin n ↦ j.val < a) ∪
            (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsub]
      calc ∑ j : Fin n with a ≤ j.val ∧ j.val < b, (s.steps (π' j)).1
          ≤ ∑ j : Fin n with a ≤ j.val ∧ j.val < b, |(s.steps (π' j)).1| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ j : Fin n with k_arc.val ≤ j.val, |(s.steps (π' j)).1| :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
              fun _ _ _ ↦ abs_nonneg _
    · have hsub : (∑ j : Fin n with j.val < b, (s.steps (π' j)).1) -
          (∑ j : Fin n with j.val < a, (s.steps (π' j)).1) =
          -(∑ j : Fin n with b ≤ j.val ∧ j.val < a, (s.steps (π' j)).1) := by
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < b)
            (Finset.univ.filter fun j : Fin n ↦ b ≤ j.val ∧ j.val < a) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hunion : (Finset.univ.filter fun j : Fin n ↦ j.val < a) =
            (Finset.univ.filter fun j : Fin n ↦ j.val < b) ∪
            (Finset.univ.filter fun j : Fin n ↦ b ≤ j.val ∧ j.val < a) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hsub, ← Finset.sum_neg_distrib]
      calc ∑ j : Fin n with b ≤ j.val ∧ j.val < a, -(s.steps (π' j)).1
          ≤ ∑ j : Fin n with b ≤ j.val ∧ j.val < a, |(s.steps (π' j)).1| :=
            Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
        _ ≤ ∑ j : Fin n with k_arc.val ≤ j.val, |(s.steps (π' j)).1| :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
              fun _ _ _ ↦ abs_nonneg _
  have hsum_step : ∑ i : Fin n with i.val < d, (s.steps i).1 ≤
      (d : ℝ) * ((P.V kR.val).1 - (P.V kL.val).1) := by
    have hstep_le : ∀ i : Fin n, (s.steps i).1 ≤ (P.V kR.val).1 - (P.V kL.val).1 := fun i ↦ by
      let idx : Fin n := π⁻¹ i
      have hst : s.steps i = P.V (idx.val + 1) - P.V idx.val := by
        rw [hstep_fwd idx]; simp [idx]
      have hV1 : P.V (idx.val + 1) = P.V (finRotate n idx).val := by
        rw [finRotate_eq_add_one (by omega)]
        by_cases hlast : idx.val + 1 = n
        · have h0 : (idx + ⟨1, by omega⟩).val = 0 := by
            rw [Fin.val_add]; simp [hlast]
          rw [h0, hlast, P.hVm]
        · have h1 : (idx + ⟨1, by omega⟩).val = idx.val + 1 := by
            rw [Fin.val_add]
            exact Nat.mod_eq_of_lt (by dsimp; omega)
          rw [h1]
      have hx_eq : (s.steps i).1 = (P.V (finRotate n idx).val).1 - (P.V idx.val).1 := by
        rw [hst, hV1]; simp
      rw [hx_eq]
      linarith [hkR_max (finRotate n idx) (Finset.mem_univ _), hkL_min idx (Finset.mem_univ _)]
    have hcard_le : (Finset.univ.filter fun i : Fin n ↦ i.val < d).card ≤ d := by
      calc (Finset.univ.filter fun i : Fin n ↦ i.val < d).card
          ≤ (Finset.range d).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val) ?_ ?_
            · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_range.mpr
                (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)
            · intro _ _ _ _ h; exact Fin.ext h
        _ = d := Finset.card_range d
    have hspan_nonneg : 0 ≤ (P.V kR.val).1 - (P.V kL.val).1 := by
      linarith [hkR_max kL (Finset.mem_univ kL)]
    calc ∑ i : Fin n with i.val < d, (s.steps i).1
        ≤ ∑ _i : Fin n with _i.val < d, ((P.V kR.val).1 - (P.V kL.val).1) :=
          Finset.sum_le_sum fun i _ ↦ hstep_le i
      _ = ((Finset.univ.filter fun i : Fin n ↦ i.val < d).card : ℝ) *
            ((P.V kR.val).1 - (P.V kL.val).1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((P.V kR.val).1 - (P.V kL.val).1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hspan_nonneg
  have hreindex : ∑ j : Fin n with k_arc.val ≤ j.val, |(s.steps (π' j)).1| =
      ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
        |(s.steps (π i)).1| := by
    refine Finset.sum_bij (fun j _ ↦ j + p) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hsub : ((j + p).val + n - p.val) % n = j.val := by
        rw [← fin_val_sub_eq_mod (j + p) p, add_sub_cancel_right]
      rw [hsub, ← hk_val]; exact hj
    · intro j₁ _ j₂ _ h; exact add_right_cancel h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i - p, ?_, sub_add_cancel i p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [fin_val_sub_eq_mod i p, hk_val]; exact hi
    · intro j _; rfl
  refine ⟨p, q, kL, kR, hpq, hp, hqA.1, hlt_pq, hsupp,
    fun j ↦ hkL_min j (Finset.mem_univ j), fun j ↦ hkR_max j (Finset.mem_univ j),
    hkL_comp, hkR_comp, ?_⟩
  rw [← hreindex]
  exact le_trans hsum_step (mul_le_mul_of_nonneg_left hspan_le (Nat.cast_nonneg d))

/-- **Hull-Carrying Supporting Chord with Marked Ends**: every simple general-position walk with
`x > 0` on `i < d` and `x < 0` on `d ≤ i` has a strictly supporting chord `(p, q)` with marked
forward-arc ends whose complementary arc carries both `x`-extrema, yielding
`∑_{i < d} x_i ≤ d * ∑_{comp} |x_i|`. -/
theorem exists_supporting_chord_marked_ends_extrema {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    ∃ p q kL kR : Fin n, p ≠ q ∧ (π p).val < d ∧ (π ((finRotate n)⁻¹ q)).val < d ∧
      (s.waypoint π p.val).1 < (s.waypoint π q.val).1 ∧
      ((∀ j : Fin n, j ≠ p → j ≠ q →
        det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val) < 0) ∨
       (∀ j : Fin n, j ≠ p → j ≠ q →
        0 < det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val))) ∧
      (∀ j : Fin n, (s.waypoint π kL.val).1 ≤ (s.waypoint π j.val).1) ∧
      (∀ j : Fin n, (s.waypoint π j.val).1 ≤ (s.waypoint π kR.val).1) ∧
      ((kL - p).val = 0 ∨ (q - p).val ≤ (kL - p).val) ∧
      ((kR - p).val = 0 ∨ (q - p).val ≤ (kR - p).val) ∧
      (∑ i : Fin n with i.val < d, (s.steps i).1) ≤
        (d : ℝ) * ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
          |(s.steps (π i)).1| := by
  let P := s.toSimplePoly hn hgp π hsimp
  obtain ⟨oddLeft, hodd⟩ := P.exists_oddLeft
  cases oddLeft
  · obtain ⟨p, q, kL, kR, hpq, hp, hq, hlt, hsupp, hkL_min, hkR_max, hkL_c, hkR_c, hcomp⟩ :=
      exists_supporting_chord_marked_ends_hull_cw hn s hgp hup hdown π hsimp hodd
    exact ⟨p, q, kL, kR, hpq, hp, hq, hlt, Or.inl hsupp, hkL_min, hkR_max, hkL_c, hkR_c, hcomp⟩
  · -- Counter-clockwise (`oddLeft = true`): reflect vertically so the image polygon is clockwise.
    let s' : StepList n := s.mapLinear reflectY
    have hgp' : s'.IsGeneralPosition := isGeneralPosition_reflectY hgp
    have hsimp' : s'.IsSimpleWalk π := (s.isSimpleWalk_mapLinear reflectY π).mpr hsimp
    have hwp : ∀ j : ℕ, s'.waypoint π j = reflectY (s.waypoint π j) := fun j ↦ by
      unfold waypoint
      change ∑ i ∈ _, reflectY (s.steps (π i)) = reflectY (∑ i ∈ _, s.steps (π i))
      rw [map_sum]
    let P' := s'.toSimplePoly hn hgp' π hsimp'
    obtain ⟨odd', hodd'⟩ := P'.exists_oddLeft
    have hodd'_false : odd' = false := by
      cases odd'
      · rfl
      · -- Contradiction at the unique `x`-minimum vertex `kL`, which has opposite turn signs.
        exfalso
        have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        obtain ⟨kL, -, hkL_min⟩ := Finset.exists_min_image Finset.univ
          (fun j : Fin n ↦ (P.V j.val).1) hne_univ
        let ℓ : Plane →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ -v.1
            map_add' := fun a b ↦ by simp; ring
            map_smul' := fun r a ↦ by simp }
        have hexp : ∀ j < n, j ≠ kL.val → ℓ (P.V j) < ℓ (P.V kL.val) := fun j hj hjk ↦ by
          have hne := (waypoint_distinct_xy_of_generalPosition hgp π
            (show (⟨j, hj⟩ : Fin n) ≠ kL by intro h; exact hjk (congrArg Fin.val h))).1
          have hle := hkL_min ⟨j, hj⟩ (Finset.mem_univ _)
          have : (P.V kL.val).1 < (P.V j).1 := lt_of_le_of_ne hle (Ne.symm hne)
          simp [ℓ]; linarith
        have hexp' : ∀ j < n, j ≠ kL.val → ℓ (P'.V j) < ℓ (P'.V kL.val) := fun j hj hjk ↦ by
          have h1 : (P'.V j).1 = (P.V j).1 := by
            change (s'.waypoint π j).1 = (s.waypoint π j).1; rw [hwp]; rfl
          have h2 : (P'.V kL.val).1 = (P.V kL.val).1 := by
            change (s'.waypoint π kL.val).1 = (s.waypoint π kL.val).1; rw [hwp]; rfl
          have h3 := hexp j hj hjk
          simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk] at h3 ⊢
          linarith
        have hturn1 := P.exposed_turn_of_oddLeft hodd kL.isLt ℓ hexp
        have hturn2 := P'.exposed_turn_of_oddLeft hodd' kL.isLt ℓ hexp'
        simp only [↓reduceIte] at hturn1 hturn2
        have hflip : det2 (P'.V kL.val - P'.V (if kL.val = 0 then n - 1 else kL.val - 1))
            (P'.V (kL.val + 1) - P'.V kL.val) =
            -det2 (P.V kL.val - P.V (if kL.val = 0 then n - 1 else kL.val - 1))
              (P.V (kL.val + 1) - P.V kL.val) := by
          change det2 (s'.waypoint π kL.val - s'.waypoint π _)
              (s'.waypoint π (kL.val + 1) - s'.waypoint π kL.val) =
            -det2 (s.waypoint π kL.val - s.waypoint π _)
              (s.waypoint π (kL.val + 1) - s.waypoint π kL.val)
          rw [hwp, hwp, hwp]
          simp only [det2, reflectY_apply, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    rw [hodd'_false] at hodd'
    have hup' : ∀ i : Fin n, i.val < d → 0 < (s'.steps i).1 := hup
    have hdown' : ∀ i : Fin n, d ≤ i.val → (s'.steps i).1 < 0 := hdown
    obtain ⟨p, q, kL, kR, hpq, hp, hq, hlt, hsupp, hkL_min, hkR_max, hkL_c, hkR_c, hcomp⟩ :=
      exists_supporting_chord_marked_ends_hull_cw hn s' hgp' hup' hdown' π hsimp' hodd'
    refine ⟨p, q, kL, kR, hpq, hp, hq, ?_, Or.inr ?_, ?_, ?_, hkL_c, hkR_c, hcomp⟩
    · simpa [hwp, reflectY_apply] using hlt
    · intro j hjp hjq
      have h := hsupp j hjp hjq
      have heq : det2 (s'.waypoint π q.val - s'.waypoint π p.val)
          (s'.waypoint π j.val - s'.waypoint π p.val) =
          -det2 (s.waypoint π q.val - s.waypoint π p.val)
            (s.waypoint π j.val - s.waypoint π p.val) := by
        rw [hwp, hwp, hwp]; simp [det2, reflectY_apply]; ring
      rw [heq] at h; linarith
    · intro j; simpa [hwp, reflectY_apply] using hkL_min j
    · intro j; simpa [hwp, reflectY_apply] using hkR_max j

theorem exists_supporting_chord_marked_ends_hull {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    ∃ p q : Fin n, p ≠ q ∧ (π p).val < d ∧ (π ((finRotate n)⁻¹ q)).val < d ∧
      (s.waypoint π p.val).1 < (s.waypoint π q.val).1 ∧
      ((∀ j : Fin n, j ≠ p → j ≠ q →
        det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val) < 0) ∨
       (∀ j : Fin n, j ≠ p → j ≠ q →
        0 < det2 (s.waypoint π q.val - s.waypoint π p.val)
          (s.waypoint π j.val - s.waypoint π p.val))) ∧
      (∑ i : Fin n with i.val < d, (s.steps i).1) ≤
        (d : ℝ) * ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
          |(s.steps (π i)).1| := by
  obtain ⟨p, q, _, _, hpq, hp, hq, hlt, hsupp, _, _, _, _, hcomp⟩ :=
    exists_supporting_chord_marked_ends_extrema hn s hgp hup hdown π hsimp
  exact ⟨p, q, hpq, hp, hq, hlt, hsupp, hcomp⟩

/-! ### Fixed-Depth `O_d(1 / n)` Upper Bound -/

/-- Elementary truncated-harmonic bound: for `1 ≤ m` and `1 ≤ c`,
`∑_{i=1}^{m-1} min (1 / i, c / m) ≤ 1 + log c`. -/
lemma sum_Ico_min_inv_le {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 ≤ c) :
    ∑ i ∈ Finset.Ico 1 m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) ≤ 1 + Real.log c := by
  have hc_pos : 0 < c := by linarith
  have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg hc
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  by_cases hm1 : m = 1
  · subst hm1; simp; linarith
  have hm2 : 2 ≤ m := by omega
  let L : ℕ := Nat.floor ((m : ℝ) / c)
  by_cases hL0 : L = 0
  · have hmc_lt1 : (m : ℝ) / c < 1 := by
      have h := Nat.lt_floor_add_one ((m : ℝ) / c)
      dsimp [L] at hL0
      rw [hL0] at h
      simpa using h
    have hm_lt_c : (m : ℝ) < c := (div_lt_one hc_pos).mp hmc_lt1
    have hsum_eq : ∑ i ∈ Finset.Ico 1 m, (1 : ℝ) / (i : ℝ) = harmonicSum (m - 1) := by
      unfold harmonicSum
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_Ico.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_Ico.mp hi₁).1
        have h2 := (Finset.mem_Ico.mp hi₂).1
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have h1 := (Finset.mem_Ico.mp hi).1
        have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
          have : i - 1 + 1 = i := by omega
          exact_mod_cast this
        rw [hcast]
    calc ∑ i ∈ Finset.Ico 1 m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))
        ≤ ∑ i ∈ Finset.Ico 1 m, (1 : ℝ) / (i : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = harmonicSum (m - 1) := hsum_eq
      _ ≤ 1 + Real.log ((m - 1 : ℕ) : ℝ) := harmonicSum_le_one_add_log (by omega)
      _ ≤ 1 + Real.log c := by
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          linarith [Real.log_le_log hm1_pos (show ((m - 1 : ℕ) : ℝ) ≤ c by linarith)]
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hL_le_mc : (L : ℝ) ≤ (m : ℝ) / c := Nat.floor_le (by positivity)
    have hmc_lt_L1 : (m : ℝ) / c < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmc_le_m : (m : ℝ) / c ≤ (m : ℝ) := div_le_self hm_pos.le hc
    have hL_le_m : L ≤ m := by
      have : (L : ℝ) ≤ (m : ℝ) := le_trans hL_le_mc hmc_le_m
      exact_mod_cast this
    by_cases hLm : L = m
    · calc ∑ i ∈ Finset.Ico 1 m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))
          ≤ ∑ _i ∈ Finset.Ico 1 m, c / (m : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = ((m - 1 : ℕ) : ℝ) * (c / (m : ℝ)) := by simp
        _ ≤ (m : ℝ) * (c / (m : ℝ)) := by
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c := mul_div_cancel₀ c hm_pos.ne'
        _ ≤ 1 + Real.log c := by
            have hc1 : c ≤ 1 := by
              have h1 : (m : ℝ) ≤ (m : ℝ) / c := by simpa [hLm] using hL_le_mc
              have h2 : (m : ℝ) * c ≤ (m : ℝ) := (le_div_iff₀ hc_pos).mp h1
              nlinarith
            have hceq : c = 1 := le_antisymm hc1 hc
            rw [hceq, Real.log_one]; linarith
    · have hL_lt_m : L < m := lt_of_le_of_ne hL_le_m hLm
      let α : ℝ := (m : ℝ) / c - (L : ℝ)
      have hα0 : 0 ≤ α := sub_nonneg.mpr hL_le_mc
      have hα1 : α < 1 := by dsimp [α]; linarith
      have hLα : (L : ℝ) + α = (m : ℝ) / c := by dsimp [α]; ring
      have hLα_pos : 0 < (L : ℝ) + α := by rw [hLα]; positivity
      have hcm_eq : c / (m : ℝ) = 1 / ((L : ℝ) + α) := by
        rw [hLα, one_div_div]
      -- Split `Ico 1 m = Ico 1 (L + 1) ∪ Ico (L + 1) m`.
      have hsplit1 : ∑ i ∈ Finset.Ico 1 m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) =
          (∑ i ∈ Finset.Ico 1 (L + 1), min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))) +
          (∑ i ∈ Finset.Ico (L + 1) m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))) := by
        rw [Finset.sum_Ico_consecutive _ (by omega : 1 ≤ L + 1) (by omega : L + 1 ≤ m)]
      have hpart1 : ∑ i ∈ Finset.Ico 1 (L + 1), min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) ≤
          1 - α / ((L : ℝ) + α) := by
        calc ∑ i ∈ Finset.Ico 1 (L + 1), min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))
            ≤ ∑ _i ∈ Finset.Ico 1 (L + 1), c / (m : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = (L : ℝ) * (c / (m : ℝ)) := by simp
          _ = (L : ℝ) / ((L : ℝ) + α) := by rw [hcm_eq]; ring
          _ = 1 - α / ((L : ℝ) + α) := by field_simp [hLα_pos.ne']; ring
      rw [hsplit1]
      by_cases hL1m : L + 1 = m
      · have hempty : Finset.Ico (L + 1) m = ∅ := by rw [hL1m, Finset.Ico_self]
        rw [hempty, Finset.sum_empty, add_zero]
        have : 0 ≤ α / ((L : ℝ) + α) := div_nonneg hα0 hLα_pos.le
        linarith
      · have hL1_lt_m : L + 1 < m := by omega
        have hsplit2 : ∑ i ∈ Finset.Ico (L + 1) m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) =
            min ((1 : ℝ) / ((L + 1 : ℕ) : ℝ)) (c / (m : ℝ)) +
            ∑ i ∈ Finset.Ico (L + 2) m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot hL1_lt_m]
        have hstep_mid : (1 - α / ((L : ℝ) + α)) + (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
            1 + Real.log (((L : ℝ) + 1) / ((L : ℝ) + α)) := by
          have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
          have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hα_cmp : α / ((L : ℝ) + 1) ≤ α / ((L : ℝ) + α) :=
            div_le_div_of_nonneg_left hα0 hLα_pos (by linarith)
          have hlog : Real.log (((L : ℝ) + α) / ((L : ℝ) + 1)) ≤
              ((L : ℝ) + α) / ((L : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hLα_pos hL1_pos)
          have hlog_inv : Real.log (((L : ℝ) + 1) / ((L : ℝ) + α)) =
              -Real.log (((L : ℝ) + α) / ((L : ℝ) + 1)) := by
            rw [Real.log_div hL1_pos.ne' hLα_pos.ne', Real.log_div hLα_pos.ne' hL1_pos.ne']; ring
          have halg : 1 - ((L : ℝ) + α) / ((L : ℝ) + 1) = (1 - α) / ((L : ℝ) + 1) := by
            field_simp [hL1_pos.ne']; ring
          have halg2 : (1 : ℝ) / ((L : ℝ) + 1) - α / ((L : ℝ) + 1) = (1 - α) / ((L : ℝ) + 1) := by
            ring
          linarith
        -- Telescoping bound on `Ico (L + 2) m`.
        have htele : ∀ t : ℕ, L + 2 ≤ t →
            ∑ i ∈ Finset.Ico (L + 2) t, (1 : ℝ) / (i : ℝ) ≤
              Real.log ((t - 1 : ℕ) : ℝ) - Real.log ((L : ℝ) + 1) := by
          intro t
          induction t with
          | zero => omega
          | succ t ih =>
            intro ht
            by_cases hteq : t = L + 1
            · subst hteq
              have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
              simp [hcast]
            · have ht2 : L + 2 ≤ t := by omega
              rw [Finset.sum_Ico_succ_top (by omega : L + 2 ≤ t)]
              have hih := ih ht2
              have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
              have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < t - 1)
              have hcast_t : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
                have : t - 1 + 1 = t := by omega
                exact_mod_cast this
              have hlog1 : Real.log (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ≤
                  ((t - 1 : ℕ) : ℝ) / (t : ℝ) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos ht1_pos ht_pos)
              rw [Real.log_div ht1_pos.ne' ht_pos.ne'] at hlog1
              have hstep : (1 : ℝ) / (t : ℝ) = 1 - ((t - 1 : ℕ) : ℝ) / (t : ℝ) := by
                field_simp [ht_pos.ne']; linarith
              have hsub : t + 1 - 1 = t := by omega
              rw [hsub]
              linarith
        have hpart2 : ∑ i ∈ Finset.Ico (L + 2) m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ)) ≤
            Real.log ((m - 1 : ℕ) : ℝ) - Real.log ((L : ℝ) + 1) := by
          calc ∑ i ∈ Finset.Ico (L + 2) m, min ((1 : ℝ) / (i : ℝ)) (c / (m : ℝ))
              ≤ ∑ i ∈ Finset.Ico (L + 2) m, (1 : ℝ) / (i : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
            _ ≤ Real.log ((m - 1 : ℕ) : ℝ) - Real.log ((L : ℝ) + 1) := htele m (by omega)
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hfinal : 1 + Real.log (((L : ℝ) + 1) / ((L : ℝ) + α)) +
            (Real.log ((m - 1 : ℕ) : ℝ) - Real.log ((L : ℝ) + 1)) ≤ 1 + Real.log c := by
          rw [Real.log_div (by positivity) hLα_pos.ne', hLα, Real.log_div hm_pos.ne' hc_pos.ne']
          have hlog_le : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
            Real.log_le_log hm1_pos (by exact_mod_cast Nat.sub_le m 1)
          linarith
        rw [hsplit2]
        have hmid_min : min ((1 : ℝ) / ((L + 1 : ℕ) : ℝ)) (c / (m : ℝ)) ≤
            (1 : ℝ) / ((L + 1 : ℕ) : ℝ) := min_le_left _ _
        linarith

/-- Four-case mediant inequality: for positive reals `r, j, c₁, c₂`,
`min (1/r + 1/j, c₁/j, c₂/r) ≤ min (1/r, c₁/(r+j)) + min (1/j, c₂/(r+j))`. -/
lemma min_three_le_add_min {r j c₁ c₂ : ℝ}
    (hr : 0 < r) (hj : 0 < j) :
    min (1 / r + 1 / j) (min (c₁ / j) (c₂ / r)) ≤
      min (1 / r) (c₁ / (r + j)) + min (1 / j) (c₂ / (r + j)) := by
  have hm : 0 < r + j := add_pos hr hj
  by_cases h1 : 1 / r ≤ c₁ / (r + j)
  · by_cases h2 : 1 / j ≤ c₂ / (r + j)
    · rw [min_eq_left h1, min_eq_left h2]
      exact min_le_left _ _
    · have h2' : c₂ / (r + j) ≤ 1 / j := le_of_not_ge h2
      rw [min_eq_left h1, min_eq_right h2']
      have hc₂j : c₂ * j ≤ r + j := by
        have := (div_le_div_iff₀ hm hj).mp h2'
        linarith
      have hle : c₂ / r ≤ 1 / r + c₂ / (r + j) := by
        rw [div_add_div _ _ hr.ne' hm.ne', div_le_div_iff₀ hr (mul_pos hr hm)]
        nlinarith
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hle
  · have h1' : c₁ / (r + j) ≤ 1 / r := le_of_not_ge h1
    by_cases h2 : 1 / j ≤ c₂ / (r + j)
    · rw [min_eq_right h1', min_eq_left h2]
      have hc₁r : c₁ * r ≤ r + j := by
        have := (div_le_div_iff₀ hm hr).mp h1'
        linarith
      have hle : c₁ / j ≤ c₁ / (r + j) + 1 / j := by
        rw [div_add_div _ _ hm.ne' hj.ne', div_le_div_iff₀ hj (mul_pos hm hj)]
        nlinarith
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hle
    · have h2' : c₂ / (r + j) ≤ 1 / j := le_of_not_ge h2
      rw [min_eq_right h1', min_eq_right h2']
      have hmed : c₁ / j ≤ (c₁ + c₂) / (r + j) ∨ c₂ / r ≤ (c₁ + c₂) / (r + j) := by
        by_contra hnot
        push Not at hnot
        have ha : (c₁ + c₂) * j < c₁ * (r + j) := (div_lt_div_iff₀ hm hj).mp hnot.1
        have hb : (c₁ + c₂) * r < c₂ * (r + j) := (div_lt_div_iff₀ hm hr).mp hnot.2
        linarith
      have hadd : c₁ / (r + j) + c₂ / (r + j) = (c₁ + c₂) / (r + j) := by ring
      rw [hadd]
      rcases hmed with ha | hb
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ha
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hb

/-- Number of `k`-element subsets of `Fin n` containing `a` and omitting `b` (`a ≠ b`). -/
lemma card_powersetCard_mem_notMem {n k : ℕ} (hk1 : 1 ≤ k) {a b : Fin n} (hab : a ≠ b) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun S ↦ a ∈ S ∧ b ∉ S).card = (n - 2).choose (k - 1) := by
  classical
  let U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hU_card : U.card = n - 2 := by
    have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hU_card, ← Finset.card_powersetCard (k - 1) U]
  refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, haS, hbS⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSp).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxb ↦ hbS (hxb ▸ hxS),
        Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
    · rw [Finset.card_erase_of_mem haS, hScard]
  · intro S₁ hS₁ S₂ hS₂ heq
    have ha₁ := (Finset.mem_filter.mp hS₁).2.1
    have ha₂ := (Finset.mem_filter.mp hS₂).2.1
    rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
  · intro T hT
    obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have haT : a ∉ T := fun ha ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU ha)).2).1 rfl
    have hbT : b ∉ T := fun hb ↦
      (Finset.mem_erase.mp (hTU hb)).1 rfl
    refine ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro x _; exact Finset.mem_univ x
    · rw [Finset.card_insert_of_notMem haT, hTcard]; omega
    · exact Finset.mem_insert_self a T
    · intro hb
      rcases Finset.mem_insert.mp hb with hba | hb'
      · exact hab hba.symm
      · exact hbT hb'
    · exact Finset.erase_insert haT

/-- **Fixed-Depth `O_d(1 / n)` Upper Bound**: for all `n ≥ 3`, `d ≥ 3`, and every admissible list
`s : StepList n` with `s.HasClosedDepth d`,
`s.treatProb ≤ 2 d (3 + log (d (d - 1))) / (n - 1)`. -/
theorem treatProb_le_fixedDepth {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤ 2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / ((n : ℝ) - 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d', s', hd'1, hd'_le, _, hprob, hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn s hdepth
  -- If `d' ≤ 2`, apply the exact depth-2 bound `2 / (n - 1)`.
  by_cases hd'2 : d' ≤ 2
  · have hdepth2 : s'.HasClosedDepthTwo := by
      refine ⟨⟨0, by omega⟩, ⟨d' - 1, by omega⟩, LinearMap.fst ℝ ℝ ℝ,
        hup ⟨0, by omega⟩ (by dsimp; omega), fun j hj0 hj1 ↦ ?_⟩
      have hge : d' ≤ j.val := by
        have h0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have h1 : j.val ≠ d' - 1 := fun h ↦ hj1 (Fin.ext h)
        omega
      exact (hdown j hge).le
    have h2 := s'.treatProb_le_of_closedDepthTwo hn hdepth2
    have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := by
      apply Real.log_nonneg
      have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc s.treatProb ≤ s'.treatProb := hprob
      _ ≤ 2 / ((n : ℝ) - 1) := h2
      _ ≤ 2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / ((n : ℝ) - 1) := by
          apply div_le_div_of_nonneg_right _ hnm1_pos.le
          nlinarith
  -- Otherwise `3 ≤ d' ≤ d` and `d' < n`.
  have hd'3 : 3 ≤ d' := by omega
  have hd'_lt_n : d' < n := by
    by_contra hge
    have hpos : ∀ i : Fin n, 0 < (s'.steps i).1 := fun i ↦ hup i (by omega)
    have hsum_pos : 0 < ∑ i : Fin n, (s'.steps i).1 :=
      Finset.sum_pos (fun i _ ↦ hpos i) ⟨0, Finset.mem_univ _⟩
    have hsum0 : ∑ i : Fin n, (s'.steps i).1 = 0 := by
      rw [← Prod.fst_sum, s'.sum_eq_zero]; rfl
    linarith
  have hn4 : 4 ≤ n := by omega
  let M₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hM₀_card : M₀.card = d' := by
    rw [← Finset.card_range d']
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  let T : ℝ := ∑ i ∈ M₀, (s'.steps i).1
  have hT_pos : 0 < T := Finset.sum_pos (fun i hi ↦ hup i (Finset.mem_filter.mp hi).2)
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hsum_abs : ∑ i : Fin n, |(s'.steps i).1| = 2 * T := by
    have hsplit : ∑ i : Fin n, |(s'.steps i).1| =
        (∑ i ∈ M₀, |(s'.steps i).1|) + (∑ i ∈ M₀ᶜ, |(s'.steps i).1|) := by
      rw [Finset.sum_add_sum_compl]
    have h1 : ∑ i ∈ M₀, |(s'.steps i).1| = T := by
      refine Finset.sum_congr rfl fun i hi ↦ abs_of_pos (hup i (Finset.mem_filter.mp hi).2)
    have h2 : ∑ i ∈ M₀ᶜ, |(s'.steps i).1| = T := by
      have hneg : ∑ i ∈ M₀ᶜ, |(s'.steps i).1| = -(∑ i ∈ M₀ᶜ, (s'.steps i).1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge : d' ≤ i.val := not_lt.mp (fun h ↦ (Finset.mem_compl.mp hi)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        exact abs_of_neg (hdown i hge)
      have htot : (∑ i ∈ M₀, (s'.steps i).1) + (∑ i ∈ M₀ᶜ, (s'.steps i).1) = 0 := by
        rw [Finset.sum_add_sum_compl, ← Prod.fst_sum, s'.sum_eq_zero]; rfl
      linarith
    rw [hsplit, h1, h2]; ring
  let E : Finset (Fin n) → Prop := fun S ↦ T ≤ (d' : ℝ) * ∑ i ∈ Sᶜ, |(s'.steps i).1|
  -- Cover every simple permutation of `s'` by `(side, p, k)` with `HasSupportingChordAt` and `E`.
  let Cover : Bool → Fin n → Fin n → Finset (Equiv.Perm (Fin n)) := fun side p k ↦
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      HasSupportingChordAt s' d' side p k π ∧
      E ((Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image (π * Equiv.addRight p))
  let NonZero : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val
  have hsub_cover : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π) ⊆
      ({false, true} : Finset Bool).biUnion fun side ↦
        Finset.univ.biUnion fun p : Fin n ↦
          NonZero.biUnion fun k : Fin n ↦ Cover side p k := by
    intro π hπ
    have hsimp : s'.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
    obtain ⟨p, q, hpq, hp, hq, _, hsupp, hcomp⟩ :=
      s'.exists_supporting_chord_marked_ends_hull hn hgp hup hdown π hsimp
    let k : Fin n := q - p
    have hk_ne0 : k ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h ↦ hk_ne0 (Fin.ext h))
    have hpk : p + k = q := add_sub_cancel p q
    have hk_val : k.val = (q.val + n - p.val) % n := fin_val_sub_eq_mod q p
    have hE : E ((Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image
        (π * Equiv.addRight p)) := by
      dsimp only [E, T, M₀]
      have hsum_eq :
          ∑ i ∈ ((Finset.univ.filter fun j : Fin n ↦ j.val < k.val).image
              (π * Equiv.addRight p))ᶜ, |(s'.steps i).1| =
          ∑ i : Fin n with (q.val + n - p.val) % n ≤ (i.val + n - p.val) % n,
            |(s'.steps (π i)).1| := by
        refine Finset.sum_bij (fun e _ ↦ π⁻¹ e) ?_ ?_ ?_ ?_
        · intro e he
          have he' := Finset.mem_compl.mp he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt
          push Not at hlt
          apply he'
          refine Finset.mem_image.mpr ⟨π⁻¹ e - p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [fin_val_sub_eq_mod, hk_val]; exact hlt
          · change π ((π⁻¹ e - p) + p) = e
            rw [sub_add_cancel]; exact π.apply_symm_apply e
        · intro e₁ _ e₂ _ h; exact π⁻¹.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨π i, Finset.mem_compl.mpr ?_, Equiv.symm_apply_apply π i⟩
          intro hmem
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
          have hji : j + p = i := π.injective hjeq
          have hj_eq : j = i - p := eq_sub_of_add_eq hji
          rw [hj_eq, fin_val_sub_eq_mod, hk_val] at hjk
          omega
        · intro e _; simp
      rw [hsum_eq]; exact hcomp
    rcases hsupp with hsuppL | hsuppR
    · refine Finset.mem_biUnion.mpr ⟨false, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp, by rwa [hpk], fun j hjp hjpk ↦ by
            rw [hpk] at hjpk ⊢; simpa using hsuppL j hjp hjpk⟩, hE⟩⟩⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨true, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp, by rwa [hpk], fun j hjp hjpk ↦ by
            rw [hpk] at hjpk ⊢; simpa using hsuppR j hjp hjpk⟩, hE⟩⟩⟩⟩
  -- Shift invariance: `(Cover side p k).card = (Cover side 0 k).card`.
  have hshift_card : ∀ (side : Bool) (p k : Fin n), (Cover side p k).card = (Cover side 0 k).card :=
    fun side p k ↦ by
      refine Finset.card_bij (fun π _ ↦ π * Equiv.addRight p) ?_ ?_ ?_
      · intro π hπ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hasSupportingChordAt_iff_shift (by omega) s' d' side p k π).mp hsc, ?_⟩
        have hadd0 : (π * Equiv.addRight p) * Equiv.addRight (0 : Fin n) =
            π * Equiv.addRight p := by
          ext x; simp
        rwa [hadd0]
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro σ hσ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hσ).2
        refine ⟨σ * (Equiv.addRight p)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          inv_mul_cancel_right σ _⟩
        · rw [hasSupportingChordAt_iff_shift (by omega) s' d' side p k, inv_mul_cancel_right]
          exact hsc
        · rw [inv_mul_cancel_right]
          have hadd0 : σ * Equiv.addRight (0 : Fin n) = σ := by ext x; simp
          rwa [← hadd0]
  -- Union bound over `side`, `p`, `k`.
  let kOne : Fin n := ⟨1, by omega⟩
  let GeTwo : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val
  have hsplit_k : NonZero = insert kOne GeTwo := by
    ext k; simp only [NonZero, GeTwo, kOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]; omega
  have hkOne_not : kOne ∉ GeTwo := by simp [GeTwo, kOne]
  have hcover_le : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card ≤
      2 * n * d' * (n - 2).factorial +
      n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
    have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card ≤
        ∑ side ∈ ({false, true} : Finset Bool),
          n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
      calc _ ≤ (({false, true} : Finset Bool).biUnion fun side ↦
              Finset.univ.biUnion fun p : Fin n ↦
                NonZero.biUnion fun k : Fin n ↦ Cover side p k).card :=
            Finset.card_le_card hsub_cover
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              (Finset.univ.biUnion fun p : Fin n ↦
                NonZero.biUnion fun k : Fin n ↦ Cover side p k).card := Finset.card_biUnion_le
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              ∑ p : Fin n, (NonZero.biUnion fun k : Fin n ↦ Cover side p k).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ side ∈ ({false, true} : Finset Bool),
              ∑ p : Fin n, ∑ k ∈ NonZero, (Cover side p k).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
        _ = ∑ side ∈ ({false, true} : Finset Bool),
              n * ∑ k ∈ NonZero, (Cover side 0 k).card := by
            refine Finset.sum_congr rfl fun side _ ↦ ?_
            simp [hshift_card side]
    have h1_le : ∀ side : Bool, (Cover side 0 kOne).card ≤ d' * (n - 2).factorial := fun side ↦ by
      refine le_trans (Finset.card_le_card fun π hπ ↦ ?_) (card_supportingChord_one_le hn s' side)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.1⟩
    calc _ ≤ ∑ side ∈ ({false, true} : Finset Bool), n * ∑ k ∈ NonZero, (Cover side 0 k).card := h1
      _ = (∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card) +
            n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun side _ ↦ ?_
          rw [hsplit_k, Finset.sum_insert hkOne_not, mul_add]
      _ ≤ 2 * n * d' * (n - 2).factorial +
            n * ∑ side ∈ ({false, true} : Finset Bool), ∑ k ∈ GeTwo, (Cover side 0 k).card := by
          refine add_le_add ?_ le_rfl
          calc ∑ side ∈ ({false, true} : Finset Bool), n * (Cover side 0 kOne).card
              ≤ ∑ _side ∈ ({false, true} : Finset Bool), n * (d' * (n - 2).factorial) :=
                Finset.sum_le_sum fun side _ ↦ Nat.mul_le_mul_left n (h1_le side)
            _ = 2 * n * d' * (n - 2).factorial := by simp [mul_assoc]
  -- Bound `(Cover side 0 k).card` for each `k ∈ GeTwo` using all three subset bounds.
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let c₁ : ℝ := ((d' : ℝ) - 1) / 2
  let c₂ : ℝ := 2 * (d' : ℝ)
  have hc₁_ge1 : 1 ≤ c₁ := by
    have : (3 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'3
    dsimp [c₁]; linarith
  have hc₂_ge1 : 1 ≤ c₂ := by
    have : (3 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'3
    dsimp [c₂]; linarith
  have hcover_k_le : ∀ (side : Bool) (k : Fin n), 2 ≤ k.val →
      ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
          (min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ)) +
           min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ))) := by
    intro side k hk2
    have hkn : k.val < n := k.isLt
    let P_E : Finset (Finset (Fin n)) :=
      (Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter E
    -- Partition `Cover side 0 k` by first-arc step set `S ∈ P_E`.
    have hpart_k : (Cover side 0 k).card ≤
        ∑ S ∈ P_E, ((S ∩ M₀).card - 1) * ((k.val - 2).factorial * (n - k.val - 1).factorial) := by
      have hsub_u : Cover side 0 k ⊆ P_E.biUnion fun S ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s' d' side 0 k π := by
        intro π hπ
        obtain ⟨hsc, hE⟩ := (Finset.mem_filter.mp hπ).2
        have hadd0 : π * Equiv.addRight (0 : Fin n) = π := by ext x; simp
        rw [hadd0] at hE
        let S := (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π
        have hScard : S.card = k.val := by
          calc S.card
              = (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).card :=
                Finset.card_image_of_injective _ π.injective
            _ = (Finset.range k.val).card := by
                refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro _ _ _ _ h; exact Fin.ext h
                · intro j hj
                  have hj' := Finset.mem_range.mp hj
                  exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
            _ = k.val := Finset.card_range k.val
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hE⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsc⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hScard : S.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have h1 := card_supportingChord_subset_le d' hn k hk2 s' side S hScard
      dsimp only at h1
      let e₁ : Fin k.val ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let w : Plane := ∑ i ∈ S, s'.steps i
      let z : Fin k.val → ℝ :=
        fun j ↦ (if side then (-1 : ℝ) else 1) * det2 w (s'.steps (e₁ j).val)
      let M : Finset (Fin k.val) := Finset.univ.filter fun j : Fin k.val ↦ (e₁ j).val.val < d'
      have hz_sum : ∑ j : Fin k.val, z j = 0 := by
        have hsum1 : ∑ j : Fin k.val, z j =
            (if side then (-1 : ℝ) else 1) * det2 w (∑ j : Fin k.val, s'.steps (e₁ j).val) := by
          simp only [z, ← Finset.mul_sum]; congr 1
          change ∑ j : Fin k.val, det2Linear w (s'.steps (e₁ j).val) =
            det2Linear w (∑ j : Fin k.val, s'.steps (e₁ j).val)
          rw [map_sum]
        have hsum2 : ∑ j : Fin k.val, s'.steps (e₁ j).val = w := by
          dsimp only [w]
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv e₁ (fun j ↦ s'.steps (e₁ j).val)
            (fun i : S ↦ s'.steps i.val) (fun _ ↦ rfl)
        have hdet0 : det2 w w = 0 := by simp [det2]; ring
        rw [hsum1, hsum2, hdet0, mul_zero]
      have hM_card : M.card = (S ∩ M₀).card := by
        refine Finset.card_bij (fun j _ ↦ (e₁ j).val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_inter.mpr ⟨(e₁ j).property,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
        · intro _ _ _ _ h; exact e₁.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiM⟩ := Finset.mem_inter.mp hi
          refine ⟨e₁.symm ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [(Finset.mem_filter.mp hiM).2]
          · simp
      have hgap := card_markedEnds_negRoot_le hk2 M z hz_sum
      rw [hM_card] at hgap
      calc _ ≤ ((S ∩ M₀).card - 1) * (k.val - 2).factorial * (n - k.val - 1).factorial :=
            le_trans h1 (Nat.mul_le_mul_right _ hgap)
        _ = ((S ∩ M₀).card - 1) * ((k.val - 2).factorial * (n - k.val - 1).factorial) := by ring
    let A : ℝ := ∑ S ∈ P_E, (((S ∩ M₀).card - 1 : ℕ) : ℝ)
    let r : ℝ := ((k.val - 1 : ℕ) : ℝ)
    let j : ℝ := ((n - k.val : ℕ) : ℝ)
    have hr_pos : 0 < r := by dsimp [r]; exact_mod_cast (by omega : 0 < k.val - 1)
    have hj_pos : 0 < j := by dsimp [j]; exact_mod_cast (by omega : 0 < n - k.val)
    have hrj_eq : r + j = (m : ℝ) := by
      have : (k.val - 1) + (n - k.val) = m := by omega
      dsimp [r, j]; exact_mod_cast this
    -- Three upper bounds on `A`:
    -- (1) Linear bound: `A ≤ d' * C(n - 1, k - 1)`.
    have hA1 : A ≤ (d' : ℝ) * ((n - 1).choose (k.val - 1) : ℝ) := by
      have hnat : ∑ S ∈ P_E, ((S ∩ M₀).card - 1) ≤ d' * (n - 1).choose (k.val - 1) := by
        calc ∑ S ∈ P_E, ((S ∩ M₀).card - 1)
            ≤ ∑ S ∈ P_E, (S ∩ M₀).card := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ 1
          _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), (S ∩ M₀).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = M₀.card * (n - 1).choose (k.val - 1) := sum_powersetCard_inter_card (by omega) M₀
          _ = d' * (n - 1).choose (k.val - 1) := by rw [hM₀_card]
      dsimp [A]; exact_mod_cast hnat
    -- (2) Quadratic bound: `A ≤ (d' (d' - 1) / 2) * C(n - 2, k - 2)`.
    have hA2 : A ≤ ((d' : ℝ) * ((d' : ℝ) - 1) / 2) * ((n - 2).choose (k.val - 2) : ℝ) := by
      have h2nat : 2 * ∑ S ∈ P_E, ((S ∩ M₀).card - 1) ≤
          d' * (d' - 1) * (n - 2).choose (k.val - 2) := by
        calc 2 * ∑ S ∈ P_E, ((S ∩ M₀).card - 1)
            = ∑ S ∈ P_E, 2 * ((S ∩ M₀).card - 1) := by rw [Finset.mul_sum]
          _ ≤ ∑ S ∈ P_E, (S ∩ M₀).card * ((S ∩ M₀).card - 1) := by
              refine Finset.sum_le_sum fun S _ ↦ ?_
              rcases Nat.lt_or_ge (S ∩ M₀).card 2 with hlt | hge
              · have : (S ∩ M₀).card - 1 = 0 := by omega
                simp [this]
              · exact Nat.mul_le_mul_right _ hge
          _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                (S ∩ M₀).card * ((S ∩ M₀).card - 1) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = M₀.card * (M₀.card - 1) * (n - 2).choose (k.val - 2) :=
              sum_powersetCard_inter_card_falling2 hk2 M₀
          _ = d' * (d' - 1) * (n - 2).choose (k.val - 2) := by rw [hM₀_card]
      have h2R : 2 * A ≤ (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).choose (k.val - 2) : ℝ) := by
        have hcast : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d'), Nat.cast_one]
        have := (show (2 * ∑ S ∈ P_E, ((S ∩ M₀).card - 1) : ℝ) ≤
          (d' * (d' - 1) * (n - 2).choose (k.val - 2) : ℝ) by exact_mod_cast h2nat)
        simpa [A, hcast, mul_assoc] using this
      linarith
    -- (3) Markov bound on `E`: `A ≤ 2 * d'^2 * C(n - 2, k - 1)`.
    have hA3 : A ≤ 2 * (d' : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ) := by
      have hstep1 : T * A ≤ (d' : ℝ) *
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
            ((S ∩ M₀).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
        calc T * A = ∑ S ∈ P_E, T * (((S ∩ M₀).card - 1 : ℕ) : ℝ) := by rw [Finset.mul_sum]
          _ ≤ ∑ S ∈ P_E, ((d' : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1|) * ((S ∩ M₀).card : ℝ) := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hES : T ≤ (d' : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := (Finset.mem_filter.mp hS).2
              have hsub : (((S ∩ M₀).card - 1 : ℕ) : ℝ) ≤ ((S ∩ M₀).card : ℝ) := by
                exact_mod_cast Nat.sub_le _ 1
              exact mul_le_mul hES hsub (Nat.cast_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          _ = (d' : ℝ) * ∑ S ∈ P_E, ((S ∩ M₀).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (d' : ℝ) * ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                ((S ∩ M₀).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                (Nat.cast_nonneg _)
      have hdouble :
          ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
            ((S ∩ M₀).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| =
          ∑ a ∈ M₀, ∑ b ∈ Finset.univ.erase a,
            |(s'.steps b).1| * (((Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter
              fun S ↦ a ∈ S ∧ b ∉ S).card : ℝ) := by
        have hrew : ∀ S : Finset (Fin n),
            ((S ∩ M₀).card : ℝ) * ∑ b ∈ Sᶜ, |(s'.steps b).1| =
            ∑ a ∈ M₀, ∑ b ∈ Finset.univ.erase a,
              if a ∈ S ∧ b ∉ S then |(s'.steps b).1| else 0 := fun S ↦ by
          have hcard_eq : ((S ∩ M₀).card : ℝ) = ∑ a ∈ M₀, if a ∈ S then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole, Finset.inter_comm, Finset.filter_mem_eq_inter]
          rw [hcard_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases haS : a ∈ S
          · simp only [haS, ↓reduceIte, one_mul, true_and]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext b
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              and_true]
            exact ⟨fun hb ↦ ⟨fun hba ↦ hb (hba ▸ haS), hb⟩, fun h ↦ h.2⟩
          · simp [haS]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      have hdouble_le :
          ∑ a ∈ M₀, ∑ b ∈ Finset.univ.erase a,
            |(s'.steps b).1| * (((Finset.powersetCard k.val (Finset.univ : Finset (Fin n))).filter
              fun S ↦ a ∈ S ∧ b ∉ S).card : ℝ) ≤
          (d' : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
        calc _ = ∑ a ∈ M₀, ∑ b ∈ Finset.univ.erase a,
              |(s'.steps b).1| * ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
              have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
              rw [card_powersetCard_mem_notMem (by omega) hab]
          _ = ∑ a ∈ M₀, (∑ b ∈ Finset.univ.erase a, |(s'.steps b).1|) *
                ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ _a ∈ M₀, (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              rw [← hsum_abs]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a Finset.univ)
                fun _ _ _ ↦ abs_nonneg _
          _ = (d' : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ) := by
              simp [hM₀_card, mul_assoc]
      have hTA : T * A ≤ T * (2 * (d' : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ)) := by
        calc T * A ≤ (d' : ℝ) * ((d' : ℝ) * (2 * T) * ((n - 2).choose (k.val - 1) : ℝ)) :=
              le_trans hstep1 (mul_le_mul_of_nonneg_left (hdouble ▸ hdouble_le) (Nat.cast_nonneg _))
          _ = T * (2 * (d' : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ)) := by ring
      exact le_of_mul_le_mul_left hTA hT_pos
    -- Convert binomial × factorial ratios into `m! / (r * j)`, `m! / (m * j)`, `m! / (m * r)`.
    let W : ℝ := ((k.val - 2).factorial : ℝ) * ((n - k.val - 1).factorial : ℝ)
    have hW_nonneg : 0 ≤ W := by positivity
    have hfac_m : m.factorial = m * (n - 2).factorial := by
      have h1 : m = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_r : (k.val - 1).factorial = (k.val - 1) * (k.val - 2).factorial := by
      have h1 : k.val - 1 = (k.val - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_j : (n - k.val).factorial = (n - k.val) * (n - k.val - 1).factorial := by
      have h1 : n - k.val = (n - k.val - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hB1 : ((n - 1).choose (k.val - 1) : ℝ) * W = (m.factorial : ℝ) / (r * j) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ n - 1 by omega)
      have hsub : n - 1 - (k.val - 1) = n - k.val := by omega
      rw [hsub, hfac_r, hfac_j] at hch
      rw [eq_div_iff (mul_pos hr_pos hj_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) hch
      push_cast at hcast
      dsimp [W, r, j, m] at hcast ⊢; linarith
    have hB2 : ((n - 2).choose (k.val - 2) : ℝ) * W = (m.factorial : ℝ) / ((m : ℝ) * j) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 2 ≤ n - 2 by omega)
      have hsub : n - 2 - (k.val - 2) = n - k.val := by omega
      rw [hsub, hfac_j] at hch
      rw [eq_div_iff (mul_pos hm_pos hj_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) (congrArg (m * ·) hch)
      rw [← hfac_m] at hcast
      push_cast at hcast
      dsimp [W, j, m] at hcast ⊢; linarith
    have hB3 : ((n - 2).choose (k.val - 1) : ℝ) * W = (m.factorial : ℝ) / ((m : ℝ) * r) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ n - 2 by omega)
      have hsub : n - 2 - (k.val - 1) = n - k.val - 1 := by omega
      rw [hsub, hfac_r] at hch
      rw [eq_div_iff (mul_pos hm_pos hr_pos).ne']
      have hcast := congrArg (fun t : ℕ ↦ (t : ℝ)) (congrArg (m * ·) hch)
      rw [← hfac_m] at hcast
      push_cast at hcast
      dsimp [W, r, m] at hcast ⊢; linarith
    have hpart_R : ((Cover side 0 k).card : ℝ) ≤ A * W := by
      have hcast : ((Cover side 0 k).card : ℝ) ≤
          ∑ S ∈ P_E, (((S ∩ M₀).card - 1 : ℕ) : ℝ) * W := by
        simpa [W] using (show ((Cover side 0 k).card : ℝ) ≤ _ by exact_mod_cast hpart_k)
      rwa [← Finset.sum_mul] at hcast
    have hAW1 : A * W ≤ ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (1 / r + 1 / j) := by
      calc A * W ≤ (d' : ℝ) * ((n - 1).choose (k.val - 1) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA1 hW_nonneg
        _ = (d' : ℝ) * (((n - 1).choose (k.val - 1) : ℝ) * W) := by ring
        _ = (d' : ℝ) * ((m.factorial : ℝ) / (r * j)) := by rw [hB1]
        _ = ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (1 / r + 1 / j) := by
            field_simp [hm_pos.ne', hr_pos.ne', hj_pos.ne']; rw [← hrj_eq]; ring
    have hAW2 : A * W ≤ ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (c₁ / j) := by
      calc A * W ≤ ((d' : ℝ) * ((d' : ℝ) - 1) / 2) * ((n - 2).choose (k.val - 2) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA2 hW_nonneg
        _ = ((d' : ℝ) * ((d' : ℝ) - 1) / 2) * (((n - 2).choose (k.val - 2) : ℝ) * W) := by ring
        _ = ((d' : ℝ) * ((d' : ℝ) - 1) / 2) * ((m.factorial : ℝ) / ((m : ℝ) * j)) := by rw [hB2]
        _ = ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (c₁ / j) := by dsimp [c₁]; ring
    have hAW3 : A * W ≤ ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (c₂ / r) := by
      calc A * W ≤ 2 * (d' : ℝ) ^ 2 * ((n - 2).choose (k.val - 1) : ℝ) * W :=
            mul_le_mul_of_nonneg_right hA3 hW_nonneg
        _ = 2 * (d' : ℝ) ^ 2 * (((n - 2).choose (k.val - 1) : ℝ) * W) := by ring
        _ = 2 * (d' : ℝ) ^ 2 * ((m.factorial : ℝ) / ((m : ℝ) * r)) := by rw [hB3]
        _ = ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (c₂ / r) := by dsimp [c₂]; ring
    have hpref_nonneg : 0 ≤ (m.factorial : ℝ) * (d' : ℝ) / (m : ℝ) := by positivity
    have hAW_min : A * W ≤ ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
        min (1 / r + 1 / j) (min (c₁ / j) (c₂ / r)) := by
      rw [mul_min_of_nonneg _ _ hpref_nonneg, mul_min_of_nonneg _ _ hpref_nonneg]
      exact le_min hAW1 (le_min hAW2 hAW3)
    have hmed := min_three_le_add_min (c₁ := c₁) (c₂ := c₂) hr_pos hj_pos
    rw [hrj_eq] at hmed
    exact le_trans hpart_R (le_trans hAW_min (mul_le_mul_of_nonneg_left hmed hpref_nonneg))
  -- Sum over `k ∈ GeTwo` and apply `sum_Ico_min_inv_le`.
  have hsum_side : ∀ side : Bool,
      ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) * (2 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) := by
    intro side
    have hsum1 : ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
        ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
          ((∑ k ∈ GeTwo, min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ))) +
           (∑ k ∈ GeTwo, min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ hcover_k_le side k (Finset.mem_filter.mp hk).2
    have hre1 : ∑ k ∈ GeTwo, min ((1 : ℝ) / ((k.val - 1 : ℕ) : ℝ)) (c₁ / (m : ℝ)) =
        ∑ r ∈ Finset.Ico 1 m, min ((1 : ℝ) / (r : ℝ)) (c₁ / (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k.val - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' := Finset.mem_Ico.mp hr
        exact ⟨⟨r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by simp⟩
      · intro _ _; rfl
    have hre2 : ∑ k ∈ GeTwo, min ((1 : ℝ) / ((n - k.val : ℕ) : ℝ)) (c₂ / (m : ℝ)) =
        ∑ j ∈ Finset.Ico 1 m, min ((1 : ℝ) / (j : ℝ)) (c₂ / (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ n - k.val) ?_ ?_ ?_ ?_
      · intro k hk
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 := k₁.isLt
        have h2 := k₂.isLt
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        exact ⟨⟨n - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
      · intro _ _; rfl
    have hI1 := sum_Ico_min_inv_le (by omega : 1 ≤ m) hc₁_ge1
    have hI2 := sum_Ico_min_inv_le (by omega : 1 ≤ m) hc₂_ge1
    have hlog_add : Real.log c₁ + Real.log c₂ = Real.log ((d' : ℝ) * ((d' : ℝ) - 1)) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      congr 1; dsimp [c₁, c₂]; ring
    calc ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ)
        ≤ ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
            ((1 + Real.log c₁) + (1 + Real.log c₂)) := by
          refine le_trans hsum1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [hre1, hre2]; linarith
      _ = ((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
            (2 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) := by
          rw [← hlog_add]; ring
  -- Combine `k = 1` and `2 ≤ k < n`, divide by `n!`, and lift `d' ≤ d`.
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
    have h1 : n = m + 1 := by omega
    have hnat : n.factorial = n * m.factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    exact_mod_cast hnat
  have hfac_m2 : (m.factorial : ℝ) = (m : ℝ) * ((n - 2).factorial : ℝ) := by
    have h1 : m = (n - 2) + 1 := by omega
    have hnat : m.factorial = m * (n - 2).factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    exact_mod_cast hnat
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcard_R : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
      (n.factorial : ℝ) *
        (2 * (d' : ℝ) * (3 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) / ((n : ℝ) - 1)) := by
    have hcast : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
        (n : ℝ) * ∑ side ∈ ({false, true} : Finset Bool),
          ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) := by
      exact_mod_cast hcover_le
    have hsum_two : ∑ side ∈ ({false, true} : Finset Bool),
        ∑ k ∈ GeTwo, ((Cover side 0 k).card : ℝ) ≤
        2 * (((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
          (2 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1)))) := by
      calc _ ≤ ∑ _side ∈ ({false, true} : Finset Bool),
            (((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
              (2 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1)))) :=
            Finset.sum_le_sum fun side _ ↦ hsum_side side
        _ = _ := by simp [two_mul]
    have hterm1 : 2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) =
        (n.factorial : ℝ) * (2 * (d' : ℝ) / (m : ℝ)) := by
      rw [hfac_n, hfac_m2]; field_simp [hm_pos.ne']
    calc ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ)
        ≤ 2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
          (n : ℝ) * (2 * (((m.factorial : ℝ) * (d' : ℝ) / (m : ℝ)) *
            (2 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))))) := by
            linarith [mul_le_mul_of_nonneg_left hsum_two (Nat.cast_nonneg n)]
      _ = (n.factorial : ℝ) *
            (2 * (d' : ℝ) * (3 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) / (m : ℝ)) := by
            rw [hterm1, hfac_n]; ring
      _ = (n.factorial : ℝ) *
            (2 * (d' : ℝ) * (3 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) / ((n : ℝ) - 1)) := by
            rw [hm_eq]
  have hprob' : s'.treatProb ≤
      2 * (d' : ℝ) * (3 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) / ((n : ℝ) - 1) := by
    unfold treatProb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos, mul_comm]
    exact hcard_R
  have hmono :
      2 * (d' : ℝ) * (3 + Real.log ((d' : ℝ) * ((d' : ℝ) - 1))) / ((n : ℝ) - 1) ≤
      2 * (d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) / ((n : ℝ) - 1) := by
    have hd'_le_R : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'_le
    have hd'3_R : (3 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'3
    have hprod_pos : 0 < (d' : ℝ) * ((d' : ℝ) - 1) := by nlinarith
    have hprod_le : (d' : ℝ) * ((d' : ℝ) - 1) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    have hlog_le : Real.log ((d' : ℝ) * ((d' : ℝ) - 1)) ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) :=
      Real.log_le_log hprod_pos hprod_le
    have hlog_nonneg : 0 ≤ Real.log ((d' : ℝ) * ((d' : ℝ) - 1)) :=
      Real.log_nonneg (by nlinarith)
    apply div_le_div_of_nonneg_right _ (by rw [← hm_eq]; exact hm_pos.le)
    nlinarith
  exact le_trans hprob (le_trans hprob' hmono)


/-- A permutation `π` has a *marked supporting chord* for a subset `J : Finset (Fin n)` if there
exist distinct vertices `p ≠ q` whose forward arc starts (`π p`) and ends
(`π ((finRotate n)⁻¹ q)`) in `J` and all other vertices lie strictly on one side of the line
through `V p` and `V q`. -/
def HasMarkedSupportingChord {n : ℕ} (s : StepList n) (J : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ p q : Fin n, p ≠ q ∧ π p ∈ J ∧ π ((finRotate n)⁻¹ q) ∈ J ∧
    ((∀ j : Fin n, j ≠ p → j ≠ q →
      det2 (s.waypoint π q.val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val) < 0) ∨
     (∀ j : Fin n, j ≠ p → j ≠ q →
      0 < det2 (s.waypoint π q.val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val)))

open Classical in
/-- **Supporting-chord bound for an arbitrary marked subset `J`**: for any `n ≥ 3`, any step list
`s : StepList n`, and any deterministic marked set `J : Finset (Fin n)`, at most
`n! * (2 |J| + 4 |J| H_{n - 2}) / (n - 1)` permutations admit a marked supporting chord for `J`. -/
theorem card_hasMarkedSupportingChord_le {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (J : Finset (Fin n)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      s.HasMarkedSupportingChord J π).card : ℝ) ≤
      (n.factorial : ℝ) *
        ((2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1)) := by
  have : NeZero n := ⟨by omega⟩
  -- Build a relabeling `σ : Equiv.Perm (Fin n)` mapping `{i | i.val < J.card}` onto `J`.
  let d' : ℕ := J.card
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hd'_le : d' ≤ n := by
    simpa [d'] using Finset.card_le_univ J
  have hAcard : A.card = d' := by
    have hbij : A.card = (Finset.univ : Finset (Fin d')).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hAc_card : (Aᶜ : Finset (Fin n)).card = (Jᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hAcard]
  let e1 : {i : Fin n // i ∈ A} ≃ {i : Fin n // i ∈ J} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hAcard, d'])
  let e2 : {i : Fin n // i ∉ A} ≃ {i : Fin n // i ∉ J} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i : Fin n // i ∉ A} = (Aᶜ : Finset (Fin n)).card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      have h2 : Fintype.card {i : Fin n // i ∉ J} = (Jᶜ : Finset (Fin n)).card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [h1, h2, hAc_card])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ A then (e1 ⟨i, hi⟩).val else (e2 ⟨i, hi⟩).val
      invFun := fun j ↦ if hj : j ∈ J then (e1.symm ⟨j, hj⟩).val else (e2.symm ⟨j, hj⟩).val
      left_inv := fun i ↦ by
        by_cases hi : i ∈ A
        · simp [hi, (e1 ⟨i, hi⟩).property]
        · simp [hi, (e2 ⟨i, hi⟩).property]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ J
        · simp [hj, (e1.symm ⟨j, hj⟩).property]
        · simp [hj, (e2.symm ⟨j, hj⟩).property] }
  have hσ_mem : ∀ i : Fin n, σ i ∈ J ↔ i.val < d' := fun i ↦ by
    change (if hi : i ∈ A then (e1 ⟨i, hi⟩).val else (e2 ⟨i, hi⟩).val) ∈ J ↔ i.val < d'
    by_cases hi : i ∈ A
    · simp [hi, (e1 ⟨i, hi⟩).property, (Finset.mem_filter.mp hi).2]
    · simp only [hi, ↓reduceDIte, (e2 ⟨i, hi⟩).property, false_iff]
      intro hlt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  let s' : StepList n := s.relabel σ
  have hbij :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s.HasMarkedSupportingChord J π).card ≤
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        ∃ (side : Bool) (p k : Fin n), 1 ≤ k.val ∧ HasSupportingChordAt s' d' side p k τ).card := by
    refine Finset.card_le_card_of_injOn (fun π ↦ σ⁻¹ * π) ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨p, q, hpq, hpJ, hqJ, hsupp⟩
      let τ : Equiv.Perm (Fin n) := σ⁻¹ * π
      have hwp_eq : ∀ j : ℕ, s'.waypoint (σ⁻¹ * π) j = s.waypoint π j := fun j ↦ by
        rw [s.waypoint_relabel σ (σ⁻¹ * π) j, mul_inv_cancel_left]
      have hp' : (τ p).val < d' := (hσ_mem (τ p)).mp (by simpa [τ] using hpJ)
      have hq' : (τ ((finRotate n)⁻¹ q)).val < d' :=
        (hσ_mem (τ ((finRotate n)⁻¹ q))).mp (by simpa [τ] using hqJ)
      let k : Fin n := q - p
      have hk1 : 1 ≤ k.val := by
        by_contra h0
        have hk0 : (q - p).val = 0 := by omega
        exact hpq (sub_eq_zero.mp (Fin.ext hk0)).symm
      have hp_add_k : p + k = q := add_sub_cancel p q
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases hsupp with hneg | hpos
      · refine ⟨false, p, k, hk1, hp', by rwa [hp_add_k], fun j hjp hjq ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hp_add_k, hwp_eq]
        exact hneg j hjp (by rwa [hp_add_k] at hjq)
      · refine ⟨true, p, k, hk1, hp', by rwa [hp_add_k], fun j hjp hjq ↦ ?_⟩
        simp only [↓reduceIte, hp_add_k, hwp_eq]
        linarith [hpos j hjp (by rwa [hp_add_k] at hjq)]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
  exact le_trans (Nat.cast_le.mpr hbij) (card_exists_supportingChord_le hn s' d')

/-- **Global Exposed-Vertex Turn-Sign Dichotomy**: for any simple general-position walk `π` of
length `n ≥ 3`, there is a single polygon orientation `ccw : Bool` such that at every strictly
exposed vertex `k` (maximizing any linear functional `ℓ : Plane →ₗ[ℝ] ℝ`), the turn determinant
`det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))` is strictly positive if `ccw = true`
and strictly negative if `ccw = false`. -/
theorem exists_orient_exposed_turn {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    ∃ ccw : Bool, ∀ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
      (∀ j : Fin n, j ≠ k → ℓ (s.waypoint π j.val) < ℓ (s.waypoint π k.val)) →
      if ccw then 0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))
      else det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0 := by
  let P := s.toSimplePoly hn hgp π hsimp
  obtain ⟨oddLeft, hodd⟩ := P.exists_oddLeft
  refine ⟨oddLeft, fun k ℓ hexp ↦ ?_⟩
  have hexp' : ∀ j < n, j ≠ k.val → ℓ (P.V j) < ℓ (P.V k.val) := fun j hj hjk ↦
    hexp ⟨j, hj⟩ (fun h ↦ hjk (congrArg Fin.val h))
  have hturn := P.exposed_turn_of_oddLeft hodd k.isLt ℓ hexp'
  have hfwd : P.V (k.val + 1) - P.V k.val = s.steps (π k) := by
    change s.waypoint π (k.val + 1) - s.waypoint π k.val = s.steps (π k)
    exact s.waypoint_succ_sub π k
  have hprev : P.V k.val - P.V (if k.val = 0 then n - 1 else k.val - 1) =
      s.steps (π ((finRotate n)⁻¹ k)) := by
    have hrot_inv : ((finRotate n)⁻¹ k).val = if k.val = 0 then n - 1 else k.val - 1 := by
      have h1 : finRotate n
          ⟨if k.val = 0 then n - 1 else k.val - 1, by split_ifs <;> omega⟩ = k := by
        apply Fin.ext
        rcases n with _ | m
        · omega
        · by_cases hk0 : k.val = 0
          · have heq_last : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by simp [Fin.val_last])
            simp only [hk0, ↓reduceIte, coe_finRotate, heq_last]
          · have hne : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
              intro h; have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
            simp only [hk0, ↓reduceIte, coe_finRotate, hne]
            omega
      have := (Equiv.symm_apply_eq (finRotate n)).mpr h1.symm
      exact congrArg Fin.val this
    let prev : Fin n := (finRotate n)⁻¹ k
    have hprev_val : prev.val = if k.val = 0 then n - 1 else k.val - 1 := hrot_inv
    rw [← hprev_val]
    have hsucc : s.waypoint π (prev.val + 1) = s.waypoint π k.val := by
      by_cases hk0 : k.val = 0
      · have hp : prev.val = n - 1 := by simpa [hk0] using hprev_val
        rw [hp, Nat.sub_add_cancel (by omega), hk0, s.waypoint_self, s.waypoint_zero]
      · have hp : prev.val + 1 = k.val := by
          have : prev.val = k.val - 1 := by simpa [hk0] using hprev_val
          omega
        rw [hp]
    change s.waypoint π k.val - s.waypoint π prev.val = s.steps (π prev)
    rw [← hsucc]
    exact s.waypoint_succ_sub π prev
  simpa only [hfwd, hprev] using hturn

end StepList

end SupportingChordBounds

end Rwd
