/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth

/-!
# Low Tukey-Depth Upper Bounds (All Fixed Depths `d`)

This file establishes a scalable upper bound on `StepList.treatProb` valid simultaneously for all
`n ≥ 4` and all Tukey depths `2 ≤ d < n`, without depth-by-depth casework:

* **Harmonic Sum (`Rwd.harmonicSum`)** and its elementary bound `harmonicSum_le_one_add_log`.
* **General-Position Perturbation (`StepList.exists_perturb_openDepth_generalPosition`)**: any
  minimal closed Tukey-depth-`d` list can be normalized via `GL₂(ℝ)` and perturbed within any
  `δ > 0` (preserving `treatProb` via `exists_pos_treatProb_le_of_close`) so that `d` steps have
  `x > 0`, `n - d` steps have `x < 0`, all waypoints have distinct `x`- and `y`-coordinates, and
  no three waypoints of any walk are collinear.
* **Universal Extremum-Orientation Obstruction (`StepList.not_isSimpleWalk_of_top_bot_left`)**:
  an elementary horizontal ray-crossing parity proof showing that in any simple walk, it is
  impossible for both a strict upper-hull extreme point and a strict lower-hull extreme point to
  have both incident steps moving strictly leftward (`dx < 0`).
* **Jarvis-March Upper-Hull Edge Lemma**: whenever no interior downward vertex is a strict
  upper-hull extreme point (and no two upward steps are cyclically adjacent), some supporting edge
  `[B_r, A_{r'}]` of the upper hull joins a Type-`B` vertex to a Type-`A` vertex.
* **Universal Cyclic-Shift Argmax Bound (`Rwd.card_argmax_eq_le`)**: for arbitrary reals
  `z : Fin m → ℝ` and `1 ≤ k < m`, the probability that a uniformly random permutation achieves its
  strict global prefix-sum maximum at index `k` is at most `1 / k + 1 / (m - k)`.
* **All-`d` Low-Tukey-Depth Upper Bound (`StepList.treatProb_le_of_closedDepth` and
  `StepList.treatProb_le_log_div_of_closedDepth`)**: for all `n ≥ 4`, `2 ≤ d < n`, and
  `s.HasClosedDepth d`,
  `p(s) ≤ d(d - 1)/(n - 1) + 2 d(d - 1)(2d - 1) H_n / (n - 1) ≤ 4 d³ (1 + log n) / (n - 1)`.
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

private def HasAdjUp {n : ℕ} (d : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin n, (π k).val < d ∧ (π (finRotate n k)).val < d

/-- A vertex `k` is a strict upper-hull extreme point of `π` if it uniquely maximizes `y + c x`
for some `c : ℝ`. -/
private def IsUpperExtreme {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∃ c : ℝ, ∀ j : Fin n, j ≠ k →
    (s.waypoint π j.val).2 + c * (s.waypoint π j.val).1 <
      (s.waypoint π k.val).2 + c * (s.waypoint π k.val).1

/-- A vertex `k` is a strict lower-hull extreme point of `π` if it uniquely minimizes `y + c x`
for some `c : ℝ`. -/
private def IsLowerExtreme {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∃ c : ℝ, ∀ j : Fin n, j ≠ k →
    (s.waypoint π k.val).2 + c * (s.waypoint π k.val).1 <
      (s.waypoint π j.val).2 + c * (s.waypoint π j.val).1

/-- The *Upper Case*: no interior downward vertex is a strict upper-hull extreme point. -/
private def UpperCase {n : ℕ} (d : ℕ) (s : StepList n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, IsDownInterior d π k → ¬ IsUpperExtreme s π k

/-- **Jarvis-March Upper-Hull Edge Lemma**: in a general-position open-depth-`d` walk with
`¬ HasAdjUp d π` and `UpperCase d s π`, there exist a Type-`B` vertex `k_B` and a Type-`A` vertex
`k_A` with `(V k_B).1 < (V k_A).1` such that every other vertex lies strictly below the line from
`V k_B` to `V k_A`. -/
private lemma exists_upperHull_edge_B_A {n d : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (π : Equiv.Perm (Fin n)) (hnadj : ¬ HasAdjUp d π) (huc : UpperCase d s π) :
    ∃ kB kA : Fin n, IsTypeB d π kB ∧ IsTypeA d π kA ∧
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
      IsTypeB d π k → IsUpperExtreme s π k →
      ∃ kB kA : Fin n, IsTypeB d π kB ∧ IsTypeA d π kA ∧
        (V kB).1 < (V kA).1 ∧
        ∀ j : Fin n, j ≠ kB → j ≠ kA → det2 (V kA - V kB) (V j - V kB) < 0 := by
    intro m
    induction m with
    | zero =>
      intro k hcard hkB _
      have hk_ne_R : k ≠ kR := fun h => by
        rw [h] at hkB; exact absurd hkR_A.1 (not_lt.mpr hkB.1)
      have hR_in : kR ∈ Right k := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hkR_max k (Finset.mem_univ k)) (hdx k kR hk_ne_R)⟩
      have hpos : 0 < (Right k).card := Finset.card_pos.mpr ⟨kR, hR_in⟩
      omega
    | succ m ih =>
      intro k hcard hkB ⟨ck, hck⟩
      have hk_ne_R : k ≠ kR := fun h => by
        rw [h] at hkB; exact absurd hkR_A.1 (not_lt.mpr hkB.1)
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
      -- Classify `k'`: cannot be `IsDownInterior` (by `huc`) or adjacent-up (by `hnadj`).
      have hk'_type : IsTypeB d π k' ∨ IsTypeA d π k' := by
        by_cases hin : (π ((finRotate n)⁻¹ k')).val < d
        · by_cases hout : (π k').val < d
          · exfalso
            apply hnadj
            refine ⟨(finRotate n)⁻¹ k', hin, ?_⟩
            rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          · exact Or.inr ⟨hin, not_lt.mp hout⟩
        · by_cases hout : (π k').val < d
          · exact Or.inl ⟨not_lt.mp hin, hout⟩
          · exact absurd hk'_ext (huc k' ⟨not_lt.mp hin, not_lt.mp hout⟩)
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
  exact hstep_ind (Right kL).card kL le_rfl hkL_B hkL_ext

end StepList

/-! ### Universal cyclic-shift argmax bound and zero-sum cycle lemma -/

/-- Partial sum `∑_{i < j} z (τ i)` for a permutation `τ : Equiv.Perm (Fin m)`. -/
private def prefixSum {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (j : ℕ) : ℝ :=
  ∑ i : Fin m with i.val < j, z (τ i)

private lemma prefixSum_zero {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_self {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ m = ∑ i : Fin m, z (τ i) := by
  unfold prefixSum
  congr 1
  ext i
  simp

private lemma prefixSum_succ {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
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
private lemma prefixSum_shift {m : ℕ} [NeZero m] (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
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

/-- **Universal Cyclic-Shift Argmax Bound**: for any `m` real numbers `z : Fin m → ℝ` and any
`1 ≤ k < m`, the number of permutations `τ ∈ S_m` whose partial sums `∑_{i < j} z (τ i)` attain
their unique strict global maximum over `0 ≤ j ≤ m` at `j = k` is at most
`(1 / k + 1 / (m - k)) * m!`. -/
theorem card_argmax_eq_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (z : Fin m → ℝ) :
    (Nat.card {τ : Equiv.Perm (Fin m) //
      ∀ j : ℕ, j ≤ m → j ≠ k →
        (∑ i : Fin m with i.val < j, z (τ i)) <
        (∑ i : Fin m with i.val < k, z (τ i))} : ℝ) ≤
      (1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ))) * (Nat.factorial m : ℝ) := by
  classical
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let P : Equiv.Perm (Fin m) → Prop := fun τ =>
    ∀ j : ℕ, j ≤ m → j ≠ k → prefixSum z τ j < prefixSum z τ k
  -- Step 1: for every fixed `τ`, at most `m / k + m / (m - k)` cyclic shifts satisfy `P`.
  have hshift_bound : ∀ τ : Equiv.Perm (Fin m),
      ((Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card : ℝ) ≤
        (m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ)) := by
    intro τ
    let W : Finset (Fin m) := Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)
    let W₁ : Finset (Fin m) := W.filter fun r : Fin m => r.val + k ≤ m
    let W₂ : Finset (Fin m) := W.filter fun r : Fin m => m < r.val + k
    have hW_sub : W ⊆ W₁ ∪ W₂ := by
      intro r hr
      rw [Finset.mem_union]
      by_cases h : r.val + k ≤ m
      · exact Or.inl (Finset.mem_filter.mpr ⟨hr, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    -- `W₁`: every element `r` makes `r + k` strict argmax of `prefixSum z τ` on `[r, m]`.
    have hW1_max : ∀ r ∈ W₁, ∀ t : ℕ, r.val ≤ t → t ≤ m → t ≠ r.val + k →
        prefixSum z τ t < prefixSum z τ (r.val + k) := by
      intro r hr t hrt htm htne
      have hPr : P (τ * Equiv.addRight r) := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hrk : r.val + k ≤ m := (Finset.mem_filter.mp hr).2
      have hlt := hPr (t - r.val) (by omega) (by omega)
      have h1 := prefixSum_shift z τ r (t - r.val) (by omega)
      have h2 := prefixSum_shift z τ r k (by omega)
      have hsum1 : r.val + (t - r.val) = t := by omega
      rw [hsum1] at h1
      simp only [htm, hrk, ↓reduceIte] at h1 h2
      rw [h1, h2] at hlt
      linarith
    have hW1_gap : ∀ r₁ ∈ W₁, ∀ r₂ ∈ W₁, r₁.val < r₂.val → r₁.val + k < r₂.val := by
      intro r₁ hr₁ r₂ hr₂ hlt
      by_contra hle
      push Not at hle
      have hr1k : r₁.val + k ≤ m := (Finset.mem_filter.mp hr₁).2
      have hr2k : r₂.val + k ≤ m := (Finset.mem_filter.mp hr₂).2
      have h1 := hW1_max r₁ hr₁ (r₂.val + k) (by omega) hr2k (by omega)
      have h2 := hW1_max r₂ hr₂ (r₁.val + k) hle hr1k (by omega)
      linarith
    have hW1_card : W₁.card * k ≤ m := by
      have hbi : (W₁.biUnion fun r : Fin m => Finset.Ico r.val (r.val + k)).card =
          W₁.card * k := by
        rw [Finset.card_biUnion]
        · have hpt : ∀ r ∈ W₁, (Finset.Ico r.val (r.val + k)).card = k := fun r _ => by
            simp
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
        · intro r₁ hr₁ r₂ hr₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1 hx2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hg := hW1_gap r₁ hr₁ r₂ hr₂ hlt; omega
          · have hg := hW1_gap r₂ hr₂ r₁ hr₁ hgt; omega
      have hsub : (W₁.biUnion fun r : Fin m => Finset.Ico r.val (r.val + k)) ⊆ Finset.range m := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨r, hr, hxI⟩ := hx
        have hrk : r.val + k ≤ m := (Finset.mem_filter.mp hr).2
        rw [Finset.mem_Ico] at hxI
        rw [Finset.mem_range]
        omega
      calc W₁.card * k
          = (W₁.biUnion fun r : Fin m => Finset.Ico r.val (r.val + k)).card := hbi.symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
    -- `W₂`: every element `r` makes `r + k - m` strict argmax of `prefixSum z τ` on `[0, r]`.
    have hW2_max : ∀ r ∈ W₂, ∀ t : ℕ, t ≤ r.val → t ≠ r.val + k - m →
        prefixSum z τ t < prefixSum z τ (r.val + k - m) := by
      intro r hr t htr htne
      have hPr : P (τ * Equiv.addRight r) := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hrk : m < r.val + k := (Finset.mem_filter.mp hr).2
      have hlt := hPr (t + m - r.val) (by omega) (by omega)
      have h1 := prefixSum_shift z τ r (t + m - r.val) (by omega)
      have h2 := prefixSum_shift z τ r k (by omega)
      have hnot2 : ¬ r.val + k ≤ m := by omega
      simp only [hnot2, ↓reduceIte] at h2
      have h1_eq : prefixSum z (τ * Equiv.addRight r) (t + m - r.val) =
          (∑ i : Fin m, z (τ i)) + prefixSum z τ t - prefixSum z τ r.val := by
        rw [h1]
        by_cases ht0 : t = 0
        · subst ht0
          have heq1 : r.val + (0 + m - r.val) = m := by omega
          simp only [heq1, le_rfl, ↓reduceIte, prefixSum_self, prefixSum_zero, add_zero]
        · have hgt1 : ¬ r.val + (t + m - r.val) ≤ m := by omega
          have heq1 : r.val + (t + m - r.val) - m = t := by omega
          simp only [hgt1, ↓reduceIte, heq1]
      rw [h1_eq, h2] at hlt
      linarith
    have hW2_gap : ∀ r₁ ∈ W₂, ∀ r₂ ∈ W₂, r₁.val < r₂.val → r₁.val + (m - k) < r₂.val := by
      intro r₁ hr₁ r₂ hr₂ hlt
      by_contra hle
      push Not at hle
      have hr1k : m < r₁.val + k := (Finset.mem_filter.mp hr₁).2
      have hr2k : m < r₂.val + k := (Finset.mem_filter.mp hr₂).2
      have h1 := hW2_max r₂ hr₂ (r₁.val + k - m) (by omega) (by omega)
      have h2 := hW2_max r₁ hr₁ (r₂.val + k - m) (by omega) (by omega)
      linarith
    have hW2_card : W₂.card * (m - k) ≤ m := by
      have hbi : (W₂.biUnion fun r : Fin m => Finset.Ico (r.val - (m - k)) r.val).card =
          W₂.card * (m - k) := by
        rw [Finset.card_biUnion]
        · have hpt : ∀ r ∈ W₂, (Finset.Ico (r.val - (m - k)) r.val).card = m - k := fun r hr => by
            have hrk : m < r.val + k := (Finset.mem_filter.mp hr).2
            rw [Nat.card_Ico]; omega
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
        · intro r₁ hr₁ r₂ hr₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1 hx2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hg := hW2_gap r₁ hr₁ r₂ hr₂ hlt; omega
          · have hg := hW2_gap r₂ hr₂ r₁ hr₁ hgt; omega
      have hsub : (W₂.biUnion fun r : Fin m => Finset.Ico (r.val - (m - k)) r.val) ⊆
          Finset.range m := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨r, _, hxI⟩ := hx
        rw [Finset.mem_Ico] at hxI
        rw [Finset.mem_range]
        exact lt_trans hxI.2 r.isLt
      calc W₂.card * (m - k)
          = (W₂.biUnion fun r : Fin m => Finset.Ico (r.val - (m - k)) r.val).card := hbi.symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hsub
        _ = m := Finset.card_range m
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
      linarith
    have h1_real : (W₁.card : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast hW1_card
    have h2_real : (W₂.card : ℝ) ≤ (m : ℝ) / ((m : ℝ) - (k : ℝ)) := by
      rw [le_div_iff₀ hmk_pos]
      have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm.le
      rw [← hcast]
      exact_mod_cast hW2_card
    have hcard_le : W.card ≤ W₁.card + W₂.card :=
      le_trans (Finset.card_le_card hW_sub) (Finset.card_union_le W₁ W₂)
    have hcard_le_r : (W.card : ℝ) ≤ (W₁.card : ℝ) + (W₂.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  -- Step 2: double-count over `(τ, r) ∈ S_m × Fin m`.
  have hdouble :
      m * Nat.card {τ : Equiv.Perm (Fin m) // P τ} =
        ∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card := by
    have hsum :
        (∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card) =
        ∑ r : Fin m, ∑ τ : Equiv.Perm (Fin m), if P (τ * Equiv.addRight r) then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum]
    have hinner : ∀ r : Fin m,
        (∑ τ : Equiv.Perm (Fin m), if P (τ * Equiv.addRight r) then 1 else 0) =
          Nat.card {τ : Equiv.Perm (Fin m) // P τ} := fun r => by
      have hcomp := Equiv.sum_comp (Equiv.mulRight (Equiv.addRight r))
        (fun τ : Equiv.Perm (Fin m) => if P τ then 1 else 0)
      change (∑ τ : Equiv.Perm (Fin m),
        if P ((Equiv.mulRight (Equiv.addRight r)) τ) then 1 else 0) = _
      rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbound_sum :
      ((m : ℝ) * (Nat.card {τ : Equiv.Perm (Fin m) // P τ} : ℝ)) ≤
        (Nat.factorial m : ℝ) * ((m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ))) := by
    have hcast : ((m : ℝ) * (Nat.card {τ : Equiv.Perm (Fin m) // P τ} : ℝ)) =
        ∑ τ : Equiv.Perm (Fin m),
          ((Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hcast]
    calc ∑ τ : Equiv.Perm (Fin m),
            ((Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card : ℝ)
        ≤ ∑ _τ : Equiv.Perm (Fin m),
            ((m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ))) :=
          Finset.sum_le_sum fun τ _ => hshift_bound τ
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            ((m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.factorial m : ℝ) * ((m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ))) := by
          rw [Fintype.card_perm, Fintype.card_fin]
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hrhs : (Nat.factorial m : ℝ) * ((m : ℝ) / (k : ℝ) + (m : ℝ) / ((m : ℝ) - (k : ℝ))) =
      (m : ℝ) * ((1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ))) * (Nat.factorial m : ℝ)) := by
    ring
  rw [hrhs] at hbound_sum
  exact le_of_mul_le_mul_left hbound_sum hm_r

/-- **Zero-Sum Cycle Lemma**: for `m ≥ 1` real numbers `z : Fin m → ℝ` summing to `0`, at most
`(1 / m) * m!` permutations `τ ∈ S_m` have all proper partial sums strictly negative. -/
private lemma card_cycle_neg_le {m : ℕ} (hm : 1 ≤ m) (z : Fin m → ℝ)
    (hsum : ∑ i : Fin m, z i = 0) :
    (Nat.card {τ : Equiv.Perm (Fin m) //
      ∀ j : ℕ, 0 < j → j < m → (∑ i : Fin m with i.val < j, z (τ i)) < 0} : ℝ) ≤
      (1 / (m : ℝ)) * (Nat.factorial m : ℝ) := by
  classical
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let P : Equiv.Perm (Fin m) → Prop := fun τ =>
    ∀ j : ℕ, 0 < j → j < m → prefixSum z τ j < 0
  have hshift_card : ∀ τ : Equiv.Perm (Fin m),
      (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card ≤ 1 := by
    intro τ
    have hT : ∑ i : Fin m, z (τ i) = 0 := (Equiv.sum_comp τ z).trans hsum
    have huniq : ∀ r₁ r₂ : Fin m, P (τ * Equiv.addRight r₁) → P (τ * Equiv.addRight r₂) →
        r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      by_contra hne
      have hgt : ∀ r a : Fin m, P (τ * Equiv.addRight r) → a ≠ r →
          prefixSum z τ a.val < prefixSum z τ r.val := by
        intro r a hPr har
        let j : ℕ := if r.val < a.val then a.val - r.val else a.val + m - r.val
        have hj0 : 0 < j := by dsimp only [j]; split_ifs <;> omega
        have hjm : j < m := by
          dsimp only [j]; split_ifs with hlt
          · omega
          · have hval_ne : a.val ≠ r.val := Fin.val_ne_of_ne har
            omega
        have hlt := hPr j hj0 hjm
        have hsh := prefixSum_shift z τ r j hjm.le
        rw [hT, zero_add] at hsh
        have heq : prefixSum z (τ * Equiv.addRight r) j =
            prefixSum z τ a.val - prefixSum z τ r.val := by
          rw [hsh]
          dsimp only [j]
          split_ifs with hlt1 hlt2
          · rw [show r.val + (a.val - r.val) = a.val by omega]
          · omega
          · have hval_ne : a.val ≠ r.val := Fin.val_ne_of_ne har
            have ha0 : a.val = 0 := by omega
            have heq_m : r.val + (a.val + m - r.val) = m := by omega
            rw [heq_m, ha0, prefixSum_self, hT, prefixSum_zero]
          · rw [show r.val + (a.val + m - r.val) - m = a.val by omega]
        rw [heq] at hlt
        linarith
      have ha := hgt r₁ r₂ h1 (Ne.symm hne)
      have hb := hgt r₂ r₁ h2 hne
      linarith
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    exact huniq r₁ r₂ (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
  have hdouble :
      m * Nat.card {τ : Equiv.Perm (Fin m) // P τ} =
        ∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card := by
    have hsum' :
        (∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card) =
        ∑ r : Fin m, ∑ τ : Equiv.Perm (Fin m), if P (τ * Equiv.addRight r) then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum']
    have hinner : ∀ r : Fin m,
        (∑ τ : Equiv.Perm (Fin m), if P (τ * Equiv.addRight r) then 1 else 0) =
          Nat.card {τ : Equiv.Perm (Fin m) // P τ} := fun r => by
      have hcomp := Equiv.sum_comp (Equiv.mulRight (Equiv.addRight r))
        (fun τ : Equiv.Perm (Fin m) => if P τ then 1 else 0)
      change (∑ τ : Equiv.Perm (Fin m),
        if P ((Equiv.mulRight (Equiv.addRight r)) τ) then 1 else 0) = _
      rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnat : m * Nat.card {τ : Equiv.Perm (Fin m) // P τ} ≤ Nat.factorial m := by
    rw [hdouble]
    calc ∑ τ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun r : Fin m => P (τ * Equiv.addRight r)).card
        ≤ ∑ _τ : Equiv.Perm (Fin m), 1 := Finset.sum_le_sum fun τ _ => hshift_card τ
      _ = Fintype.card (Equiv.Perm (Fin m)) := by simp
      _ = Nat.factorial m := by rw [Fintype.card_perm, Fintype.card_fin]
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hreal : (m : ℝ) * (Nat.card {τ : Equiv.Perm (Fin m) // P τ} : ℝ) ≤
      (m : ℝ) * ((1 / (m : ℝ)) * (Nat.factorial m : ℝ)) := by
    have h1 : (m : ℝ) * ((1 / (m : ℝ)) * (Nat.factorial m : ℝ)) = (Nat.factorial m : ℝ) := by
      field_simp [hm_r.ne']
    rw [h1]
    exact_mod_cast hnat
  exact le_of_mul_le_mul_left hreal hm_r

/-! ### All-`d` low-Tukey-depth upper bounds -/

open Classical in
/-- Lift a permutation `σ` of `Fin m` along an embedding `φ : Fin m ↪ Fin n` by acting as `σ`
on `Set.range φ` and fixing all points outside `Set.range φ`. -/
private noncomputable def permOnEmbed {m n : ℕ} (φ : Fin m ↪ Fin n)
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun x := if h : ∃ i : Fin m, φ i = x then φ (σ (Classical.choose h)) else x
  invFun x := if h : ∃ i : Fin m, φ i = x then φ (σ⁻¹ (Classical.choose h)) else x
  left_inv x := by
    dsimp only
    by_cases h : ∃ i : Fin m, φ i = x
    · simp only [h, ↓reduceDIte]
      set i := Classical.choose h
      have hi : φ i = x := Classical.choose_spec h
      split_ifs with h'
      · have hch : Classical.choose h' = σ i := φ.injective (Classical.choose_spec h')
        rw [hch, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact hi
      · exact absurd ⟨σ i, rfl⟩ h'
    · simp only [h, ↓reduceDIte]
  right_inv x := by
    dsimp only
    by_cases h : ∃ i : Fin m, φ i = x
    · simp only [h, ↓reduceDIte]
      set i := Classical.choose h
      have hi : φ i = x := Classical.choose_spec h
      split_ifs with h'
      · have hch : Classical.choose h' = σ⁻¹ i := φ.injective (Classical.choose_spec h')
        rw [hch, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hi
      · exact absurd ⟨σ⁻¹ i, rfl⟩ h'
    · simp only [h, ↓reduceDIte]

private lemma permOnEmbed_apply_mem {m n : ℕ} (φ : Fin m ↪ Fin n)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permOnEmbed φ σ (φ i) = φ (σ i) := by
  classical
  have h : ∃ j : Fin m, φ j = φ i := ⟨i, rfl⟩
  change (if h' : ∃ j : Fin m, φ j = φ i then φ (σ (Classical.choose h')) else φ i) = φ (σ i)
  rw [show (if h' : ∃ j : Fin m, φ j = φ i then φ (σ (Classical.choose h')) else φ i) =
      φ (σ (Classical.choose h)) by simp]
  congr 2
  exact φ.injective (Classical.choose_spec h)

private lemma permOnEmbed_apply_not_mem {m n : ℕ} (φ : Fin m ↪ Fin n)
    (σ : Equiv.Perm (Fin m)) (x : Fin n) (hx : ∀ i : Fin m, φ i ≠ x) :
    permOnEmbed φ σ x = x := by
  classical
  have h : ¬ ∃ j : Fin m, φ j = x := by rintro ⟨j, hj⟩; exact hx j hj
  change (if h' : ∃ j : Fin m, φ j = x then φ (σ (Classical.choose h')) else x) = x
  simp [h]

/-- Two strictly increasing functions `Fin k → ℕ` with the same image are equal. -/
private lemma strictMono_eq_of_image_eq {k : ℕ} {f g : Fin k → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) :
    f = g := by
  have hpt : ∀ (t : ℕ) (ht : t < k), f ⟨t, ht⟩ = g ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have hmem : f ⟨t, ht⟩ ∈ Finset.univ.image g := by
        rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      obtain ⟨j, -, hgj⟩ := Finset.mem_image.mp hmem
      by_cases hlt : j.val < t
      · have heq : f j = g j := by simpa only [Fin.eta] using ih j.val hlt j.isLt
        have hlt_f : f j < f ⟨t, ht⟩ := hf hlt
        rw [← heq] at hgj
        omega
      · by_cases hgt : t < j.val
        · have hmem' : g ⟨t, ht⟩ ∈ Finset.univ.image f := by
            rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
          obtain ⟨l, -, hfl⟩ := Finset.mem_image.mp hmem'
          have hlt_g : g ⟨t, ht⟩ < g j := hg hgt
          have hlt_l : l.val < t := by
            by_contra hge
            push Not at hge
            have hle_f : f ⟨t, ht⟩ ≤ f l := hf.monotone hge
            omega
          have heq : f l = g l := by simpa only [Fin.eta] using ih l.val hlt_l l.isLt
          rw [heq] at hfl
          have hlt_gl : g l < g ⟨t, ht⟩ := hg hlt_l
          omega
        · have hj_eq : j = ⟨t, ht⟩ := Fin.ext (by dsimp only; omega)
          rw [← hgj, hj_eq]
  funext i
  exact hpt i.val i.isLt

/-- Value of `(finRotate d)⁻¹ r` for `2 ≤ d`. -/
private lemma val_finRotate_inv {d : ℕ} (hd : 2 ≤ d) (r : Fin d) :
    ((finRotate d)⁻¹ r).val = if r.val = 0 then d - 1 else r.val - 1 := by
  rcases d with _ | m
  · omega
  · have hpred : (finRotate (m + 1))⁻¹ r =
        if r.val = 0 then ⟨m, by omega⟩ else ⟨r.val - 1, by omega⟩ := by
      apply (finRotate (m + 1)).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      split_ifs with h0
      · apply Fin.ext
        rw [coe_finRotate]
        have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
        simp [hlast, h0]
      · apply Fin.ext
        rw [coe_finRotate]
        have hne : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h => by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp only [hne, ↓reduceIte]
        omega
    rw [hpred]
    split_ifs <;> simp

/-- Next `U`-position after `p r`, wrapping to `n` at `r = d - 1`. -/
private def nextPos (n d : ℕ) (p : Fin d → ℕ) (r : Fin d) : ℕ :=
  if h : r.val + 1 < d then p ⟨r.val + 1, h⟩ else n

/-- Length of the `r`-th downward gap strictly between `p r` and `nextPos n d p r`. -/
private def gapLen (n d : ℕ) (p : Fin d → ℕ) (r : Fin d) : ℕ :=
  nextPos n d p r - p r - 1

private lemma orderEmbOfFin_zero_eq {d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ}
    (hcard : S.card = d) (h0 : 0 ∈ S) :
    S.orderEmbOfFin hcard ⟨0, by omega⟩ = 0 := by
  have hmem : 0 ∈ Set.range (S.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]; exact h0
  obtain ⟨j, hj⟩ := hmem
  have hle : S.orderEmbOfFin hcard ⟨0, by omega⟩ ≤ S.orderEmbOfFin hcard j :=
    (S.orderEmbOfFin hcard).monotone (Nat.zero_le j.val)
  omega

private lemma not_mem_of_between_orderEmb {n d : ℕ} {S : Finset ℕ}
    (hcard : S.card = d) (r : Fin d) {x : ℕ}
    (hlo : S.orderEmbOfFin hcard r < x)
    (hhi : x < nextPos n d (S.orderEmbOfFin hcard) r) :
    x ∉ S := by
  intro hx
  have hmem : x ∈ Set.range (S.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨j, rfl⟩ := hmem
  have hrj : r < j := (S.orderEmbOfFin hcard).lt_iff_lt.mp hlo
  have hlt : r.val + 1 < d := by omega
  have hnext : nextPos n d (S.orderEmbOfFin hcard) r = S.orderEmbOfFin hcard ⟨r.val + 1, hlt⟩ := by
    unfold nextPos; simp [hlt]
  rw [hnext] at hhi
  have hle : S.orderEmbOfFin hcard ⟨r.val + 1, hlt⟩ ≤ S.orderEmbOfFin hcard j :=
    (S.orderEmbOfFin hcard).monotone (show r.val + 1 ≤ j.val by exact hrj)
  omega

private lemma gapLen_le_sub {n d : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range n)
    (hcard : S.card = d) (r : Fin d) :
    gapLen n d (S.orderEmbOfFin hcard) r ≤ n - d := by
  let p := S.orderEmbOfFin hcard
  have hpr_lt : p r < n := Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem S hcard r))
  have hnext_le : nextPos n d p r ≤ n := by
    unfold nextPos; split_ifs with h
    · exact (Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem S hcard ⟨r.val + 1, h⟩))).le
    · exact le_rfl
  let I : Finset ℕ := Finset.Ico (p r + 1) (nextPos n d p r)
  have hdisj : Disjoint I S := by
    rw [Finset.disjoint_left]
    intro x hxI hxS
    rw [Finset.mem_Ico] at hxI
    dsimp only [p] at hxI
    exact not_mem_of_between_orderEmb hcard r (by omega) hxI.2 hxS
  have hunion : I ∪ S ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxI | hxS
    · rw [Finset.mem_Ico] at hxI; rw [Finset.mem_range]; omega
    · exact hsub hxS
  have hle : I.card + S.card ≤ n := by
    calc I.card + S.card = (I ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hunion
      _ = n := Finset.card_range n
  have hIcard : I.card = gapLen n d (S.orderEmbOfFin hcard) r := by
    dsimp only [I, gapLen, p]; rw [Nat.card_Ico]; omega
  rw [hIcard, hcard] at hle
  omega

/-- Stars-and-bars gap distribution bound: among all `(d - 1)`-subsets `T ⊆ {1, ..., n - 1}`,
at most `Nat.choose (n - 2) (d - 2)` have `gapLen (insert 0 T) r = k` for any `1 ≤ k ≤ n - d`. -/
private lemma card_powersetCard_gapLen_eq_le {n d k : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (r : Fin d) (hk1 : 1 ≤ k) (_hk2 : k ≤ n - d) :
    (((Finset.Ico 1 n).powersetCard (d - 1)).filter fun T =>
      ∃ h : (insert 0 T).card = d, gapLen n d ((insert 0 T).orderEmbOfFin h) r = k).card ≤
      Nat.choose (n - 2) (d - 2) := by
  classical
  let A : Finset (Finset ℕ) := ((Finset.Ico 1 n).powersetCard (d - 1)).filter fun T =>
    ∃ h : (insert 0 T).card = d, gapLen n d ((insert 0 T).orderEmbOfFin h) r = k
  let B : Finset (Finset ℕ) := (Finset.Ico 1 (n - 1 - k)).powersetCard (d - 2)
  have hT_props : ∀ T ∈ A,
      (insert 0 T).card = d ∧ (0 ∉ T) ∧ (insert 0 T ⊆ Finset.range n) := by
    intro T hT
    have hmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
    have h0 : 0 ∉ T := fun h => by
      have := Finset.mem_Ico.mp (hmem.1 h); omega
    have hcard : (insert 0 T).card = d := by
      rw [Finset.card_insert_of_notMem h0, hmem.2]; omega
    have hsub : insert 0 T ⊆ Finset.range n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hmem.1 hxT)).2
    exact ⟨hcard, h0, hsub⟩
  -- Collapse the `k`-element gap after `p r` (deleting `p (r + 1)`, or `p (d - 1)` if `r = d - 1`).
  let gFun (T : Finset ℕ) (h : (insert 0 T).card = d) (i : Fin (d - 2)) : ℕ :=
    let p := (insert 0 T).orderEmbOfFin h
    if hr : r.val + 1 < d then
      if hi : i.val < r.val then p ⟨i.val + 1, by omega⟩
      else p ⟨i.val + 2, by omega⟩ - (k + 1)
    else
      p ⟨i.val + 1, by omega⟩
  have hg_mono : ∀ T (hT : T ∈ A), StrictMono (gFun T (hT_props T hT).1) := by
    intro T hT
    obtain ⟨hcard, _, _⟩ := hT_props T hT
    obtain ⟨_, hgap⟩ := (Finset.mem_filter.mp hT).2
    intro i j hij
    dsimp only [gFun]
    set p := (insert 0 T).orderEmbOfFin hcard
    have hgap' : gapLen n d p r = k := hgap
    have hpm : StrictMono p := p.strictMono
    by_cases hr : r.val + 1 < d
    · simp only [hr, ↓reduceDIte]
      have hnext : nextPos n d p r = p ⟨r.val + 1, hr⟩ := by unfold nextPos; simp [hr]
      have hpr1 : p ⟨r.val + 1, hr⟩ = p r + k + 1 := by
        have hlt : p r < p ⟨r.val + 1, hr⟩ := hpm (show (r : Fin d) < ⟨r.val + 1, hr⟩ by
          change r.val < r.val + 1; omega)
        dsimp only [gapLen] at hgap'
        rw [hnext] at hgap'
        omega
      by_cases hi : i.val < r.val <;> by_cases hj : j.val < r.val
      · simp only [hi, hj, ↓reduceDIte]
        exact hpm (show (⟨i.val + 1, by omega⟩ : Fin d) < ⟨j.val + 1, by omega⟩ from
          Nat.add_lt_add_right hij 1)
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : p ⟨i.val + 1, by omega⟩ ≤ p r := hpm.monotone (show i.val + 1 ≤ r.val by omega)
        have h2 : p ⟨r.val + 1, hr⟩ < p ⟨j.val + 2, by omega⟩ :=
          hpm (show r.val + 1 < j.val + 2 by omega)
        omega
      · have hij' : i.val < j.val := hij; omega
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : p ⟨r.val + 1, hr⟩ < p ⟨i.val + 2, by omega⟩ :=
          hpm (show r.val + 1 < i.val + 2 by omega)
        have h2 : p ⟨i.val + 2, by omega⟩ < p ⟨j.val + 2, by omega⟩ :=
          hpm (show i.val + 2 < j.val + 2 from Nat.add_lt_add_right hij 2)
        omega
    · simp only [hr, ↓reduceDIte]
      exact hpm (show i.val + 1 < j.val + 1 from Nat.add_lt_add_right hij 1)
  let f : Finset ℕ → Finset ℕ := fun T =>
    if h : (insert 0 T).card = d then Finset.univ.image (gFun T h) else ∅
  have hmaps : Set.MapsTo f A B := by
    intro T hT
    obtain ⟨hcard, _, hsub⟩ := hT_props T hT
    obtain ⟨_, hgap⟩ := (Finset.mem_filter.mp hT).2
    have hf_eq : f T = Finset.univ.image (gFun T hcard) := by dsimp only [f]; simp [hcard]
    rw [hf_eq]
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Ico]
      dsimp only [gFun]
      set p := (insert 0 T).orderEmbOfFin hcard
      have hgap' : gapLen n d p r = k := hgap
      have hp0 : p ⟨0, by omega⟩ = 0 :=
        orderEmbOfFin_zero_eq (by omega) hcard (Finset.mem_insert_self 0 T)
      have hpm : StrictMono p := p.strictMono
      by_cases hr : r.val + 1 < d
      · simp only [hr, ↓reduceDIte]
        have hnext : nextPos n d p r = p ⟨r.val + 1, hr⟩ := by unfold nextPos; simp [hr]
        have hpr1 : p ⟨r.val + 1, hr⟩ = p r + k + 1 := by
          have hlt : p r < p ⟨r.val + 1, hr⟩ := hpm (show r.val < r.val + 1 by omega)
          dsimp only [gapLen] at hgap'; rw [hnext] at hgap'; omega
        by_cases hi : i.val < r.val
        · simp only [hi, ↓reduceDIte]
          have hpr1_lt : p ⟨r.val + 1, hr⟩ < n :=
            Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem _ hcard ⟨r.val + 1, hr⟩))
          have hlo : p ⟨0, by omega⟩ < p ⟨i.val + 1, by omega⟩ := hpm (show 0 < i.val + 1 by omega)
          have hhi : p ⟨i.val + 1, by omega⟩ ≤ p r := hpm.monotone (show i.val + 1 ≤ r.val by omega)
          omega
        · simp only [hi, ↓reduceDIte]
          have hlo : p ⟨r.val + 1, hr⟩ < p ⟨i.val + 2, by omega⟩ :=
            hpm (show r.val + 1 < i.val + 2 by omega)
          have hhi : p ⟨i.val + 2, by omega⟩ < n :=
            Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem _ hcard ⟨i.val + 2, by omega⟩))
          omega
      · simp only [hr, ↓reduceDIte]
        have hnext : nextPos n d p r = n := by unfold nextPos; simp [hr]
        have hpr_lt : p r < n := Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem _ hcard r))
        have hpr_eq : p r = n - 1 - k := by
          dsimp only [gapLen] at hgap'; rw [hnext] at hgap'; omega
        have hlo : p ⟨0, by omega⟩ < p ⟨i.val + 1, by omega⟩ := hpm (show 0 < i.val + 1 by omega)
        have hhi : p ⟨i.val + 1, by omega⟩ < p r := hpm (show i.val + 1 < r.val by omega)
        omega
    · rw [Finset.card_image_of_injective _ (hg_mono T hT).injective, Finset.card_univ,
        Fintype.card_fin]
  have hinj : Set.InjOn f A := by
    intro T₁ hT₁ T₂ hT₂ heq
    obtain ⟨hc1, h01, hsub1⟩ := hT_props T₁ hT₁
    obtain ⟨hc2, h02, hsub2⟩ := hT_props T₂ hT₂
    obtain ⟨_, hgap1⟩ := (Finset.mem_filter.mp hT₁).2
    obtain ⟨_, hgap2⟩ := (Finset.mem_filter.mp hT₂).2
    set p₁ := (insert 0 T₁).orderEmbOfFin hc1
    set p₂ := (insert 0 T₂).orderEmbOfFin hc2
    have hgap1' : gapLen n d p₁ r = k := hgap1
    have hgap2' : gapLen n d p₂ r = k := hgap2
    have him : Finset.univ.image (gFun T₁ hc1) = Finset.univ.image (gFun T₂ hc2) := by
      have h1 : f T₁ = Finset.univ.image (gFun T₁ hc1) := by dsimp only [f]; simp [hc1]
      have h2 : f T₂ = Finset.univ.image (gFun T₂ hc2) := by dsimp only [f]; simp [hc2]
      rw [← h1, ← h2, heq]
    have hg_eq : gFun T₁ hc1 = gFun T₂ hc2 :=
      strictMono_eq_of_image_eq (hg_mono T₁ hT₁) (hg_mono T₂ hT₂) him
    have hp1_0 : p₁ ⟨0, by omega⟩ = 0 :=
      orderEmbOfFin_zero_eq (by omega) hc1 (Finset.mem_insert_self 0 T₁)
    have hp2_0 : p₂ ⟨0, by omega⟩ = 0 :=
      orderEmbOfFin_zero_eq (by omega) hc2 (Finset.mem_insert_self 0 T₂)
    have hp_eq : ∀ j : Fin d, p₁ j = p₂ j := by
      intro j
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj, hp1_0, hp2_0]
      · by_cases hr : r.val + 1 < d
        · have hnext1 : nextPos n d p₁ r = p₁ ⟨r.val + 1, hr⟩ := by unfold nextPos; simp [hr]
          have hnext2 : nextPos n d p₂ r = p₂ ⟨r.val + 1, hr⟩ := by unfold nextPos; simp [hr]
          have h1r1 : p₁ ⟨r.val + 1, hr⟩ = p₁ r + k + 1 := by
            have hlt : p₁ r < p₁ ⟨r.val + 1, hr⟩ := p₁.strictMono (show r.val < r.val + 1 by omega)
            dsimp only [gapLen] at hgap1'; rw [hnext1] at hgap1'; omega
          have h2r1 : p₂ ⟨r.val + 1, hr⟩ = p₂ r + k + 1 := by
            have hlt : p₂ r < p₂ ⟨r.val + 1, hr⟩ := p₂.strictMono (show r.val < r.val + 1 by omega)
            dsimp only [gapLen] at hgap2'; rw [hnext2] at hgap2'; omega
          have hle_r : ∀ u : Fin d, u.val ≤ r.val → p₁ u = p₂ u := by
            intro u hu
            by_cases hu0 : u.val = 0
            · have : u = ⟨0, by omega⟩ := Fin.ext hu0; rw [this, hp1_0, hp2_0]
            · have hpt := congrFun hg_eq ⟨u.val - 1, by omega⟩
              dsimp only [gFun] at hpt
              have hlt_u : u.val - 1 < r.val := by omega
              simp only [hr, ↓reduceDIte, hlt_u] at hpt
              have hu_eq : (⟨u.val - 1 + 1, by omega⟩ : Fin d) = u := Fin.ext (by dsimp only; omega)
              rwa [hu_eq] at hpt
          by_cases hjr : j.val ≤ r.val
          · exact hle_r j hjr
          · by_cases hjr1 : j.val = r.val + 1
            · have hj_eq : j = ⟨r.val + 1, hr⟩ := Fin.ext hjr1
              rw [hj_eq, h1r1, h2r1, hle_r r le_rfl]
            · have hpt := congrFun hg_eq ⟨j.val - 2, by omega⟩
              dsimp only [gFun] at hpt
              have hge_j : ¬ (j.val - 2 < r.val) := by omega
              simp only [hr, ↓reduceDIte, hge_j] at hpt
              have hj_eq : (⟨j.val - 2 + 2, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
              rw [hj_eq] at hpt
              change p₁ j - (k + 1) = p₂ j - (k + 1) at hpt
              have h1gt : p₁ ⟨r.val + 1, hr⟩ < p₁ j :=
                p₁.strictMono (show r.val + 1 < j.val by omega)
              have h2gt : p₂ ⟨r.val + 1, hr⟩ < p₂ j :=
                p₂.strictMono (show r.val + 1 < j.val by omega)
              omega
        · by_cases hjr : j.val = r.val
          · have hj_eq : j = r := Fin.ext hjr
            rw [hj_eq]
            have hnext1 : nextPos n d p₁ r = n := by unfold nextPos; simp [hr]
            have hnext2 : nextPos n d p₂ r = n := by unfold nextPos; simp [hr]
            have h1lt : p₁ r < n := Finset.mem_range.mp (hsub1 (Finset.orderEmbOfFin_mem _ hc1 r))
            have h2lt : p₂ r < n := Finset.mem_range.mp (hsub2 (Finset.orderEmbOfFin_mem _ hc2 r))
            dsimp only [gapLen] at hgap1' hgap2'
            rw [hnext1] at hgap1'
            rw [hnext2] at hgap2'
            omega
          · have hpt := congrFun hg_eq ⟨j.val - 1, by omega⟩
            dsimp only [gFun] at hpt
            simp only [hr, ↓reduceDIte] at hpt
            have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
            rwa [hj_eq] at hpt
    have hins : insert 0 T₁ = insert 0 T₂ := by
      ext x
      have h1 : x ∈ insert 0 T₁ ↔ x ∈ Set.range p₁ := by
        rw [Finset.range_orderEmbOfFin]; rfl
      have h2 : x ∈ insert 0 T₂ ↔ x ∈ Set.range p₂ := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [h1, h2]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, (hp_eq j).symm.trans hj⟩,
        fun ⟨j, hj⟩ => ⟨j, (hp_eq j).trans hj⟩⟩
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp [h01, h02]
    · have h1 : x ∈ T₁ ↔ x ∈ insert 0 T₁ := by simp [hx0]
      have h2 : x ∈ T₂ ↔ x ∈ insert 0 T₂ := by simp [hx0]
      rw [h1, h2, hins]
  have hle : A.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hB : B.card ≤ Nat.choose (n - 2) (d - 2) := by
    dsimp only [B]
    rw [Finset.card_powersetCard, Nat.card_Ico]
    exact Nat.choose_le_choose (d - 2) (by omega)
  exact le_trans hle hB

/-- Summing `1 / L_r(T)` over all `(d - 1)`-subsets `T ⊆ {1, ..., n - 1}` with `L_r(T) ≥ 1` gives
at most `Nat.choose (n - 2) (d - 2) * harmonicSum n`. -/
private lemma sum_inv_gapLen_le {n d : ℕ} (hd : 2 ≤ d) (hdn : d < n) (r : Fin d) :
    (∑ T ∈ (Finset.Ico 1 n).powersetCard (d - 1),
      if h : (insert 0 T).card = d then
        let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
        if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
      else 0) ≤
      (Nat.choose (n - 2) (d - 2) : ℝ) * harmonicSum n := by
  classical
  let AllT : Finset (Finset ℕ) := (Finset.Ico 1 n).powersetCard (d - 1)
  have hcard_all : ∀ T ∈ AllT, (insert 0 T).card = d ∧ insert 0 T ⊆ Finset.range n := fun T hT => by
    have hmem := Finset.mem_powersetCard.mp hT
    have h0 : 0 ∉ T := fun h => by have := Finset.mem_Ico.mp (hmem.1 h); omega
    refine ⟨by rw [Finset.card_insert_of_notMem h0, hmem.2]; omega, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hmem.1 hxT)).2
  let valT : Finset ℕ → ℕ := fun T =>
    if h : (insert 0 T).card = d then gapLen n d ((insert 0 T).orderEmbOfFin h) r else 0
  have hsum_eq :
      (∑ T ∈ AllT,
        if h : (insert 0 T).card = d then
          let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
          if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
        else 0) =
      ∑ k ∈ Finset.Icc 1 (n - d),
        ((AllT.filter fun T => valT T = k).card : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
    have hrew : ∀ T ∈ AllT,
        (if h : (insert 0 T).card = d then
          let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
          if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
        else 0) =
        ∑ k ∈ Finset.Icc 1 (n - d), if valT T = k then (1 : ℝ) / (k : ℝ) else 0 := by
      intro T hT
      obtain ⟨hc, hsub⟩ := hcard_all T hT
      have hv : valT T = gapLen n d ((insert 0 T).orderEmbOfFin hc) r := by
        dsimp only [valT]; simp [hc]
      have hle : valT T ≤ n - d := by rw [hv]; exact gapLen_le_sub hsub hc r
      simp only [hc, ↓reduceDIte, ← hv]
      by_cases h1 : 1 ≤ valT T
      · simp only [h1, ↓reduceIte]
        rw [Finset.sum_ite_eq]
        have hmem : valT T ∈ Finset.Icc 1 (n - d) := Finset.mem_Icc.mpr ⟨h1, hle⟩
        simp [hmem]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hne : valT T ≠ k := by omega
        simp [hne]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  calc ∑ k ∈ Finset.Icc 1 (n - d),
          ((AllT.filter fun T => valT T = k).card : ℝ) * ((1 : ℝ) / (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 (n - d), (Nat.choose (n - 2) (d - 2) : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hfilt : (AllT.filter fun T => valT T = k) =
            (AllT.filter fun T =>
              ∃ h : (insert 0 T).card = d, gapLen n d ((insert 0 T).orderEmbOfFin h) r = k) := by
          ext T
          simp only [Finset.mem_filter]
          refine and_congr_right fun hT => ?_
          obtain ⟨hc, _⟩ := hcard_all T hT
          simp only [valT, hc, ↓reduceDIte, exists_true_left]
        have hcle : (AllT.filter fun T => valT T = k).card ≤ Nat.choose (n - 2) (d - 2) := by
          rw [hfilt]
          exact card_powersetCard_gapLen_eq_le hd hdn r hk1 hk2
        have hcle_r : ((AllT.filter fun T => valT T = k).card : ℝ) ≤
            (Nat.choose (n - 2) (d - 2) : ℝ) := by exact_mod_cast hcle
        exact mul_le_mul_of_nonneg_right hcle_r (by positivity)
    _ = (Nat.choose (n - 2) (d - 2) : ℝ) * ∑ k ∈ Finset.Icc 1 (n - d), (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.mul_sum]
    _ = (Nat.choose (n - 2) (d - 2) : ℝ) * harmonicSum (n - d) := by
        congr 1
        unfold harmonicSum
        have hbij : ∑ k ∈ Finset.Icc 1 (n - d), (1 : ℝ) / (k : ℝ) =
            ∑ i ∈ Finset.range (n - d), (1 : ℝ) / ((i : ℝ) + 1) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk
            have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              rw [Nat.cast_sub hk.1]; simp
            rw [hk_cast]
        exact hbij
    _ ≤ (Nat.choose (n - 2) (d - 2) : ℝ) * harmonicSum n :=
        mul_le_mul_of_nonneg_left (harmonicSum_mono (Nat.sub_le n d)) (by positivity)

/-- Exact cardinality of the set of permutations `π ∈ S_n` fixing `0` and placing the `U`-steps
at a prescribed `d`-element set `S ⊆ {0, ..., n - 1}` containing `0`: `(d - 1)! * (n - d)!`. -/
private lemma card_fixZero_of_eq_posSet {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (S : Finset ℕ) (hsub : S ⊆ Finset.range n) (h0 : 0 ∈ S) (hcard : S.card = d) :
    Nat.card {π : Equiv.Perm (Fin n) //
      π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S} =
      Nat.factorial (d - 1) * Nat.factorial (n - d) := by
  classical
  let z0 : Fin n := ⟨0, by omega⟩
  let PosAllU : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val ∈ S
  let PosU : Finset (Fin n) := PosAllU.erase z0
  let PosD : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val ∉ S
  let ValAllU : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < d
  let ValU : Finset (Fin n) := ValAllU.erase z0
  let ValD : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d ≤ i.val
  have hPosAllU_card : PosAllU.card = d := by
    have him : PosAllU.image Fin.val = S := by
      ext x
      simp only [Finset.mem_image, PosAllU, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx; exact ⟨⟨x, Finset.mem_range.mp (hsub hx)⟩, hx, rfl⟩
    rw [← hcard, ← him, Finset.card_image_of_injective _ Fin.val_injective]
  have hz0_PosAllU : z0 ∈ PosAllU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  have hPosU_card : PosU.card = d - 1 := by
    rw [Finset.card_erase_of_mem hz0_PosAllU, hPosAllU_card]
  have hPosD_card : PosD.card = n - d := by
    have hdisj : Disjoint PosAllU PosD := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : PosAllU ∪ PosD = Finset.univ := by
      ext k; simp only [PosAllU, PosD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hPosAllU_card] at htot
    omega
  have hValAllU_card : ValAllU.card = d := by
    have him : ValAllU.image Fin.val = Finset.range d := by
      ext x
      simp only [Finset.mem_image, ValAllU, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [← Finset.card_range d, ← him, Finset.card_image_of_injective _ Fin.val_injective]
  have hz0_ValAllU : z0 ∈ ValAllU :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [z0]; omega⟩
  have hValU_card : ValU.card = d - 1 := by
    rw [Finset.card_erase_of_mem hz0_ValAllU, hValAllU_card]
  have hValD_card : ValD.card = n - d := by
    have hdisj : Disjoint ValAllU ValD := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : ValAllU ∪ ValD = Finset.univ := by
      ext k; simp only [ValAllU, ValD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact lt_or_ge k.val d
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hValAllU_card] at htot
    omega
  let Ω := {π : Equiv.Perm (Fin n) // π z0 = z0 ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S}
  let eΩ : Ω ≃ (PosU ≃ ValU) × (PosD ≃ ValD) :=
    { toFun := fun ⟨π, hπ0, hπS⟩ =>
        ( { toFun := fun ⟨k, hk⟩ => ⟨π k, Finset.mem_erase.mpr ⟨fun h =>
              (Finset.mem_erase.mp hk).1 (π.injective (h.trans hπ0.symm)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hπS k).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2⟩⟩⟩
            invFun := fun ⟨i, hi⟩ => ⟨π⁻¹ i, Finset.mem_erase.mpr ⟨fun h =>
              (Finset.mem_erase.mp hi).1 (by
                have h1 := congrArg π h
                rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hπ0] at h1
                exact h1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hπS (π⁻¹ i)).mp (by
                  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                  exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)⟩⟩⟩
            left_inv := fun ⟨k, _⟩ => Subtype.ext (π.symm_apply_apply k)
            right_inv := fun ⟨i, _⟩ => Subtype.ext (π.apply_symm_apply i) },
          { toFun := fun ⟨k, hk⟩ => ⟨π k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_lt.mp fun hlt => (Finset.mem_filter.mp hk).2 ((hπS k).mp hlt)⟩⟩
            invFun := fun ⟨i, hi⟩ => ⟨π⁻¹ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun hmem => not_lt.mpr (Finset.mem_filter.mp hi).2 (by
                have h := (hπS (π⁻¹ i)).mpr hmem
                rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h)⟩⟩
            left_inv := fun ⟨k, _⟩ => Subtype.ext (π.symm_apply_apply k)
            right_inv := fun ⟨i, _⟩ => Subtype.ext (π.apply_symm_apply i) } )
      invFun := fun ⟨eU, eD⟩ =>
        let f : Fin n → Fin n := fun k =>
          if h0k : k = z0 then z0
          else if hkU : k ∈ PosU then (eU ⟨k, hkU⟩).val
          else (eD ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem =>
            hkU (Finset.mem_erase.mpr ⟨h0k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)⟩⟩).val
        let g : Fin n → Fin n := fun i =>
          if h0i : i = z0 then z0
          else if hiU : i ∈ ValU then (eU.symm ⟨i, hiU⟩).val
          else (eD.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp fun hlt =>
            hiU (Finset.mem_erase.mpr ⟨h0i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)⟩⟩).val
        ⟨{ toFun := f
           invFun := g
           left_inv := fun k => by
             dsimp only [f, g]
             by_cases h0k : k = z0
             · simp [h0k]
             · by_cases hkU : k ∈ PosU
               · have hmem := (eU ⟨k, hkU⟩).property
                 have hne0 : (eU ⟨k, hkU⟩).val ≠ z0 := (Finset.mem_erase.mp hmem).1
                 simp only [h0k, ↓reduceDIte, hkU, hne0, hmem, Subtype.coe_eta,
                   Equiv.symm_apply_apply]
               · have hkD : k ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem =>
                   hkU (Finset.mem_erase.mpr ⟨h0k,
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)⟩
                 have hmem := (eD ⟨k, hkD⟩).property
                 have hge : d ≤ (eD ⟨k, hkD⟩).val.val := (Finset.mem_filter.mp hmem).2
                 have hne0 : (eD ⟨k, hkD⟩).val ≠ z0 := fun h => by
                   have := congrArg Fin.val h; dsimp only [z0] at this; omega
                 have hnotU : (eD ⟨k, hkD⟩).val ∉ ValU := fun h => by
                   have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; omega
                 simp only [h0k, ↓reduceDIte, hkU, hne0, hnotU, Subtype.coe_eta,
                   Equiv.symm_apply_apply]
           right_inv := fun i => by
             dsimp only [f, g]
             by_cases h0i : i = z0
             · simp [h0i]
             · by_cases hiU : i ∈ ValU
               · have hmem := (eU.symm ⟨i, hiU⟩).property
                 have hne0 : (eU.symm ⟨i, hiU⟩).val ≠ z0 := (Finset.mem_erase.mp hmem).1
                 simp only [h0i, ↓reduceDIte, hiU, hne0, hmem, Subtype.coe_eta,
                   Equiv.apply_symm_apply]
               · have hiD : i ∈ ValD :=
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp fun hlt =>
                   hiU (Finset.mem_erase.mpr ⟨h0i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)⟩
                 have hmem := (eD.symm ⟨i, hiD⟩).property
                 have hnotS : (eD.symm ⟨i, hiD⟩).val.val ∉ S := (Finset.mem_filter.mp hmem).2
                 have hne0 : (eD.symm ⟨i, hiD⟩).val ≠ z0 := fun h => hnotS (by rw [h]; exact h0)
                 have hnotU : (eD.symm ⟨i, hiD⟩).val ∉ PosU := fun h =>
                   hnotS (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
                 simp only [h0i, ↓reduceDIte, hiU, hne0, hnotU, Subtype.coe_eta,
                   Equiv.apply_symm_apply] },
         ⟨by dsimp only [Equiv.coe_fn_mk, f]; simp, fun k => by
           dsimp only [Equiv.coe_fn_mk, f]
           by_cases h0k : k = z0
           · subst h0k; simp [z0, h0]; omega
           · by_cases hkU : k ∈ PosU
             · simp only [h0k, ↓reduceDIte, hkU]
               have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (eU ⟨k, hkU⟩).property).2).2
               have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hkU).2).2
               exact ⟨fun _ => h2, fun _ => h1⟩
             · simp only [h0k, ↓reduceDIte, hkU]
               have hkD : k ∈ PosD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem =>
                 hkU (Finset.mem_erase.mpr ⟨h0k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)⟩
               have h1 := (Finset.mem_filter.mp (eD ⟨k, hkD⟩).property).2
               have h2 := (Finset.mem_filter.mp hkD).2
               exact ⟨fun hlt => by omega, fun hmem => absurd hmem h2⟩⟩⟩
      left_inv := fun ⟨π, hπ0, hπS⟩ => by
        apply Subtype.ext; ext k
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with h0k hkU
        · rw [h0k, hπ0]
        · rfl
        · rfl
      right_inv := fun ⟨eU, eD⟩ => by
        apply Prod.ext
        · apply Equiv.ext; rintro ⟨k, hk⟩; apply Subtype.ext
          have hne0 : k ≠ z0 := (Finset.mem_erase.mp hk).1
          change (if h0k : k = z0 then z0
            else if hkU : k ∈ PosU then (eU ⟨k, hkU⟩).val else _) = (eU ⟨k, hk⟩).val
          simp only [hne0, ↓reduceDIte, hk]
        · apply Equiv.ext; rintro ⟨k, hk⟩; apply Subtype.ext
          have hnotS : k.val ∉ S := (Finset.mem_filter.mp hk).2
          have hne0 : k ≠ z0 := fun h => hnotS (by rw [h]; exact h0)
          have hnotU : k ∉ PosU := fun h =>
            hnotS (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
          change (if h0k : k = z0 then z0
            else if hkU : k ∈ PosU then (eU ⟨k, hkU⟩).val
            else (eD ⟨k, _⟩).val) = (eD ⟨k, hk⟩).val
          simp only [hne0, ↓reduceDIte, hnotU] }
  have hcard_equiv : ∀ {α β : Type} [Fintype α] [Fintype β] {k : ℕ},
      Fintype.card α = k → Fintype.card β = k → Nat.card (α ≃ β) = Nat.factorial k := by
    intro α β _ _ k hα hβ
    let eα : α ≃ Fin k := Fintype.equivOfCardEq (by simp [hα])
    let eβ : β ≃ Fin k := Fintype.equivOfCardEq (by simp [hβ])
    rw [Nat.card_congr (Equiv.equivCongr eα eβ), Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  have hΩ_card : Nat.card Ω = Nat.factorial (d - 1) * Nat.factorial (n - d) := by
    rw [Nat.card_congr eΩ, Nat.card_prod]
    rw [hcard_equiv (α := PosU) (β := ValU) (by rw [Fintype.card_coe, hPosU_card])
        (by rw [Fintype.card_coe, hValU_card]),
      hcard_equiv (α := PosD) (β := ValD) (by rw [Fintype.card_coe, hPosD_card])
        (by rw [Fintype.card_coe, hValD_card])]
  exact hΩ_card

namespace StepList

/-- Cyclic-shift factorization for any rotation-invariant predicate `Q` on `S_{m + 1}`:
`|{π : π 0 = 0 ∧ Q π}| * (m + 1) = |{π : Q π}|`. -/
private lemma card_fixZero_mul_eq {m : ℕ} (Q : Equiv.Perm (Fin (m + 1)) → Prop)
    (hQ : ∀ (π : Equiv.Perm (Fin (m + 1))) (r : Fin (m + 1)),
      Q (π * dihedralHom m (.r r)) ↔ Q π) :
    Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ Q π} * (m + 1) =
      Nat.card {π : Equiv.Perm (Fin (m + 1)) // Q π} := by
  have hmul_neg : ∀ r : Fin (m + 1),
      dihedralHom m (.r r) * dihedralHom m (.r (-r)) = 1 := fun r =>
    Equiv.ext fun i => by change (i + (-r)) + r = i; abel
  have hneg_mul : ∀ r : Fin (m + 1),
      dihedralHom m (.r (-r)) * dihedralHom m (.r r) = 1 := fun r =>
    Equiv.ext fun i => by change (i + r) + (-r) = i; abel
  have hfix0 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (π * dihedralHom m (.r (π⁻¹ 0))) 0 = 0 := fun π => by
    change π ((0 : Fin (m + 1)) + π⁻¹ 0) = 0
    rw [zero_add]; simp [Equiv.Perm.inv_def]
  let e : {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ Q π} × Fin (m + 1) ≃
      {π : Equiv.Perm (Fin (m + 1)) // Q π} :=
    { toFun := fun ⟨⟨π, _, hπQ⟩, r⟩ =>
        ⟨π * dihedralHom m (.r (-r)), (hQ π (-r)).mpr hπQ⟩
      invFun := fun ⟨π, hπQ⟩ =>
        (⟨π * dihedralHom m (.r (π⁻¹ 0)), hfix0 π, (hQ π (π⁻¹ 0)).mpr hπQ⟩, π⁻¹ 0)
      left_inv := fun ⟨⟨π, hπ0, _⟩, r⟩ => by
        have hinv0 : (π * dihedralHom m (.r (-r)))⁻¹ 0 = r := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          symm
          change π (r + (-r)) = 0
          rw [add_neg_cancel, hπ0]
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [hinv0, mul_assoc, hneg_mul, mul_one]
        · exact hinv0
      right_inv := fun ⟨π, _⟩ => by
        apply Subtype.ext
        dsimp only
        rw [mul_assoc, hmul_neg, mul_one] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin]

/-- By cyclic-shift invariance, `s.treatProb` equals the fraction of `π ∈ S_{m+1}` with `π 0 = 0`
that yield a simple walk. -/
private lemma treatProb_eq_fixZero {m : ℕ} (s : StepList (m + 1)) :
    s.treatProb =
      (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ s.IsSimpleWalk π} : ℝ) /
        (Nat.factorial m : ℝ) := by
  have hQ : ∀ (π : Equiv.Perm (Fin (m + 1))) (r : Fin (m + 1)),
      s.IsSimpleWalk (π * dihedralHom m (.r r)) ↔ s.IsSimpleWalk π := fun π r =>
    s.isSimpleWalk_comp_dihedral π (by rw [← range_dihedralHom m]; exact ⟨.r r, rfl⟩)
  have hcard := card_fixZero_mul_eq (fun π => s.IsSimpleWalk π) hQ
  unfold treatProb
  rw [← hcard, Nat.factorial_succ]
  push_cast
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm1]

/-- Union bound on `HasAdjUp d` among permutations fixing `0`, via `card_perm_cycAdj`. -/
private lemma card_fixZero_hasAdjUp_le {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (hdn : d < m + 1) :
    (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ HasAdjUp d π} : ℝ) ≤
      ((d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ))) * (Nat.factorial m : ℝ) := by
  classical
  have hQ : ∀ (π : Equiv.Perm (Fin (m + 1))) (r : Fin (m + 1)),
      HasAdjUp d (π * dihedralHom m (.r r)) ↔ HasAdjUp d π := by
    intro π r
    have hrot : ∀ k : Fin (m + 1), finRotate (m + 1) k + r = finRotate (m + 1) (k + r) :=
      fun k => by rw [finRotate_apply, finRotate_apply]; abel
    constructor
    · rintro ⟨k, h1, h2⟩
      refine ⟨k + r, h1, ?_⟩
      change (π (finRotate (m + 1) k + r)).val < d at h2
      rwa [hrot k] at h2
    · rintro ⟨k, h1, h2⟩
      refine ⟨k - r, ?_, ?_⟩
      · change (π ((k - r) + r)).val < d; rwa [sub_add_cancel]
      · change (π (finRotate (m + 1) (k - r) + r)).val < d
        rw [hrot (k - r), sub_add_cancel]; exact h2
  have hmul := card_fixZero_mul_eq (HasAdjUp d) hQ
  -- Bound `Nat.card {π // HasAdjUp d π}` over unordered pairs `a < b < d`.
  let Pairs : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val
  have hPairs_card : 2 * Pairs.card = d * (d - 1) := by
    let PairsRev : Finset (Fin d × Fin d) :=
      Finset.univ.filter fun p : Fin d × Fin d => p.2.val < p.1.val
    have hdisj : Disjoint Pairs PairsRev := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Pairs ∪ PairsRev = (Finset.univ : Finset (Fin d)).offDiag := by
      ext ⟨a, b⟩
      simp only [Pairs, PairsRev, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      omega
    have heq_card : Pairs.card = PairsRev.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Pairs, PairsRev, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Pairs, PairsRev, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one,
      ← heq_card] at htot
    omega
  let AdjSet (p : Fin d × Fin d) : Finset (Equiv.Perm (Fin (m + 1))) :=
    let a : Fin (m + 1) := ⟨p.1.val, by omega⟩
    let b : Fin (m + 1) := ⟨p.2.val, by omega⟩
    Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      π⁻¹ b = cyclicShift (m + 1) (π⁻¹ a) ∨ π⁻¹ a = cyclicShift (m + 1) (π⁻¹ b)
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => HasAdjUp d π) ⊆
      Pairs.biUnion AdjSet := by
    intro π hπ
    obtain ⟨k, h1, h2⟩ := (Finset.mem_filter.mp hπ).2
    have hrot_ne : finRotate (m + 1) k ≠ k := by
      intro heq
      rw [finRotate_apply] at heq
      have h10 : (1 : Fin (m + 1)) = 0 := by
        have := congrArg (· - k) heq
        simpa [add_sub_cancel_left] using this
      have h1v := congrArg Fin.val h10
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1v
      omega
    have hval_ne : (π k).val ≠ (π (finRotate (m + 1) k)).val :=
      fun h => hrot_ne (π.injective (Fin.ext h)).symm
    have hinv_eq : π⁻¹ (π (finRotate (m + 1) k)) = cyclicShift (m + 1) (π⁻¹ (π k)) := by
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, cyclicShift]
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨(⟨(π k).val, h1⟩, ⟨(π (finRotate (m + 1) k)).val, h2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
      simpa only [Fin.eta] using hinv_eq
    · refine Finset.mem_biUnion.mpr ⟨(⟨(π (finRotate (m + 1) k)).val, h2⟩, ⟨(π k).val, h1⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
      simpa only [Fin.eta] using hinv_eq
  have htot_le : (Nat.card {π : Equiv.Perm (Fin (m + 1)) // HasAdjUp d π} : ℝ) ≤
      ((d : ℝ) * ((d : ℝ) - 1) / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ) := by
    have hcard_le : Nat.card {π : Equiv.Perm (Fin (m + 1)) // HasAdjUp d π} ≤
        ∑ p ∈ Pairs, (AdjSet p).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcard_le_r : (Nat.card {π : Equiv.Perm (Fin (m + 1)) // HasAdjUp d π} : ℝ) ≤
        ∑ p ∈ Pairs, ((AdjSet p).card : ℝ) := by exact_mod_cast hcard_le
    have hterm : ∀ p ∈ Pairs, ((AdjSet p).card : ℝ) =
        (2 / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ) := by
      intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      have hab : (⟨p.1.val, by omega⟩ : Fin (m + 1)) ≠ ⟨p.2.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hc := card_perm_cycAdj (n := m + 1) (by omega) hab
      have hcast_m : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
      rw [hcast_m] at hc
      have hfac_ne : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by positivity
      have heq : ((AdjSet p).card : ℝ) =
          (Nat.card {π : Equiv.Perm (Fin (m + 1)) //
            π⁻¹ ⟨p.2.val, by omega⟩ = cyclicShift (m + 1) (π⁻¹ ⟨p.1.val, by omega⟩) ∨
            π⁻¹ ⟨p.1.val, by omega⟩ = cyclicShift (m + 1) (π⁻¹ ⟨p.2.val, by omega⟩)} : ℝ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [heq, ← hc, div_mul_cancel₀ _ hfac_ne]
    calc (Nat.card {π : Equiv.Perm (Fin (m + 1)) // HasAdjUp d π} : ℝ)
        ≤ ∑ p ∈ Pairs, ((AdjSet p).card : ℝ) := hcard_le_r
      _ = ∑ _p ∈ Pairs, ((2 / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ)) :=
          Finset.sum_congr rfl hterm
      _ = (Pairs.card : ℝ) * ((2 / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * (Pairs.card : ℝ)) / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ) := by ring
      _ = ((d : ℝ) * ((d : ℝ) - 1) / (m : ℝ)) * (Nat.factorial (m + 1) : ℝ) := by
          have h2p : (2 * (Pairs.card : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) := by
            have hcast : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            rw [← hcast]
            exact_mod_cast hPairs_card
          rw [h2p]
  have hmul_r : (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ HasAdjUp d π} : ℝ) *
      ((m : ℝ) + 1) = (Nat.card {π : Equiv.Perm (Fin (m + 1)) // HasAdjUp d π} : ℝ) := by
    exact_mod_cast hmul
  rw [Nat.factorial_succ] at htot_le
  push_cast at htot_le
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ HasAdjUp d π} : ℝ) *
      ((m : ℝ) + 1) ≤
      (((d : ℝ) * ((d : ℝ) - 1) / (m : ℝ)) * (Nat.factorial m : ℝ)) * ((m : ℝ) + 1) := by
    linarith [htot_le, hmul_r]
  exact le_of_mul_le_mul_right h1 hm1_pos

/-- Difference of two waypoints as the sum of steps in `[a, b)`. -/
private lemma waypoint_sub_eq_sum_Ico {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {a b : ℕ} (hab : a ≤ b) :
    s.waypoint π b - s.waypoint π a =
      ∑ x : Fin n with a ≤ x.val ∧ x.val < b, s.steps (π x) := by
  unfold waypoint
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => x.val < a)
      (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hun : (Finset.univ.filter fun x : Fin n => x.val < a) ∪
      (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b) =
      Finset.univ.filter fun x : Fin n => x.val < b := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hun, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Complement-arc waypoint difference using zero total sum: for `a ≤ b`,
`waypoint π a - waypoint π b = ∑_{x < a ∨ b ≤ x} s.steps (π x)`. -/
private lemma waypoint_sub_eq_sum_compl {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {a b : ℕ} (hab : a ≤ b) :
    s.waypoint π a - s.waypoint π b =
      ∑ x : Fin n with x.val < a ∨ b ≤ x.val, s.steps (π x) := by
  have htot : ∑ x : Fin n, s.steps (π x) = 0 :=
    (Equiv.sum_comp π s.steps).trans s.sum_eq_zero
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => x.val < a ∨ b ≤ x.val)
      (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hun : (Finset.univ.filter fun x : Fin n => x.val < a ∨ b ≤ x.val) ∪
      (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsum := Finset.sum_union hdisj (f := fun x : Fin n => s.steps (π x))
  rw [hun, htot, ← waypoint_sub_eq_sum_Ico s π hab] at hsum
  have h1 : (∑ x : Fin n with x.val < a ∨ b ≤ x.val, s.steps (π x)) +
      (s.waypoint π b - s.waypoint π a) = 0 := hsum.symm
  ext
  · have := congrArg Prod.fst h1; simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero] at this ⊢
    linarith
  · have := congrArg Prod.snd h1; simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero] at this ⊢
    linarith

/-- Unified wrap-around identity: `V(nextPos rPrev) = V(p r)` for all `r : Fin d`. -/
private lemma waypoint_nextPos_prev {n d : ℕ} (hd : 2 ≤ d) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (p : Fin d → ℕ) (hp0 : p ⟨0, by omega⟩ = 0) (r : Fin d) :
    s.waypoint π (nextPos n d p ((finRotate d)⁻¹ r)) = s.waypoint π (p r) := by
  have hval := val_finRotate_inv hd r
  unfold nextPos
  split_ifs with hlt
  · have hrpos : 0 < r.val := by
      by_contra h0; push Not at h0
      have hr0 : r.val = 0 := by omega
      simp only [hr0, ↓reduceIte] at hval
      omega
    have hr_eq : (⟨((finRotate d)⁻¹ r).val + 1, hlt⟩ : Fin d) = r := by
      apply Fin.ext; dsimp only; rw [hval]; simp [hrpos.ne']; omega
    rw [hr_eq]
  · have hr0 : r.val = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hval
      have hrlt : r.val < d := r.isLt
      omega
    have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr_eq, hp0, s.waypoint_self, s.waypoint_zero]

/-- **Case 1 (`r' = (finRotate d)⁻¹ r`)**: within `Ω(S)`, at most `(1 / L r') * |Ω(S)|`
permutations satisfy the strict upper-hull edge condition for `(B_r, A_{r'})`. -/
private lemma card_bad_sameRun_le {n d : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (s : StepList n) (S : Finset ℕ) (hsub : S ⊆ Finset.range n) (h0 : 0 ∈ S)
    (hcard : S.card = d) (hgap : ∀ j : Fin d, 1 ≤ gapLen n d (S.orderEmbOfFin hcard) j)
    (r : Fin d) :
    let p := S.orderEmbOfFin hcard
    let r' := (finRotate d)⁻¹ r
    (Nat.card {π : Equiv.Perm (Fin n) //
      (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧
      ∀ j : Fin n, j.val ≠ p r → j.val ≠ p r' + 1 →
        det2 (s.waypoint π (p r' + 1) - s.waypoint π (p r))
          (s.waypoint π j.val - s.waypoint π (p r)) < 0} : ℝ) ≤
      (1 / (gapLen n d p r' : ℝ)) *
        (Nat.card {π : Equiv.Perm (Fin n) //
          π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S} : ℝ) := by
  classical
  set p := S.orderEmbOfFin hcard
  let r' := (finRotate d)⁻¹ r
  let m : ℕ := gapLen n d p r'
  have hm1 : 1 ≤ m := hgap r'
  have hpr'_lt : p r' < n := Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem S hcard r'))
  have hnext_le : nextPos n d p r' ≤ n := by
    unfold nextPos; split_ifs with h
    · exact (Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem S hcard ⟨r'.val + 1, h⟩))).le
    · exact le_rfl
  have hp0 : p ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq (by omega) hcard h0
  have hpr'_add_m : p r' + 1 + m = nextPos n d p r' := by
    have hm1' : 1 ≤ nextPos n d p r' - p r' - 1 := hm1
    dsimp only [m, gapLen]; omega
  let φ : Fin m ↪ Fin n :=
    { toFun := fun i => ⟨p r' + 1 + i.val, by omega⟩
      inj' := fun i j hij => Fin.ext (by have := congrArg Fin.val hij; dsimp only at this; omega) }
  have hφ_val : ∀ i : Fin m, (φ i).val = p r' + 1 + i.val := fun _ => rfl
  have hφ_notS : ∀ i : Fin m, (φ i).val ∉ S := fun i =>
    not_mem_of_between_orderEmb hcard r'
      (by change p r' < (φ i).val; rw [hφ_val]; omega)
      (by change (φ i).val < nextPos n d p r'; rw [hφ_val]; omega)
  let Ω := {π : Equiv.Perm (Fin n) //
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S}
  let Good (π : Equiv.Perm (Fin n)) : Prop :=
    ∀ j : Fin n, j.val ≠ p r → j.val ≠ p r' + 1 →
      det2 (s.waypoint π (p r' + 1) - s.waypoint π (p r))
        (s.waypoint π j.val - s.waypoint π (p r)) < 0
  have hact_mem : ∀ (π : Ω) (σ : Equiv.Perm (Fin m)),
      (π.val * permOnEmbed φ σ) ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ k : Fin n, ((π.val * permOnEmbed φ σ) k).val < d ↔ k.val ∈ S := by
    intro π σ
    constructor
    · change π.val (permOnEmbed φ σ ⟨0, by omega⟩) = ⟨0, by omega⟩
      have hne0 : ∀ i : Fin m, φ i ≠ ⟨0, by omega⟩ := fun i h => by
        have hv := congrArg Fin.val h; rw [hφ_val] at hv; dsimp only at hv; omega
      rw [permOnEmbed_apply_not_mem φ σ _ hne0, π.property.1]
    · intro k
      change (π.val (permOnEmbed φ σ k)).val < d ↔ k.val ∈ S
      rw [π.property.2]
      by_cases hex : ∃ i : Fin m, φ i = k
      · obtain ⟨i, rfl⟩ := hex
        rw [permOnEmbed_apply_mem]
        exact ⟨fun h => absurd h (hφ_notS (σ i)), fun h => absurd h (hφ_notS i)⟩
      · push Not at hex
        rw [permOnEmbed_apply_not_mem φ σ k hex]
  let act (σ : Equiv.Perm (Fin m)) : Ω ≃ Ω :=
    { toFun := fun π => ⟨π.val * permOnEmbed φ σ, hact_mem π σ⟩
      invFun := fun π => ⟨π.val * permOnEmbed φ σ⁻¹, hact_mem π σ⁻¹⟩
      left_inv := fun π => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change π.val (permOnEmbed φ σ (permOnEmbed φ σ⁻¹ x)) = π.val x
        by_cases hex : ∃ i : Fin m, φ i = x
        · obtain ⟨i, rfl⟩ := hex
          rw [permOnEmbed_apply_mem, permOnEmbed_apply_mem, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply]
        · push Not at hex
          rw [permOnEmbed_apply_not_mem _ _ _ hex, permOnEmbed_apply_not_mem _ _ _ hex]
      right_inv := fun π => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change π.val (permOnEmbed φ σ⁻¹ (permOnEmbed φ σ x)) = π.val x
        by_cases hex : ∃ i : Fin m, φ i = x
        · obtain ⟨i, rfl⟩ := hex
          rw [permOnEmbed_apply_mem, permOnEmbed_apply_mem, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply]
        · push Not at hex
          rw [permOnEmbed_apply_not_mem _ _ _ hex, permOnEmbed_apply_not_mem _ _ _ hex] }
  -- Double-count over `(π, σ) ∈ Ω × S_m`.
  have hdouble :
      Nat.factorial m * Nat.card {π : Ω // Good π.val} =
        ∑ π : Ω, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card := by
    have hsum :
        (∑ π : Ω, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card) =
        ∑ σ : Equiv.Perm (Fin m), ∑ π : Ω, if Good (act σ π).val then 1 else 0 := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hsum]
    have hinner : ∀ σ : Equiv.Perm (Fin m),
        (∑ π : Ω, if Good (act σ π).val then 1 else 0) = Nat.card {π : Ω // Good π.val} := by
      intro σ
      have hcomp := Equiv.sum_comp (act σ) (fun π : Ω => if Good π.val then 1 else 0)
      rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
  -- For each fixed `π : Ω`, apply `card_cycle_neg_le` to `z i := det2 w (s.steps (π (φ i)))`.
  have hfiber : ∀ π : Ω,
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card : ℝ) ≤
        (1 / (m : ℝ)) * (Nat.factorial m : ℝ) := by
    intro π
    let Wrun : Plane := ∑ i : Fin m, s.steps (π.val (φ i))
    let w : Plane := -Wrun
    let z : Fin m → ℝ := fun i => det2 w (s.steps (π.val (φ i)))
    have hz_sum : ∑ i : Fin m, z i = 0 := by
      change ∑ i : Fin m, det2Linear w (s.steps (π.val (φ i))) = 0
      rw [← map_sum]
      change det2 (-Wrun) Wrun = 0
      rw [det2_neg_left, det2_self, neg_zero]
    have hw_eq : ∀ σ : Equiv.Perm (Fin m),
        s.waypoint (act σ π).val (p r' + 1) - s.waypoint (act σ π).val (p r) = w := by
      intro σ
      rw [← waypoint_nextPos_prev hd s (act σ π).val p hp0 r]
      change s.waypoint (act σ π).val (p r' + 1) - s.waypoint (act σ π).val (nextPos n d p r') = w
      have hsub_run := waypoint_sub_eq_sum_Ico s (act σ π).val
        (a := p r' + 1) (b := nextPos n d p r')
        (by omega)
      have hsum_run : ∑ x : Fin n with p r' + 1 ≤ x.val ∧ x.val < nextPos n d p r',
          s.steps ((act σ π).val x) = Wrun := by
        have hbij : ∑ x : Fin n with p r' + 1 ≤ x.val ∧ x.val < nextPos n d p r',
            s.steps ((act σ π).val x) = ∑ i : Fin m, s.steps ((act σ π).val (φ i)) := by
          symm
          refine Finset.sum_bij (fun i _ => φ i) ?_ ?_ ?_ ?_
          · intro i _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_val]
            omega
          · intro i₁ _ i₂ _ h; exact φ.injective h
          · intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            refine ⟨⟨x.val - (p r' + 1), by omega⟩, Finset.mem_univ _,
              Fin.ext (by rw [hφ_val]; dsimp only; omega)⟩
          · intro _ _; rfl
        rw [hbij]
        have hpt : ∀ i : Fin m, s.steps ((act σ π).val (φ i)) = s.steps (π.val (φ (σ i))) :=
          fun i => by change s.steps (π.val (permOnEmbed φ σ (φ i))) = _; rw [permOnEmbed_apply_mem]
        rw [Finset.sum_congr rfl fun i _ => hpt i]
        exact Equiv.sum_comp σ (fun i : Fin m => s.steps (π.val (φ i)))
      rw [hsum_run] at hsub_run
      dsimp only [w]
      rw [← hsub_run]; abel
    have hsub_set : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val) ⊆
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
          ∀ j : ℕ, 0 < j → j < m → (∑ i : Fin m with i.val < j, z (σ i)) < 0) := by
      intro σ hσ
      have hG : Good (act σ π).val := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj0 hjm => ?_⟩
      let vj : Fin n := ⟨p r' + 1 + j, by omega⟩
      have hvj_notS : vj.val ∉ S :=
        not_mem_of_between_orderEmb hcard r'
          (by change p r' < p r' + 1 + j; omega)
          (by change p r' + 1 + j < nextPos n d p r'; omega)
      have hvj_ne_r : vj.val ≠ p r := fun h =>
        hvj_notS (h ▸ Finset.orderEmbOfFin_mem S hcard r)
      have hvj_ne_r' : vj.val ≠ p r' + 1 := by dsimp only [vj]; omega
      have hdet := hG vj hvj_ne_r hvj_ne_r'
      rw [hw_eq σ] at hdet
      have hdiff : s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r' + 1) =
          ∑ i : Fin m with i.val < j, s.steps (π.val (φ (σ i))) := by
        rw [waypoint_sub_eq_sum_Ico s (act σ π).val (by dsimp only [vj]; omega)]
        symm
        refine Finset.sum_bij (fun i _ => φ i) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_val, vj]
          omega
        · intro i₁ _ i₂ _ h; exact φ.injective h
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine ⟨⟨x.val - (p r' + 1), by dsimp only [vj] at hx'; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [vj] at hx' ⊢; omega⟩,
            Fin.ext (by rw [hφ_val]; dsimp only; omega)⟩
        · intro i _
          change s.steps (π.val (φ (σ i))) = s.steps (π.val (permOnEmbed φ σ (φ i)))
          rw [permOnEmbed_apply_mem]
      have hdet_eq : ∑ i : Fin m with i.val < j, z (σ i) =
          det2 w (s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r)) := by
        have hsum_z : ∑ i : Fin m with i.val < j, z (σ i) =
            det2 w (s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r' + 1)) := by
          rw [hdiff]
          change ∑ i ∈ _, det2Linear w (s.steps (π.val (φ (σ i)))) = det2Linear w _
          rw [map_sum]
        rw [hsum_z]
        have hdecomp : s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r) =
            (s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r' + 1)) + w := by
          rw [← hw_eq σ]; abel
        rw [hdecomp, det2_add_right, det2_self, add_zero]
      rw [hdet_eq]
      exact hdet
    have hcard_le : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card ≤
        Nat.card {σ : Equiv.Perm (Fin m) //
          ∀ j : ℕ, 0 < j → j < m → (∑ i : Fin m with i.val < j, z (σ i)) < 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_le_card hsub_set
    have hcard_le_r : ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        Good (act σ π).val).card : ℝ) ≤
        (Nat.card {σ : Equiv.Perm (Fin m) //
          ∀ j : ℕ, 0 < j → j < m → (∑ i : Fin m with i.val < j, z (σ i)) < 0} : ℝ) := by
      exact_mod_cast hcard_le
    exact le_trans hcard_le_r (card_cycle_neg_le hm1 z hz_sum)
  have hcast_d : (Nat.factorial m : ℝ) * (Nat.card {π : Ω // Good π.val} : ℝ) =
      ∑ π : Ω,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card : ℝ) := by
    exact_mod_cast hdouble
  have hsum_le : (Nat.factorial m : ℝ) * (Nat.card {π : Ω // Good π.val} : ℝ) ≤
      (Nat.factorial m : ℝ) * ((1 / (m : ℝ)) * (Nat.card Ω : ℝ)) := by
    rw [hcast_d]
    calc ∑ π : Ω, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            Good (act σ π).val).card : ℝ)
        ≤ ∑ _π : Ω, ((1 / (m : ℝ)) * (Nat.factorial m : ℝ)) :=
          Finset.sum_le_sum fun π _ => hfiber π
      _ = (Fintype.card Ω : ℝ) * ((1 / (m : ℝ)) * (Nat.factorial m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.factorial m : ℝ) * ((1 / (m : ℝ)) * (Nat.card Ω : ℝ)) := by
          rw [Nat.card_eq_fintype_card]; ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hle_Ω := le_of_mul_le_mul_left hsum_le hfac_pos
  have heq_sub : Nat.card {π : Equiv.Perm (Fin n) //
      (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧ Good π} =
      Nat.card {π : Ω // Good π.val} := by
    refine Nat.card_congr
      { toFun := fun ⟨π, h1, h2⟩ => ⟨⟨π, h1⟩, h2⟩
        invFun := fun ⟨⟨π, h1⟩, h2⟩ => ⟨π, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  dsimp only
  rw [heq_sub]
  exact hle_Ω

/-- **Case 2 (`r' ≠ (finRotate d)⁻¹ r`)**: within `Ω(S)`, at most
`(1 / L rPrev + 1 / L r') * |Ω(S)|` permutations satisfy the strict upper-hull edge condition
for `(B_r, A_{r'})`, proved by applying `card_argmax_eq_le` to the concatenation of runs
`I(rPrev)` and `I(r')`. -/
private lemma card_bad_diffRun_le {n d : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (s : StepList n) (S : Finset ℕ) (hsub : S ⊆ Finset.range n) (h0 : 0 ∈ S)
    (hcard : S.card = d) (hgap : ∀ j : Fin d, 1 ≤ gapLen n d (S.orderEmbOfFin hcard) j)
    (r r' : Fin d) (hne : r' ≠ (finRotate d)⁻¹ r) :
    let p := S.orderEmbOfFin hcard
    let rPrev := (finRotate d)⁻¹ r
    (Nat.card {π : Equiv.Perm (Fin n) //
      (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧
      ∀ j : Fin n, j.val ≠ p r → j.val ≠ p r' + 1 →
        det2 (s.waypoint π (p r' + 1) - s.waypoint π (p r))
          (s.waypoint π j.val - s.waypoint π (p r)) < 0} : ℝ) ≤
      (1 / (gapLen n d p rPrev : ℝ) + 1 / (gapLen n d p r' : ℝ)) *
        (Nat.card {π : Equiv.Perm (Fin n) //
          π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S} : ℝ) := by
  classical
  set p := S.orderEmbOfFin hcard
  set rPrev := (finRotate d)⁻¹ r
  let k₁ : ℕ := gapLen n d p rPrev
  let k₂ : ℕ := gapLen n d p r'
  let m : ℕ := k₁ + k₂
  have hk₁1 : 1 ≤ k₁ := hgap rPrev
  have hk₂1 : 1 ≤ k₂ := hgap r'
  have hk₁m : k₁ < m := by omega
  have hp_lt : ∀ j : Fin d, p j < n := fun j =>
    Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem S hcard j))
  have hnext_le : ∀ j : Fin d, nextPos n d p j ≤ n := fun j => by
    unfold nextPos; split_ifs with h
    · exact (hp_lt ⟨j.val + 1, h⟩).le
    · exact le_rfl
  have hnext_prev_le : nextPos n d p rPrev ≤ n := hnext_le rPrev
  have hnext_r'_le : nextPos n d p r' ≤ n := hnext_le r'
  have hp0 : p ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq (by omega) hcard h0
  have hk1_eq : p rPrev + 1 + k₁ = nextPos n d p rPrev := by
    have hk₁1' : 1 ≤ nextPos n d p rPrev - p rPrev - 1 := hk₁1
    dsimp only [k₁, gapLen]; omega
  have hk2_eq : p r' + 1 + k₂ = nextPos n d p r' := by
    have hk₂1' : 1 ≤ nextPos n d p r' - p r' - 1 := hk₂1
    dsimp only [k₂, gapLen]; omega
  have hdisj_runs : ∀ a b : ℕ, a < k₁ → b < k₂ → p rPrev + 1 + a ≠ p r' + 1 + b := by
    intro a b ha hb heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hnext_r' : nextPos n d p r' = p ⟨r'.val + 1, by omega⟩ := by
        unfold nextPos; simp [show r'.val + 1 < d by omega]
      have hle : p ⟨r'.val + 1, by omega⟩ ≤ p rPrev :=
        p.monotone (show r'.val + 1 ≤ rPrev.val by omega)
      omega
    · have hnext_prev : nextPos n d p rPrev = p ⟨rPrev.val + 1, by omega⟩ := by
        unfold nextPos; simp [show rPrev.val + 1 < d by omega]
      have hle : p ⟨rPrev.val + 1, by omega⟩ ≤ p r' :=
        p.monotone (show rPrev.val + 1 ≤ r'.val by omega)
      omega
  let φ : Fin m ↪ Fin n :=
    { toFun := fun i =>
        if h : i.val < k₁ then ⟨p rPrev + 1 + i.val, by omega⟩
        else ⟨p r' + 1 + (i.val - k₁), by omega⟩
      inj' := fun i j hij => by
        have hv := congrArg Fin.val hij
        by_cases hi : i.val < k₁ <;> by_cases hj : j.val < k₁
        · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)
        · simp only [hi, hj, ↓reduceDIte] at hv
          exact absurd hv (hdisj_runs i.val (j.val - k₁) hi (by omega))
        · simp only [hi, hj, ↓reduceDIte] at hv
          exact absurd hv.symm (hdisj_runs j.val (i.val - k₁) hj (by omega))
        · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega) }
  have hφ_val : ∀ i : Fin m, (φ i).val =
      if i.val < k₁ then p rPrev + 1 + i.val else p r' + 1 + (i.val - k₁) := fun i => by
    change (if h : i.val < k₁ then (⟨p rPrev + 1 + i.val, by omega⟩ : Fin n)
      else ⟨p r' + 1 + (i.val - k₁), by omega⟩).val = _
    by_cases hi : i.val < k₁ <;> simp only [hi, ↓reduceDIte, ↓reduceIte]
  have hφ_notS : ∀ i : Fin m, (φ i).val ∉ S := fun i => by
    rw [hφ_val]
    by_cases hi : i.val < k₁
    · simp only [hi, ↓reduceIte]
      exact not_mem_of_between_orderEmb hcard rPrev
        (by change p rPrev < p rPrev + 1 + i.val; omega)
        (by change p rPrev + 1 + i.val < nextPos n d p rPrev; omega)
    · simp only [hi, ↓reduceIte]
      exact not_mem_of_between_orderEmb hcard r'
        (by change p r' < p r' + 1 + (i.val - k₁); omega)
        (by change p r' + 1 + (i.val - k₁) < nextPos n d p r'; omega)
  let Ω := {π : Equiv.Perm (Fin n) //
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S}
  let Good (π : Equiv.Perm (Fin n)) : Prop :=
    ∀ j : Fin n, j.val ≠ p r → j.val ≠ p r' + 1 →
      det2 (s.waypoint π (p r' + 1) - s.waypoint π (p r))
        (s.waypoint π j.val - s.waypoint π (p r)) < 0
  have hact_mem : ∀ (π : Ω) (σ : Equiv.Perm (Fin m)),
      (π.val * permOnEmbed φ σ) ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ k : Fin n, ((π.val * permOnEmbed φ σ) k).val < d ↔ k.val ∈ S := by
    intro π σ
    constructor
    · change π.val (permOnEmbed φ σ ⟨0, by omega⟩) = ⟨0, by omega⟩
      have hne0 : ∀ i : Fin m, φ i ≠ ⟨0, by omega⟩ := fun i h => hφ_notS i (by rw [h]; exact h0)
      rw [permOnEmbed_apply_not_mem φ σ _ hne0, π.property.1]
    · intro k
      change (π.val (permOnEmbed φ σ k)).val < d ↔ k.val ∈ S
      rw [π.property.2]
      by_cases hex : ∃ i : Fin m, φ i = k
      · obtain ⟨i, rfl⟩ := hex
        rw [permOnEmbed_apply_mem]
        exact ⟨fun h => absurd h (hφ_notS (σ i)), fun h => absurd h (hφ_notS i)⟩
      · push Not at hex
        rw [permOnEmbed_apply_not_mem φ σ k hex]
  let act (σ : Equiv.Perm (Fin m)) : Ω ≃ Ω :=
    { toFun := fun π => ⟨π.val * permOnEmbed φ σ, hact_mem π σ⟩
      invFun := fun π => ⟨π.val * permOnEmbed φ σ⁻¹, hact_mem π σ⁻¹⟩
      left_inv := fun π => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change π.val (permOnEmbed φ σ (permOnEmbed φ σ⁻¹ x)) = π.val x
        by_cases hex : ∃ i : Fin m, φ i = x
        · obtain ⟨i, rfl⟩ := hex
          rw [permOnEmbed_apply_mem, permOnEmbed_apply_mem, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply]
        · push Not at hex
          rw [permOnEmbed_apply_not_mem _ _ _ hex, permOnEmbed_apply_not_mem _ _ _ hex]
      right_inv := fun π => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change π.val (permOnEmbed φ σ⁻¹ (permOnEmbed φ σ x)) = π.val x
        by_cases hex : ∃ i : Fin m, φ i = x
        · obtain ⟨i, rfl⟩ := hex
          rw [permOnEmbed_apply_mem, permOnEmbed_apply_mem, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply]
        · push Not at hex
          rw [permOnEmbed_apply_not_mem _ _ _ hex, permOnEmbed_apply_not_mem _ _ _ hex] }
  have hdouble :
      Nat.factorial m * Nat.card {π : Ω // Good π.val} =
        ∑ π : Ω, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card := by
    have hsum :
        (∑ π : Ω, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card) =
        ∑ σ : Equiv.Perm (Fin m), ∑ π : Ω, if Good (act σ π).val then 1 else 0 := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hsum]
    have hinner : ∀ σ : Equiv.Perm (Fin m),
        (∑ π : Ω, if Good (act σ π).val then 1 else 0) = Nat.card {π : Ω // Good π.val} := by
      intro σ
      have hcomp := Equiv.sum_comp (act σ) (fun π : Ω => if Good π.val then 1 else 0)
      rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
  -- Key invariance: `V (p r' + 1) - V (p r)` is independent of `σ : Equiv.Perm (Fin m)`.
  have hw_inv : ∀ (π : Ω) (σ : Equiv.Perm (Fin m)),
      s.waypoint (act σ π).val (p r' + 1) - s.waypoint (act σ π).val (p r) =
        s.waypoint π.val (p r' + 1) - s.waypoint π.val (p r) := by
    intro π σ
    have hval_prev := val_finRotate_inv hd r
    by_cases hle : p r ≤ p r' + 1
    · rw [waypoint_sub_eq_sum_Ico s (act σ π).val hle, waypoint_sub_eq_sum_Ico s π.val hle]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      change s.steps (π.val (permOnEmbed φ σ x)) = s.steps (π.val x)
      rw [permOnEmbed_apply_not_mem φ σ x]
      intro i hfi
      have hv := congrArg Fin.val hfi
      rw [hφ_val] at hv
      by_cases hi : i.val < k₁
      · simp only [hi, ↓reduceIte] at hv
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte] at hval_prev
          have hr'_lt : r'.val < d - 1 := by
            have : r'.val ≠ rPrev.val := Fin.val_ne_of_ne hne
            dsimp only [rPrev] at this; omega
          have hnext_r' : nextPos n d p r' = p ⟨r'.val + 1, by omega⟩ := by
            unfold nextPos; simp [show r'.val + 1 < d by omega]
          have hle1 : p ⟨r'.val + 1, by omega⟩ ≤ p rPrev :=
            p.monotone (show r'.val + 1 ≤ rPrev.val by dsimp only [rPrev]; omega)
          omega
        · simp only [hr0, ↓reduceIte] at hval_prev
          have hnext_prev : nextPos n d p rPrev = p r := by
            unfold nextPos
            have hlt_p : rPrev.val + 1 < d := by dsimp only [rPrev]; omega
            simp only [hlt_p, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only [rPrev]; omega
          omega
      · simp only [hi, ↓reduceIte] at hv
        omega
    · have hlt : p r' + 1 ≤ p r := by omega
      rw [waypoint_sub_eq_sum_compl s (act σ π).val hlt, waypoint_sub_eq_sum_compl s π.val hlt]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      change s.steps (π.val (permOnEmbed φ σ x)) = s.steps (π.val x)
      rw [permOnEmbed_apply_not_mem φ σ x]
      intro i hfi
      have hv := congrArg Fin.val hfi
      rw [hφ_val] at hv
      have hr'_lt_r : r'.val < r.val := by
        by_contra hge; push Not at hge
        have : p r ≤ p r' := p.monotone hge
        omega
      have hr0 : r.val ≠ 0 := by omega
      simp only [hr0, ↓reduceIte] at hval_prev
      have hnext_prev : nextPos n d p rPrev = p r := by
        unfold nextPos
        have hlt_p : rPrev.val + 1 < d := by dsimp only [rPrev]; omega
        simp only [hlt_p, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only [rPrev]; omega
      have hr'_lt_prev : r'.val < rPrev.val := by
        have : r'.val ≠ rPrev.val := Fin.val_ne_of_ne hne
        dsimp only [rPrev] at this ⊢; omega
      have hnext_r' : nextPos n d p r' = p ⟨r'.val + 1, by omega⟩ := by
        unfold nextPos; simp [show r'.val + 1 < d by omega]
      have hp_r'_lt : p r' < p rPrev := p.strictMono hr'_lt_prev
      have hp_r'1_le : p ⟨r'.val + 1, by omega⟩ ≤ p rPrev :=
        p.monotone (show r'.val + 1 ≤ rPrev.val by omega)
      have hp_prev_lt : p rPrev < p r :=
        p.strictMono (show rPrev.val < r.val by dsimp only [rPrev]; omega)
      by_cases hi : i.val < k₁
      · simp only [hi, ↓reduceIte] at hv; omega
      · simp only [hi, ↓reduceIte] at hv; omega
  -- For each fixed `π : Ω`, apply `card_argmax_eq_le` to `z i := det2 w (s.steps (π (φ i)))`.
  have hfiber : ∀ π : Ω,
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card : ℝ) ≤
        (1 / (k₁ : ℝ) + 1 / (k₂ : ℝ)) * (Nat.factorial m : ℝ) := by
    intro π
    let w : Plane := s.waypoint π.val (p r' + 1) - s.waypoint π.val (p r)
    let z : Fin m → ℝ := fun i => det2 w (s.steps (π.val (φ i)))
    have hsub_set : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val) ⊆
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
          ∀ j : ℕ, j ≤ m → j ≠ k₁ →
            (∑ i : Fin m with i.val < j, z (σ i)) <
            (∑ i : Fin m with i.val < k₁, z (σ i))) := by
      intro σ hσ
      have hG : Good (act σ π).val := (Finset.mem_filter.mp hσ).2
      have hwσ : s.waypoint (act σ π).val (p r' + 1) - s.waypoint (act σ π).val (p r) = w :=
        hw_inv π σ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hjm hjk1 => ?_⟩
      by_cases hjlt : j < k₁
      · -- `0 ≤ j < k₁`: `S_{k₁} - S_j = det2 w (V (p r) - V (p rPrev + 1 + j)) > 0`.
        let vj : Fin n := ⟨p rPrev + 1 + j, by omega⟩
        have hvj_notS : vj.val ∉ S :=
          not_mem_of_between_orderEmb hcard rPrev
            (by change p rPrev < p rPrev + 1 + j; omega)
            (by change p rPrev + 1 + j < nextPos n d p rPrev; omega)
        have hvj_ne_r : vj.val ≠ p r := fun h =>
          hvj_notS (h ▸ Finset.orderEmbOfFin_mem S hcard r)
        have hvj_ne_r' : vj.val ≠ p r' + 1 := by
          have := hdisj_runs j 0 hjlt (by omega)
          dsimp only [vj]; omega
        have hdet := hG vj hvj_ne_r hvj_ne_r'
        rw [hwσ] at hdet
        have hdiff_sum : (∑ i : Fin m with i.val < k₁, z (σ i)) -
            (∑ i : Fin m with i.val < j, z (σ i)) =
            ∑ i : Fin m with j ≤ i.val ∧ i.val < k₁, z (σ i) := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i.val < j)
              (Finset.univ.filter fun i : Fin m => j ≤ i.val ∧ i.val < k₁) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hun : (Finset.univ.filter fun i : Fin m => i.val < j) ∪
              (Finset.univ.filter fun i : Fin m => j ≤ i.val ∧ i.val < k₁) =
              Finset.univ.filter fun i : Fin m => i.val < k₁ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hun, Finset.sum_union hdisj, add_sub_cancel_left]
        have hvec_sum : ∑ i : Fin m with j ≤ i.val ∧ i.val < k₁, s.steps (π.val (φ (σ i))) =
            s.waypoint (act σ π).val (p r) - s.waypoint (act σ π).val vj.val := by
          have hnext_prev_eq : s.waypoint (act σ π).val (nextPos n d p rPrev) =
              s.waypoint (act σ π).val (p r) :=
            waypoint_nextPos_prev hd s (act σ π).val p hp0 r
          rw [← hnext_prev_eq,
            waypoint_sub_eq_sum_Ico s (act σ π).val (by dsimp only [vj]; omega)]
          refine Finset.sum_bij (fun i _ => φ i) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_val, hi'.2, ↓reduceIte, vj]
            omega
          · intro i₁ _ i₂ _ h; exact φ.injective h
          · intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            have hlt1 : x.val - (p rPrev + 1) < k₁ := by dsimp only [vj] at hx'; omega
            refine ⟨⟨x.val - (p rPrev + 1), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [vj] at hx' ⊢; omega⟩,
              Fin.ext (by
                rw [hφ_val]; simp only [hlt1, ↓reduceIte]; dsimp only [vj] at hx'; omega)⟩
          · intro i _
            change s.steps (π.val (φ (σ i))) = s.steps (π.val (permOnEmbed φ σ (φ i)))
            rw [permOnEmbed_apply_mem]
        have hdet_eq : (∑ i : Fin m with i.val < k₁, z (σ i)) -
            (∑ i : Fin m with i.val < j, z (σ i)) =
            -det2 w (s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r)) := by
          rw [hdiff_sum]
          change ∑ i ∈ _, det2Linear w (s.steps (π.val (φ (σ i)))) = _
          rw [← map_sum, hvec_sum]
          change det2 w (s.waypoint (act σ π).val (p r) - s.waypoint (act σ π).val vj.val) = _
          rw [show s.waypoint (act σ π).val (p r) - s.waypoint (act σ π).val vj.val =
            -(s.waypoint (act σ π).val vj.val - s.waypoint (act σ π).val (p r)) by abel,
            det2_neg_right]
        linarith
      · -- `k₁ < j ≤ m`: write `t = j - k₁` (`1 ≤ t ≤ k₂`).
        let t : ℕ := j - k₁
        have ht1 : 1 ≤ t := by omega
        have htk2 : t ≤ k₂ := by omega
        have hdiff_sum : (∑ i : Fin m with i.val < j, z (σ i)) -
            (∑ i : Fin m with i.val < k₁, z (σ i)) =
            ∑ i : Fin m with k₁ ≤ i.val ∧ i.val < j, z (σ i) := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i.val < k₁)
              (Finset.univ.filter fun i : Fin m => k₁ ≤ i.val ∧ i.val < j) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hun : (Finset.univ.filter fun i : Fin m => i.val < k₁) ∪
              (Finset.univ.filter fun i : Fin m => k₁ ≤ i.val ∧ i.val < j) =
              Finset.univ.filter fun i : Fin m => i.val < j := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hun, Finset.sum_union hdisj, add_sub_cancel_left]
        have hvec_sum : ∑ i : Fin m with k₁ ≤ i.val ∧ i.val < j, s.steps (π.val (φ (σ i))) =
            s.waypoint (act σ π).val (p r' + 1 + t) - s.waypoint (act σ π).val (p r' + 1) := by
          rw [waypoint_sub_eq_sum_Ico s (act σ π).val (by omega)]
          refine Finset.sum_bij (fun i _ => φ i) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            have hnot : ¬ (i.val < k₁) := by omega
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_val, hnot, ↓reduceIte]
            omega
          · intro i₁ _ i₂ _ h; exact φ.injective h
          · intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            have hnot : ¬ (k₁ + (x.val - (p r' + 1)) < k₁) := by omega
            refine ⟨⟨k₁ + (x.val - (p r' + 1)), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by rw [hφ_val]; simp only [hnot, ↓reduceIte]; omega)⟩
          · intro i _
            change s.steps (π.val (φ (σ i))) = s.steps (π.val (permOnEmbed φ σ (φ i)))
            rw [permOnEmbed_apply_mem]
        -- Identify vertex `v : Fin n` with `V v = V (p r' + 1 + t)` and `v ∉ {p r, p r' + 1}`.
        have hex_v : ∃ v : Fin n, v.val ≠ p r ∧ v.val ≠ p r' + 1 ∧
            s.waypoint (act σ π).val v.val = s.waypoint (act σ π).val (p r' + 1 + t) := by
          by_cases hlt_n : p r' + 1 + t < n
          · refine ⟨⟨p r' + 1 + t, hlt_n⟩, ?_, by dsimp only; omega, rfl⟩
            change p r' + 1 + t ≠ p r
            by_cases htk : t < k₂
            · intro heq
              exact not_mem_of_between_orderEmb hcard r'
                (by change p r' < p r' + 1 + t; omega)
                (by change p r' + 1 + t < nextPos n d p r'; omega)
                (heq ▸ Finset.orderEmbOfFin_mem S hcard r)
            · have hteq : p r' + 1 + t = nextPos n d p r' := by omega
              have hr'_lt : r'.val + 1 < d := by
                by_contra hge; unfold nextPos at hteq; simp [hge] at hteq; omega
              have hnext_r' : nextPos n d p r' = p ⟨r'.val + 1, hr'_lt⟩ := by
                unfold nextPos; simp [hr'_lt]
              rw [hteq, hnext_r']
              intro heq
              have hfin : (⟨r'.val + 1, hr'_lt⟩ : Fin d) = r := p.injective heq
              apply hne
              apply Fin.ext
              have hval_prev := val_finRotate_inv hd r
              have hrval : r.val = r'.val + 1 := (congrArg Fin.val hfin).symm
              have hrne0 : r.val ≠ 0 := by omega
              simp only [hrne0, ↓reduceIte] at hval_prev
              omega
          · have hteq : p r' + 1 + t = n := by omega
            refine ⟨⟨0, by omega⟩, ?_, by dsimp only; omega, ?_⟩
            · intro heq
              have h0r : p r = p ⟨0, by omega⟩ := by rw [hp0]; exact heq.symm
              have hr0 : r = ⟨0, by omega⟩ := p.injective h0r
              have hr'last : r'.val + 1 = d := by
                by_contra hlt'
                have hlt'' : r'.val + 1 < d := by omega
                have hnext_r' : nextPos n d p r' = p ⟨r'.val + 1, hlt''⟩ := by
                  unfold nextPos; simp [hlt'']
                have hlt_n' := hp_lt ⟨r'.val + 1, hlt''⟩
                omega
              apply hne
              apply Fin.ext
              have hval_prev := val_finRotate_inv hd r
              have hrval0 : r.val = 0 := congrArg Fin.val hr0
              simp only [hrval0, ↓reduceIte] at hval_prev
              omega
            · rw [hteq, s.waypoint_self, s.waypoint_zero]
        obtain ⟨v, hvr, hvr', hv_eq⟩ := hex_v
        have hdet := hG v hvr hvr'
        rw [hwσ] at hdet
        have hdet_eq : (∑ i : Fin m with i.val < j, z (σ i)) -
            (∑ i : Fin m with i.val < k₁, z (σ i)) =
            det2 w (s.waypoint (act σ π).val v.val - s.waypoint (act σ π).val (p r)) := by
          rw [hdiff_sum]
          change ∑ i ∈ _, det2Linear w (s.steps (π.val (φ (σ i)))) = _
          rw [← map_sum, hvec_sum, ← hv_eq]
          have hdecomp : s.waypoint (act σ π).val v.val - s.waypoint (act σ π).val (p r) =
              (s.waypoint (act σ π).val v.val - s.waypoint (act σ π).val (p r' + 1)) + w := by
            rw [← hwσ]; abel
          change det2 w _ = _
          rw [hdecomp, det2_add_right, det2_self, add_zero]
        linarith
    have hcard_le : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card ≤
        Nat.card {σ : Equiv.Perm (Fin m) //
          ∀ j : ℕ, j ≤ m → j ≠ k₁ →
            (∑ i : Fin m with i.val < j, z (σ i)) <
            (∑ i : Fin m with i.val < k₁, z (σ i))} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_le_card hsub_set
    have hcard_le_r : ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        Good (act σ π).val).card : ℝ) ≤
        (Nat.card {σ : Equiv.Perm (Fin m) //
          ∀ j : ℕ, j ≤ m → j ≠ k₁ →
            (∑ i : Fin m with i.val < j, z (σ i)) <
            (∑ i : Fin m with i.val < k₁, z (σ i))} : ℝ) := by
      exact_mod_cast hcard_le
    have harg := card_argmax_eq_le hk₁1 hk₁m z
    have hmk : (m : ℝ) - (k₁ : ℝ) = (k₂ : ℝ) := by dsimp only [m]; push_cast; ring
    rw [hmk] at harg
    exact le_trans hcard_le_r harg
  have hcast_d : (Nat.factorial m : ℝ) * (Nat.card {π : Ω // Good π.val} : ℝ) =
      ∑ π : Ω,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => Good (act σ π).val).card : ℝ) := by
    exact_mod_cast hdouble
  have hsum_le : (Nat.factorial m : ℝ) * (Nat.card {π : Ω // Good π.val} : ℝ) ≤
      (Nat.factorial m : ℝ) * ((1 / (k₁ : ℝ) + 1 / (k₂ : ℝ)) * (Nat.card Ω : ℝ)) := by
    rw [hcast_d]
    calc ∑ π : Ω, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            Good (act σ π).val).card : ℝ)
        ≤ ∑ _π : Ω, ((1 / (k₁ : ℝ) + 1 / (k₂ : ℝ)) * (Nat.factorial m : ℝ)) :=
          Finset.sum_le_sum fun π _ => hfiber π
      _ = (Fintype.card Ω : ℝ) * ((1 / (k₁ : ℝ) + 1 / (k₂ : ℝ)) * (Nat.factorial m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.factorial m : ℝ) * ((1 / (k₁ : ℝ) + 1 / (k₂ : ℝ)) * (Nat.card Ω : ℝ)) := by
          rw [Nat.card_eq_fintype_card]; ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hle_Ω := le_of_mul_le_mul_left hsum_le hfac_pos
  have heq_sub : Nat.card {π : Equiv.Perm (Fin n) //
      (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧ Good π} =
      Nat.card {π : Ω // Good π.val} := by
    refine Nat.card_congr
      { toFun := fun ⟨π, h1, h2⟩ => ⟨⟨π, h1⟩, h2⟩
        invFun := fun ⟨⟨π, h1⟩, h2⟩ => ⟨π, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  dsimp only
  rw [heq_sub]
  exact hle_Ω

/-- Upper bound on the number of `0`-fixing permutations without adjacent upward steps that satisfy
`UpperCase d s π`, combining `exists_upperHull_edge_B_A`, `card_bad_sameRun_le`,
`card_bad_diffRun_le`, and `sum_inv_gapLen_le`. -/
private lemma card_fixZero_upperCase_le {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) (hdn : d < m + 1)
    (s : StepList (m + 1)) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin (m + 1), i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin (m + 1), d ≤ i.val → (s.steps i).1 < 0) :
    (Nat.card {π : Equiv.Perm (Fin (m + 1)) //
      π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π} : ℝ) ≤
      (((d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum (m + 1)) / (m : ℝ)) *
        (Nat.factorial m : ℝ) := by
  classical
  let n : ℕ := m + 1
  let AllT : Finset (Finset ℕ) := (Finset.Ico 1 n).powersetCard (d - 1)
  have hT_props : ∀ T ∈ AllT,
      0 ∉ T ∧ (insert 0 T).card = d ∧ insert 0 T ⊆ Finset.range n := fun T hT => by
    have hmem := Finset.mem_powersetCard.mp hT
    have h0 : 0 ∉ T := fun h => by have := Finset.mem_Ico.mp (hmem.1 h); omega
    refine ⟨h0, by rw [Finset.card_insert_of_notMem h0, hmem.2]; omega, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hmem.1 hxT)).2
  let Slice (T : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (π 0 = 0 ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ insert 0 T) ∧
        ¬ HasAdjUp d π ∧ UpperCase d s π
  -- Partition `{π : π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π}` by `T = {k > 0 : (π k).val < d}`.
  have hsub_all : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π) ⊆ AllT.biUnion Slice := by
    intro π hπ
    obtain ⟨hπ0, hnadj, huc⟩ := (Finset.mem_filter.mp hπ).2
    let P : Finset ℕ := (Finset.univ.filter fun k : Fin n => (π k).val < d).image Fin.val
    let T : Finset ℕ := P.erase 0
    have h0P : 0 ∈ P := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hπ0]; simp; omega
    have hP_card : P.card = d := by
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      have him : (Finset.univ.filter fun k : Fin n => (π k).val < d).image (Fin.val ∘ π) =
          Finset.range d := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
          Function.comp_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          refine ⟨π⁻¹ ⟨x, by omega⟩, ?_, ?_⟩
          · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact hx
          · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have hcard_im := Finset.card_image_of_injective
        (Finset.univ.filter fun k : Fin n => (π k).val < d)
        (Fin.val_injective.comp π.injective)
      rw [him, Finset.card_range] at hcard_im
      exact hcard_im.symm
    have hT_mem : T ∈ AllT := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hx0, hxP⟩ := Finset.mem_erase.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxP
        exact Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
      · rw [Finset.card_erase_of_mem h0P, hP_card]
    refine Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨⟨hπ0, fun k => ?_⟩, hnadj, huc⟩
    rw [Finset.insert_erase h0P]
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨j, hj, heq⟩ => Fin.val_injective heq ▸ hj⟩
  -- Bound each `Slice T` in terms of `∑ r, 1 / gapLen r`.
  have hslice_le : ∀ T ∈ AllT, ((Slice T).card : ℝ) ≤
      ((2 * (d : ℝ) - 1) * ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ)) *
        ∑ r : Fin d,
          if h : (insert 0 T).card = d then
            let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
            if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
          else 0 := by
    intro T hT
    obtain ⟨h0T, hcardT, hsubT⟩ := hT_props T hT
    let S := insert 0 T
    let p := S.orderEmbOfFin hcardT
    have h0S : 0 ∈ S := Finset.mem_insert_self 0 T
    have hp0 : p ⟨0, by omega⟩ = 0 := orderEmbOfFin_zero_eq (by omega) hcardT h0S
    by_cases hgap : ∀ r : Fin d, 1 ≤ gapLen n d p r
    · -- Every `π ∈ Slice T` has an upper-hull edge `(B_r, A_{r'})` for some `(r, r')`.
      let BadPair (rr : Fin d × Fin d) : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (π 0 = 0 ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧
          ∀ j : Fin n, j.val ≠ p rr.1 → j.val ≠ p rr.2 + 1 →
            det2 (s.waypoint π (p rr.2 + 1) - s.waypoint π (p rr.1))
              (s.waypoint π j.val - s.waypoint π (p rr.1)) < 0
      have hsub_slice : Slice T ⊆ (Finset.univ : Finset (Fin d × Fin d)).biUnion BadPair := by
        intro π hπ
        obtain ⟨⟨hπ0, hπS⟩, hnadj, huc⟩ := (Finset.mem_filter.mp hπ).2
        obtain ⟨kB, kA, hkB, hkA, _, hbelow⟩ :=
          exists_upperHull_edge_B_A (by omega) s hgp hup hdown π hnadj huc
        have hkB_S : kB.val ∈ S := (hπS kB).mp hkB.2
        have hr_ex : ∃ r : Fin d, p r = kB.val := by
          have : kB.val ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hkB_S
          exact this
        obtain ⟨r, hr⟩ := hr_ex
        have hkA_prev_S : ((finRotate n)⁻¹ kA).val ∈ S := (hπS ((finRotate n)⁻¹ kA)).mp hkA.1
        have hr'_ex : ∃ r' : Fin d, p r' = ((finRotate n)⁻¹ kA).val := by
          have : ((finRotate n)⁻¹ kA).val ∈ Set.range p := by
            rw [Finset.range_orderEmbOfFin]; exact hkA_prev_S
          exact this
        obtain ⟨r', hr'⟩ := hr'_ex
        have hpr'_lt_m : p r' + 1 < n := by
          have h1 := hgap r'
          have hnext_le : nextPos n d p r' ≤ n := by
            unfold nextPos; split_ifs with h
            · exact (Finset.mem_range.mp
                (hsubT (Finset.orderEmbOfFin_mem S hcardT ⟨r'.val + 1, h⟩))).le
            · exact le_rfl
          dsimp only [gapLen] at h1; omega
        have hkA_val : kA.val = p r' + 1 := by
          have hrot_eq : finRotate n ((finRotate n)⁻¹ kA) = kA := by
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          have hval_rot :
              (finRotate n ((finRotate n)⁻¹ kA)).val = ((finRotate n)⁻¹ kA).val + 1 := by
            have hne_last : (finRotate (m + 1))⁻¹ kA ≠ Fin.last m := fun h => by
              have h1 := congrArg Fin.val h
              simp only [Fin.val_last] at h1
              dsimp only [n] at hpr'_lt_m hr'
              omega
            change (finRotate (m + 1) ((finRotate (m + 1))⁻¹ kA)).val = _
            rw [coe_finRotate]
            simp only [hne_last, ↓reduceIte]
            rfl
          rw [← hrot_eq, hval_rot, hr']
        refine Finset.mem_biUnion.mpr ⟨(r, r'), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hπ0, hπS⟩, fun j hj1 hj2 => ?_⟩⟩
        rw [hr, ← hkA_val]
        exact hbelow j (fun h => hj1 (by rw [h, hr])) (fun h => hj2 (by rw [h, hkA_val]))
      have hΩ_card : (Nat.card {π : Equiv.Perm (Fin n) //
          π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S} : ℝ) =
          ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ) := by
        exact_mod_cast card_fixZero_of_eq_posSet (by omega) hdn S hsubT h0S hcardT
      have hpair_le : ∀ rr : Fin d × Fin d, ((BadPair rr).card : ℝ) ≤
          (if rr.2 = (finRotate d)⁻¹ rr.1 then (1 : ℝ) / (gapLen n d p rr.2 : ℝ)
            else (1 : ℝ) / (gapLen n d p ((finRotate d)⁻¹ rr.1) : ℝ) +
              (1 : ℝ) / (gapLen n d p rr.2 : ℝ)) *
            ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ) := by
        rintro ⟨r, r'⟩
        have hcast_eq : ((BadPair (r, r')).card : ℝ) =
            (Nat.card {π : Equiv.Perm (Fin n) //
              (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ∀ k : Fin n, (π k).val < d ↔ k.val ∈ S) ∧
              ∀ j : Fin n, j.val ≠ p r → j.val ≠ p r' + 1 →
                det2 (s.waypoint π (p r' + 1) - s.waypoint π (p r))
                  (s.waypoint π j.val - s.waypoint π (p r)) < 0} : ℝ) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
        rw [hcast_eq, ← hΩ_card]
        dsimp only
        split_ifs with heq
        · subst heq
          exact card_bad_sameRun_le hd hdn s S hsubT h0S hcardT hgap r
        · exact card_bad_diffRun_le hd hdn s S hsubT h0S hcardT hgap r r' heq
      -- Evaluate the sum over `(r, r') : Fin d × Fin d`.
      have hdouble_weight :
          (∑ rr : Fin d × Fin d,
            if rr.2 = (finRotate d)⁻¹ rr.1 then (1 : ℝ) / (gapLen n d p rr.2 : ℝ)
            else (1 : ℝ) / (gapLen n d p ((finRotate d)⁻¹ rr.1) : ℝ) +
              (1 : ℝ) / (gapLen n d p rr.2 : ℝ)) =
          (2 * (d : ℝ) - 1) * ∑ a : Fin d, (1 : ℝ) / (gapLen n d p a : ℝ) := by
        let g : Fin d → ℝ := fun a => (1 : ℝ) / (gapLen n d p a : ℝ)
        rw [Fintype.sum_prod_type]
        have hreindex :
            (∑ r : Fin d, ∑ r' : Fin d,
              if r' = (finRotate d)⁻¹ r then g r' else g ((finRotate d)⁻¹ r) + g r') =
            ∑ a : Fin d, ∑ b : Fin d, if b = a then g b else g a + g b :=
          Equiv.sum_comp (finRotate d)⁻¹ (fun a : Fin d =>
            ∑ b : Fin d, if b = a then g b else g a + g b)
        rw [hreindex]
        have hinner : ∀ a : Fin d,
            (∑ b : Fin d, if b = a then g b else g a + g b) =
              ((d : ℝ) - 1) * g a + ∑ b : Fin d, g b := fun a => by
          have hrew : ∀ b : Fin d,
              (if b = a then g b else g a + g b) = g b + (if b = a then 0 else g a) := fun b => by
            split_ifs <;> ring
          rw [Finset.sum_congr rfl fun b _ => hrew b, Finset.sum_add_distrib]
          have hsum_ga : ∑ b : Fin d, (if b = a then (0 : ℝ) else g a) = ((d : ℝ) - 1) * g a := by
            have hfilt : (Finset.univ.filter fun b : Fin d => b ≠ a) = Finset.univ.erase a := by
              ext b; simp
            rw [show (∑ b : Fin d, if b = a then (0 : ℝ) else g a) =
                ∑ b ∈ Finset.univ.filter (fun b : Fin d => b ≠ a), g a by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp_all]
            rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
              Nat.cast_one]
          rw [hsum_ga, add_comm]
        rw [Finset.sum_congr rfl fun a _ => hinner a, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hcard_le : ((Slice T).card : ℝ) ≤ ∑ rr : Fin d × Fin d, ((BadPair rr).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub_slice) Finset.card_biUnion_le
      have hsum_rhs : ∑ r : Fin d,
            (if h : (insert 0 T).card = d then
              let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
              if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
            else 0) = ∑ a : Fin d, (1 : ℝ) / (gapLen n d p a : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hcardT, ↓reduceDIte]
        have hga : 1 ≤ gapLen n d ((insert 0 T).orderEmbOfFin hcardT) a := hgap a
        simp only [hga, ↓reduceIte]
        rfl
      rw [hsum_rhs]
      calc ((Slice T).card : ℝ)
          ≤ ∑ rr : Fin d × Fin d, ((BadPair rr).card : ℝ) := hcard_le
        _ ≤ ∑ rr : Fin d × Fin d,
              (if rr.2 = (finRotate d)⁻¹ rr.1 then (1 : ℝ) / (gapLen n d p rr.2 : ℝ)
                else (1 : ℝ) / (gapLen n d p ((finRotate d)⁻¹ rr.1) : ℝ) +
                  (1 : ℝ) / (gapLen n d p rr.2 : ℝ)) *
                ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun rr _ => hpair_le rr
        _ = (∑ rr : Fin d × Fin d,
              if rr.2 = (finRotate d)⁻¹ rr.1 then (1 : ℝ) / (gapLen n d p rr.2 : ℝ)
              else (1 : ℝ) / (gapLen n d p ((finRotate d)⁻¹ rr.1) : ℝ) +
                (1 : ℝ) / (gapLen n d p rr.2 : ℝ)) *
              ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ) := by
            rw [← Finset.sum_mul]
        _ = ((2 * (d : ℝ) - 1) * ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ)) *
              ∑ a : Fin d, (1 : ℝ) / (gapLen n d p a : ℝ) := by
            rw [hdouble_weight]; ring
    · -- If some gap has length `0`, then `Slice T = ∅` because `¬ HasAdjUp d π` is impossible!
      have hempty : Slice T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        obtain ⟨⟨_, hπS⟩, hnadj, _⟩ := (Finset.mem_filter.mp hπ).2
        push Not at hgap
        obtain ⟨r, hr0⟩ := hgap
        have hpr_lt : p r < n := Finset.mem_range.mp (hsubT (Finset.orderEmbOfFin_mem S hcardT r))
        have hpr_S : p r ∈ S := Finset.orderEmbOfFin_mem S hcardT r
        have hnext_eq : nextPos n d p r = p r + 1 := by
          have hlt : p r < nextPos n d p r := by
            unfold nextPos; split_ifs with h
            · exact p.strictMono (show r.val < r.val + 1 by omega)
            · exact hpr_lt
          dsimp only [gapLen] at hr0; omega
        apply hnadj
        refine ⟨⟨p r, hpr_lt⟩, (hπS ⟨p r, hpr_lt⟩).mpr hpr_S, ?_⟩
        rw [hπS]
        unfold nextPos at hnext_eq
        split_ifs at hnext_eq with h
        · have hne_last : (⟨p r, hpr_lt⟩ : Fin (m + 1)) ≠ Fin.last m := fun hlast => by
            have h1 := congrArg Fin.val hlast
            simp only [Fin.val_last] at h1
            have h2 :=
              Finset.mem_range.mp (hsubT (Finset.orderEmbOfFin_mem S hcardT ⟨r.val + 1, h⟩))
            dsimp only [n] at h2
            dsimp only [p] at hnext_eq h1
            omega
          have hval : (finRotate (m + 1) ⟨p r, hpr_lt⟩).val = p r + 1 := by
            rw [coe_finRotate]; simp [hne_last]
          rw [hval, ← hnext_eq]
          exact Finset.orderEmbOfFin_mem S hcardT ⟨r.val + 1, h⟩
        · have hlast : (⟨p r, hpr_lt⟩ : Fin (m + 1)) = Fin.last m := by
            apply Fin.ext; simp [Fin.val_last]; omega
          have hval : (finRotate (m + 1) ⟨p r, hpr_lt⟩).val = 0 := by
            rw [coe_finRotate]; simp [hlast]
          rw [hval]; exact h0S
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have h2d : (0 : ℝ) ≤ 2 * (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      refine mul_nonneg (mul_nonneg h2d (by positivity)) ?_
      refine Finset.sum_nonneg fun r _ => ?_
      simp only [hcardT, ↓reduceDIte]
      split_ifs <;> positivity
  -- Sum over `T ∈ AllT`, swap sums with `r : Fin d`, and apply `sum_inv_gapLen_le`.
  have hcard_le : (Nat.card {π : Equiv.Perm (Fin n) //
      π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π} : ℝ) ≤
      ∑ T ∈ AllT, ((Slice T).card : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast le_trans (Finset.card_le_card hsub_all) Finset.card_biUnion_le
  -- Combinatorial identity: `m * C(m-1, d-2) * (d-1)! * (m+1-d)! = (d-1) * m!`.
  have hcomb_nat :
      m * (Nat.choose (n - 2) (d - 2) * (Nat.factorial (d - 1) * Nat.factorial (n - d))) =
        (d - 1) * Nat.factorial m := by
    have hch1 : m * Nat.choose (m - 1) (d - 2) = Nat.choose m (d - 1) * (d - 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (d - 2)
      rw [show m - 1 + 1 = m by omega, show d - 2 + 1 = d - 1 by omega] at h
      exact h
    have hch2 : Nat.choose m (d - 1) * (Nat.factorial (d - 1) * Nat.factorial (m - (d - 1))) =
        Nat.factorial m := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hnm1 : n - 2 = m - 1 := by omega
    have hnd : n - d = m - (d - 1) := by omega
    rw [hnm1, hnd, ← mul_assoc, hch1, mul_comm (Nat.choose m (d - 1)) (d - 1), mul_assoc, hch2]
  have hcomb_real :
      (Nat.factorial (d - 1) * Nat.factorial (n - d) : ℝ) * (Nat.choose (n - 2) (d - 2) : ℝ) =
        (((d : ℝ) - 1) / (m : ℝ)) * (Nat.factorial m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : (m : ℝ) * ((Nat.choose (n - 2) (d - 2) : ℝ) *
        ((Nat.factorial (d - 1) : ℝ) * (Nat.factorial (n - d) : ℝ))) =
        ((d : ℝ) - 1) * (Nat.factorial m : ℝ) := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hd1]
      exact_mod_cast hcomb_nat
    field_simp [hm_pos.ne']
    linarith
  calc (Nat.card {π : Equiv.Perm (Fin n) //
          π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π} : ℝ)
      ≤ ∑ T ∈ AllT, ((Slice T).card : ℝ) := hcard_le
    _ ≤ ∑ T ∈ AllT,
          (((2 * (d : ℝ) - 1) * ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ)) *
            ∑ r : Fin d,
              if h : (insert 0 T).card = d then
                let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
                if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
              else 0) := Finset.sum_le_sum hslice_le
    _ = ((2 * (d : ℝ) - 1) * ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ)) *
          ∑ r : Fin d, ∑ T ∈ AllT,
            (if h : (insert 0 T).card = d then
              let L := gapLen n d ((insert 0 T).orderEmbOfFin h) r
              if 1 ≤ L then (1 : ℝ) / (L : ℝ) else 0
            else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((2 * (d : ℝ) - 1) * ((Nat.factorial (d - 1) * Nat.factorial (n - d) : ℕ) : ℝ)) *
          ∑ _r : Fin d, ((Nat.choose (n - 2) (d - 2) : ℝ) * harmonicSum n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          exact mul_nonneg (by linarith) (by positivity))
        exact Finset.sum_le_sum fun r _ => sum_inv_gapLen_le hd hdn r
    _ = ((2 * (d : ℝ) - 1) * (d : ℝ) * harmonicSum n) *
          (((Nat.factorial (d - 1) : ℝ) * (Nat.factorial (n - d) : ℝ)) *
            (Nat.choose (n - 2) (d - 2) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
    _ = (((d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) / (m : ℝ)) *
          (Nat.factorial m : ℝ) := by
        rw [hcomb_real]; ring

/-- Open-depth-`d` general-position upper bound on `s.treatProb`. -/
private lemma treatProb_le_of_openDepth_generalPosition {n d : ℕ} (hn : 4 ≤ n) (hd : 2 ≤ d)
    (hdn : d < n) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    s.treatProb ≤
      ((d : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1) +
        (2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) / ((n : ℝ) - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  let s' : StepList (m + 1) := s.mapLinear reflectY
  have hgp' : s'.IsGeneralPosition := isGeneralPosition_reflectY hgp
  have hup' : ∀ i : Fin (m + 1), i.val < d → 0 < (s'.steps i).1 := hup
  have hdown' : ∀ i : Fin (m + 1), d ≤ i.val → (s'.steps i).1 < 0 := hdown
  have hwp_refl : ∀ (π : Equiv.Perm (Fin (m + 1))) (k : ℕ),
      s'.waypoint π k = reflectY (s.waypoint π k) := fun π k => by
    unfold waypoint
    change ∑ i ∈ _, reflectY (s.steps (π i)) = reflectY (∑ i ∈ _, s.steps (π i))
    rw [map_sum]
  -- Every simple walk satisfies either `HasAdjUp d`, `UpperCase d s`, or `UpperCase d s'`.
  have hcover : ∀ π : Equiv.Perm (Fin (m + 1)), s.IsSimpleWalk π →
      HasAdjUp d π ∨ (¬ HasAdjUp d π ∧ UpperCase d s π) ∨
        (¬ HasAdjUp d π ∧ UpperCase d s' π) := by
    intro π hsimp
    by_cases hadj : HasAdjUp d π
    · exact Or.inl hadj
    · right
      by_cases huc : UpperCase d s π
      · exact Or.inl ⟨hadj, huc⟩
      · right
        refine ⟨hadj, fun k hk hup_ext => ?_⟩
        unfold UpperCase at huc
        push Not at huc
        obtain ⟨k_top, hk_top_in, ⟨c₁, hc₁⟩⟩ := huc
        obtain ⟨c₂, hc₂⟩ := hup_ext
        apply not_isSimpleWalk_of_top_bot_left (by omega) s hgp π k_top k c₁ (-c₂) hc₁
        · intro j hjk
          have h := hc₂ j hjk
          rw [hwp_refl π j.val, hwp_refl π k.val] at h
          simp only [reflectY_apply] at h
          linarith
        · exact hdown _ hk_top_in.1
        · exact hdown _ hk_top_in.2
        · exact hdown _ hk.1
        · exact hdown _ hk.2
        · exact hsimp
  have hsub_finset :
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π 0 = 0 ∧ s.IsSimpleWalk π) ⊆
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π 0 = 0 ∧ HasAdjUp d π) ∪
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π) ∪
       (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s' π)) := by
    intro π hπ
    obtain ⟨h0, hsimp⟩ := (Finset.mem_filter.mp hπ).2
    rcases hcover π hsimp with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h2⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h3⟩))
  have hcard_le :
      (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ s.IsSimpleWalk π} : ℝ) ≤
        (Nat.card {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0 ∧ HasAdjUp d π} : ℝ) +
        (Nat.card {π : Equiv.Perm (Fin (m + 1)) //
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π} : ℝ) +
        (Nat.card {π : Equiv.Perm (Fin (m + 1)) //
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s' π} : ℝ) := by
    have hnat : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          π 0 = 0 ∧ s.IsSimpleWalk π).card ≤
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π 0 = 0 ∧ HasAdjUp d π).card +
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π).card +
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s' π).card := by
      have h1 := Finset.card_le_card hsub_finset
      have h2 := Finset.card_union_le
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π 0 = 0 ∧ HasAdjUp d π)
        ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π) ∪
         (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s' π))
      have h3 := Finset.card_union_le
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s π)
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π 0 = 0 ∧ ¬ HasAdjUp d π ∧ UpperCase d s' π)
      omega
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast hnat
  have hb1 := card_fixZero_hasAdjUp_le (m := m) (d := d) (by omega) hd hdn
  have hb2 := card_fixZero_upperCase_le hm hd hdn s hgp hup hdown
  have hb3 := card_fixZero_upperCase_le hm hd hdn s' hgp' hup' hdown'
  rw [treatProb_eq_fixZero s]
  have hcast_m : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
  rw [hcast_m]
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  have hrhs_eq :
      ((d : ℝ) * ((d : ℝ) - 1) / (m : ℝ) +
        2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum (m + 1) / (m : ℝ)) *
      (Nat.factorial m : ℝ) =
      ((d : ℝ) * ((d : ℝ) - 1) / (m : ℝ)) * (Nat.factorial m : ℝ) +
      (((d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum (m + 1)) / (m : ℝ)) *
        (Nat.factorial m : ℝ) +
      (((d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum (m + 1)) / (m : ℝ)) *
        (Nat.factorial m : ℝ) := by ring
  rw [hrhs_eq]
  linarith

/-- **All-`d` Low-Tukey-Depth Upper Bound**: for every `n ≥ 4`, every `2 ≤ d < n`, and every
admissible step list `s : StepList n` of closed Tukey depth at most `d` (`s.HasClosedDepth d`),
`s.treatProb ≤ d(d - 1)/(n - 1) + 2 d(d - 1)(2d - 1) H_n / (n - 1)`. -/
theorem treatProb_le_of_closedDepth {n d : ℕ} (hn : 4 ≤ n) (hd : 2 ≤ d) (hdn : d < n)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤
      ((d : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1) +
        (2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) / ((n : ℝ) - 1) := by
  classical
  -- Pass to the minimal closed Tukey depth `d' ≤ d`.
  let hex : ∃ k : ℕ, s.HasClosedDepth k := ⟨d, hdepth⟩
  let d' : ℕ := Nat.find hex
  have hd'_spec : s.HasClosedDepth d' := Nat.find_spec hex
  have hd'_le : d' ≤ d := Nat.find_min' hex hdepth
  have hd'_min : ∀ k : ℕ, k < d' → ¬ s.HasClosedDepth k := fun k hk => Nat.find_min hex hk
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH_nn : 0 ≤ harmonicSum n := harmonicSum_nonneg n
  by_cases hd'2 : d' ≤ 2
  · -- Depth `≤ 2`: use the sharp `2 / (n - 1)` bound from `Rwd.DepthTwo`.
    have h2 : s.HasClosedDepthTwo := (s.hasClosedDepth_two_iff).mp (hd'_spec.mono hd'2)
    have hle := s.treatProb_le_of_closedDepthTwo (by omega) h2
    have hnum : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) +
        2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n := by
      have h1 : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
      have h2' : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n := by
        have hpoly : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) := by nlinarith
        nlinarith [mul_nonneg hpoly hH_nn]
      linarith
    have hdiv : (2 : ℝ) / ((n : ℝ) - 1) ≤
        ((d : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1) +
          (2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) / ((n : ℝ) - 1) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum hn1_pos.le
    exact le_trans hle hdiv
  · -- Minimal depth `3 ≤ d' ≤ d < n`: every witness step in `U` is strictly positive.
    have hd'3 : 3 ≤ d' := by omega
    obtain ⟨U, ℓ, hUcard_le, ⟨a, haU, ha_pos⟩, hU_le⟩ := hd'_spec
    have hUcard : U.card = d' := by
      by_contra hne
      have hlt : U.card < d' := by omega
      exact hd'_min U.card hlt ⟨U, ℓ, le_rfl, ⟨a, haU, ha_pos⟩, hU_le⟩
    have hU_pos : ∀ u ∈ U, 0 < ℓ (s.steps u) := by
      intro u hu
      by_contra hle
      push Not at hle
      have hua : u ≠ a := fun h => by subst h; linarith
      apply hd'_min (d' - 1) (by omega)
      refine ⟨U.erase u, ℓ, by rw [Finset.card_erase_of_mem hu, hUcard],
        ⟨a, Finset.mem_erase.mpr ⟨hua.symm, haU⟩, ha_pos⟩, fun j hj => ?_⟩
      by_cases hju : j = u
      · exact hju ▸ hle
      · exact hU_le j fun hjU => hj (Finset.mem_erase.mpr ⟨hju, hjU⟩)
    -- Construct a relabeling `σ : Equiv.Perm (Fin n)` sending `{i | i.val < d'}` onto `U`.
    let V : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < d'
    have hVcard : V.card = d' := by
      have him : V.image Fin.val = Finset.range d' := by
        ext x
        simp only [Finset.mem_image, V, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [← Finset.card_range d', ← him, Finset.card_image_of_injective _ Fin.val_injective]
    let eU : {i : Fin n // i ∈ V} ≃ {u : Fin n // u ∈ U} :=
      Fintype.equivOfCardEq (by simp [hVcard, hUcard])
    let eC : {i : Fin n // i ∉ V} ≃ {u : Fin n // u ∉ U} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {i : Fin n // i ∉ V} = n - d' := by
          have := Fintype.card_subtype_compl (fun i : Fin n => i ∈ V)
          simp only [Fintype.card_fin, Fintype.card_coe, hVcard] at this; omega
        have h2 : Fintype.card {u : Fin n // u ∉ U} = n - d' := by
          have := Fintype.card_subtype_compl (fun u : Fin n => u ∈ U)
          simp only [Fintype.card_fin, Fintype.card_coe, hUcard] at this; omega
        rw [h1, h2])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i ∈ V then (eU ⟨i, h⟩).val else (eC ⟨i, h⟩).val
        invFun := fun u => if h : u ∈ U then (eU.symm ⟨u, h⟩).val else (eC.symm ⟨u, h⟩).val
        left_inv := fun i => by
          dsimp only
          by_cases h : i ∈ V
          · have hmem := (eU ⟨i, h⟩).property
            simp only [h, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
          · have hmem := (eC ⟨i, h⟩).property
            simp only [h, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun u => by
          dsimp only
          by_cases h : u ∈ U
          · have hmem := (eU.symm ⟨u, h⟩).property
            simp only [h, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
          · have hmem := (eC.symm ⟨u, h⟩).property
            simp only [h, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.apply_symm_apply] }
    let s₁ : StepList n := s.relabel σ
    have hs₁_prob : s₁.treatProb = s.treatProb := s.treatProb_relabel σ
    have hs₁_up : ∀ i : Fin n, i.val < d' → 0 < ℓ (s₁.steps i) := fun i hlt => by
      have hiV : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      change 0 < ℓ (s.steps (σ i))
      have hσ : σ i = (eU ⟨i, hiV⟩).val := by dsimp only [σ]; simp [hiV]
      rw [hσ]
      exact hU_pos _ (eU ⟨i, hiV⟩).property
    have hs₁_down : ∀ i : Fin n, d' ≤ i.val → ℓ (s₁.steps i) ≤ 0 := fun i hge => by
      have hiV : i ∉ V := fun h => by have := (Finset.mem_filter.mp h).2; omega
      change ℓ (s.steps (σ i)) ≤ 0
      have hσ : σ i = (eC ⟨i, hiV⟩).val := by dsimp only [σ]; simp [hiV]
      rw [hσ]
      exact hU_le _ (eC ⟨i, hiV⟩).property
    -- Normalize `ℓ` to `Prod.fst` via `GL₂(ℝ)`.
    have hℓ_ne : ∃ v : Plane, ℓ v ≠ 0 :=
      ⟨s₁.steps ⟨0, by omega⟩, (hs₁_up ⟨0, by omega⟩ (by dsimp only; omega)).ne'⟩
    obtain ⟨A, hA⟩ := exists_linearEquiv_fst_eq ℓ hℓ_ne
    let s₂ : StepList n := s₁.mapLinear A
    have hs₂_prob : s₂.treatProb = s₁.treatProb := s₁.treatProb_mapLinear A
    have hs₂_up : ∀ i : Fin n, i.val < d' → 0 < (s₂.steps i).1 := fun i hlt => by
      change 0 < (A (s₁.steps i)).1; rw [hA]; exact hs₁_up i hlt
    have hs₂_down : ∀ i : Fin n, d' ≤ i.val → (s₂.steps i).1 ≤ 0 := fun i hge => by
      change (A (s₁.steps i)).1 ≤ 0; rw [hA]; exact hs₁_down i hge
    -- Perturb `s₂` to general position without decreasing `treatProb`.
    obtain ⟨δ, hδ, hclose_le⟩ := s₂.exists_pos_treatProb_le_of_close (by omega)
    obtain ⟨s₃, hclose, hs₃_up, hs₃_down, hs₃_gp⟩ :=
      exists_perturb_openDepth_generalPosition
        (by omega) (by omega) (by omega) s₂ hs₂_up hs₂_down hδ
    have hs₃_bound :=
      treatProb_le_of_openDepth_generalPosition hn (by omega) (by omega) s₃ hs₃_gp hs₃_up hs₃_down
    -- Monotonicity of the RHS in `d' ≤ d`.
    have hd'_r : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show 2 ≤ d' by omega)
    have hd'_le_r : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'_le
    have hmono1 : (d' : ℝ) * ((d' : ℝ) - 1) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    have hmono2 : 2 * (d' : ℝ) * ((d' : ℝ) - 1) * (2 * (d' : ℝ) - 1) * harmonicSum n ≤
        2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n := by
      have hpoly : 2 * (d' : ℝ) * ((d' : ℝ) - 1) * (2 * (d' : ℝ) - 1) ≤
          2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) := by
        have h1 : (d' : ℝ) * ((d' : ℝ) - 1) * (2 * (d' : ℝ) - 1) ≤
            (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) :=
          mul_le_mul hmono1 (by linarith) (by linarith) (by nlinarith)
        linarith
      exact mul_le_mul_of_nonneg_right hpoly hH_nn
    have hmono_rhs :
        ((d' : ℝ) * ((d' : ℝ) - 1)) / ((n : ℝ) - 1) +
          (2 * (d' : ℝ) * ((d' : ℝ) - 1) * (2 * (d' : ℝ) - 1) * harmonicSum n) / ((n : ℝ) - 1) ≤
        ((d : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1) +
          (2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) / ((n : ℝ) - 1) :=
      add_le_add (div_le_div_of_nonneg_right hmono1 hn1_pos.le)
        (div_le_div_of_nonneg_right hmono2 hn1_pos.le)
    calc s.treatProb = s₁.treatProb := hs₁_prob.symm
      _ = s₂.treatProb := hs₂_prob.symm
      _ ≤ s₃.treatProb := hclose_le s₃ hclose
      _ ≤ ((d' : ℝ) * ((d' : ℝ) - 1)) / ((n : ℝ) - 1) +
            (2 * (d' : ℝ) * ((d' : ℝ) - 1) * (2 * (d' : ℝ) - 1) * harmonicSum n) /
              ((n : ℝ) - 1) := hs₃_bound
      _ ≤ ((d : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1) +
            (2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n) /
              ((n : ℝ) - 1) := hmono_rhs

/-- **Logarithmic Low-Tukey-Depth Corollary (all `n ≥ 3`, all `d ≥ 1`)**: for every admissible
step list `s : StepList n` of closed Tukey depth at most `d`,
`s.treatProb ≤ 4 d³ (1 + log n) / (n - 1)`. In particular, for any fixed `d` (or any
`d = o((n / log n)^{1/3})`), `s.treatProb = O(d³ log n / n) → 0`. -/
theorem treatProb_le_log_div_of_closedDepth {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤ 4 * (d : ℝ) ^ 3 * (1 + Real.log (n : ℝ)) / ((n : ℝ) - 1) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hn3 : n = 3
  · subst hn3
    have h1 := s.treatProb_le_one
    have hrhs : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 * (1 + Real.log ((3 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - 1) := by
      have hlog3 : 0 ≤ Real.log ((3 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ) - 1)]
      push_cast at hlog3 ⊢
      nlinarith
    exact le_trans h1 hrhs
  · by_cases hd1 : d = 1
    · subst hd1
      have hhp : s.HasClosedHalfPlane := (s.hasClosedDepth_one_iff).mp hdepth
      have hle := s.treatProb_le_of_closedHalfPlane hn hhp
      refine le_trans hle (div_le_div_of_nonneg_right ?_ hn1_pos.le)
      norm_num
      linarith
    · by_cases hdn : d < n
      · have hmain := s.treatProb_le_of_closedDepth (by omega) (by omega) hdn hdepth
        have hH := harmonicSum_le_one_add_log (by omega : 1 ≤ n)
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        have hL1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
        have hcoef_nn : (0 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) := by
          have h1 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
          nlinarith
        have hmul : 2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * harmonicSum n ≤
            2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * (1 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hH hcoef_nn
        have hnum : (d : ℝ) * ((d : ℝ) - 1) +
            2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) * (1 + Real.log (n : ℝ)) ≤
            4 * (d : ℝ) ^ 3 * (1 + Real.log (n : ℝ)) := by
          have hstep1 :
              (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) * ((d : ℝ) - 1) * (1 + Real.log (n : ℝ)) :=
            le_mul_of_one_le_right (by nlinarith) hL1
          have hpoly : (d : ℝ) * ((d : ℝ) - 1) + 2 * (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) ≤
              4 * (d : ℝ) ^ 3 := by
            have hcube : (d : ℝ) ^ 3 = (d : ℝ) * ((d : ℝ) * (d : ℝ)) := by ring
            rw [hcube]
            have hsq : (0 : ℝ) ≤ (d : ℝ) * (d : ℝ) := by nlinarith
            nlinarith
          have hmul2 := mul_le_mul_of_nonneg_right hpoly
            (by linarith : (0 : ℝ) ≤ 1 + Real.log (n : ℝ))
          linarith
        refine le_trans hmain ?_
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      · have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show n ≤ d by omega)
        have h1 := s.treatProb_le_one
        have hrhs : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 * (1 + Real.log (n : ℝ)) / ((n : ℝ) - 1) := by
          rw [le_div_iff₀ hn1_pos]
          have hd3 : (n : ℝ) ≤ (d : ℝ) ^ 3 := by
            have hcube : (d : ℝ) ^ 3 = (d : ℝ) * ((d : ℝ) * (d : ℝ)) := by ring
            have hsq : (d : ℝ) ≤ (d : ℝ) * (d : ℝ) := by nlinarith
            rw [hcube]; nlinarith
          nlinarith
        exact le_trans h1 hrhs

end StepList

end Rwd
