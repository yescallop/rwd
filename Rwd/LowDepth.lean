/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth
public import Rwd.SpitzerBarrier

/-!
# Low Tukey-Depth Bounds and Unconditional Uniform Vanishing

This file combines the general-position perturbation, horizontal ray-crossing obstruction, and
supporting-chord geometry with the finite Bohnenblust–Spitzer and cycle-sum exposure barrier
machinery from `Rwd.SpitzerBarrier` to obtain sharp low-Tukey-depth bounds for all `n ≥ 3` and
all `1 ≤ d`, closing the asymptotic gap and proving unconditional uniform vanishing of
`maxTreatProb n`:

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
* **Quadratic Supporting-Chord Bound (`StepList.treatProb_le_quad_of_closedDepth`)**:
  for all `3 ≤ n`, `1 ≤ d`, and `s.HasClosedDepth d`,
  `p(s) ≤ (2 d + 2 d (d - 1) H_{n - 2}) / (n - 1)`.
* **Barrier-Weighted Low-Tukey-Depth Bound (`StepList.treatProb_le_of_closedDepth`)**:
  for all `3 ≤ n`, `1 ≤ d`, and `s.HasClosedDepth d`,
  `p(s) ≤ (2 d + 3.2 × 10^8 · d (1 + log d) H_{n - 2}) / (n - 1)`.
* **Unconditional Uniform Vanishing (`StepList.treatProb_le_uniform`, `maxTreatProb_le_uniform`,
  `tendsto_maxTreatProb_zero`)**: combining the barrier-weighted low-depth bound with
  `StepList.treatProb_le_two_div_of_highDepth` at `d = ⌈30 √(n log n)⌉` yields
  `maxTreatProb n ≤ 2 × 10^10 · (1 + log n)^(5/2) / √n → 0` as `n → ∞`.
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

/-! ### Supporting-chord counting, sharp low-depth bounds, and uniform vanishing -/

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

/-- Any finite set of cardinality `u` can be enumerated in nonincreasing order of `f`. -/
private lemma exists_decreasing_equiv_aux {α : Type*} (f : α → ℝ) :
    ∀ (u : ℕ) (M : Finset α), M.card = u →
      ∃ m : Fin u ≃ M, ∀ p q : Fin u, p ≤ q → f (m q).val ≤ f (m p).val := by
  classical
  intro u
  induction u with
  | zero =>
    intro M hcard
    have hM : M = ∅ := Finset.card_eq_zero.mp hcard
    subst hM
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) (∅ : Finset α), fun p ↦ Fin.elim0 p⟩
  | succ u ih =>
    intro M hcard
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image M f hne
    let M' : Finset α := M.erase x₀
    have hM' : M'.card = u := by
      rw [Finset.card_erase_of_mem hx₀, hcard]
      simp
    obtain ⟨m', hm'⟩ := ih M' hM'
    let toFun : Fin (u + 1) → M :=
      Fin.cases ⟨x₀, hx₀⟩ fun i ↦
        ⟨(m' i).val, Finset.mem_of_mem_erase (m' i).property⟩
    have hto_inj : Function.Injective toFun := by
      intro p q
      refine Fin.cases ?_ (fun i ↦ ?_) p
      · refine Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_) q
        exfalso
        have h1 : x₀ = (m' j).val := congrArg Subtype.val h
        have h2 := (m' j).property
        rw [← h1] at h2
        exact (Finset.mem_erase.mp h2).1 rfl
      · refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) q
        · exfalso
          have h1 : (m' i).val = x₀ := congrArg Subtype.val h
          have h2 := (m' i).property
          rw [h1] at h2
          exact (Finset.mem_erase.mp h2).1 rfl
        · have hval : (m' i).val = (m' j).val := congrArg (fun x : M ↦ x.val) h
          exact congrArg Fin.succ (m'.injective (Subtype.ext hval))
    have hcard_eq : Fintype.card (Fin (u + 1)) = Fintype.card M := by
      rw [Fintype.card_fin, Fintype.card_coe, hcard]
    let m : Fin (u + 1) ≃ M :=
      Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
        ⟨hto_inj, hcard_eq⟩)
    refine ⟨m, fun p q ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) p
    · intro _
      exact hx₀_max (m q).val (m q).property
    · refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) q
      · exact absurd h (by simp)
      · have hij : i ≤ j := by
          change i.val ≤ j.val
          have : i.succ.val ≤ j.succ.val := h
          simp only [Fin.val_succ] at this
          omega
        exact hm' i j hij

private lemma exists_decreasing_equiv {α : Type*} (f : α → ℝ) (M : Finset α) :
    ∃ m : Fin M.card ≃ M, ∀ p q : Fin M.card, p ≤ q → f (m q).val ≤ f (m p).val :=
  exists_decreasing_equiv_aux f M.card M rfl

private lemma offDiag_card_eq_mul_pred {α : Type*} (M : Finset α) :
    M.offDiag.card = M.card * (M.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

open Classical in
/-- Unweighted (quadratic) bound on the first-arc permutations with both ends in `M`. -/
private lemma card_markedEnds_le_quad {k : ℕ} (hk : 2 ≤ k) (M : Finset (Fin k)) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
      τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M).card ≤
      M.card * (M.card - 1) * (k - 2).factorial := by
  classical
  let T : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
      τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M
  let idx0 : Fin k := ⟨0, by omega⟩
  let idxLast : Fin k := ⟨k - 1, by omega⟩
  have hidx_ne : idx0 ≠ idxLast := by
    intro h; have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
  have hpart : T.card = ∑ ab ∈ M.offDiag,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ idxLast = ab.1 ∧ τ idx0 = ab.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_offDiag]
      constructor
      · rintro ⟨h0, hL⟩
        exact ⟨(τ idxLast, τ idx0), ⟨hL, h0, fun h ↦ hidx_ne (τ.injective h.symm)⟩, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, _⟩, rfl, rfl⟩
        exact ⟨hb, ha⟩
    · intro ab₁ _ ab₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))
  rw [hpart]
  have hfiber : ∀ ab ∈ M.offDiag,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ idxLast = ab.1 ∧ τ idx0 = ab.2).card ≤ (k - 2).factorial := by
    intro ab hab
    have hab_ne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
    let Rem : Finset (Fin k) := (Finset.univ.erase ab.1).erase ab.2
    have hRem_card : Rem.card = k - 2 := by
      have h1 : ab.2 ∈ Finset.univ.erase ab.1 :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ ab.1),
        Finset.card_univ, Fintype.card_fin]
      omega
    let eR : Fin (k - 2) ≃ Rem :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRem_card])).symm
    let toPerm : (τ : Equiv.Perm (Fin k)) → τ idxLast = ab.1 ∧ τ idx0 = ab.2 →
        Equiv.Perm (Fin (k - 2)) := fun τ hτ ↦
      let f : Fin (k - 2) → Fin (k - 2) := fun i ↦
        eR.symm ⟨τ ⟨i.val + 1, by omega⟩, by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h
            have h' := τ.injective (h.trans hτ.2.symm)
            have := congrArg Fin.val h'; dsimp [idx0] at this; omega
          · intro h
            have h' := τ.injective (h.trans hτ.1.symm)
            have := congrArg Fin.val h'; dsimp [idxLast] at this; omega⟩
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        have h1 := congrArg (fun t ↦ (eR t).val) hij
        simp only [f, Equiv.apply_symm_apply] at h1
        have h2 := τ.injective h1
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hcard_le : (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ idxLast = ab.1 ∧ τ idx0 = ab.2).card ≤
        (Finset.univ : Finset (Equiv.Perm (Fin (k - 2)))).card := by
      refine Finset.card_le_card_of_injOn
        (fun τ ↦ if h : τ idxLast = ab.1 ∧ τ idx0 = ab.2 then toPerm τ h else 1)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ₂)).2
      simp only [h1, h2, and_self, dite_true] at heq
      ext j
      by_cases hj0 : j.val = 0
      · have hj : j = idx0 := Fin.ext hj0
        rw [hj, h1.2, h2.2]
      · by_cases hjL : j.val = k - 1
        · have hj : j = idxLast := Fin.ext hjL
          rw [hj, h1.1, h2.1]
        · let i : Fin (k - 2) := ⟨j.val - 1, by omega⟩
          have hi := congrArg (fun ρ : Equiv.Perm (Fin (k - 2)) ↦ (eR (ρ i)).val) heq
          simp only [toPerm, Equiv.ofBijective_apply, Equiv.apply_symm_apply] at hi
          have hj_eq : (⟨i.val + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [i]; omega)
          exact congrArg Fin.val (by simpa [hj_eq] using hi)
    calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (k - 2)))).card := hcard_le
      _ = (k - 2).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc ∑ ab ∈ M.offDiag,
          (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
            τ idxLast = ab.1 ∧ τ idx0 = ab.2).card
      ≤ ∑ _ab ∈ M.offDiag, (k - 2).factorial := Finset.sum_le_sum hfiber
    _ = M.offDiag.card * (k - 2).factorial := by simp
    _ = M.card * (M.card - 1) * (k - 2).factorial := by rw [offDiag_card_eq_mul_pred]

open Classical in
/-- Barrier-weighted bound on the first-arc permutations with both ends in `M` and strictly
negative proper prefix sums, via `prefixMax_barrier_le`. -/
private lemma card_markedEnds_negRoot_barrier {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (z : Fin k → ℝ) (hz : ∑ i : Fin k, z i = 0)
    (M : Finset (Fin k)) (hMd : M.card ≤ d) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k - 1, by omega⟩ ∈ M ∧
        ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0).card : ℝ) ≤
      ((k - 2).factorial : ℝ) *
        (80000000 * (M.card : ℝ) * (1 + Real.log (d : ℝ))) := by
  classical
  let idx0 : Fin k := ⟨0, by omega⟩
  let idxLast : Fin k := ⟨k - 1, by omega⟩
  have hidx_ne : idx0 ≠ idxLast := by
    intro h; have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
  let T : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
      τ idx0 ∈ M ∧ τ idxLast ∈ M ∧ ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0
  have hlog_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  by_cases hM2 : M.card ≤ 1
  · have hT0 : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨h0, hL, _⟩ := (Finset.mem_filter.mp hτ).2
      have heq := Finset.card_le_one.mp hM2 (τ idx0) h0 (τ idxLast) hL
      exact hidx_ne (τ.injective heq)
    rw [show (Finset.univ.filter _).card = T.card from rfl, hT0, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hM2
    let u : ℕ := M.card
    obtain ⟨m, hm⟩ := exists_decreasing_equiv (fun i : Fin k ↦ |z i|) M
    let Pairs : Finset (Fin u × Fin u) :=
      Finset.univ.filter fun pq : Fin u × Fin u ↦ pq.1 ≠ pq.2
    let Fiber : Fin u × Fin u → Finset (Equiv.Perm (Fin k)) := fun pq ↦
      Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦
        τ idxLast = (m pq.1).val ∧ τ idx0 = (m pq.2).val ∧
        ∀ j : ℕ, 0 < j → j < k → prefixSum z τ j < 0
    have hpart : T.card = ∑ pq ∈ Pairs, (Fiber pq).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext τ
        simp only [T, Fiber, Pairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨h0, hL, hneg⟩
          let p : Fin u := m.symm ⟨τ idxLast, hL⟩
          let q : Fin u := m.symm ⟨τ idx0, h0⟩
          have hpq : p ≠ q := fun h ↦ by
            have h1 := congrArg (fun t ↦ (m t).val) h
            simp only [p, q, Equiv.apply_symm_apply] at h1
            exact hidx_ne (τ.injective h1.symm)
          refine ⟨(p, q), hpq, ?_, ?_, hneg⟩ <;> simp [p, q]
        · rintro ⟨⟨p, q⟩, _, hL, h0, hneg⟩
          exact ⟨h0 ▸ (m q).property, hL ▸ (m p).property, hneg⟩
      · intro pq₁ _ pq₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro τ h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have hp : pq₁.1 = pq₂.1 :=
          m.injective (Subtype.ext (h1'.1.symm.trans h2'.1))
        have hq : pq₁.2 = pq₂.2 :=
          m.injective (Subtype.ext (h1'.2.1.symm.trans h2'.2.1))
        exact hne (Prod.ext hp hq)
    -- Bound each fiber `(p, q)` using `prefixMax_barrier_le`.
    have hfiber_le : ∀ pq ∈ Pairs,
        ((Fiber pq).card : ℝ) ≤
          ((k - 2).factorial : ℝ) * (40000000 / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ))) := by
      intro pq hpq
      have hpq_ne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
      by_cases hne : (Fiber pq).Nonempty
      · obtain ⟨τ₀, hτ₀⟩ := hne
        obtain ⟨hτ₀_L, hτ₀_0, hτ₀_neg⟩ := (Finset.mem_filter.mp hτ₀).2
        let a : Fin k := (m pq.1).val
        let b : Fin k := (m pq.2).val
        have hab_ne : a ≠ b := fun h ↦ hpq_ne (m.injective (Subtype.ext h))
        -- Sign conditions: `z b < 0` and `0 < z a`.
        have hzb_neg : z b < 0 := by
          have h1 := hτ₀_neg 1 (by omega) (by omega)
          have hps : prefixSum z τ₀ 1 = z (τ₀ idx0) := by
            have := prefixSum_succ z τ₀ (j := 0) (by omega)
            simp only [prefixSum_zero, zero_add] at this
            exact this
          rwa [hps, hτ₀_0] at h1
        have hza_pos : 0 < z a := by
          have h1 := hτ₀_neg (k - 1) (by omega) (by omega)
          have h2 := prefixSum_succ z τ₀ (j := k - 1) (by omega)
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, prefixSum_self, Equiv.sum_comp τ₀ z, hz] at h2
          have h3 : (⟨k - 1, by omega⟩ : Fin k) = idxLast := rfl
          rw [h3, hτ₀_L] at h2
          linarith
        let A : ℝ := max |z a| |z b|
        have hA_pos : 0 < A := lt_of_lt_of_le (abs_pos.mpr hza_pos.ne') (le_max_left _ _)
        let Rem : Finset (Fin k) := (Finset.univ.erase a).erase b
        have hRem_card : Rem.card = k - 2 := by
          have hb_in : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
          omega
        let eR : Fin (k - 2) ≃ Rem :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRem_card])).symm
        let x : Fin (k - 2) → ℝ := fun i ↦ z (eR i).val
        -- Total sum of `x` is `-z a - z b`, hence `|∑ x| ≤ 2 A`.
        have hx_sum : ∑ i : Fin (k - 2), x i = -z a - z b := by
          have hsum1 : ∑ i : Fin (k - 2), x i = ∑ j ∈ Rem, z j := by
            rw [← Finset.sum_coe_sort Rem]
            exact Fintype.sum_equiv eR (fun i ↦ z (eR i).val) (fun j : Rem ↦ z j.val) (fun _ ↦ rfl)
          rw [hsum1]
          have hb_in : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ _⟩
          have h1 := Finset.add_sum_erase (Finset.univ.erase a) z hb_in
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) z (Finset.mem_univ a)
          rw [hz] at h2
          linarith
        have hx_total : |∑ i : Fin (k - 2), x i| ≤ 2 * A := by
          rw [hx_sum]
          calc |-z a - z b| = |-(z a + z b)| := by ring_nf
            _ = |z a + z b| := abs_neg _
            _ ≤ |z a| + |z b| := abs_add_le _ _
            _ ≤ A + A := add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * A := by ring
        -- At least `min pq.1.val pq.2.val` entries of `x` satisfy `A ≤ |x i|`.
        have hr_le : min pq.1.val pq.2.val ≤
            (Finset.univ.filter fun i : Fin (k - 2) ↦ A ≤ |x i|).card := by
          let r : ℕ := min pq.1.val pq.2.val
          have hr_lt : r < u := lt_of_le_of_lt (Nat.min_le_left _ _) pq.1.isLt
          have hf_mem : ∀ t : Fin r, (m ⟨t.val, by omega⟩).val ∈ Rem := fun t ↦ by
            have ht1 : (⟨t.val, by omega⟩ : Fin u) < pq.1 := by
              change t.val < pq.1.val
              exact lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)
            have ht2 : (⟨t.val, by omega⟩ : Fin u) < pq.2 := by
              change t.val < pq.2.val
              exact lt_of_lt_of_le t.isLt (Nat.min_le_right _ _)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            · intro h; exact ht2.ne (m.injective (Subtype.ext h))
            · intro h; exact ht1.ne (m.injective (Subtype.ext h))
          let g : Fin r → Fin (k - 2) := fun t ↦ eR.symm ⟨(m ⟨t.val, by omega⟩).val, hf_mem t⟩
          have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
            have h1 := congrArg (fun i ↦ (eR i).val) h
            simp only [g, Equiv.apply_symm_apply] at h1
            have h2 := m.injective (Subtype.ext h1)
            have h3 : t₁.val = t₂.val := by simpa using congrArg Fin.val h2
            exact Fin.ext h3
          have hle_card : (Finset.univ : Finset (Fin r)).card ≤
              (Finset.univ.filter fun i : Fin (k - 2) ↦ A ≤ |x i|).card := by
            refine Finset.card_le_card_of_injOn g (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ hg_inj h)
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            simp only [x, g, Equiv.apply_symm_apply]
            have ht1 : (⟨t.val, by omega⟩ : Fin u) ≤ pq.1 := by
              change t.val ≤ pq.1.val
              exact le_trans t.isLt.le (Nat.min_le_left _ _)
            have ht2 : (⟨t.val, by omega⟩ : Fin u) ≤ pq.2 := by
              change t.val ≤ pq.2.val
              exact le_trans t.isLt.le (Nat.min_le_right _ _)
            exact max_le (hm _ _ ht1) (hm _ _ ht2)
          rw [Finset.card_univ, Fintype.card_fin] at hle_card
          exact hle_card
        -- Inject `Fiber pq` into `{ρ : Equiv.Perm (Fin (k - 2)) | prefixMax x ρ ≤ A}`.
        let toPerm : (τ : Equiv.Perm (Fin k)) → τ ∈ Fiber pq → Equiv.Perm (Fin (k - 2)) :=
          fun τ hτ ↦
            let hτ' := (Finset.mem_filter.mp hτ).2
            let f : Fin (k - 2) → Fin (k - 2) := fun i ↦
              eR.symm ⟨τ ⟨i.val + 1, by omega⟩, by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                · intro h
                  have h' := τ.injective (h.trans hτ'.2.1.symm)
                  have := congrArg Fin.val h'; dsimp [idx0] at this; omega
                · intro h
                  have h' := τ.injective (h.trans hτ'.1.symm)
                  have := congrArg Fin.val h'; dsimp [idxLast] at this; omega⟩
            have hf_inj : Function.Injective f := fun i j hij ↦ by
              have h1 := congrArg (fun t ↦ (eR t).val) hij
              simp only [f, Equiv.apply_symm_apply] at h1
              have h2 := τ.injective h1
              exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hcard_le : (Fiber pq).card ≤
            (Finset.univ.filter fun ρ : Equiv.Perm (Fin (k - 2)) ↦ prefixMax x ρ ≤ A).card := by
          refine Finset.card_le_card_of_injOn
            (fun τ ↦ if h : τ ∈ Fiber pq then toPerm τ h else 1) ?_ ?_
          · intro τ hτ
            have hτm : τ ∈ Fiber pq := Finset.mem_coe.mp hτ
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            simp only [hτm, dite_true]
            rw [prefixMax_le_iff]
            intro t ht
            have hτ' := (Finset.mem_filter.mp hτm).2
            have hps_eq : ∀ s : ℕ, s ≤ k - 2 →
                prefixSum x (toPerm τ hτm) s = prefixSum z τ (s + 1) - z b := by
              intro s
              induction s with
              | zero =>
                intro _
                rw [prefixSum_zero]
                have h1 := prefixSum_succ z τ (j := 0) (by omega)
                simp only [prefixSum_zero, zero_add] at h1
                have h0 : (⟨0, by omega⟩ : Fin k) = idx0 := rfl
                rw [h1, h0, hτ'.2.1, sub_self]
              | succ s ih =>
                intro hs
                rw [prefixSum_succ x (toPerm τ hτm) (j := s) (by omega), ih (by omega),
                  prefixSum_succ z τ (j := s + 1) (by omega)]
                have hx_step : x (toPerm τ hτm ⟨s, by omega⟩) = z (τ ⟨s + 1, by omega⟩) := by
                  change z (eR (eR.symm ⟨τ ⟨s + 1, by omega⟩, _⟩)).val = z (τ ⟨s + 1, by omega⟩)
                  rw [Equiv.apply_symm_apply]
                rw [hx_step]
                ring
            rw [hps_eq t ht]
            have hneg := hτ'.2.2 (t + 1) (by omega) (by omega)
            have hzb_le : -z b ≤ A := by
              rw [← abs_of_neg hzb_neg]
              exact le_max_right _ _
            linarith
          · intro τ₁ hτ₁ τ₂ hτ₂ heq
            have hτ₁m : τ₁ ∈ Fiber pq := Finset.mem_coe.mp hτ₁
            have hτ₂m : τ₂ ∈ Fiber pq := Finset.mem_coe.mp hτ₂
            simp only [hτ₁m, hτ₂m, dite_true] at heq
            have h1 := (Finset.mem_filter.mp hτ₁m).2
            have h2 := (Finset.mem_filter.mp hτ₂m).2
            ext j
            by_cases hj0 : j.val = 0
            · have hj : j = idx0 := Fin.ext hj0
              rw [hj, h1.2.1, h2.2.1]
            · by_cases hjL : j.val = k - 1
              · have hj : j = idxLast := Fin.ext hjL
                rw [hj, h1.1, h2.1]
              · let i : Fin (k - 2) := ⟨j.val - 1, by omega⟩
                have hi := congrArg (fun ρ : Equiv.Perm (Fin (k - 2)) ↦ (eR (ρ i)).val) heq
                have hto1 : (eR (toPerm τ₁ hτ₁m i)).val = τ₁ ⟨i.val + 1, by omega⟩ := by
                  change (eR (eR.symm ⟨τ₁ ⟨i.val + 1, by omega⟩, _⟩)).val = _
                  rw [Equiv.apply_symm_apply]
                have hto2 : (eR (toPerm τ₂ hτ₂m i)).val = τ₂ ⟨i.val + 1, by omega⟩ := by
                  change (eR (eR.symm ⟨τ₂ ⟨i.val + 1, by omega⟩, _⟩)).val = _
                  rw [Equiv.apply_symm_apply]
                rw [hto1, hto2] at hi
                have hj_eq : (⟨i.val + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [i]; omega)
                rw [hj_eq] at hi
                exact congrArg Fin.val hi
        have hbar := prefixMax_barrier_le x A hA_pos hx_total hr_le
        have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := by positivity
        have hbar' : ((Finset.univ.filter fun ρ : Equiv.Perm (Fin (k - 2)) ↦
            prefixMax x ρ ≤ A).card : ℝ) ≤
            ((k - 2).factorial : ℝ) *
              (40000000 / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ))) := by
          have := (div_le_iff₀ hfac_pos).mp hbar
          linarith
        exact le_trans (Nat.cast_le.mpr hcard_le) hbar'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    -- Sum `1 / (1 + min p q)` over all ordered pairs `p ≠ q` in `Fin u`.
    have hsum_pairs :
        ∑ pq ∈ Pairs, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) ≤
          2 * (u : ℝ) * harmonicSum (u - 1) := by
      let LT : Finset (Fin u × Fin u) :=
        Finset.univ.filter fun pq : Fin u × Fin u ↦ pq.1.val < pq.2.val
      let GT : Finset (Fin u × Fin u) :=
        Finset.univ.filter fun pq : Fin u × Fin u ↦ pq.2.val < pq.1.val
      have hdisj : Disjoint LT GT := by
        rw [Finset.disjoint_left]
        intro pq h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have hgt := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Pairs = LT ∪ GT := by
        ext ⟨p, q⟩
        simp only [Pairs, LT, GT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hne
          exact lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
        · rintro (h | h) <;> intro heq <;> subst heq <;> omega
      have hsymm :
          ∑ pq ∈ GT, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) =
            ∑ pq ∈ LT, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_ ?_
        · intro pq hpq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩
        · intro a _ b _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro pq hpq
          exact ⟨(pq.2, pq.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩, rfl⟩
        · intro pq _
          rw [min_comm]
      have hLT :
          ∑ pq ∈ LT, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) ≤
            (u : ℝ) * harmonicSum (u - 1) := by
        have hrew :
            ∑ pq ∈ LT, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) =
              ∑ p : Fin u, ∑ q ∈ Finset.univ.filter (fun q : Fin u ↦ p.val < q.val),
                (1 : ℝ) / (1 + (p.val : ℝ)) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun pq _ ↦ ⟨pq.1, pq.2⟩) ?_ ?_ ?_ ?_
          · intro pq hpq
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2⟩⟩
          · intro a _ b _ h
            exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
          · intro ⟨p, q⟩ hpq
            exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hpq).2).2⟩, rfl⟩
          · intro pq hpq
            have hlt : pq.1.val < pq.2.val := (Finset.mem_filter.mp hpq).2
            rw [Nat.min_eq_left hlt.le]
        rw [hrew]
        have hterm : ∀ p : Fin u,
            ∑ _q ∈ Finset.univ.filter (fun q : Fin u ↦ p.val < q.val),
              (1 : ℝ) / (1 + (p.val : ℝ)) ≤
            if p.val < u - 1 then (u : ℝ) / (1 + (p.val : ℝ)) else 0 := by
          intro p
          rw [Finset.sum_const, nsmul_eq_mul]
          split_ifs with hp
          · have hcard_le : ((Finset.univ.filter fun q : Fin u ↦ p.val < q.val).card : ℝ) ≤
                (u : ℝ) := by
              have : (Finset.univ.filter fun q : Fin u ↦ p.val < q.val).card ≤ u := by
                simpa using Finset.card_le_univ (Finset.univ.filter fun q : Fin u ↦ p.val < q.val)
              exact_mod_cast this
            calc ((Finset.univ.filter fun q : Fin u ↦ p.val < q.val).card : ℝ) *
                    (1 / (1 + (p.val : ℝ)))
                ≤ (u : ℝ) * (1 / (1 + (p.val : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = (u : ℝ) / (1 + (p.val : ℝ)) := by ring
          · have hemp : Finset.univ.filter (fun q : Fin u ↦ p.val < q.val) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              have := (Finset.mem_filter.mp hq).2
              omega
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        calc ∑ p : Fin u, ∑ _q ∈ Finset.univ.filter (fun q : Fin u ↦ p.val < q.val),
                (1 : ℝ) / (1 + (p.val : ℝ))
            ≤ ∑ p : Fin u, if p.val < u - 1 then (u : ℝ) / (1 + (p.val : ℝ)) else 0 :=
              Finset.sum_le_sum fun p _ ↦ hterm p
          _ = ∑ j ∈ Finset.range (u - 1), (u : ℝ) / (1 + (j : ℝ)) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun p _ ↦ p.val) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
              · intro p₁ _ p₂ _ h; exact Fin.ext h
              · intro j hj
                have hj' := Finset.mem_range.mp hj
                exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
              · intro _ _; rfl
          _ = (u : ℝ) * harmonicSum (u - 1) := by
              unfold harmonicSum
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      rw [hunion, Finset.sum_union hdisj, hsymm]
      linarith
    have hharm_le : harmonicSum (u - 1) ≤ 1 + Real.log (d : ℝ) :=
      le_trans (harmonicSum_mono (by omega : u - 1 ≤ d)) (harmonicSum_le_one_add_log hd)
    rw [show (Finset.univ.filter _).card = T.card from rfl, hpart, Nat.cast_sum]
    calc ∑ pq ∈ Pairs, ((Fiber pq).card : ℝ)
        ≤ ∑ pq ∈ Pairs, ((k - 2).factorial : ℝ) *
            (40000000 / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ))) :=
          Finset.sum_le_sum hfiber_le
      _ = ((k - 2).factorial : ℝ) * 40000000 *
            ∑ pq ∈ Pairs, (1 : ℝ) / (1 + ((min pq.1.val pq.2.val : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun pq _ ↦ ?_
          ring
      _ ≤ ((k - 2).factorial : ℝ) * 40000000 * (2 * (u : ℝ) * harmonicSum (u - 1)) :=
          mul_le_mul_of_nonneg_left hsum_pairs (by positivity)
      _ ≤ ((k - 2).factorial : ℝ) * 40000000 * (2 * (u : ℝ) * (1 + Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hharm_le (by positivity)) (by positivity)
      _ = ((k - 2).factorial : ℝ) * (80000000 * (M.card : ℝ) * (1 + Real.log (d : ℝ))) := by
          ring

/-- Subset-intersection first moment:
`∑_{|S|=k} |S ∩ M₀| = |M₀| * C(n - 1, k - 1)`. -/
private lemma sum_powersetCard_inter_card {n k : ℕ} (hk1 : 1 ≤ k) (M₀ : Finset (Fin n)) :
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
private lemma sum_powersetCard_inter_card_falling2 {n k : ℕ} (hk2 : 2 ≤ k) (M₀ : Finset (Fin n)) :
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
private lemma finRotate_eq_add_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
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
private lemma waypoint_shift_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : StepList n)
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
private def HasSupportingChordAt {n : ℕ} (s : StepList n) (d' : ℕ) (side : Bool)
    (p k : Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
  (π p).val < d' ∧
  (π ((finRotate n)⁻¹ (p + k))).val < d' ∧
  ∀ j : Fin n, j ≠ p → j ≠ p + k →
    (if side then (-1 : ℝ) else 1) *
      det2 (s.waypoint π (p + k).val - s.waypoint π p.val)
        (s.waypoint π j.val - s.waypoint π p.val) < 0

/-- Cyclic shift invariance of `HasSupportingChordAt` in the starting vertex `p`. -/
private lemma hasSupportingChordAt_iff_shift {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : StepList n)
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
private lemma card_supportingChord_one_le {n d' : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n)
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
private lemma card_supportingChord_subset_le {n : ℕ} (d' : ℕ) [NeZero n] (hn : 3 ≤ n)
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
private lemma exists_generalPosition_openDepth_of_hasClosedDepth {n d : ℕ} (hn : 3 ≤ n)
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
/-- Common supporting-chord decomposition of `s.treatProb` for a general-position step list `s`
with `x > 0` on `i < d'` and `x < 0` on `d' ≤ i`. -/
private lemma card_simple_le_supportingChord_sum {n d' : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d' → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d' ≤ i.val → (s.steps i).1 < 0) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s.IsSimpleWalk π).card ≤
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
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s.IsSimpleWalk π) ⊆
        Finset.biUnion ({false, true} : Finset Bool) fun side ↦
          Finset.biUnion (Finset.univ : Finset (Fin n)) fun p ↦
            Finset.biUnion NonZero fun k ↦ Cover side p k := by
    intro π hπ
    have hsimp : s.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
    obtain ⟨p, q, hp, hq, hlt, hsup⟩ :=
      s.exists_supporting_chord_marked_ends hn hgp hup hdown π hsimp
    have hpq : p ≠ q := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    let k : Fin n := q - p
    have hk1 : 1 ≤ k.val := by
      by_contra h0
      have hk0 : (q - p).val = 0 := by omega
      exact hpq (sub_eq_zero.mp (Fin.ext hk0)).symm
    have hp_add_k : p + k = q := add_sub_cancel p q
    rcases hsup with hneg | hpos
    · refine Finset.mem_biUnion.mpr ⟨false, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, ?_⟩⟩⟩
      simp only [Cover, Finset.mem_filter, Finset.mem_univ, true_and, HasSupportingChordAt,
        hp_add_k, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ⟨hp, hq, hneg⟩
    · refine Finset.mem_biUnion.mpr ⟨true, by simp, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, ?_⟩⟩⟩
      simp only [Cover, Finset.mem_filter, Finset.mem_univ, true_and, HasSupportingChordAt,
        hp_add_k, ↓reduceIte]
      exact ⟨hp, hq, fun j hjp hjq ↦ by linarith [hpos j hjp hjq]⟩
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
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s.IsSimpleWalk π).card ≤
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

namespace StepList

/-- **Quadratic Low-Tukey-Depth Bound**: for all `n ≥ 3` and every step list `s` of
closed Tukey depth at most `d`,
`s.treatProb ≤ (2 d + 2 d (d - 1) H_{n - 2}) / (n - 1)`. -/
theorem treatProb_le_quad_of_closedDepth {n d : ℕ} (hn : 3 ≤ n)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤
      (2 * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) - 1) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d', s', hd'1, hd'd, hd'n, hprob, hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn s hdepth
  let M₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hM₀_card : M₀.card = d' := by
    have : M₀.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  have hcount := card_simple_le_supportingChord_sum hn s' hgp hup hdown
  have hinner : ∀ (side : Bool) (k : Fin n), 2 ≤ k.val →
      (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s' d' side 0 k π).card : ℝ)) ≤
      (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) / ((n - k.val : ℕ) : ℝ) := by
    intro side k hk2
    have hkn : k.val < n := k.isLt
    have hS_le : ∀ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s' d' side 0 k π).card ≤
        (S ∩ M₀).card * ((S ∩ M₀).card - 1) *
          (k.val - 2).factorial * (n - k.val - 1).factorial := by
      intro S hS
      have hScard : S.card = k.val := (Finset.mem_powersetCard.mp hS).2
      have h1 := card_supportingChord_subset_le d' hn k hk2 s' side S hScard
      dsimp only at h1
      let e₁ : Fin k.val ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let M : Finset (Fin k.val) := Finset.univ.filter fun j : Fin k.val ↦ (e₁ j).val.val < d'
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
      have h2 :
          (Finset.univ.filter fun τ : Equiv.Perm (Fin k.val) ↦
            τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k.val - 1, by omega⟩ ∈ M ∧
            ∀ j : ℕ, 0 < j → j < k.val →
              prefixSum (fun j ↦ (if side then (-1 : ℝ) else 1) *
                det2 (∑ i ∈ S, s'.steps i) (s'.steps (e₁ j).val)) τ j < 0).card ≤
          M.card * (M.card - 1) * (k.val - 2).factorial := by
        refine le_trans (Finset.card_le_card ?_) (card_markedEnds_le_quad hk2 M)
        intro τ hτ
        obtain ⟨h0, hL, _⟩ := (Finset.mem_filter.mp hτ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hL⟩
      rw [hM_card] at h2
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hnat :
        (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s' d' side 0 k π).card) ≤
        d' * (d' - 1) * (n - 2).choose (k.val - 2) *
          (k.val - 2).factorial * (n - k.val - 1).factorial := by
      calc _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                (S ∩ M₀).card * ((S ∩ M₀).card - 1) *
                  (k.val - 2).factorial * (n - k.val - 1).factorial :=
            Finset.sum_le_sum hS_le
        _ = (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              (S ∩ M₀).card * ((S ∩ M₀).card - 1)) *
              ((k.val - 2).factorial * (n - k.val - 1).factorial) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = d' * (d' - 1) * (n - 2).choose (k.val - 2) *
              (k.val - 2).factorial * (n - k.val - 1).factorial := by
            rw [sum_powersetCard_inter_card_falling2 hk2 M₀, hM₀_card]
            ring
    have hchoose : (n - 2).choose (k.val - 2) * (k.val - 2).factorial * (n - k.val).factorial =
        (n - 2).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k.val - 2 ≤ n - 2 by omega)
      have hsub : n - 2 - (k.val - 2) = n - k.val := by omega
      rwa [hsub] at h
    have hfac_nk : (n - k.val).factorial = (n - k.val) * (n - k.val - 1).factorial := by
      have h1 : n - k.val = (n - k.val - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hnk_pos : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
    have hcast :
        ((d' * (d' - 1) * (n - 2).choose (k.val - 2) *
          (k.val - 2).factorial * (n - k.val - 1).factorial : ℕ) : ℝ) =
        (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) / ((n - k.val : ℕ) : ℝ) := by
      have hd'sub : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by
        rw [Nat.cast_sub hd'1]; simp
      have hchooseR : (((n - 2).choose (k.val - 2) : ℝ) * ((k.val - 2).factorial : ℝ) *
          (((n - k.val : ℕ) : ℝ) * ((n - k.val - 1).factorial : ℝ))) = ((n - 2).factorial : ℝ) := by
        have := congrArg (fun t : ℕ ↦ (t : ℝ)) (hfac_nk ▸ hchoose)
        push_cast at this
        linarith
      rw [eq_div_iff hnk_pos.ne']
      push_cast
      rw [hd'sub]
      linear_combination (d' : ℝ) * ((d' : ℝ) - 1) * hchooseR
    rw [← Nat.cast_sum, ← hcast]
    exact_mod_cast hnat
  -- Combine `k = 1` and `2 ≤ k < n` and divide by `n!`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnfac : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have h1 : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hn1, Nat.factorial_succ, ← hn1]
      conv_lhs => rw [hn2, Nat.factorial_succ, ← hn2]
      ring
    have h2 := congrArg (fun t : ℕ ↦ (t : ℝ)) h1
    push_cast at h2
    have hn1sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rwa [hn1sub] at h2
  have hs'_le :
      s'.treatProb ≤
        (2 * (d' : ℝ) + 2 * (d' : ℝ) * ((d' : ℝ) - 1) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
    unfold treatProb
    have hR : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
        (n : ℝ) * ∑ side ∈ ({false, true} : Finset Bool),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
            ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
                HasSupportingChordAt s' d' side 0 k π).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      exact this
    have hsum_le :
        ∑ side ∈ ({false, true} : Finset Bool),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
            ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
                HasSupportingChordAt s' d' side 0 k π).card : ℝ) ≤
        2 * (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) * harmonicSum (n - 2) := by
      calc _ ≤ ∑ _side ∈ ({false, true} : Finset Bool),
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
                  (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) / ((n - k.val : ℕ) : ℝ) :=
            Finset.sum_le_sum fun side _ ↦ Finset.sum_le_sum fun k hk ↦
              hinner side k (Finset.mem_filter.mp hk).2
        _ = 2 * ((d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) *
              ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) := by
            simp only [Finset.sum_pair (by decide : false ≠ true), two_mul]
            rw [sum_fin_ge_two_eq_Ico
              (fun k ↦ (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) / ((n - k : ℕ) : ℝ))]
            have hpull :
                ∑ k ∈ Finset.Ico 2 n,
                  (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) / ((n - k : ℕ) : ℝ) =
                (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) *
                  ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hpull]
        _ = 2 * (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) * harmonicSum (n - 2) := by
            rw [sum_Ico_inv_sub_eq_harmonicSum hn]; ring
    have hcountR : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        (2 * (n : ℝ) * (d' : ℝ) +
          2 * (n : ℝ) * (d' : ℝ) * ((d' : ℝ) - 1) * harmonicSum (n - 2)) *
          ((n - 2).factorial : ℝ) := by
      calc _ ≤ 2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
              (n : ℝ) * (2 * (d' : ℝ) * ((d' : ℝ) - 1) * ((n - 2).factorial : ℝ) *
                harmonicSum (n - 2)) :=
            le_trans hR (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hn_pos.le))
        _ = _ := by ring
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hnfac]
    have hfac_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hn1_pos]
    nlinarith
  have hd'_real : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'd
  have hd'1_real : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'1
  have hharm_nonneg : 0 ≤ harmonicSum (n - 2) := harmonicSum_nonneg _
  have hmono :
      (2 * (d' : ℝ) + 2 * (d' : ℝ) * ((d' : ℝ) - 1) * harmonicSum (n - 2)) / ((n : ℝ) - 1) ≤
      (2 * (d : ℝ) + 2 * (d : ℝ) * ((d : ℝ) - 1) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ hn1_pos.le
    have hprod_le : (d' : ℝ) * ((d' : ℝ) - 1) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    nlinarith
  exact le_trans hprob (le_trans hs'_le hmono)

/-- **Sharp Barrier-Weighted Low-Tukey-Depth Bound**: for all `n ≥ 3`, `d ≥ 1`, and every step
list `s` of closed Tukey depth at most `d`,
`s.treatProb ≤ (2 d + 3.2 × 10^8 · d (1 + log d) H_{n - 2}) / (n - 1)`. -/
theorem treatProb_le_of_closedDepth {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (s : StepList n) (hdepth : s.HasClosedDepth d) :
    s.treatProb ≤
      (2 * (d : ℝ) +
        320000000 * (d : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2)) /
        ((n : ℝ) - 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d', s', hd'1, hd'd, hd'n, hprob, hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn s hdepth
  let M₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < d'
  have hM₀_card : M₀.card = d' := by
    have : M₀.card = (Finset.range d').card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    rw [this, Finset.card_range]
  have hcount := card_simple_le_supportingChord_sum hn s' hgp hup hdown
  have hlog_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hinner : ∀ (side : Bool) (k : Fin n), 2 ≤ k.val →
      (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s' d' side 0 k π).card : ℝ)) ≤
      80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) /
        (((k.val - 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)) := by
    intro side k hk2
    have hkn : k.val < n := k.isLt
    have hS_le : ∀ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
          HasSupportingChordAt s' d' side 0 k π).card : ℝ) ≤
        ((S ∩ M₀).card : ℝ) *
          (80000000 * (1 + Real.log (d : ℝ)) * ((k.val - 2).factorial : ℝ) *
            ((n - k.val - 1).factorial : ℝ)) := by
      intro S hS
      have hScard : S.card = k.val := (Finset.mem_powersetCard.mp hS).2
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
          simp only [z, ← Finset.mul_sum]
          congr 1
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
        · intro j₁ _ j₂ _ h; exact e₁.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiM⟩ := Finset.mem_inter.mp hi
          refine ⟨e₁.symm ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [(Finset.mem_filter.mp hiM).2]
          · simp
      have hMd : M.card ≤ d := by
        rw [hM_card]
        exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have hbar := card_markedEnds_negRoot_barrier hk2 hd z hz_sum M hMd
      rw [hM_card] at hbar
      have h1R :
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
            HasSupportingChordAt s' d' side 0 k π).card : ℝ) ≤
          ((Finset.univ.filter fun τ : Equiv.Perm (Fin k.val) ↦
            τ ⟨0, by omega⟩ ∈ M ∧ τ ⟨k.val - 1, by omega⟩ ∈ M ∧
            ∀ j : ℕ, 0 < j → j < k.val → prefixSum z τ j < 0).card : ℝ) *
            ((n - k.val - 1).factorial : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr h1
        rw [Nat.cast_mul] at h
        exact h
      calc _ ≤ ((k.val - 2).factorial : ℝ) *
              (80000000 * ((S ∩ M₀).card : ℝ) * (1 + Real.log (d : ℝ))) *
              ((n - k.val - 1).factorial : ℝ) :=
            le_trans h1R (mul_le_mul_of_nonneg_right hbar (by positivity))
        _ = ((S ∩ M₀).card : ℝ) *
              (80000000 * (1 + Real.log (d : ℝ)) * ((k.val - 2).factorial : ℝ) *
                ((n - k.val - 1).factorial : ℝ)) := by ring
    have hchoose : (n - 1).choose (k.val - 1) * (k.val - 1).factorial * (n - k.val).factorial =
        (n - 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k.val - 1 ≤ n - 1 by omega)
      have hsub : n - 1 - (k.val - 1) = n - k.val := by omega
      rwa [hsub] at h
    have hfac_k1 : (k.val - 1).factorial = (k.val - 1) * (k.val - 2).factorial := by
      have h1 : k.val - 1 = (k.val - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hfac_nk : (n - k.val).factorial = (n - k.val) * (n - k.val - 1).factorial := by
      have h1 : n - k.val = (n - k.val - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hk1_pos : (0 : ℝ) < ((k.val - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k.val - 1)
    have hnk_pos : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
    have hchooseR :
        (((n - 1).choose (k.val - 1) : ℝ) * ((k.val - 2).factorial : ℝ) *
          ((n - k.val - 1).factorial : ℝ)) =
        ((n - 1).factorial : ℝ) / (((k.val - 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)) := by
      rw [eq_div_iff (mul_pos hk1_pos hnk_pos).ne']
      have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (hfac_nk ▸ hfac_k1 ▸ hchoose)
      push_cast at h
      linarith
    have hsum_u :
        (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), ((S ∩ M₀).card : ℝ)) =
        (d' : ℝ) * ((n - 1).choose (k.val - 1) : ℝ) := by
      rw [← Nat.cast_sum, sum_powersetCard_inter_card (by omega : 1 ≤ k.val) M₀, hM₀_card]
      push_cast; rfl
    calc _ ≤ ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              ((S ∩ M₀).card : ℝ) *
                (80000000 * (1 + Real.log (d : ℝ)) * ((k.val - 2).factorial : ℝ) *
                  ((n - k.val - 1).factorial : ℝ)) :=
          Finset.sum_le_sum hS_le
      _ = (∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), ((S ∩ M₀).card : ℝ)) *
            (80000000 * (1 + Real.log (d : ℝ)) * ((k.val - 2).factorial : ℝ) *
              ((n - k.val - 1).factorial : ℝ)) := by rw [Finset.sum_mul]
      _ = 80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) *
            (((n - 1).choose (k.val - 1) : ℝ) * ((k.val - 2).factorial : ℝ) *
              ((n - k.val - 1).factorial : ℝ)) := by rw [hsum_u]; ring
      _ = 80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) /
            (((k.val - 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)) := by rw [hchooseR]; ring
  -- Combine `k = 1` and `2 ≤ k < n` and divide by `n!`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnfac1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have h1 : n.factorial = n * (n - 1).factorial := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Nat.factorial_succ]
      rw [← hn1]
    exact_mod_cast h1
  have hnfac2 : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have h1 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hn2, Nat.factorial_succ]
      rw [← hn2]
    have h2 := congrArg (fun t : ℕ ↦ (t : ℝ)) h1
    push_cast at h2
    have hn1sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rwa [hn1sub] at h2
  have hs'_le :
      s'.treatProb ≤
        (2 * (d' : ℝ) +
          320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2)) /
          ((n : ℝ) - 1) := by
    unfold treatProb
    have hR : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
        (n : ℝ) * ∑ side ∈ ({false, true} : Finset Bool),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
            ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
                HasSupportingChordAt s' d' side 0 k π).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      exact this
    have hsum_le :
        ∑ side ∈ ({false, true} : Finset Bool),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
            ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
                (Finset.univ.filter fun i : Fin n ↦ i.val < k.val).image π = S ∧
                HasSupportingChordAt s' d' side 0 k π).card : ℝ) ≤
        320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) *
          harmonicSum (n - 2) / ((n : ℝ) - 1) := by
      calc _ ≤ ∑ _side ∈ ({false, true} : Finset Bool),
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val),
                  80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) /
                    (((k.val - 1 : ℕ) : ℝ) * ((n - k.val : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun side _ ↦ Finset.sum_le_sum fun k hk ↦
              hinner side k (Finset.mem_filter.mp hk).2
        _ = 2 * (80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) *
              ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))) := by
            simp only [Finset.sum_pair (by decide : false ≠ true), two_mul]
            rw [sum_fin_ge_two_eq_Ico
              (fun k ↦ 80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) /
                (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)))]
            have hpull :
                ∑ k ∈ Finset.Ico 2 n,
                  80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) /
                    (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) =
                80000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) *
                  ∑ k ∈ Finset.Ico 2 n, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hpull]
        _ = 320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * ((n - 1).factorial : ℝ) *
              harmonicSum (n - 2) / ((n : ℝ) - 1) := by
            rw [sum_Ico_inv_prod_eq_harmonicSum hn]; ring
    have htot :
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ s'.IsSimpleWalk π).card : ℝ) ≤
        2 * (n : ℝ) * (d' : ℝ) * ((n - 2).factorial : ℝ) +
          (n : ℝ) * (320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) *
            ((n - 1).factorial : ℝ) * harmonicSum (n - 2) / ((n : ℝ) - 1)) :=
      le_trans hR (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hn_pos.le))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hnfac1, hnfac2]
    rw [hnfac2] at htot
    have hfac_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hn1_pos]
    have hcancel :
        (n : ℝ) * (320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) *
          (((n : ℝ) - 1) * ((n - 2).factorial : ℝ)) * harmonicSum (n - 2) / ((n : ℝ) - 1)) =
        (n : ℝ) * (320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) *
          ((n - 2).factorial : ℝ) * harmonicSum (n - 2)) := by
      field_simp [hn1_pos.ne']
    rw [hcancel] at htot
    nlinarith
  have hd'_real : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'd
  have hharm_nonneg : 0 ≤ harmonicSum (n - 2) := harmonicSum_nonneg _
  have hmono :
      (2 * (d' : ℝ) +
        320000000 * (d' : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2)) / ((n : ℝ) - 1) ≤
      (2 * (d : ℝ) +
        320000000 * (d : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ hn1_pos.le
    have hcoeff : 0 ≤ 2 + 320000000 * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2) := by positivity
    nlinarith
  exact le_trans hprob (le_trans hs'_le hmono)

/-- **Unconditional Uniform Upper Bound**: for every `n ≥ 3` and every admissible step list
`s : StepList n`,
`s.treatProb ≤ 2 × 10^10 · (1 + log n)^(5 / 2) / √n`. -/
theorem treatProb_le_uniform {n : ℕ} (hn : 3 ≤ n) (s : StepList n) :
    s.treatProb ≤
      20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_ge1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
  have hL52_ge1 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) :=
    Real.one_le_rpow hL_ge1 (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hn6 : n < 6
  · have hsqrt_le : Real.sqrt (n : ℝ) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by exact_mod_cast (by omega : n ≤ 9)⟩
    calc s.treatProb ≤ 1 := s.treatProb_le_one
      _ ≤ 20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
          rw [le_div_iff₀ hsqrt_pos]; nlinarith
  · push Not at hn6
    have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      have hexp : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp
    let th : ℝ := 30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
    have hth_ge1 : 1 ≤ th := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith
      dsimp [th]; linarith
    let d : ℕ := Nat.ceil th
    have hd_ge : th ≤ (d : ℝ) := Nat.le_ceil th
    have hd1 : 1 ≤ d := by
      have : (1 : ℝ) ≤ (d : ℝ) := le_trans hth_ge1 hd_ge
      exact_mod_cast this
    have hd_lt : (d : ℝ) < th + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd_le31 : (d : ℝ) ≤ 31 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith
      dsimp [th] at hd_lt; linarith
    by_cases hdepth : s.HasClosedDepth (d - 1)
    · have hdepth_d : s.HasClosedDepth d := hdepth.mono (Nat.sub_le d 1)
      by_cases hdn : d ≤ n
      · have hlow := s.treatProb_le_of_closedDepth hn hd1 hdepth_d
        have hlog_d : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdn)
        have hharm : harmonicSum (n - 2) ≤ 1 + Real.log (n : ℝ) := by
          have h1 := harmonicSum_le_one_add_log (by omega : 1 ≤ n - 2)
          have h2 : Real.log ((n - 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 2))
              (by exact_mod_cast (by omega : n - 2 ≤ n))
          linarith
        have hsqrt_prod :
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
              Real.sqrt (n : ℝ) * Real.sqrt (1 + Real.log (n : ℝ)) := by
          rw [Real.sqrt_mul hn_pos.le]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hsqrt_pos.le
        have hL52 :
            Real.sqrt (1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 =
              (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
          have hL_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + Real.log (n : ℝ)) 2,
            ← Real.rpow_add hL_pos]
          norm_num
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hnum_le :
            2 * (d : ℝ) + 320000000 * (d : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2) ≤
            320000002 * (d : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
          have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
          have hsq_ge1 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
          have hprod : (1 + Real.log (d : ℝ)) * harmonicSum (n - 2) ≤
              (1 + Real.log (n : ℝ)) ^ 2 := by
            have h1 : 0 ≤ 1 + Real.log (d : ℝ) := by
              linarith [Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))]
            have h2 : 1 + Real.log (d : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
            nlinarith [harmonicSum_nonneg (n - 2)]
          nlinarith
        have hstep1 :
            320000002 * (d : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 ≤
            320000002 * (31 * Real.sqrt (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
          have hd_bound : (d : ℝ) ≤ 31 * Real.sqrt (n : ℝ) * Real.sqrt (1 + Real.log (n : ℝ)) :=
            le_trans hd_le31 (by nlinarith)
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_bound (by norm_num : (0 : ℝ) ≤ 320000002))
            (sq_nonneg (1 + Real.log (n : ℝ)))
          calc _ ≤ 320000002 * (31 * Real.sqrt (n : ℝ) * Real.sqrt (1 + Real.log (n : ℝ))) *
                  (1 + Real.log (n : ℝ)) ^ 2 := hmul
            _ = 320000002 * (31 * Real.sqrt (n : ℝ)) *
                  (Real.sqrt (1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2) := by ring
            _ = _ := by rw [hL52]
        have hn_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        have hden : 5 * (n : ℝ) ≤ 6 * ((n : ℝ) - 1) := by linarith
        calc s.treatProb
            ≤ (2 * (d : ℝ) +
                320000000 * (d : ℝ) * (1 + Real.log (d : ℝ)) * harmonicSum (n - 2)) /
                ((n : ℝ) - 1) := hlow
          _ ≤ (320000002 * (31 * Real.sqrt (n : ℝ)) *
                (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2)) / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_right (le_trans hnum_le hstep1) hn1_pos.le
          _ ≤ 20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
              rw [div_le_div_iff₀ hn1_pos hsqrt_pos]
              have hL52_nonneg : 0 ≤ (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by positivity
              have : 320000002 * (31 * Real.sqrt (n : ℝ)) *
                  (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) * Real.sqrt (n : ℝ) =
                  9920000062 * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
                calc _ = 9920000062 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                        (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by ring
                  _ = _ := by rw [hn_eq]
              rw [this]
              nlinarith
      · -- `n < d`: then `√n ≤ 31 √(log n)`, so the RHS is already `≥ 1`.
        have hnd : (n : ℝ) < (d : ℝ) := by exact_mod_cast (not_le.mp hdn)
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ 31 * Real.sqrt (Real.log (n : ℝ)) := by
          have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
              31 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
            have h2 := le_trans hnd.le hd_le31
            rw [Real.sqrt_mul hn_pos.le] at h2
            linarith
          nlinarith
        have hlog_le : Real.sqrt (Real.log (n : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
          have h1 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
            rw [Real.sqrt_le_iff]
            exact ⟨hlog_nonneg, by nlinarith⟩
          linarith
        have hL_le_L52 : 1 + Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
          conv_lhs => rw [← Real.rpow_one (1 + Real.log (n : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        calc s.treatProb ≤ 1 := s.treatProb_le_one
          _ ≤ 20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
              rw [le_div_iff₀ hsqrt_pos]
              nlinarith
    · -- High Tukey depth: `s.treatProb ≤ 2 / (n - 1)`.
      have hhigh := s.treatProb_le_two_div_of_highDepth hn6 hd1 hdepth hd_ge
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hsqrt_le_n1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by
        rw [Real.sqrt_le_iff]
        exact ⟨hn1_pos.le, by nlinarith⟩
      calc s.treatProb ≤ 2 / ((n : ℝ) - 1) := hhigh
        _ ≤ 20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
            rw [div_le_div_iff₀ hn1_pos hsqrt_pos]
            nlinarith

end StepList

/-- **Unconditional Uniform Upper Bound on `maxTreatProb`**: for every `n ≥ 3`,
`maxTreatProb n ≤ 2 × 10^10 · (1 + log n)^(5 / 2) / √n`. -/
theorem maxTreatProb_le_uniform {n : ℕ} (hn : 3 ≤ n) :
    maxTreatProb n ≤
      20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb hn).1
  rw [← hs]
  exact s.treatProb_le_uniform hn

/-- **Unconditional Vanishing of `maxTreatProb`**: `maxTreatProb n → 0` as `n → ∞`. -/
theorem tendsto_maxTreatProb_zero :
    Filter.Tendsto maxTreatProb Filter.atTop (nhds 0) := by
  have hzero :
      Filter.Tendsto
        (fun n : ℕ ↦ 20000000000 * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) := by
    have hlog_o := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 10 by norm_num)
    have hlog_tend :
        Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 10)) Filter.atTop (nhds 0) :=
      hlog_o.tendsto_div_nhds_zero
    have hinv_tend :
        Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ ((1 : ℝ) / 10)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 10))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx.le, ← one_div]
    have hbase :
        Filter.Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x ^ ((1 : ℝ) / 10))
          Filter.atTop (nhds 0) := by
      have h := hinv_tend.add hlog_tend
      simp only [add_zero] at h
      refine h.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    have hpow :
        Filter.Tendsto (fun x : ℝ ↦ ((1 + Real.log x) / x ^ ((1 : ℝ) / 10)) ^ ((5 : ℝ) / 2))
          Filter.atTop (nhds 0) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ y ^ ((5 : ℝ) / 2)) 0 :=
        Real.continuousAt_rpow_const 0 ((5 : ℝ) / 2) (Or.inr (by norm_num))
      have h0 : (0 : ℝ) ^ ((5 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
      rw [← h0]
      exact hcont.tendsto.comp hbase
    have hq_tend :
        Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ ((1 : ℝ) / 4)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 4))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx.le, ← one_div]
    have hprod :
        Filter.Tendsto
          (fun x : ℝ ↦ 20000000000 * (((1 + Real.log x) / x ^ ((1 : ℝ) / 10)) ^ ((5 : ℝ) / 2) *
            (1 / x ^ ((1 : ℝ) / 4))))
          Filter.atTop (nhds 0) := by
      have h := (hpow.mul hq_tend).const_mul (20000000000 : ℝ)
      simpa using h
    have hnat := hprod.comp tendsto_natCast_atTop_atTop
    refine hnat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_nonneg : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))]
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow hL_nonneg (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
    have hexp : ((1 : ℝ) / 10) * ((5 : ℝ) / 2) = (1 : ℝ) / 4 := by norm_num
    rw [hexp]
    have hpow_mul :
        (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    rw [div_mul_div_comm, mul_one, hpow_mul, mul_div_assoc]
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb hn).1
    rw [← hs]
    exact s.treatProb_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact maxTreatProb_le_uniform hn

end SupportingChordBounds

end Rwd
