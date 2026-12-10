/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropModel

/-!
# Periodic Lift, Universal Separated Bound (`S ≤ 2`), and Crossing Deficits

This module builds the `H`-periodic lift `liftVert : ℤ → Plane` of a residual cycle `resCycle σ pl`
and proves:
1. Walk-to-lift non-crossing bridges (`valid_no_cross_u`, `valid_no_cross_edges`) and the vertical
   slab crossing lemma `vert_seg_cross`.
2. **Lemma 1** (`separated_valid_le_two`): for every separated placement `pl = .dist g₁ g₂ hne`,
   `(validSlots T σ pl).card ≤ 2`.
3. **Lemma 5 separated building blocks**: Crossing Criterion & One-Sidedness, Double-Crossing Zero,
   and Same-Sign Single-Crossing Deficit.
-/

@[expose] public section

namespace Rwd

namespace IndividualDropSep

open Finset TallRisesComb TallRisesGeom TallRisesWalk IndividualDropModel

private lemma mem_segment_trans {p q a c z : Plane}
    (ha : a ∈ segment ℝ p q) (hc : c ∈ segment ℝ p q) (hz : z ∈ segment ℝ a c) :
    z ∈ segment ℝ p q := by
  rcases ha with ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩
  rcases hc with ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s * u₁ + t * u₂, s * v₁ + t * v₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-! ### Section 1: Periodic Lift & Walk Non-Crossing Bridges -/

/-- The `j`-th step vector of the residual cycle `resCycle σ pl`. -/
noncomputable def resStep {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (j : Fin (m + 2)) : Plane :=
  T.s.steps ((resCycle σ pl)[j.val]'(by rw [resCycle_length]; exact j.isLt))

/-- Cyclic prefix sum `∑_{r < j} resStep r` for `j : ℕ`. -/
noncomputable def cycVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (j : ℕ) : Plane :=
  ∑ r : Fin (m + 2) with r.val < j, resStep T σ pl r

/-- Helper: integer mod `m + 2` as `Fin (m + 2)`. -/
def modFin (m : ℕ) (z : ℤ) : Fin (m + 2) :=
  ⟨(z % ((m + 2 : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (m + 2 : ℕ) := by positivity
    have hlt := Int.emod_lt_of_pos z hpos
    have hnn := Int.emod_nonneg z hpos.ne'
    omega⟩

/-- The `H`-periodic lift `V : ℤ → Plane` of `resCycle σ pl`:
`liftVert T σ pl (q * (m + 2) + r) = cycVert r + (0, q * H)`. -/
noncomputable def liftVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) : Plane :=
  let q : ℤ := z / ((m + 2 : ℕ) : ℤ)
  cycVert T σ pl (modFin m z).val + (0, (q : ℝ) * T.H)

lemma sum_resStep {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) :
    ∑ r : Fin (m + 2), resStep T σ pl r = (0, T.H) := by
  have hperm := rawInsert_perm σ pl ⟨0, by omega⟩
  have hsum_all : ∑ j : Fin (m + 3), T.s.steps j = 0 := T.s.sum_eq_zero
  let hpi := (rawInsertPerm σ pl ⟨0, by omega⟩).val
  have hpi0 : hpi ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    (rawInsertPerm σ pl ⟨0, by omega⟩).property
  have hsum_pi : ∑ j : Fin (m + 3), T.s.steps (hpi j) = 0 := by
    rw [Equiv.sum_comp hpi T.s.steps]; exact hsum_all
  have hsplit : ∑ j : Fin (m + 3), T.s.steps (hpi j) =
      T.s.steps (hpi ⟨0, by omega⟩) + ∑ r : Fin (m + 2), resStep T σ pl r := by
    let f : Fin (m + 2) → Fin (m + 3) := fun r => ⟨r.val + 1, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (m + 3))) =
        insert ⟨0, by omega⟩ (Finset.univ.image f) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
        Fin.ext_iff, f]
      by_cases hj : j.val = 0
      · exact Or.inl hj
      · exact Or.inr ⟨⟨j.val - 1, by omega⟩, by dsimp; omega⟩
    rw [huniv, Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, f]
      rintro ⟨r, hr⟩; omega)]
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; simp [f] at this; omega))]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hget : hpi (f r) = (resCycle σ pl)[r.val]'(by rw [resCycle_length]; exact r.isLt) := by
      have hp := permList_rawInsertPerm σ pl ⟨0, by omega⟩
      have h1 : (permList hpi)[r.val + 1]'(by simp [permList]) = hpi (f r) := by
        simp [permList, f]
      have h2 : (rawInsert σ pl ⟨0, by omega⟩)[r.val + 1]'(by
          rw [rawInsert_length]; omega) =
          (resCycle σ pl)[r.val]'(by rw [resCycle_length]; exact r.isLt) := by
        simp [rawInsert]
      rw [← h1, ← h2]
      have hq := congrArg (fun l => l[r.val + 1]?) hp
      rw [List.getElem?_eq_getElem (by simp [permList]),
          List.getElem?_eq_getElem (by rw [rawInsert_length]; omega)] at hq
      exact Option.some.inj hq
    rw [hget]; rfl
  rw [hsplit, hpi0] at hsum_pi
  have hu : T.s.steps ⟨0, by omega⟩ = (0, -T.H) := by
    ext
    · exact T.hu_x
    · simp [NormIndDrop.H, NormIndDrop.uIdx]
  rw [hu] at hsum_pi
  ext
  · have := congrArg Prod.fst hsum_pi; simp at this; linarith
  · have := congrArg Prod.snd hsum_pi; simp at this; linarith

lemma cycVert_zero {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) : cycVert T σ pl 0 = 0 := by
  simp [cycVert]

lemma cycVert_full {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) : cycVert T σ pl (m + 2) = (0, T.H) := by
  unfold cycVert
  have h : (Finset.univ.filter fun r : Fin (m + 2) => r.val < m + 2) = Finset.univ := by
    ext r; simp
  rw [h, sum_resStep]

lemma cycVert_succ {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (j : Fin (m + 2)) :
    cycVert T σ pl (j.val + 1) = cycVert T σ pl j.val + resStep T σ pl j := by
  unfold cycVert
  have h : (Finset.univ.filter fun r : Fin (m + 2) => r.val < j.val + 1) =
      insert j (Finset.univ.filter fun r : Fin (m + 2) => r.val < j.val) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma liftVert_add_period {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    liftVert T σ pl (z + ((m + 2 : ℕ) : ℤ)) = liftVert T σ pl z + (0, T.H) := by
  unfold liftVert modFin
  have hpos : (0 : ℤ) < (m + 2 : ℕ) := by positivity
  have hmod : (z + ((m + 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ) = z % ((m + 2 : ℕ) : ℤ) :=
    Int.add_emod_right z ((m + 2 : ℕ) : ℤ)
  have hdiv : (z + ((m + 2 : ℕ) : ℤ)) / ((m + 2 : ℕ) : ℤ) = z / ((m + 2 : ℕ) : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hpos.ne']
  simp only [hmod, hdiv]
  ext
  · simp
  · simp; ring

lemma liftVert_sub_period {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    liftVert T σ pl (z - ((m + 2 : ℕ) : ℤ)) = liftVert T σ pl z - (0, T.H) := by
  have h := liftVert_add_period T σ pl (z - ((m + 2 : ℕ) : ℤ))
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma liftVert_add_mul_period {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z q : ℤ) :
    liftVert T σ pl (z + ((m + 2 : ℕ) : ℤ) * q) = liftVert T σ pl z + (0, (q : ℝ) * T.H) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + ((m + 2 : ℕ) : ℤ) * ((n : ℤ) + 1) =
        (z + ((m + 2 : ℕ) : ℤ) * (n : ℤ)) + ((m + 2 : ℕ) : ℤ) by ring,
      liftVert_add_period, ih]
    ext
    · simp
    · simp only [Prod.snd_add, Int.cast_add, Int.cast_natCast, Int.cast_one]; ring
  | pred n ih =>
    rw [show z + ((m + 2 : ℕ) : ℤ) * (-(n : ℤ) - 1) =
        (z + ((m + 2 : ℕ) : ℤ) * -(n : ℤ)) - ((m + 2 : ℕ) : ℤ) by ring,
      liftVert_sub_period, ih]
    ext
    · simp
    · simp only [Prod.snd_sub, Prod.snd_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
        Int.cast_one]; ring

lemma liftVert_succ {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    liftVert T σ pl (z + 1) = liftVert T σ pl z + resStep T σ pl (modFin m z) := by
  have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
  let M : ℤ := ((m + 2 : ℕ) : ℤ)
  let r : ℤ := z % M
  let q : ℤ := z / M
  have hr_nn : 0 ≤ r := Int.emod_nonneg z hpos.ne'
  have hr_lt : r < M := Int.emod_lt_of_pos z hpos
  have hzq : z = M * q + r := (Int.mul_ediv_add_emod z M).symm
  have hmf : (modFin m z).val = r.toNat := rfl
  by_cases hr1 : r + 1 < M
  · have hmod1 : (z + 1) % M = r + 1 := by
      have : z + 1 = M * q + (r + 1) := by omega
      rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hr1]
    have hdiv1 : (z + 1) / M = q := by
      have : z + 1 = M * q + (r + 1) := by omega
      rw [this, Int.mul_add_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt (by omega) hr1, add_zero]
    unfold liftVert
    dsimp only
    change cycVert T σ pl ((z + 1) % M).toNat + (0, (((z + 1) / M : ℤ) : ℝ) * T.H) =
      cycVert T σ pl (modFin m z).val + (0, (q : ℝ) * T.H) + resStep T σ pl (modFin m z)
    rw [hmod1, hdiv1]
    have hnat : (r + 1).toNat = (modFin m z).val + 1 := by simp only [hmf]; omega
    rw [hnat, cycVert_succ]
    ext
    · simp
    · simp; ring
  · have hr_eq : r + 1 = M := by omega
    have hmod1 : (z + 1) % M = 0 := by
      have : z + 1 = M * (q + 1) := by linarith
      rw [this, Int.mul_emod_right]
    have hdiv1 : (z + 1) / M = q + 1 := by
      have : z + 1 = M * (q + 1) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ hpos.ne']
    unfold liftVert
    dsimp only
    change cycVert T σ pl ((z + 1) % M).toNat + (0, (((z + 1) / M : ℤ) : ℝ) * T.H) =
      cycVert T σ pl (modFin m z).val + (0, (q : ℝ) * T.H) + resStep T σ pl (modFin m z)
    rw [hmod1, hdiv1, Int.toNat_zero, cycVert_zero, zero_add]
    have hsucc : (modFin m z).val + 1 = m + 2 := by simp only [hmf]; omega
    have hfull := cycVert_succ T σ pl (modFin m z)
    rw [hsucc, cycVert_full] at hfull
    ext
    · have := congrArg Prod.fst hfull; simp at this ⊢; linarith
    · have := congrArg Prod.snd hfull; simp at this ⊢; linarith

/-- Waypoint `r + 1` of `rawInsertPerm σ pl k` equals `liftVert (k + r) - liftVert k - (0, H)`. -/
lemma waypoint_eq_liftVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    ∀ r : ℕ, r ≤ m + 2 →
      T.s.waypoint (rawInsertPerm σ pl k).val (r + 1) =
        liftVert T σ pl ((k.val : ℤ) + r) - liftVert T σ pl (k.val : ℤ) - (0, T.H) := by
  intro r hr
  induction r with
  | zero =>
    have h0 : (rawInsertPerm σ pl k).val ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      (rawInsertPerm σ pl k).property
    have h1 := T.s.waypoint_succ (rawInsertPerm σ pl k).val ⟨0, by omega⟩
    dsimp only at h1
    rw [zero_add, T.s.waypoint_zero, zero_add, h0] at h1
    rw [h1]
    ext
    · simpa using T.hu_x
    · simp [NormIndDrop.H, NormIndDrop.uIdx]
  | succ r ih =>
    have hstep := T.s.waypoint_succ (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩
    dsimp only at hstep
    rw [hstep, ih (by omega)]
    have hpi : (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ =
        (resCycle σ pl)[(k.val + r) % (m + 2)]'(by
          rw [resCycle_length]; exact Nat.mod_lt _ (by omega)) := by
      have hp := permList_rawInsertPerm σ pl k
      have h1 : (permList (rawInsertPerm σ pl k).val)[r + 1]'(by simp [permList]; omega) =
          (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ := by simp [permList]
      have h2 : (rawInsert σ pl k)[r + 1]'(by rw [rawInsert_length]; omega) =
          ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[r]'(by
            simp only [List.length_append, List.length_drop, List.length_take, resCycle_length,
              Nat.min_eq_left k.isLt.le]; omega) := by
        simp [rawInsert]
      have h12 : (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ =
          ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[r]'(by
            simp only [List.length_append, List.length_drop, List.length_take, resCycle_length,
              Nat.min_eq_left k.isLt.le]; omega) := by
        rw [← h1, ← h2]
        have hq := congrArg (fun l => l[r + 1]?) hp
        rw [List.getElem?_eq_getElem (by simp [permList]; omega),
            List.getElem?_eq_getElem (by rw [rawInsert_length]; omega)] at hq
        exact Option.some.inj hq
      rw [h12]
      have hdl : ((resCycle σ pl).drop k.val).length = m + 2 - k.val := by
        simp [resCycle_length]
      by_cases hlt : r < m + 2 - k.val
      · rw [List.getElem_append_left (by omega), List.getElem_drop]
        congr 1; rw [Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1
        have hsum : k.val + r = (m + 2) + (r - (m + 2 - k.val)) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hdl]
    have hmod : (modFin m ((k.val : ℤ) + (r : ℤ))).val = (k.val + r) % (m + 2) := by
      unfold modFin
      dsimp only
      have hnat : ((k.val : ℤ) + (r : ℤ)) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
      rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
    have hres : T.s.steps ((rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩) =
        resStep T σ pl (modFin m ((k.val : ℤ) + (r : ℤ))) := by
      rw [hpi]; unfold resStep; congr 2
    rw [hres]
    have hcast : ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = ((k.val : ℤ) + (r : ℤ)) + 1 := by
      push_cast; ring
    rw [hcast, liftVert_succ]
    ext
    · simp; ring
    · simp; ring

/-- Distinct `x`-coordinates: for `1 ≤ r ≤ m + 1`, `(liftVert (k + r)).1 ≠ (liftVert k).1`. -/
lemma liftVert_x_ne {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m + 1) :
    (liftVert T σ pl ((k.val : ℤ) + r)).1 ≠ (liftVert T σ pl (k.val : ℤ)).1 := by
  let π := (rawInsertPerm σ pl k).val
  have hwp := waypoint_eq_liftVert T σ pl k r (by omega)
  intro heq
  have hwx : (T.s.waypoint π (r + 1)).1 = 0 := by
    rw [hwp]; simp [heq]
  have hpi0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := (rawInsertPerm σ pl k).property
  let I : Finset (Fin (m + 3)) :=
    (Finset.univ.filter fun j : Fin (m + 3) => 1 ≤ j.val ∧ j.val < r + 1).image π
  have hI_nonempty : I.Nonempty := by
    refine ⟨π ⟨1, by omega⟩, Finset.mem_image.mpr ⟨⟨1, by omega⟩, ?_, rfl⟩⟩
    simp; omega
  have hI_ssub : I ⊂ Finset.univ.erase ⟨0, by omega⟩ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hj0 : j = ⟨0, by omega⟩ := π.injective (h0.trans hpi0.symm)
      have := (Finset.mem_filter.mp hj).2.1
      rw [hj0] at this; simp at this
    · intro heqI
      have hmem : π ⟨m + 2, by omega⟩ ∈ I := by
        rw [heqI]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have := congrArg Fin.val (π.injective (h0.trans hpi0.symm))
        simp at this
      rcases Finset.mem_image.mp hmem with ⟨j, hj, heqj⟩
      have hjeq : j.val = m + 2 := congrArg Fin.val (π.injective heqj)
      have hjlt : j.val < r + 1 := (Finset.mem_filter.mp hj).2.2
      omega
  have hsumI : ∑ x ∈ I, (T.s.steps x).1 = 0 := by
    rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
    have hwp_def : (T.s.waypoint π (r + 1)).1 =
        ∑ j : Fin (m + 3) with j.val < r + 1, (T.s.steps (π j)).1 := by
      unfold StepList.waypoint; rw [Prod.fst_sum]
    rw [hwp_def] at hwx
    have hsplit : (Finset.univ.filter fun j : Fin (m + 3) => j.val < r + 1) =
        insert ⟨0, by omega⟩ (Finset.univ.filter fun j : Fin (m + 3) =>
          1 ≤ j.val ∧ j.val < r + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hwx
    rw [hpi0, T.hu_x, zero_add] at hwx
    exact hwx
  exact T.hsubsum_x I hI_nonempty hI_ssub hsumI

/-- Non-crossing with `u`: if `k ∈ validSlots T σ pl` and `1 ≤ r ≤ m`, then edge `k + r` of the
lift is disjoint from the vertical segment `[liftVert k, liftVert (k + m + 2)]`. -/
lemma mem_validSlots_iff {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    k ∈ validSlots T σ pl ↔ T.s.IsSimpleWalk (rawInsertPerm σ pl k).val := by
  classical
  unfold validSlots
  simp

lemma valid_no_cross_u {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ pl) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m) :
    ¬ ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r))
        (liftVert T σ pl ((k.val : ℤ) + r + 1)) ∧
      z ∈ segment ℝ (liftVert T σ pl (k.val : ℤ))
        (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) := by
  have hsimp : T.s.IsSimpleWalk (rawInsertPerm σ pl k).val :=
    (mem_validSlots_iff T σ pl k).mp hk
  have hm := T.hm
  rintro ⟨z, hz1, hz2⟩
  let c : Plane := liftVert T σ pl (k.val : ℤ) + (0, T.H)
  let z' : Plane := z - c
  have h1 : z' ∈ T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ := by
    unfold StepList.closedStepSeg; rw [closedSeg_eq_segment]
    have hw1 := waypoint_eq_liftVert T σ pl k r (by omega)
    have hw2 := waypoint_eq_liftVert T σ pl k (r + 1) (by omega)
    have hcast : ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = (k.val : ℤ) + r + 1 := by push_cast; ring
    rw [hcast] at hw2
    rcases hz1 with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    dsimp only
    rw [hw1, hw2]
    have hb_eq : b = 1 - a := by linarith
    ext <;> (simp only [z', c, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb_eq]; ring)
  have h2 : z' ∈ T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨0, by omega⟩ := by
    unfold StepList.closedStepSeg; rw [closedSeg_eq_segment]
    have hw0 : T.s.waypoint (rawInsertPerm σ pl k).val 0 = 0 := T.s.waypoint_zero _
    have hw1 : T.s.waypoint (rawInsertPerm σ pl k).val 1 = (0, -T.H) := by
      have := waypoint_eq_liftVert T σ pl k 0 (by omega)
      simpa using this
    rw [show (0 : ℕ) + 1 = 1 from rfl, hw0, hw1]
    rcases hz2 with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, a, hb, ha, by linarith, ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hper := liftVert_add_period T σ pl (k.val : ℤ)
    ext <;> (simp only [z', c, hper, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, hb_eq]; ring)
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) _).mp hsimp
  have hinter := hseg ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by simp [Fin.lt_def])
  have hmem : z' ∈ T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨0, by omega⟩ ∩
      T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ := ⟨h2, h1⟩
  rw [hinter] at hmem
  have hne1 : r ≠ 0 := by omega
  have hne2 : r ≠ m + 1 := by omega
  simp [hne1, hne2] at hmem

/-- Non-crossing between two non-adjacent lift edges `r₁` and `r₂` (`0 ≤ r₁`, `r₁ + 1 < r₂`,
`r₂ < m + 2`). -/
lemma valid_no_cross_edges {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ pl) {r₁ r₂ : ℕ} (h12 : r₁ + 1 < r₂) (hr2 : r₂ < m + 2) :
    ¬ ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r₁))
        (liftVert T σ pl ((k.val : ℤ) + r₁ + 1)) ∧
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r₂))
        (liftVert T σ pl ((k.val : ℤ) + r₂ + 1)) := by
  have hsimp : T.s.IsSimpleWalk (rawInsertPerm σ pl k).val :=
    (mem_validSlots_iff T σ pl k).mp hk
  have hm := T.hm
  rintro ⟨z, hz1, hz2⟩
  let c : Plane := liftVert T σ pl (k.val : ℤ) + (0, T.H)
  let z' : Plane := z - c
  have hmem : ∀ (r : ℕ) (hr : r < m + 2),
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r))
        (liftVert T σ pl ((k.val : ℤ) + r + 1)) →
      z' ∈ T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨r + 1, by omega⟩ := by
    intro r hr hz
    unfold StepList.closedStepSeg; rw [closedSeg_eq_segment]
    have hw1 := waypoint_eq_liftVert T σ pl k r (by omega)
    have hw2 := waypoint_eq_liftVert T σ pl k (r + 1) (by omega)
    have hcast : ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = (k.val : ℤ) + r + 1 := by push_cast; ring
    rw [hcast] at hw2
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    dsimp only
    rw [hw1, hw2]
    have hb_eq : b = 1 - a := by linarith
    ext <;> (simp only [z', c, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb_eq]; ring)
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) _).mp hsimp
  have hinter := hseg ⟨r₁ + 1, by omega⟩ ⟨r₂ + 1, by omega⟩ (by simp [Fin.lt_def]; omega)
  have hboth : z' ∈ T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨r₁ + 1, by omega⟩ ∩
      T.s.closedStepSeg (rawInsertPerm σ pl k).val ⟨r₂ + 1, by omega⟩ :=
    ⟨hmem r₁ (by omega) hz1, hmem r₂ hr2 hz2⟩
  rw [hinter] at hboth
  have hne1 : r₂ ≠ r₁ + 1 := by omega
  simp [hne1] at hboth

/-- Vertical-segment crossing lemma: if `p₁, p₂` lie on opposite sides of `x` and both have
`y ∈ [yLo, yHi]`, then `[p₁, p₂]` meets `[(x, yLo), (x, yHi)]`. -/
lemma vert_seg_cross {p₁ p₂ : Plane} {x yLo yHi : ℝ}
    (hx : (p₁.1 < x ∧ x < p₂.1) ∨ (p₂.1 < x ∧ x < p₁.1))
    (hy1 : yLo ≤ p₁.2 ∧ p₁.2 ≤ yHi) (hy2 : yLo ≤ p₂.2 ∧ p₂.2 ≤ yHi) :
    ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ (x, yLo) (x, yHi) := by
  have hne : p₂.1 - p₁.1 ≠ 0 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  let t : ℝ := (x - p₁.1) / (p₂.1 - p₁.1)
  have ht0 : 0 ≤ t := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · rw [div_le_iff_of_neg (by linarith)]; linarith
  let z : Plane := (1 - t) • p₁ + t • p₂
  have hzx : z.1 = x := by
    simp only [z, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
    field_simp [hne]; ring
  have hzy_lo : yLo ≤ z.2 := by
    simp only [z, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hzy_hi : z.2 ≤ yHi := by
    simp only [z, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  refine ⟨z, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
  by_cases hyl : yLo = yHi
  · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    ext
    · simp [hzx]
    · simp; linarith
  · have hylt : yLo < yHi := lt_of_le_of_ne (by linarith) hyl
    let s : ℝ := (z.2 - yLo) / (yHi - yLo)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    ext
    · simp [hzx]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
      have hne' : yHi - yLo ≠ 0 := by linarith
      field_simp [hne']; ring

/-- If a segment `[p₁, p₂]` crosses `y = y₀` from outside `y₀` to inside the slab `[yLo, yHi]`
and avoids the vertical segment `[(x, yLo), (x, yHi)]`, then `segXAt p₁ p₂ y₀` lies on the same
side of `x` as the slab endpoint. -/
lemma segXAt_same_side_of_no_cross_u {p₁ p₂ : Plane} {x yLo yHi y₀ : ℝ}
    (hp : p₁.2 < p₂.2) (hy0 : p₁.2 ≤ y₀ ∧ y₀ ≤ p₂.2)
    (hy0_slab : yLo ≤ y₀ ∧ y₀ ≤ yHi) (hp2_slab : yLo ≤ p₂.2 ∧ p₂.2 ≤ yHi)
    (hno : ¬ ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ (x, yLo) (x, yHi)) :
    (p₂.1 < x → segXAt p₁ p₂ y₀ < x) ∧ (x < p₂.1 → x < segXAt p₁ p₂ y₀) := by
  have hmem : (segXAt p₁ p₂ y₀, y₀) ∈ segment ℝ p₁ p₂ :=
    segXAt_mem_segment hy0.1 hy0.2 hp
  have hne : segXAt p₁ p₂ y₀ ≠ x := by
    intro heq
    apply hno
    refine ⟨(segXAt p₁ p₂ y₀, y₀), hmem, ?_⟩
    rw [heq]
    by_cases hyl : yLo = yHi
    · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      ext
      · simp
      · simp; linarith
    · have hylt : yLo < yHi := lt_of_le_of_ne (by linarith) hyl
      let s : ℝ := (y₀ - yLo) / (yHi - yLo)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨1 - s, s, by linarith,
        div_nonneg (by linarith) (by linarith), by ring, ?_⟩
      ext
      · simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
        have hne' : yHi - yLo ≠ 0 := by linarith
        field_simp [hne']; ring
  constructor
  · intro hlt
    by_contra hge
    have hgt : x < segXAt p₁ p₂ y₀ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    obtain ⟨z, hz_sub, hz_u⟩ := vert_seg_cross (p₁ := (segXAt p₁ p₂ y₀, y₀)) (p₂ := p₂)
      (Or.inr ⟨hlt, hgt⟩) hy0_slab hp2_slab
    exact hno ⟨z, mem_segment_trans hmem (right_mem_segment ℝ p₁ p₂) hz_sub, hz_u⟩
  · intro hgt
    by_contra hle
    have hlt : segXAt p₁ p₂ y₀ < x := lt_of_le_of_ne (not_lt.mp hle) hne
    obtain ⟨z, hz_sub, hz_u⟩ := vert_seg_cross (p₁ := (segXAt p₁ p₂ y₀, y₀)) (p₂ := p₂)
      (Or.inl ⟨hlt, hgt⟩) hy0_slab hp2_slab
    exact hno ⟨z, mem_segment_trans hmem (right_mem_segment ℝ p₁ p₂) hz_sub, hz_u⟩

/-- Symmetric version of `segXAt_same_side_of_no_cross_u` when `p₁` is in the slab and `p₂` is
above `y₀`. -/
lemma segXAt_same_side_of_no_cross_u_top {p₁ p₂ : Plane} {x yLo yHi y₀ : ℝ}
    (hp : p₁.2 < p₂.2) (hy0 : p₁.2 ≤ y₀ ∧ y₀ ≤ p₂.2)
    (hy0_slab : yLo ≤ y₀ ∧ y₀ ≤ yHi) (hp1_slab : yLo ≤ p₁.2 ∧ p₁.2 ≤ yHi)
    (hno : ¬ ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ (x, yLo) (x, yHi)) :
    (p₁.1 < x → segXAt p₁ p₂ y₀ < x) ∧ (x < p₁.1 → x < segXAt p₁ p₂ y₀) := by
  have hmem : (segXAt p₁ p₂ y₀, y₀) ∈ segment ℝ p₁ p₂ :=
    segXAt_mem_segment hy0.1 hy0.2 hp
  have hne : segXAt p₁ p₂ y₀ ≠ x := by
    intro heq
    apply hno
    refine ⟨(segXAt p₁ p₂ y₀, y₀), hmem, ?_⟩
    rw [heq]
    by_cases hyl : yLo = yHi
    · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      ext
      · simp
      · simp; linarith
    · have hylt : yLo < yHi := lt_of_le_of_ne (by linarith) hyl
      let s : ℝ := (y₀ - yLo) / (yHi - yLo)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨1 - s, s, by linarith,
        div_nonneg (by linarith) (by linarith), by ring, ?_⟩
      ext
      · simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
        have hne' : yHi - yLo ≠ 0 := by linarith
        field_simp [hne']; ring
  constructor
  · intro hlt
    by_contra hge
    have hgt : x < segXAt p₁ p₂ y₀ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    obtain ⟨z, hz_sub, hz_u⟩ := vert_seg_cross (p₁ := p₁) (p₂ := (segXAt p₁ p₂ y₀, y₀))
      (Or.inl ⟨hlt, hgt⟩) hp1_slab hy0_slab
    exact hno ⟨z, mem_segment_trans (left_mem_segment ℝ p₁ p₂) hmem hz_sub, hz_u⟩
  · intro hgt
    by_contra hle
    have hlt : segXAt p₁ p₂ y₀ < x := lt_of_le_of_ne (not_lt.mp hle) hne
    obtain ⟨z, hz_sub, hz_u⟩ := vert_seg_cross (p₁ := p₁) (p₂ := (segXAt p₁ p₂ y₀, y₀))
      (Or.inr ⟨hlt, hgt⟩) hp1_slab hy0_slab
    exact hno ⟨z, mem_segment_trans (left_mem_segment ℝ p₁ p₂) hmem hz_sub, hz_u⟩

/-! ### Section 2: Separated Placement Slab Structure & Unilaterality -/

/-- Step index at cyclic position `z : ℤ`. -/
def resIdx {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) : Fin (m + 3) :=
  (resCycle σ pl)[(modFin m z).val]'(by rw [resCycle_length]; exact (modFin m z).isLt)

lemma resStep_eq_steps_resIdx {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    resStep T σ pl (modFin m z) = T.s.steps (resIdx σ pl z) := rfl

lemma modFin_val_self {m : ℕ} (k : Fin (m + 2)) : modFin m (k.val : ℤ) = k := by
  apply Fin.ext; unfold modFin; dsimp
  rw [Int.emod_eq_of_lt (by omega) (by have := k.isLt; omega), Int.toNat_natCast]

lemma resIdx_congr_modFin {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) {z₁ z₂ : ℤ}
    (h : modFin m z₁ = modFin m z₂) : resIdx σ pl z₁ = resIdx σ pl z₂ := by
  unfold resIdx; simp only [h]

lemma resIdx_add_period {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    resIdx σ pl (z + ((m + 2 : ℕ) : ℤ)) = resIdx σ pl z := by
  have hm : modFin m (z + ((m + 2 : ℕ) : ℤ)) = modFin m z := by
    apply Fin.ext; unfold modFin; dsimp; rw [Int.add_emod_right]
  unfold resIdx; simp only [hm]

/-- A cyclic step `z` is a drop iff its index is `< 3` (i.e. `1` or `2`). -/
def isDrop {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) : Prop :=
  (resIdx σ pl z).val < 3

/-- A cyclic step `z` is a rise iff its index is `≥ 3`. -/
def isRise {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) : Prop :=
  3 ≤ (resIdx σ pl z).val

lemma isDrop_or_isRise {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    isDrop σ pl z ∨ isRise σ pl z := by
  unfold isDrop isRise; omega

lemma not_isDrop_and_isRise {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    ¬ (isDrop σ pl z ∧ isRise σ pl z) := by
  unfold isDrop isRise; omega

lemma resIdx_ne_zero {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    (resIdx σ pl z).val ≠ 0 := by
  have hmem : resIdx σ pl z ∈ resCycle σ pl := List.getElem_mem _
  have hperm := rawInsert_perm σ pl ⟨0, by omega⟩
  have hnd : (rawInsert σ pl ⟨0, by omega⟩).Nodup :=
    hperm.nodup_iff.mpr (List.nodup_finRange (m + 3))
  simp only [rawInsert, List.drop_zero, List.take_zero, List.append_nil, List.nodup_cons] at hnd
  intro h0
  exact hnd.1 ((show resIdx σ pl z = ⟨0, by omega⟩ from Fin.ext h0) ▸ hmem)

lemma resStep_y_of_isRise {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) (h : isRise σ pl z) :
    max T.δ₁ T.δ₂ < (resStep T σ pl (modFin m z)).2 :=
  T.hrise (resIdx σ pl z) h

lemma resStep_y_of_isDrop {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) (h : isDrop σ pl z) :
    (resStep T σ pl (modFin m z)).2 = -T.δ₁ ∨ (resStep T σ pl (modFin m z)).2 = -T.δ₂ := by
  have h0 := resIdx_ne_zero σ pl z
  have h12 : (resIdx σ pl z).val = 1 ∨ (resIdx σ pl z).val = 2 := by unfold isDrop at h; omega
  rcases h12 with h1 | h2
  · left
    have : resIdx σ pl z = T.t1Idx := Fin.ext h1
    rw [resStep_eq_steps_resIdx, this]; simp [NormIndDrop.δ₁]
  · right
    have : resIdx σ pl z = T.t2Idx := Fin.ext h2
    rw [resStep_eq_steps_resIdx, this]; simp [NormIndDrop.δ₂]

lemma resStep_y_neg_of_isDrop {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) (h : isDrop σ pl z) :
    (resStep T σ pl (modFin m z)).2 < 0 := by
  rcases resStep_y_of_isDrop T σ pl z h with h1 | h2
  · linarith [T.δ₁_pos]
  · linarith [T.δ₂_pos]

lemma resIdx_inj_on_period {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m)
    {z₁ z₂ : ℤ} (h : resIdx σ pl z₁ = resIdx σ pl z₂) :
    modFin m z₁ = modFin m z₂ := by
  have hperm := rawInsert_perm σ pl ⟨0, by omega⟩
  have hnd : (resCycle σ pl).Nodup := by
    have hnd' := hperm.nodup_iff.mpr (List.nodup_finRange (m + 3))
    simp only [rawInsert, List.drop_zero, List.take_zero, List.append_nil, List.nodup_cons] at hnd'
    exact hnd'.2
  exact Fin.ext (hnd.getElem_inj_iff.mp h)

/-- In a separated placement `pl = .dist g₁ g₂ hne`, no two cyclically adjacent steps are both
drops. -/
lemma sep_no_adj_drops {m : ℕ} [NeZero m] (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂)
    (z : ℤ) : ¬ (isDrop σ (.dist g₁ g₂ hne) z ∧ isDrop σ (.dist g₁ g₂ hne) (z + 1)) := by
  rintro ⟨hd1, hd2⟩
  -- Every block in `resCycle σ (.dist g₁ g₂ hne)` has length 1 or 2, starting with a rise.
  -- Hence no two consecutive elements of `resCycle` (including wrap-around) are both drops.
  set pl := Placement.dist g₁ g₂ hne
  have hne_idx : resIdx σ pl z ≠ resIdx σ pl (z + 1) := by
    intro heq
    have hm := resIdx_inj_on_period σ pl heq
    have hpos : (0 : ℤ) < (m + 2 : ℕ) := by positivity
    have h1 : z % ((m + 2 : ℕ) : ℤ) = (z + 1) % ((m + 2 : ℕ) : ℤ) := by
      have hv : (z % ((m + 2 : ℕ) : ℤ)).toNat = ((z + 1) % ((m + 2 : ℕ) : ℤ)).toNat :=
        congrArg Fin.val hm
      have hnn1 := Int.emod_nonneg z hpos.ne'
      have hnn2 := Int.emod_nonneg (z + 1) hpos.ne'
      omega
    have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (z + 1) - z := by
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
    simp only [add_sub_cancel_left] at hdiv
    have := Int.le_of_dvd (by norm_num) hdiv
    omega
  -- Check that `resCycle σ pl` has no two adjacent `< 3` elements, and head is `≥ 3`.
  have hhead : 3 ≤ ((resCycle σ pl)[0]'(by rw [resCycle_length]; omega)).val := by
    have h0 := (rawInsert_perm σ pl ⟨0, by omega⟩)
    -- `resCycle` starts with `⟨3 + (σ 0).val, _⟩`
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k =>
      have hfr : List.finRange (k + 1) = 0 :: (List.finRange (k + 1)).tail := by
        cases h : List.finRange (k + 1) with
        | nil => have := congrArg List.length h; simp at this
        | cons a t =>
          have ha : a = 0 := by
            have := congrArg (fun l => l[0]?) h
            simp only [List.getElem?_eq_getElem (by simp : 0 < (List.finRange (k + 1)).length),
              List.getElem_finRange, List.getElem?_cons_zero, Option.some.injEq] at this
            exact this.symm
          rw [ha]; rfl
      have hflat : resCycle σ pl =
          (⟨3 + (σ.val 0).val, by omega⟩ :: gapRun pl 0) ++
          ((List.finRange (k + 1)).tail.flatMap fun g =>
            ⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g) := by
        unfold resCycle; conv_lhs => rw [hfr]; rw [List.flatMap_cons]
      simp [hflat]
  have hno_adj_list : ∀ (L : List (Fin m)),
      ∀ i : ℕ, (hi : i + 1 < (L.flatMap fun g =>
        (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)) :: gapRun pl g).length) →
      ¬ ((L.flatMap fun g =>
          (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)) :: gapRun pl g)[i]'(by omega)).val < 3 ∨
      ¬ ((L.flatMap fun g =>
          (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)) :: gapRun pl g)[i + 1]'hi).val < 3 := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons g rest ih =>
      intro i hi
      have hgap : (gapRun pl g).length ≤ 1 := by
        simp only [pl, gapRun, List.length_append]
        by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂
        · exact absurd (h1.symm.trans h2) hne
        · simp [h1, hne]
        · simp [h2, hne.symm]
        · simp [h1, h2]
      simp only [List.flatMap_cons, List.cons_append] at hi ⊢
      cases i with
      | zero => left; simp
      | succ i' =>
        have hnil_or_sing : gapRun pl g = [] ∨ ∃ d, gapRun pl g = [d] := by
          cases hg : gapRun pl g with
          | nil => exact Or.inl rfl
          | cons d ds =>
            have hds : ds = [] := List.eq_nil_of_length_eq_zero (by
              have hlen := congrArg List.length hg; simp only [List.length_cons] at hlen; omega)
            subst hds; exact Or.inr ⟨d, rfl⟩
        rcases hnil_or_sing with hnil | ⟨d, hsing⟩
        · simp only [hnil, List.nil_append] at hi ⊢
          exact ih i' (by simpa using hi)
        · simp only [hsing, List.cons_append, List.nil_append] at hi ⊢
          cases i' with
          | zero =>
            right
            cases rest with
            | nil => simp at hi
            | cons g' rest' => simp
          | succ i'' =>
            exact ih i'' (by simpa using hi)
  have hpos : (0 : ℤ) < (m + 2 : ℕ) := by positivity
  set r := (modFin m z).val
  have hr : r < m + 2 := (modFin m z).isLt
  have hnn := Int.emod_nonneg z hpos.ne'
  have hr_def : (r : ℤ) = z % ((m + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
  have hzq : z = ((m + 2 : ℕ) : ℤ) * (z / ((m + 2 : ℕ) : ℤ)) + z % ((m + 2 : ℕ) : ℤ) :=
    (Int.mul_ediv_add_emod z ((m + 2 : ℕ) : ℤ)).symm
  by_cases htop : r + 1 < m + 2
  · have hmod1 : (modFin m (z + 1)).val = r + 1 := by
      have hlt : z % ((m + 2 : ℕ) : ℤ) + 1 < ((m + 2 : ℕ) : ℤ) := by omega
      have hrem : (z + 1) % ((m + 2 : ℕ) : ℤ) = z % ((m + 2 : ℕ) : ℤ) + 1 := by
        have hz1 : z + 1 = ((m + 2 : ℕ) : ℤ) * (z / ((m + 2 : ℕ) : ℤ)) +
            (z % ((m + 2 : ℕ) : ℤ) + 1) := by omega
        rw [hz1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hlt]
      change ((z + 1) % ((m + 2 : ℕ) : ℤ)).toNat = r + 1
      rw [hrem]; omega
    have hbad := hno_adj_list (List.finRange m) r (by rw [← resCycle, resCycle_length]; exact htop)
    rcases hbad with h1 | h2
    · exact h1 hd1
    · apply h2
      change ((resCycle σ pl)[r + 1]'(by rw [resCycle_length]; exact htop)).val < 3
      have h2' : ((resCycle σ pl)[(modFin m (z + 1)).val]'(by
          rw [resCycle_length]; exact (modFin m (z + 1)).isLt)).val < 3 := hd2
      simpa only [hmod1] using h2'
  · have hr_eq : r + 1 = m + 2 := by omega
    have hmod1 : (modFin m (z + 1)).val = 0 := by
      have heq : z % ((m + 2 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
      have hrem : (z + 1) % ((m + 2 : ℕ) : ℤ) = 0 := by
        have hz1 : z + 1 = ((m + 2 : ℕ) : ℤ) * (z / ((m + 2 : ℕ) : ℤ) + 1) := by linarith
        rw [hz1, Int.mul_emod_right]
      change ((z + 1) % ((m + 2 : ℕ) : ℤ)).toNat = 0
      rw [hrem]; rfl
    have h2' : ((resCycle σ pl)[(modFin m (z + 1)).val]'(by
        rw [resCycle_length]; exact (modFin m (z + 1)).isLt)).val < 3 := hd2
    simp only [hmod1] at h2'
    omega

/-- Height difference `liftVert (a + len) - liftVert a` equals sum of `len` consecutive steps. -/
lemma liftVert_add_nat {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (a : ℤ) (len : ℕ) :
    liftVert T σ pl (a + len) - liftVert T σ pl a =
      ∑ i ∈ Finset.range len, resStep T σ pl (modFin m (a + i)) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hcast : a + ((len + 1 : ℕ) : ℤ) = (a + len) + 1 := by push_cast; ring
    rw [hcast, liftVert_succ]
    ext
    · simp; ring
    · simp; ring

/-- For any `len ≤ m + 2`, the sum of `y`-coordinates of `len` consecutive steps containing
at least `2` rises is strictly positive. -/
lemma sum_y_pos_of_two_rises {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (a : ℤ) {len : ℕ} (hlen : len ≤ m + 2)
    {i₁ i₂ : ℕ} (hi1 : i₁ < len) (hi2 : i₂ < len) (hne : i₁ ≠ i₂)
    (hr1 : isRise σ pl (a + i₁)) (hr2 : isRise σ pl (a + i₂)) :
    0 < (liftVert T σ pl (a + len)).2 - (liftVert T σ pl a).2 := by
  have hdiff : (liftVert T σ pl (a + len)).2 - (liftVert T σ pl a).2 =
      ∑ i ∈ Finset.range len, (resStep T σ pl (modFin m (a + i))).2 := by
    have := congrArg Prod.snd (liftVert_add_nat T σ pl a len)
    simpa [Prod.snd_sum] using this
  rw [hdiff]
  -- At most 2 indices in `range len` are drops (since `resIdx` is injective on `range len`).
  classical
  have hinj : ∀ i ∈ Finset.range len, ∀ j ∈ Finset.range len,
      resIdx σ pl (a + i) = resIdx σ pl (a + j) → i = j := by
    intro i hi j hj heq
    have hm := resIdx_inj_on_period σ pl heq
    have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
    have h1 : (a + (i : ℤ)) % ((m + 2 : ℕ) : ℤ) = (a + (j : ℤ)) % ((m + 2 : ℕ) : ℤ) := by
      have hv : ((a + (i : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((a + (j : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val hm
      have hnn1 := Int.emod_nonneg (a + (i : ℤ)) hpos.ne'
      have hnn2 := Int.emod_nonneg (a + (j : ℤ)) hpos.ne'
      omega
    have hdiv : ((m + 2 : ℕ) : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
      have : ((i : ℤ) - (j : ℤ)) = (a + i) - (a + j) := by ring
      rw [this]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
    rcases hdiv with ⟨q, hq⟩
    have hi' : (i : ℤ) < (len : ℤ) := by exact_mod_cast Finset.mem_range.mp hi
    have hj' : (j : ℤ) < (len : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hlen' : (len : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast hlen
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · rfl
      · have : 1 ≤ q := by omega
        nlinarith
    rw [hq0, mul_zero] at hq
    omega
  let D : Finset ℕ := (Finset.range len).filter fun i => isDrop σ pl (a + (i : ℤ))
  let R : Finset ℕ := (Finset.range len).filter fun i => ¬ isDrop σ pl (a + (i : ℤ))
  have hsplit : ∑ i ∈ Finset.range len, (resStep T σ pl (modFin m (a + (i : ℤ)))).2 =
      (∑ i ∈ D, (resStep T σ pl (modFin m (a + (i : ℤ)))).2) +
      (∑ i ∈ R, (resStep T σ pl (modFin m (a + (i : ℤ)))).2) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range len) (fun i => isDrop σ pl (a + (i : ℤ)))
      (fun i => (resStep T σ pl (modFin m (a + (i : ℤ)))).2)).symm
  rw [hsplit]
  have hD_ge : -(T.δ₁ + T.δ₂) ≤ ∑ i ∈ D, (resStep T σ pl (modFin m (a + (i : ℤ)))).2 := by
    have himg : ∑ i ∈ D, (resStep T σ pl (modFin m (a + (i : ℤ)))).2 =
        ∑ x ∈ D.image (fun i : ℕ => resIdx σ pl (a + (i : ℤ))), (T.s.steps x).2 := by
      rw [Finset.sum_image (fun i hi j hj h =>
        hinj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h)]
      rfl
    rw [himg]
    have hsub : D.image (fun i : ℕ => resIdx σ pl (a + (i : ℤ))) ⊆ {T.t1Idx, T.t2Idx} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hd := (Finset.mem_filter.mp hi).2
      have h0 := resIdx_ne_zero σ pl (a + (i : ℤ))
      simp only [Finset.mem_insert, Finset.mem_singleton, NormIndDrop.t1Idx, NormIndDrop.t2Idx]
      unfold isDrop at hd
      have : (resIdx σ pl (a + (i : ℤ))).val = 1 ∨ (resIdx σ pl (a + (i : ℤ))).val = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    have hpair : ∑ x ∈ ({T.t1Idx, T.t2Idx} : Finset (Fin (m + 3))), (T.s.steps x).2 =
        -(T.δ₁ + T.δ₂) := by
      rw [Finset.sum_pair (Fin.ne_of_val_ne (by simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx]))]
      simp [NormIndDrop.δ₁, NormIndDrop.δ₂]; ring
    rw [← hpair, ← Finset.sum_sdiff hsub]
    have hrest : ∑ x ∈ ({T.t1Idx, T.t2Idx} : Finset (Fin (m + 3))) \
        D.image (fun i : ℕ => resIdx σ pl (a + (i : ℤ))), (T.s.steps x).2 ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        have hm := (Finset.mem_sdiff.mp hx).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact T.ht1_y.le
        · exact T.ht2_y.le
    linarith
  have hR_gt : 2 * max T.δ₁ T.δ₂ < ∑ i ∈ R, (resStep T σ pl (modFin m (a + (i : ℤ)))).2 := by
    have hm1 : i₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, fun h =>
      not_isDrop_and_isRise σ pl (a + i₁) ⟨h, hr1⟩⟩
    have hm2 : i₂ ∈ R.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, fun h =>
        not_isDrop_and_isRise σ pl (a + i₂) ⟨h, hr2⟩⟩⟩
    rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
    have h1 := resStep_y_of_isRise T σ pl (a + i₁) hr1
    have h2 := resStep_y_of_isRise T σ pl (a + i₂) hr2
    have hrest : 0 ≤ ∑ i ∈ (R.erase i₁).erase i₂, (resStep T σ pl (modFin m (a + (i : ℤ)))).2 :=
      Finset.sum_nonneg fun i hi => by
        have hnd := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2
        have hr : isRise σ pl (a + i) := (isDrop_or_isRise σ pl (a + i)).resolve_left hnd
        have := resStep_y_of_isRise T σ pl (a + i) hr
        linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
    linarith
  linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]

/-- In a separated placement, `liftVert (k + r)` is strictly above `liftVert k` for every
`1 ≤ r ≤ m + 1`, except possibly `r = 1` (when `k` is a drop) or `r = 3` (Case 1b: `k` and `k+2`
are both drops). -/
lemma sep_y_gt_bottom {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : ℤ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m + 1)
    (hnot1 : ¬ (r = 1 ∧ isDrop σ (.dist g₁ g₂ hne) k))
    (hnot3 : ¬ (r = 3 ∧ isDrop σ (.dist g₁ g₂ hne) k ∧ isDrop σ (.dist g₁ g₂ hne) (k + 2))) :
    (liftVert T σ (.dist g₁ g₂ hne) k).2 < (liftVert T σ (.dist g₁ g₂ hne) (k + r)).2 := by
  set pl := Placement.dist g₁ g₂ hne
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_of_d : ∀ z : ℤ, isDrop σ pl z → isRise σ pl (z + 1) := fun z hd =>
    (isDrop_or_isRise σ pl (z + 1)).resolve_left fun hd' => hnadj z ⟨hd, hd'⟩
  by_cases hr_1 : r = 1
  · subst hr_1
    have hrise : isRise σ pl k :=
      (isDrop_or_isRise σ pl k).resolve_left fun hd => hnot1 ⟨rfl, hd⟩
    have := resStep_y_of_isRise T σ pl k hrise
    rw [show (k + (1 : ℕ)) = k + 1 by simp, liftVert_succ]
    simp only [Prod.snd_add]; linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
  · by_cases hr_2 : r = 2
    · subst hr_2
      have hsum : (liftVert T σ pl (k + (2 : ℕ))).2 - (liftVert T σ pl k).2 =
          (resStep T σ pl (modFin m k)).2 + (resStep T σ pl (modFin m (k + 1))).2 := by
        have := congrArg Prod.snd (liftVert_add_nat T σ pl k 2)
        simpa [Finset.sum_range_succ] using this
      rcases isDrop_or_isRise σ pl k with hd0 | hr0
      · have hr1' := hr_of_d k hd0
        have hy1 := resStep_y_of_isRise T σ pl (k + 1) hr1'
        rcases resStep_y_of_isDrop T σ pl k hd0 with h0 | h0 <;>
          linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
      · have hy0 := resStep_y_of_isRise T σ pl k hr0
        rcases isDrop_or_isRise σ pl (k + 1) with hd1 | hr1'
        · rcases resStep_y_of_isDrop T σ pl (k + 1) hd1 with h1 | h1 <;>
            linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
        · have hy1 := resStep_y_of_isRise T σ pl (k + 1) hr1'
          linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
    · by_cases hr_3 : r = 3
      · subst hr_3
        rcases isDrop_or_isRise σ pl k with hd0 | hr0
        · have hr1' := hr_of_d k hd0
          have hr2' : isRise σ pl (k + 2) :=
            (isDrop_or_isRise σ pl (k + 2)).resolve_left fun hd2 => hnot3 ⟨rfl, hd0, hd2⟩
          have := sum_y_pos_of_two_rises T σ pl k (len := 3) (by have := T.hm; omega)
            (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr1')
            (by simpa using hr2')
          linarith
        · rcases isDrop_or_isRise σ pl (k + 1) with hd1 | hr1'
          · have hr2' : isRise σ pl (k + 2) := by
              have := hr_of_d (k + 1) hd1; rwa [add_assoc] at this
            have := sum_y_pos_of_two_rises T σ pl k (len := 3) (by have := T.hm; omega)
              (i₁ := 0) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr2')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl k (len := 3) (by have := T.hm; omega)
              (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr1')
            linarith
      · -- `r ≥ 4`: `{0, 1, 2, 3}` has at least 2 rises since no two adjacent drops exist.
        have hr4 : 4 ≤ r := by omega
        rcases isDrop_or_isRise σ pl k with hd0 | hr0
        · have hr1' := hr_of_d k hd0
          rcases isDrop_or_isRise σ pl (k + 2) with hd2 | hr2'
          · have hr3' : isRise σ pl (k + 3) := by
              have := hr_of_d (k + 2) hd2; rwa [add_assoc] at this
            have := sum_y_pos_of_two_rises T σ pl k (len := r) (by omega)
              (i₁ := 1) (i₂ := 3) (by omega) (by omega) (by omega) (by simpa using hr1')
              (by simpa using hr3')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl k (len := r) (by omega)
              (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr1')
              (by simpa using hr2')
            linarith
        · rcases isDrop_or_isRise σ pl (k + 1) with hd1 | hr1'
          · have hr2' : isRise σ pl (k + 2) := by
              have := hr_of_d (k + 1) hd1; rwa [add_assoc] at this
            have := sum_y_pos_of_two_rises T σ pl k (len := r) (by omega)
              (i₁ := 0) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr2')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl k (len := r) (by omega)
              (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr1')
            linarith

/-- Symmetric upper bound: in a separated placement, `liftVert (k + r)` is strictly below
`liftVert (k + m + 2)` for every `1 ≤ r ≤ m + 1`, except possibly `r = m + 1` (when `k - 1` is a
drop) or `r = m - 1` (symmetric Case 1b: `k - 1` and `k - 3` are both drops). -/
lemma sep_y_lt_top {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : ℤ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m + 1)
    (hnot1 : ¬ (r = m + 1 ∧ isDrop σ (.dist g₁ g₂ hne) (k - 1)))
    (hnot3 : ¬ (r = m - 1 ∧ isDrop σ (.dist g₁ g₂ hne) (k - 1) ∧
      isDrop σ (.dist g₁ g₂ hne) (k - 3))) :
    (liftVert T σ (.dist g₁ g₂ hne) (k + r)).2 <
      (liftVert T σ (.dist g₁ g₂ hne) (k + ((m + 2 : ℕ) : ℤ))).2 := by
  set pl := Placement.dist g₁ g₂ hne
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hper : ∀ z : ℤ, isDrop σ pl (z + ((m + 2 : ℕ) : ℤ)) ↔ isDrop σ pl z := fun z => by
    unfold isDrop; rw [resIdx_add_period]
  have hperR : ∀ z : ℤ, isRise σ pl (z + ((m + 2 : ℕ) : ℤ)) ↔ isRise σ pl z := fun z => by
    unfold isRise; rw [resIdx_add_period]
  have hr_before_d : ∀ z : ℤ, isDrop σ pl z → isRise σ pl (z - 1) := fun z hd =>
    (isDrop_or_isRise σ pl (z - 1)).resolve_left fun hd' =>
      hnadj (z - 1) ⟨hd', by rwa [sub_add_cancel]⟩
  set s := m + 2 - r
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ m + 1 := by omega
  have hsum_eq : (k + (r : ℤ)) + (s : ℤ) = k + ((m + 2 : ℕ) : ℤ) := by
    have : r + s = m + 2 := by omega
    push_cast [← this]; ring
  rw [← hsum_eq]
  by_cases hs_1 : s = 1
  · have hr_eq : r = m + 1 := by omega
    have hrise : isRise σ pl (k - 1) :=
      (isDrop_or_isRise σ pl (k - 1)).resolve_left fun hd => hnot1 ⟨hr_eq, hd⟩
    have hrise' : isRise σ pl (k + r) := by
      have : (k + (r : ℤ)) = (k - 1) + ((m + 2 : ℕ) : ℤ) := by omega
      rw [this, hperR]; exact hrise
    have := resStep_y_of_isRise T σ pl (k + r) hrise'
    rw [hs_1, show (k + r + ((1 : ℕ) : ℤ)) = (k + r) + 1 by simp, liftVert_succ]
    simp only [Prod.snd_add]; linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
  · by_cases hs_2 : s = 2
    · have hsum : (liftVert T σ pl (k + r + (2 : ℕ))).2 - (liftVert T σ pl (k + r)).2 =
          (resStep T σ pl (modFin m (k + r))).2 +
          (resStep T σ pl (modFin m (k + r + 1))).2 := by
        have := congrArg Prod.snd (liftVert_add_nat T σ pl (k + r) 2)
        simpa [Finset.sum_range_succ] using this
      rw [hs_2]
      rcases isDrop_or_isRise σ pl (k + r) with hd0 | hr0
      · have hr1' : isRise σ pl (k + r + 1) :=
          (isDrop_or_isRise σ pl (k + r + 1)).resolve_left fun hd' => hnadj (k + r) ⟨hd0, hd'⟩
        have hy1 := resStep_y_of_isRise T σ pl (k + r + 1) hr1'
        rcases resStep_y_of_isDrop T σ pl (k + r) hd0 with h0 | h0 <;>
          linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
      · have hy0 := resStep_y_of_isRise T σ pl (k + r) hr0
        rcases isDrop_or_isRise σ pl (k + r + 1) with hd1 | hr1'
        · rcases resStep_y_of_isDrop T σ pl (k + r + 1) hd1 with h1 | h1 <;>
            linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
        · have hy1 := resStep_y_of_isRise T σ pl (k + r + 1) hr1'
          linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
    · by_cases hs_3 : s = 3
      · have hr_eq : r = m - 1 := by omega
        rw [hs_3]
        have hkm1 : k + (r : ℤ) + 2 = (k - 1) + ((m + 2 : ℕ) : ℤ) := by omega
        have hkm3 : k + (r : ℤ) = (k - 3) + ((m + 2 : ℕ) : ℤ) := by omega
        rcases isDrop_or_isRise σ pl (k + r + 2) with hd2 | hr2'
        · have hd_m1 : isDrop σ pl (k - 1) := by rwa [hkm1, hper] at hd2
          have hr1' : isRise σ pl (k + r + 1) := by
            have := hr_before_d (k + r + 2) hd2; rwa [show k + r + 2 - 1 = k + r +
              1 by omega] at this
          have hr0' : isRise σ pl (k + r) := by
            refine (isDrop_or_isRise σ pl (k + r)).resolve_left fun hd0 => ?_
            have hd_m3 : isDrop σ pl (k - 3) := by rwa [hkm3, hper] at hd0
            exact hnot3 ⟨hr_eq, hd_m1, hd_m3⟩
          have := sum_y_pos_of_two_rises T σ pl (k + r) (len := 3) (by have := T.hm; omega)
            (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) (by simpa using hr0')
            (by simpa using hr1')
          linarith
        · rcases isDrop_or_isRise σ pl (k + r + 1) with hd1 | hr1'
          · have hr0' : isRise σ pl (k + r) := by
              have := hr_before_d (k + r + 1) hd1; rwa [show k + r + 1 - 1 = k + r by omega] at this
            have := sum_y_pos_of_two_rises T σ pl (k + r) (len := 3) (by have := T.hm; omega)
              (i₁ := 0) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr0')
              (by simpa using hr2')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl (k + r) (len := 3) (by have := T.hm; omega)
              (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr1')
              (by simpa using hr2')
            linarith
      · -- `s ≥ 4`: `{0, 1, 2, 3}` has at least 2 rises.
        have hs4 : 4 ≤ s := by omega
        rcases isDrop_or_isRise σ pl (k + r) with hd0 | hr0
        · have hr1' : isRise σ pl (k + r + 1) :=
            (isDrop_or_isRise σ pl (k + r + 1)).resolve_left fun hd' => hnadj (k + r) ⟨hd0, hd'⟩
          rcases isDrop_or_isRise σ pl (k + r + 2) with hd2 | hr2'
          · have hr3' : isRise σ pl (k + r + 3) :=
              (isDrop_or_isRise σ pl (k + r + 3)).resolve_left fun hd' =>
                hnadj (k + r + 2) ⟨hd2, by rwa [show k + (r : ℤ) + 2 + 1 = k + (r : ℤ) + 3 by ring]⟩
            have := sum_y_pos_of_two_rises T σ pl (k + r) (len := s) (by omega)
              (i₁ := 1) (i₂ := 3) (by omega) (by omega) (by omega) (by simpa using hr1')
              (by simpa using hr3')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl (k + r) (len := s) (by omega)
              (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr1')
              (by simpa using hr2')
            linarith
        · rcases isDrop_or_isRise σ pl (k + r + 1) with hd1 | hr1'
          · have hr2' : isRise σ pl (k + r + 2) :=
              (isDrop_or_isRise σ pl (k + r + 2)).resolve_left fun hd' =>
                hnadj (k + r + 1) ⟨hd1, by rwa [show k + (r : ℤ) + 1 + 1 = k + (r : ℤ) + 2 by ring]⟩
            have := sum_y_pos_of_two_rises T σ pl (k + r) (len := s) (by omega)
              (i₁ := 0) (i₂ := 2) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr2')
            linarith
          · have := sum_y_pos_of_two_rises T σ pl (k + r) (len := s) (by omega)
              (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) (by simpa using hr0)
              (by simpa using hr1')
            linarith

/-- Predicate: `liftVert (k + r)` lies inside the vertical slab of `k`. -/
def inSlab {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) (r : ℕ) : Prop :=
  (liftVert T σ pl (k.val : ℤ)).2 ≤ (liftVert T σ pl ((k.val : ℤ) + r)).2 ∧
  (liftVert T σ pl ((k.val : ℤ) + r)).2 ≤
    (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2

/-- Left-valid slot in a separated placement: all slab vertices lie strictly left of `(V k).1`. -/
def IsSepLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) : Prop :=
  k ∈ validSlots T σ pl ∧
  ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r →
    (liftVert T σ pl ((k.val : ℤ) + r)).1 < (liftVert T σ pl (k.val : ℤ)).1

/-- Right-valid slot in a separated placement: all slab vertices lie strictly right of `(V k).1`. -/
def IsSepRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) : Prop :=
  k ∈ validSlots T σ pl ∧
  ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r →
    (liftVert T σ pl (k.val : ℤ)).1 < (liftVert T σ pl ((k.val : ℤ) + r)).1

/-- For any valid slot `k`, if two consecutive vertices `r` and `r + 1` (`1 ≤ r ≤ m`) are both
in the slab of `k`, they lie on the same side of `(V k).1`. -/
lemma slab_step_same_side {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ pl) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m)
    (hs1 : inSlab T σ pl k r) (hs2 : inSlab T σ pl k (r + 1)) :
    ((liftVert T σ pl ((k.val : ℤ) + r)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
     (liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ))).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
  have hno := valid_no_cross_u T σ pl k hk hr1 hr2
  have hne1 := liftVert_x_ne T σ pl k hr1 (by omega)
  have hne2 := liftVert_x_ne T σ pl k (r := r + 1) (by omega) (by omega)
  have hcast : ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = (k.val : ℤ) + r + 1 := by push_cast; ring
  have htop : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hbot : liftVert T σ pl (k.val : ℤ) =
      ((liftVert T σ pl (k.val : ℤ)).1, (liftVert T σ pl (k.val : ℤ)).2) := rfl
  constructor
  · intro hlt
    by_contra hge
    have hgt : (liftVert T σ pl (k.val : ℤ)).1 <
        (liftVert T σ pl ((k.val : ℤ) + (r + 1 : ℕ))).1 :=
      lt_of_le_of_ne (not_lt.mp hge) hne2.symm
    obtain ⟨z, hz1, hz2⟩ := vert_seg_cross (Or.inl ⟨hlt, hgt⟩) hs1 hs2
    rw [hcast] at hz1
    rw [← hbot, ← htop] at hz2
    exact hno ⟨z, hz1, hz2⟩
  · intro hlt
    by_contra hge
    have hgt : (liftVert T σ pl (k.val : ℤ)).1 < (liftVert T σ pl ((k.val : ℤ) + r)).1 :=
      lt_of_le_of_ne (not_lt.mp hge) hne1.symm
    obtain ⟨z, hz1, hz2⟩ := vert_seg_cross (Or.inr ⟨hlt, hgt⟩) hs1 hs2
    rw [hcast] at hz1
    rw [← hbot, ← htop] at hz2
    exact hno ⟨z, hz1, hz2⟩

/-- Contiguous slab chain: if every vertex `r ∈ [a, b]` (`1 ≤ a ≤ b ≤ m + 1`) is in the slab of `k`,
then `a` and `b` lie on the same side of `(V k).1`. -/
lemma slab_chain_same_side {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ pl) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m + 1)
    (hall : ∀ r, a ≤ r → r ≤ b → inSlab T σ pl k r) :
    ((liftVert T σ pl ((k.val : ℤ) + a)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
     (liftVert T σ pl ((k.val : ℤ) + b)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
  induction b, hab using Nat.le_induction with
  | base => exact Iff.rfl
  | succ b' hab' ih =>
    exact (ih (by omega) (fun r h1 h2 => hall r h1 (by omega))).trans
      (slab_step_same_side T σ pl k hk (by omega) (by omega)
        (hall b' hab' (by omega)) (hall (b' + 1) (by omega) le_rfl))

/-- Case 1b unilateral bridge: if `k` is valid in a separated placement, `k` and `k + 2` are drops,
and `V(k + 3)` dips below `(V k).2`, then `V(k + 2)` and `V(k + 4)` still lie on the same side of
`(V k).1` (otherwise `t_1` crosses `t_2 ∪ R_c`). -/
lemma sep_case1b_same_side_bot {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ (.dist g₁ g₂ hne))
    (hd0 : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (hd2 : isDrop σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 2))
    (hdip : (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 3)).2 <
      (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).2) :
    ((liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 2)).1 <
       (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).1 ↔
     (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 4)).1 <
       (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).1) := by
  set pl := Placement.dist g₁ g₂ hne
  set xk := (liftVert T σ pl (k.val : ℤ)).1
  set yk := (liftVert T σ pl (k.val : ℤ)).2
  set yTop := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr1 : isRise σ pl ((k.val : ℤ) + 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj (k.val : ℤ) ⟨hd0, h⟩
  have hr3 : isRise σ pl ((k.val : ℤ) + 3) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h =>
      hnadj ((k.val : ℤ) + 2) ⟨hd2, by rwa [show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) + 3 by ring]⟩
  have hy1_lt : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl ((k.val : ℤ) + 3)).2 := by
    have h1 : liftVert T σ pl ((k.val : ℤ) + 3) - liftVert T σ pl ((k.val : ℤ) + 1) =
        resStep T σ pl (modFin m ((k.val : ℤ) + 1)) +
        resStep T σ pl (modFin m ((k.val : ℤ) + 2)) := by
      have := liftVert_add_nat T σ pl ((k.val : ℤ) + 1) 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
      rw [show (k.val : ℤ) + 1 + ((2 : ℕ) : ℤ) = (k.val : ℤ) + 3 by push_cast; ring] at this
      rw [show (k.val : ℤ) + 1 + ((0 : ℕ) : ℤ) = (k.val : ℤ) + 1 by simp] at this
      rw [show (k.val : ℤ) + 1 + ((1 : ℕ) : ℤ) = (k.val : ℤ) + 2 by push_cast; ring] at this
      exact this
    have hy := congrArg Prod.snd h1
    simp only [Prod.snd_sub, Prod.snd_add] at hy
    have hra := resStep_y_of_isRise T σ pl ((k.val : ℤ) + 1) hr1
    rcases resStep_y_of_isDrop T σ pl ((k.val : ℤ) + 2) hd2 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hs2 : inSlab T σ pl k 2 :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
      (by omega) (by omega)).le,
      (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have hs4 : inSlab T σ pl k 4 :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le,
      (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have hs2' : yk ≤ (liftVert T σ pl ((k.val : ℤ) + 2)).2 ∧ (liftVert T σ pl ((k.val : ℤ) +
    2)).2 ≤ yTop := by
    simpa [inSlab, yk, yTop] using hs2
  have hs4' : yk ≤ (liftVert T σ pl ((k.val : ℤ) + 4)).2 ∧ (liftVert T σ pl ((k.val : ℤ) +
    4)).2 ≤ yTop := by
    simpa [inSlab, yk, yTop] using hs4
  have hno_u2 : ¬ ∃ z : Plane, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 3))
    (liftVert T σ pl ((k.val : ℤ) + 2)) ∧
      z ∈ segment ℝ (xk, yk) (xk, yTop) := by
    have h := valid_no_cross_u T σ pl k hk (r := 2) (by omega) (by omega)
    intro ⟨z, hz1, hz2⟩
    apply h; refine ⟨z, ?_, ?_⟩
    · rw [segment_symm]; simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) +
      3 by ring] using hz1
    · have htop : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) = (xk, yTop) := by
        ext; · rw [liftVert_add_period]; simp [xk]
        · rfl
      rwa [htop]
  have hno_u3 : ¬ ∃ z : Plane, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 3))
    (liftVert T σ pl ((k.val : ℤ) + 4)) ∧
      z ∈ segment ℝ (xk, yk) (xk, yTop) := by
    have h := valid_no_cross_u T σ pl k hk (r := 3) (by omega) (by omega)
    intro ⟨z, hz1, hz2⟩
    apply h; refine ⟨z, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 3 + 1 = (k.val : ℤ) + 4 by ring] using hz1
    · have htop : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) = (xk, yTop) := by
        ext; · rw [liftVert_add_period]; simp [xk]
        · rfl
      rwa [htop]
  have hside2 := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 3))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := xk) (yLo := yk) (yHi := yTop) (y₀ := yk)
    (by linarith [hs2'.1]) ⟨hdip.le, hs2'.1⟩ ⟨le_rfl, by linarith [hs2'.1, hs2'.2]⟩ hs2' hno_u2
  have hside4 := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 3))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + 4)) (x := xk) (yLo := yk) (yHi := yTop) (y₀ := yk)
    (by linarith [hs4'.1]) ⟨hdip.le, hs4'.1⟩ ⟨le_rfl, by linarith [hs4'.1, hs4'.2]⟩ hs4' hno_u3
  have hne2 := liftVert_x_ne T σ pl k (r := 2) (by omega) (by omega)
  have hne4 := liftVert_x_ne T σ pl k (r := 4) (by omega) (by omega)
  have hno02 := valid_no_cross_edges T σ pl k hk (r₁ := 0) (r₂ := 2) (by omega) (by omega)
  have hno03 := valid_no_cross_edges T σ pl k hk (r₁ := 0) (r₂ := 3) (by omega) (by omega)
  have hcontra : ∀ (x2lt x4gt : Prop),
      ((segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 2)) yk < xk ∧
        xk < segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 4)) yk) ∨
       (xk < segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 2)) yk ∧
        segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 4)) yk <
          xk)) → False := by
    intro _ _ hstr
    set x1s := segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl (k.val : ℤ))
      (liftVert T σ pl ((k.val : ℤ) + 3)).2
    have hsub_t1 : (x1s, (liftVert T σ pl ((k.val : ℤ) + 3)).2) ∈
        segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl (k.val : ℤ)) :=
      segXAt_mem_segment hy1_lt.le hdip.le (by linarith)
    have hsub_t2 : (segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
      2)) yk, yk) ∈
        segment ℝ (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 2)) :=
      segXAt_mem_segment hdip.le hs2'.1 (by linarith [hs2'.1])
    have hsub_rc : (segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
      4)) yk, yk) ∈
        segment ℝ (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 4)) :=
      segXAt_mem_segment hdip.le hs4'.1 (by linarith [hs4'.1])
    rcases hstr with ⟨h2l, h4r⟩ | ⟨h2r, h4l⟩
    · rcases le_total (liftVert T σ pl ((k.val : ℤ) + 3)).1 x1s with hle | hge
      · -- `t_1` crosses `R_c` on `[V(k+3).2, yk]`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := liftVert T σ pl ((k.val : ℤ) + 3)) (p₂ := (segXAt
            (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 4)) yk, yk))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
          hdip hy1_lt.le le_rfl (Or.inl ⟨hle, by rw [segXAt_right (by linarith)]; exact h4r.le⟩)
        apply hno03; refine ⟨z, ?_, ?_⟩
        · rw [segment_symm]; simpa using hz2
        · exact mem_segment_trans (left_mem_segment _ _ _) hsub_rc hz1
      · -- `t_1` crosses `t_2` on `[V(k+3).2, yk]`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := liftVert T σ pl ((k.val : ℤ) + 3)) (p₂ := (segXAt
            (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 2)) yk, yk))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
          hdip hy1_lt.le le_rfl (Or.inr ⟨hge, by rw [segXAt_right (by linarith)]; exact h2l.le⟩)
        apply hno02; refine ⟨z, ?_, ?_⟩
        · rw [segment_symm]; simpa using hz2
        · rw [segment_symm]
          simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) + 3 by ring] using
            mem_segment_trans (left_mem_segment _ _ _) hsub_t2 hz1
    · rcases le_total (liftVert T σ pl ((k.val : ℤ) + 3)).1 x1s with hle | hge
      · -- `t_1` crosses `t_2`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := liftVert T σ pl ((k.val : ℤ) + 3)) (p₂ := (segXAt
            (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 2)) yk, yk))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
          hdip hy1_lt.le le_rfl (Or.inl ⟨hle, by rw [segXAt_right (by linarith)]; exact h2r.le⟩)
        apply hno02; refine ⟨z, ?_, ?_⟩
        · rw [segment_symm]; simpa using hz2
        · rw [segment_symm]
          simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) + 3 by ring] using
            mem_segment_trans (left_mem_segment _ _ _) hsub_t2 hz1
      · -- `t_1` crosses `R_c`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := liftVert T σ pl ((k.val : ℤ) + 3)) (p₂ := (segXAt
            (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) + 4)) yk, yk))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
          hdip hy1_lt.le le_rfl (Or.inr ⟨hge, by rw [segXAt_right (by linarith)]; exact h4l.le⟩)
        apply hno03; refine ⟨z, ?_, ?_⟩
        · rw [segment_symm]; simpa using hz2
        · exact mem_segment_trans (left_mem_segment _ _ _) hsub_rc hz1
  constructor
  · intro h2l
    by_contra h4ge
    have h4r : xk < (liftVert T σ pl ((k.val : ℤ) + 4)).1 :=
      lt_of_le_of_ne (not_lt.mp h4ge) hne4.symm
    exact hcontra True True (Or.inl ⟨hside2.1 h2l, hside4.2 h4r⟩)
  · intro h4l
    by_contra h2ge
    have h2r : xk < (liftVert T σ pl ((k.val : ℤ) + 2)).1 :=
      lt_of_le_of_ne (not_lt.mp h2ge) hne2.symm
    exact hcontra True True (Or.inr ⟨hside2.2 h2r, hside4.1 h4l⟩)

/-- Symmetric Case 1b unilateral bridge at the top of the period: if `k - 1` and `k - 3` are drops
and `V(k + m - 1)` rises above `yTop`, then `V(k + m - 2)` and `V(k + m)` lie on the same side of
`(V k).1`. -/
lemma sep_case1b_same_side_top {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ (.dist g₁ g₂ hne))
    (hd1 : isDrop σ (.dist g₁ g₂ hne) ((k.val : ℤ) - 1))
    (hd3 : isDrop σ (.dist g₁ g₂ hne) ((k.val : ℤ) - 3))
    (hrise_top : (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
      (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + (m - 1 : ℕ))).2) :
    ((liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + (m - 2 : ℕ))).1 <
       (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).1 ↔
     (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + m)).1 <
       (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).1) := by
  set pl := Placement.dist g₁ g₂ hne
  set xk := (liftVert T σ pl (k.val : ℤ)).1
  set yk := (liftVert T σ pl (k.val : ℤ)).2
  set yTop := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hper : ∀ z : ℤ, isDrop σ pl (z + ((m + 2 : ℕ) : ℤ)) ↔ isDrop σ pl z := fun z => by
    unfold isDrop; rw [resIdx_add_period]
  have hd_m1 : isDrop σ pl ((k.val : ℤ) + (m - 1 : ℕ)) := by
    have : (k.val : ℤ) + (m - 1 : ℕ) = ((k.val : ℤ) - 3) + ((m + 2 : ℕ) : ℤ) := by omega
    rw [this, hper]; exact hd3
  have hd_m3 : isDrop σ pl ((k.val : ℤ) + (m + 1 : ℕ)) := by
    have : (k.val : ℤ) + (m + 1 : ℕ) = ((k.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) := by omega
    rw [this, hper]; exact hd1
  have hr_m : isRise σ pl ((k.val : ℤ) + m) := by
    have := (isDrop_or_isRise σ pl ((k.val : ℤ) + (m - 1 : ℕ) + 1)).resolve_left fun h =>
      hnadj _ ⟨hd_m1, h⟩
    rwa [show (k.val : ℤ) + (m - 1 : ℕ) + 1 = (k.val : ℤ) + m by omega] at this
  have hy_top_lt : (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))).2 <
    (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))).2 := by
    have h1 : liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)) - liftVert T σ pl ((k.val : ℤ) + (m -
      1 : ℕ)) =
        resStep T σ pl (modFin m ((k.val : ℤ) + (m - 1 : ℕ))) +
        resStep T σ pl (modFin m ((k.val : ℤ) + m)) := by
      have := liftVert_add_nat T σ pl ((k.val : ℤ) + (m - 1 : ℕ)) 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
      rw [show (k.val : ℤ) + (m - 1 : ℕ) + ((2 : ℕ) : ℤ) = (k.val : ℤ) + (m +
        1 : ℕ) by omega] at this
      rw [show (k.val : ℤ) + (m - 1 : ℕ) + ((0 : ℕ) : ℤ) = (k.val : ℤ) + (m -
        1 : ℕ) by omega] at this
      rw [show (k.val : ℤ) + (m - 1 : ℕ) + ((1 : ℕ) : ℤ) = (k.val : ℤ) + m by omega] at this
      exact this
    have hy := congrArg Prod.snd h1
    simp only [Prod.snd_sub, Prod.snd_add] at hy
    have hrm := resStep_y_of_isRise T σ pl ((k.val : ℤ) + m) hr_m
    rcases resStep_y_of_isDrop T σ pl ((k.val : ℤ) + (m - 1 : ℕ)) hd_m1 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hs_m2 : inSlab T σ pl k (m - 2) := by
    refine ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m - 2) (by omega) (by omega)
      (by omega) (by omega)).le,
      (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m - 2) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have hs_m : inSlab T σ pl k m := by
    refine ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le,
      (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have htop_eq : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) = (xk, yTop) := by
    ext; · rw [liftVert_add_period]; simp [xk]
    · rfl
  have hno_u1 : ¬ ∃ z : Plane, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ)))
      (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) ∧ z ∈ segment ℝ (xk, yk) (xk, yTop) := by
    have h := valid_no_cross_u T σ pl k hk (r := m - 2) (by omega) (by omega)
    intro ⟨z, hz1, hz2⟩
    apply h; refine ⟨z, ?_, ?_⟩
    · simpa only [show (k.val : ℤ) + (m - 2 : ℕ) + 1 = (k.val : ℤ) + (m - 1 : ℕ) by omega] using hz1
    · rwa [htop_eq]
  have hno_u2 : ¬ ∃ z : Plane, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + m))
      (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) ∧ z ∈ segment ℝ (xk, yk) (xk, yTop) := by
    have h := valid_no_cross_u T σ pl k hk (r := m - 1) (by omega) (by omega)
    intro ⟨z, hz1, hz2⟩
    apply h; refine ⟨z, ?_, ?_⟩
    · rw [segment_symm]
      simpa only [show (k.val : ℤ) + (m - 1 : ℕ) + 1 = (k.val : ℤ) + m by omega] using hz1
    · rwa [htop_eq]
  have hside_m2 := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k.val : ℤ) + (m -
    2 : ℕ)))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) (x := xk) (yLo := yk) (yHi :=
      yTop) (y₀ := yTop)
    (by linarith [hs_m2.2]) ⟨hs_m2.2, hrise_top.le⟩ ⟨by linarith [hs_m2.1, hs_m2.2], le_rfl⟩
    hs_m2 hno_u1
  have hside_m := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k.val : ℤ) + m))
    (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) (x := xk) (yLo := yk) (yHi :=
      yTop) (y₀ := yTop)
    (by linarith [hs_m.2]) ⟨hs_m.2, hrise_top.le⟩ ⟨by linarith [hs_m.1, hs_m.2], le_rfl⟩
    hs_m hno_u2
  have hne_m2 := liftVert_x_ne T σ pl k (r := m - 2) (by omega) (by omega)
  have hne_m := liftVert_x_ne T σ pl k (r := m) (by omega) (by omega)
  have hno_c := valid_no_cross_edges T σ pl k hk (r₁ := m - 2) (r₂ := m + 1) (by omega) (by omega)
  have hno_t := valid_no_cross_edges T σ pl k hk (r₁ := m - 1) (r₂ := m + 1) (by omega) (by omega)
  have hcontra :
      ((segXAt (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ))) (liftVert T σ pl ((k.val : ℤ) + (m -
        1 : ℕ))) yTop < xk ∧
        xk < segXAt (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
          1 : ℕ))) yTop) ∨
       (xk < segXAt (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ))) (liftVert T σ pl ((k.val : ℤ) +
         (m - 1 : ℕ))) yTop ∧
        segXAt (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
          1 : ℕ))) yTop < xk)) → False := by
    intro hstr
    set xTop := segXAt (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)))
      (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))) (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))).2
    have hsub1 : (segXAt (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ)))
        (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) yTop, yTop) ∈
        segment ℝ (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ))) (liftVert T σ pl ((k.val : ℤ) +
          (m - 1 : ℕ))) :=
      segXAt_mem_segment hs_m2.2 hrise_top.le (by linarith [hs_m2.2])
    have hsub2 : (segXAt (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
      1 : ℕ))) yTop, yTop) ∈
        segment ℝ (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
          1 : ℕ))) :=
      segXAt_mem_segment hs_m.2 hrise_top.le (by linarith [hs_m.2])
    have hq_left : segXAt (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)))
        (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))) yTop = xk := by
      rw [segXAt_left]; simpa [xk] using congrArg Prod.fst htop_eq
    have hcast_m1 : (k.val : ℤ) + (m + 1 : ℕ) + 1 = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by
      push_cast; ring
    have hcast_m2 : (k.val : ℤ) + (m - 2 : ℕ) + 1 = (k.val : ℤ) + (m - 1 : ℕ) := by omega
    have hcast_m : (k.val : ℤ) + (m - 1 : ℕ) + 1 = (k.val : ℤ) + m := by omega
    rcases hstr with ⟨hcl, htr⟩ | ⟨hcr, htl⟩
    · rcases le_total (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))).1 xTop with hle | hge
      · -- `t_1` crosses `t_2`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := (segXAt (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
            1 : ℕ))) yTop, yTop))
          (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ)))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) (q₂ :=
            liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
          hrise_top le_rfl hy_top_lt.le (Or.inr ⟨by rw [hq_left]; exact htr.le, hle⟩)
        apply hno_t; refine ⟨z, ?_, ?_⟩
        · rw [hcast_m, segment_symm]
          exact mem_segment_trans hsub2 (right_mem_segment _ _ _) hz1
        · rw [hcast_m1, segment_symm]; exact hz2
      · -- `t_1` crosses `R_c`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := (segXAt (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ)))
            (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) yTop, yTop))
          (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ)))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) (q₂ :=
            liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
          hrise_top le_rfl hy_top_lt.le (Or.inl ⟨by rw [hq_left]; exact hcl.le, hge⟩)
        apply hno_c; refine ⟨z, ?_, ?_⟩
        · rw [hcast_m2]; exact mem_segment_trans hsub1 (right_mem_segment _ _ _) hz1
        · rw [hcast_m1, segment_symm]; exact hz2
    · rcases le_total (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))).1 xTop with hle | hge
      · -- `t_1` crosses `R_c`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := (segXAt (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ)))
            (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))) yTop, yTop))
          (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ)))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) (q₂ :=
            liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
          hrise_top le_rfl hy_top_lt.le (Or.inr ⟨by rw [hq_left]; exact hcr.le, hle⟩)
        apply hno_c; refine ⟨z, ?_, ?_⟩
        · rw [hcast_m2]; exact mem_segment_trans hsub1 (right_mem_segment _ _ _) hz1
        · rw [hcast_m1, segment_symm]; exact hz2
      · -- `t_1` crosses `t_2`
        obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
          (p₁ := (segXAt (liftVert T σ pl ((k.val : ℤ) + m)) (liftVert T σ pl ((k.val : ℤ) + (m -
            1 : ℕ))) yTop, yTop))
          (p₂ := liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ)))
          (q₁ := liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) (q₂ :=
            liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
          hrise_top le_rfl hy_top_lt.le (Or.inl ⟨by rw [hq_left]; exact htl.le, hge⟩)
        apply hno_t; refine ⟨z, ?_, ?_⟩
        · rw [hcast_m, segment_symm]
          exact mem_segment_trans hsub2 (right_mem_segment _ _ _) hz1
        · rw [hcast_m1, segment_symm]; exact hz2
  constructor
  · intro hcl
    by_contra hmge
    have hmr : xk < (liftVert T σ pl ((k.val : ℤ) + m)).1 :=
      lt_of_le_of_ne (not_lt.mp hmge) hne_m.symm
    exact hcontra (Or.inl ⟨hside_m2.1 hcl, hside_m.2 hmr⟩)
  · intro hml
    by_contra hcge
    have hcr : xk < (liftVert T σ pl ((k.val : ℤ) + (m - 2 : ℕ))).1 :=
      lt_of_le_of_ne (not_lt.mp hcge) hne_m2.symm
    exact hcontra (Or.inr ⟨hside_m2.2 hcr, hside_m.1 hml⟩)

/-- **Unilaterality** in a separated placement: every valid slot is either `IsSepLeft` or
`IsSepRight`. -/
lemma sep_valid_left_or_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ (.dist g₁ g₂ hne)) :
    IsSepLeft T σ (.dist g₁ g₂ hne) k ∨ IsSepRight T σ (.dist g₁ g₂ hne) k := by
  set pl := Placement.dist g₁ g₂ hne
  have hm := T.hm
  -- `r = 4` is always in the slab of `k` (since `4 ≤ m - 2` for `m ≥ 6`).
  have hs4 : inSlab T σ pl k 4 :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le,
     (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  -- Every slab vertex `r ∈ [1, m + 1]` has the same `< xk` truth value as `r = 4`.
  have hsame : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r →
      ((liftVert T σ pl ((k.val : ℤ) + r)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
       (liftVert T σ pl ((k.val : ℤ) + 4)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
    intro r hr1 hr2 hsr
    have hmid : ∀ j, 4 ≤ j → j ≤ m - 2 → inSlab T σ pl k j := fun j hj1 hj2 =>
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := j) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := j) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    by_cases h4 : 4 ≤ r ∧ r ≤ m - 2
    · exact (slab_chain_same_side T σ pl k hk (a := 4) (b := r) (by omega) h4.1 (by omega)
        (fun j h1 h2 => hmid j h1 (by omega))).symm
    · by_cases hlo : r < 4
      · by_cases hs3 : inSlab T σ pl k 3
        · -- `r, ..., 4` are all in slab (since `r ≤ 3` and `2` is always in slab)
          have hs2 : inSlab T σ pl k 2 :=
            ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
              (by omega) (by omega)).le,
             (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
              (by omega) (by omega)).le⟩
          exact slab_chain_same_side T σ pl k hk (a := r) (b := 4) hr1 (by omega) (by omega)
            fun j hj1 hj2 => by
            have : j = r ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> assumption
        · -- `3` is NOT in slab, so `3` dipped below `yk` (Case 1b), hence `k` and `k+2` are drops.
          have hdip : (liftVert T σ pl ((k.val : ℤ) + 3)).2 < (liftVert T σ pl (k.val : ℤ)).2 := by
            have htop := (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 3) (by omega) (by omega)
              (by omega) (by omega)).le
            by_contra hge; exact hs3 ⟨not_lt.mp hge, htop⟩
          have hd02 : isDrop σ pl (k.val : ℤ) ∧ isDrop σ pl ((k.val : ℤ) + 2) := by
            by_contra hnd
            have hgt := sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 3) (by omega) (by omega)
              (by omega) (fun ⟨_, h1, h2⟩ => hnd ⟨h1, h2⟩)
            change (liftVert T σ pl (k.val : ℤ)).2 < (liftVert T σ pl ((k.val : ℤ) + 3)).2 at hgt
            linarith
          have hr_eq2 : r = 2 := by
            by_cases hr1' : r = 1
            · subst hr1'
              have hy1 : (liftVert T σ pl ((k.val : ℤ) + 1)).2 <
                  (liftVert T σ pl (k.val : ℤ)).2 := by
                rw [liftVert_succ]
                simp only [Prod.snd_add]
                linarith [resStep_y_neg_of_isDrop T σ pl (k.val : ℤ) hd02.1]
              have hsr1 : (liftVert T σ pl (k.val : ℤ)).2 ≤
                  (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by simpa [inSlab] using hsr.1
              linarith
            · have : r ≠ 3 := fun h => hs3 (h ▸ hsr)
              omega
          subst hr_eq2
          exact sep_case1b_same_side_bot T σ g₁ g₂ hne k hk hd02.1 hd02.2 hdip
      · -- `r > m - 2`, i.e., `r ∈ {m - 1, m, m + 1}`
        have hhi : m - 1 ≤ r := by omega
        have h4m2 := slab_chain_same_side T σ pl k hk (a := 4) (b := m - 2) (by omega)
          (by omega) (by omega) hmid
        by_cases hsm1 : inSlab T σ pl k (m - 1)
        · have hsm : inSlab T σ pl k m :=
            ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m) (by omega) (by omega)
              (by omega) (by omega)).le,
             (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m) (by omega) (by omega)
              (by omega) (by omega)).le⟩
          have hchain := slab_chain_same_side T σ pl k hk (a := m - 2) (b := r) (by omega)
            (by omega) hr2 fun j hj1 hj2 => by
              have : j = m - 2 ∨ j = m - 1 ∨ j = m ∨ j = r := by omega
              rcases this with rfl | rfl | rfl | rfl
              · exact hmid (m - 2) (by omega) le_rfl
              · exact hsm1
              · exact hsm
              · exact hsr
          exact hchain.symm.trans h4m2.symm
        · -- `m - 1` is NOT in slab, so `m - 1` rose above `yTop` (symmetric Case 1b).
          have htop_rise : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
              (liftVert T σ pl ((k.val : ℤ) + (m - 1 : ℕ))).2 := by
            have hbot := (sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m - 1) (by omega)
              (by omega) (by omega) (by omega)).le
            by_contra hle; exact hsm1 ⟨hbot, not_lt.mp hle⟩
          have hd13 : isDrop σ pl ((k.val : ℤ) - 1) ∧ isDrop σ pl ((k.val : ℤ) - 3) := by
            by_contra hnd
            have hlt := sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m - 1) (by omega) (by omega)
              (by omega) (fun ⟨_, h1, h2⟩ => hnd ⟨h1, h2⟩)
            linarith
          have hr_eqm : r = m := by
            by_cases hrm1 : r = m + 1
            · subst hrm1
              have hper : isDrop σ pl ((k.val : ℤ) + (m + 1 : ℕ)) := by
                have : (k.val : ℤ) + (m + 1 : ℕ) = ((k.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) := by
                  omega
                unfold isDrop; rw [this, resIdx_add_period]; exact hd13.1
              have hy : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
                  (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))).2 := by
                have hcast : (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) =
                    ((k.val : ℤ) + (m + 1 : ℕ)) + 1 := by push_cast; ring
                rw [hcast, liftVert_succ]
                simp only [Prod.snd_add]
                linarith [resStep_y_neg_of_isDrop T σ pl _ hper]
              have hsr2 : (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))).2 ≤
                  (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := hsr.2
              linarith [hy, hsr2]
            · have : r ≠ m - 1 := fun h => hsm1 (h ▸ hsr)
              omega
          subst hr_eqm
          exact (sep_case1b_same_side_top T σ g₁ g₂ hne k hk hd13.1 hd13.2 htop_rise).symm.trans
            h4m2.symm
  have hne4 := liftVert_x_ne T σ pl k (r := 4) (by omega) (by omega)
  rcases lt_or_gt_of_ne hne4 with hlt | hgt
  · left; exact ⟨hk, fun r h1 h2 hs => (hsame r h1 h2 hs).mpr hlt⟩
  · right
    refine ⟨hk, fun r h1 h2 hs => ?_⟩
    have hner := liftVert_x_ne T σ pl k h1 h2
    exact lt_of_le_of_ne (not_lt.mp fun h => not_lt.mpr hgt.le ((hsame r h1 h2 hs).mp h)) hner.symm

lemma not_sepLeft_and_sepRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2)) :
    ¬ (IsSepLeft T σ (.dist g₁ g₂ hne) k ∧ IsSepRight T σ (.dist g₁ g₂ hne) k) := by
  rintro ⟨hl, hr⟩
  have hm := T.hm
  have hs4 : inSlab T σ (.dist g₁ g₂ hne) k 4 :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le,
     (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 4) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  linarith [hl.2 4 (by omega) (by omega) hs4, hr.2 4 (by omega) (by omega) hs4]

/-! ### Section 3: Lemma 1 — Universal Separated Bound `S ≤ 2` -/

/-- No `{k, k + 3}` pair in Case 1b can both be `IsSepLeft` (or both `IsSepRight`): forces
`t_1 ∩ t_2 ≠ ∅`. -/
lemma sep_not_both_step3 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd0 : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (hd2 : isDrop σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 2))
    (hdip : (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 3)).2 <
      (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)).2) :
    let k₂ : Fin (m + 2) := modFin m ((k.val : ℤ) + 3)
    ¬ (IsSepLeft T σ (.dist g₁ g₂ hne) k ∧ IsSepLeft T σ (.dist g₁ g₂ hne) k₂) ∧
    ¬ (IsSepRight T σ (.dist g₁ g₂ hne) k ∧ IsSepRight T σ (.dist g₁ g₂ hne) k₂) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₂ : Fin (m + 2) := modFin m ((k.val : ℤ) + 3)
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr1 : isRise σ pl ((k.val : ℤ) + 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj (k.val : ℤ) ⟨hd0, h⟩
  have hy1_lt : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl ((k.val : ℤ) + 3)).2 := by
    have h1 := liftVert_add_nat T σ pl ((k.val : ℤ) + 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    rw [show (k.val : ℤ) + 1 + ((2 : ℕ) : ℤ) = (k.val : ℤ) + 3 by push_cast; ring,
        show (k.val : ℤ) + 1 + ((0 : ℕ) : ℤ) = (k.val : ℤ) + 1 by simp,
        show (k.val : ℤ) + 1 + ((1 : ℕ) : ℤ) = (k.val : ℤ) + 2 by push_cast; ring] at h1
    have hy := congrArg Prod.snd h1; simp only [Prod.snd_sub, Prod.snd_add] at hy
    have hra := resStep_y_of_isRise T σ pl ((k.val : ℤ) + 1) hr1
    rcases resStep_y_of_isDrop T σ pl ((k.val : ℤ) + 2) hd2 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hs2 : inSlab T σ pl k 2 :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
      (by omega) (by omega)).le,
     (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have hsm : inSlab T σ pl k₂ m :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₂.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le,
     (sep_y_lt_top T σ g₁ g₂ hne (k₂.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  -- Relationship between `liftVert (k + 3)` and `liftVert k₂`: shift by `q * (0, H)`.
  set q : ℤ := ((k.val : ℤ) + 3) / ((m + 2 : ℕ) : ℤ)
  have hk2_eq : (k.val : ℤ) + 3 = ((m + 2 : ℕ) : ℤ) * q + (k₂.val : ℤ) := by
    have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
    have hnn := Int.emod_nonneg ((k.val : ℤ) + 3) hpos.ne'
    have hdiv := Int.mul_ediv_add_emod ((k.val : ℤ) + 3) ((m + 2 : ℕ) : ℤ)
    have hto : (((k.val : ℤ) + 3) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((k.val : ℤ) + 3) % ((m + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    change (k.val : ℤ) + 3 = ((m + 2 : ℕ) : ℤ) * q + (((k.val : ℤ) + 3) % ((m + 2 : ℕ) : ℤ)).toNat
    dsimp only [q]; linarith [hdiv, hto]
  have hshift : ∀ d : ℤ, liftVert T σ pl ((k.val : ℤ) + 3 + d) = liftVert T σ pl ((k₂.val : ℤ) +
    d) + (0, (q : ℝ) * T.H) := by
    intro d
    have hq01 : q = 0 ∨ q = 1 := by
      have hklt := k.isLt
      have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
      have h0 : 0 ≤ q := Int.ediv_nonneg (by omega) hpos.le
      have h1 : q < 2 := Int.ediv_lt_of_lt_mul hpos (by omega)
      omega
    rcases hq01 with hq0 | hq1
    · have heq : (k.val : ℤ) + 3 + d = (k₂.val : ℤ) + d := by
        rw [hq0, mul_zero, zero_add] at hk2_eq; omega
      rw [heq, hq0]; simp
    · have heq : (k.val : ℤ) + 3 + d = ((k₂.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ) := by
        rw [hq1, mul_one] at hk2_eq; omega
      rw [heq, show liftVert T σ pl (((k₂.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ)) =
        liftVert T σ pl ((k₂.val : ℤ) + d) + (0, T.H) from liftVert_add_period T σ pl _, hq1]; simp
  have haux : ∀ (side : Bool),
      (if side then IsSepLeft T σ pl k ∧ IsSepLeft T σ pl k₂
       else IsSepRight T σ pl k ∧ IsSepRight T σ pl k₂) → False := by
    intro side hboth
    have hk1 : k ∈ validSlots T σ pl := by cases side <;> [exact hboth.1.1; exact hboth.1.1]
    have hk2 : k₂ ∈ validSlots T σ pl := by cases side <;> [exact hboth.2.1; exact hboth.2.1]
    have hno_t2 := valid_no_cross_u T σ pl k hk1 (r := 2) (by omega) (by omega)
    have hno_t1 := valid_no_cross_u T σ pl k₂ hk2 (r := m - 1) (by omega) (by omega)
    have htop1 : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k.val : ℤ)).1, (liftVert T σ pl ((k.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have htop2 : liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k₂.val : ℤ)).1, (liftVert T σ pl ((k₂.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have hs2' : (liftVert T σ pl (k.val : ℤ)).2 ≤ (liftVert T σ pl ((k.val : ℤ) + 2)).2 ∧
        (liftVert T σ pl ((k.val : ℤ) + 2)).2 ≤
          (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      simpa [inSlab] using hs2
    have hs_t2 := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 3))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith [hs2'.1]) ⟨hdip.le, hs2'.1⟩ ⟨le_rfl, by linarith [hs2'.1, hs2'.2]⟩ hs2'
      (fun ⟨z, hz1, hz2⟩ => hno_t2 ⟨z, by
        rw [segment_symm]; simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) +
          3 by ring] using hz1,
        by rwa [htop1]⟩)
    -- Translate `t_1` into the `k₂`-period: `V(k₂ + m)` to `V(k₂ + m + 1)`.
    have hshift_m : liftVert T σ pl ((k.val : ℤ) + 1) + (0, T.H) =
        liftVert T σ pl ((k₂.val : ℤ) + m) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-2)
      have h2 := liftVert_add_period T σ pl ((k₂.val : ℤ) - 2)
      rw [show (k.val : ℤ) + 3 + -2 = (k.val : ℤ) + 1 by ring] at h1
      rw [show (k₂.val : ℤ) - 2 + ((m + 2 : ℕ) : ℤ) = (k₂.val : ℤ) + m by omega] at h2
      have h2' : liftVert T σ pl ((k₂.val : ℤ) + -2) + (0, T.H) = liftVert T σ pl ((k₂.val : ℤ) +
        m) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_m1 : liftVert T σ pl (k.val : ℤ) + (0, T.H) =
        liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-3)
      have h2 := liftVert_add_period T σ pl ((k₂.val : ℤ) - 3)
      rw [show (k.val : ℤ) + 3 + -3 = (k.val : ℤ) by ring] at h1
      rw [show (k₂.val : ℤ) - 3 + ((m + 2 : ℕ) : ℤ) = (k₂.val : ℤ) + (m - 1 : ℕ) by omega] at h2
      have h2' : liftVert T σ pl ((k₂.val : ℤ) + -3) + (0, T.H) = liftVert T σ pl ((k₂.val : ℤ) +
        (m - 1 : ℕ)) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_0 : liftVert T σ pl ((k.val : ℤ) + 3) + (0, T.H) =
        liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift 0
      rw [add_zero, add_zero] at h1
      rw [h1, liftVert_add_period]
      ext
      · simp
      · simp; ring
    have hsegX_eq : segXAt (liftVert T σ pl ((k.val : ℤ) + 1))
      (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 3)).2 =
        segXAt (liftVert T σ pl ((k₂.val : ℤ) + m)) (liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ)))
          (liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      unfold segXAt
      have hx1 : (liftVert T σ pl ((k.val : ℤ) + 1)).1 = (liftVert T σ pl ((k₂.val : ℤ) +
        m)).1 := by
        have := congrArg Prod.fst hshift_m; simpa using this
      have hx2 : (liftVert T σ pl (k.val : ℤ)).1 = (liftVert T σ pl ((k₂.val : ℤ) + (m -
        1 : ℕ))).1 := by
        have := congrArg Prod.fst hshift_m1; simpa using this
      have hy1 : (liftVert T σ pl ((k.val : ℤ) + 1)).2 + T.H =
          (liftVert T σ pl ((k₂.val : ℤ) + m)).2 + (q : ℝ) * T.H := by
        have := congrArg Prod.snd hshift_m; simpa using this
      have hy2 : (liftVert T σ pl (k.val : ℤ)).2 + T.H =
          (liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ))).2 + (q : ℝ) * T.H := by
        have := congrArg Prod.snd hshift_m1; simpa using this
      have hy0 : (liftVert T σ pl ((k.val : ℤ) + 3)).2 + T.H =
          (liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 + (q : ℝ) * T.H := by
        have := congrArg Prod.snd hshift_0; simpa using this
      rw [hx1, hx2,
        show (liftVert T σ pl ((k.val : ℤ) + 3)).2 - (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
          (liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 -
            (liftVert T σ pl ((k₂.val : ℤ) + m)).2 by linarith,
        show (liftVert T σ pl (k.val : ℤ)).2 - (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
          (liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ))).2 - (liftVert T σ pl ((k₂.val : ℤ) +
            m)).2 by linarith]
    have hx_k2 : (liftVert T σ pl ((k.val : ℤ) + 3)).1 = (liftVert T σ pl (k₂.val : ℤ)).1 := by
      have := congrArg Prod.fst (hshift 0); simpa using this
    have hy_m1_gt : (liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
        (liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ))).2 := by
      have hy2 := congrArg Prod.snd hshift_m1
      have hy0 := congrArg Prod.snd hshift_0
      simp only [Prod.snd_add] at hy2 hy0; linarith
    have hs_t1 := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k₂.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k₂.val : ℤ) + (m - 1 : ℕ))) (x := (liftVert T σ pl (k₂.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k₂.val : ℤ)).2) (yHi := (liftVert T σ pl ((k₂.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith [hsm.2]) ⟨hsm.2, hy_m1_gt.le⟩ ⟨by linarith [hsm.1, hsm.2], le_rfl⟩ hsm
      (fun ⟨z, hz1, hz2⟩ => hno_t1 ⟨z, by
        rw [segment_symm]
        simpa only [show (k₂.val : ℤ) + (m - 1 : ℕ) + 1 = (k₂.val : ℤ) + m by omega] using hz1,
        by rwa [htop2]⟩)
    have hno02 := valid_no_cross_edges T σ pl k hk1 (r₁ := 0) (r₂ := 2) (by omega) (by omega)
    have hsub_t2 : (segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
      2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2) ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 3))
          (liftVert T σ pl ((k.val : ℤ) + 2)) :=
      segXAt_mem_segment hdip.le hs2'.1 (by linarith [hs2'.1])
    cases side
    · -- Both `IsSepRight`
      have h2r : (liftVert T σ pl (k.val : ℤ)).1 < segXAt (liftVert T σ pl ((k.val : ℤ) +
        3)) (liftVert T σ pl ((k.val : ℤ) + 2))
          (liftVert T σ pl (k.val : ℤ)).2 := hs_t2.2 (hboth.1.2 2 (by omega) (by omega) hs2)
      have h1r : (liftVert T σ pl ((k.val : ℤ) + 3)).1 <
          segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl (k.val : ℤ))
            (liftVert T σ pl ((k.val : ℤ) + 3)).2 := by
        rw [hx_k2, hsegX_eq]; exact hs_t1.2 (hboth.2.2 m (by omega) (by omega) hsm)
      obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
        (p₁ := liftVert T σ pl ((k.val : ℤ) + 3))
        (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
          2)) (liftVert T σ pl (k.val : ℤ)).2,
          (liftVert T σ pl (k.val : ℤ)).2))
        (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
        hdip hy1_lt.le le_rfl (Or.inl ⟨h1r.le, by rw [segXAt_right (by linarith)]; exact h2r.le⟩)
      apply hno02; refine ⟨z, ?_, ?_⟩
      · rw [segment_symm]; simpa using hz2
      · rw [segment_symm]
        simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) + 3 by ring] using
          mem_segment_trans (left_mem_segment _ _ _) hsub_t2 hz1
    · -- Both `IsSepLeft`
      have h2l : segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
        2)) (liftVert T σ pl (k.val : ℤ)).2 <
          (liftVert T σ pl (k.val : ℤ)).1 := hs_t2.1 (hboth.1.2 2 (by omega) (by omega) hs2)
      have h1l : segXAt (liftVert T σ pl ((k.val : ℤ) + 1))
        (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 3)).2 <
          (liftVert T σ pl ((k.val : ℤ) + 3)).1 := by
        rw [hx_k2, hsegX_eq]; exact hs_t1.1 (hboth.2.2 m (by omega) (by omega) hsm)
      obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
        (p₁ := liftVert T σ pl ((k.val : ℤ) + 3))
        (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 3)) (liftVert T σ pl ((k.val : ℤ) +
          2)) (liftVert T σ pl (k.val : ℤ)).2,
          (liftVert T σ pl (k.val : ℤ)).2))
        (q₁ := liftVert T σ pl ((k.val : ℤ) + 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
        hdip hy1_lt.le le_rfl (Or.inr ⟨h1l.le, by rw [segXAt_right (by linarith)]; exact h2l.le⟩)
      apply hno02; refine ⟨z, ?_, ?_⟩
      · rw [segment_symm]; simpa using hz2
      · rw [segment_symm]
        simpa only [Nat.cast_ofNat, show (k.val : ℤ) + 2 + 1 = (k.val : ℤ) + 3 by ring] using
          mem_segment_trans (left_mem_segment _ _ _) hsub_t2 hz1
  exact ⟨haux true, haux false⟩

/-- If `R_b` (at `k - 1`) and `R_a` (at `k + 1`) cross in the lift (where `k` is a drop), then
every valid slot must lie in `{k, k + 1 mod (m + 2)}`. -/
lemma sep_valid_subset_of_flank_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hcross : ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) - 1))
        (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)) ∧
      z ∈ segment ℝ (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 1))
        (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 2))) :
    ∀ k' ∈ validSlots T σ (.dist g₁ g₂ hne),
      k' = k ∨ k' = modFin m ((k.val : ℤ) + 1) := by
  set pl := Placement.dist g₁ g₂ hne
  have hm := T.hm
  intro k' hk'
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne0, hne1⟩
  -- Let `d` be the distance from `k'` to `k - 1` mod `m + 2`.
  let r₁ : ℕ := (m + 2 + k.val - 1 - k'.val) % (m + 2)
  have hr1_lt : r₁ < m + 2 := Nat.mod_lt _ (by omega)
  have hklt := k.isLt; have hk'lt := k'.isLt
  have hmod_r1 : (k'.val + r₁) % (m + 2) = (m + 2 + k.val - 1) % (m + 2) := by
    have h1 : (k'.val + (m + 2 + k.val - 1 - k'.val)) % (m + 2) =
        (m + 2 + k.val - 1) % (m + 2) := by congr 1; omega
    dsimp only [r₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
  have hr1_ne1 : r₁ ≠ m := by
    intro h
    rw [h] at hmod_r1
    have h1 : (k'.val + m) % (m + 2) = (m + 2 + k.val - 1) % (m + 2) := hmod_r1
    have h2 : (k'.val + m + 2) % (m + 2) = (m + 2 + k.val + 1) % (m + 2) := by
      have : (k'.val + m + 2) % (m + 2) = ((k'.val + m) % (m + 2) + 2) % (m + 2) := by
        rw [Nat.add_mod ((k'.val + m) % (m + 2)) 2, Nat.mod_mod, ← Nat.add_mod]
      rw [this, h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [show k'.val + m + 2 = k'.val + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk'lt,
      show m + 2 + k.val + 1 = (m + 2) + (k.val + 1) by omega, Nat.add_mod_left] at h2
    apply hne1; apply Fin.ext
    change k'.val = (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat
    have hnat : ((k.val : ℤ) + 1) = ((k.val + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]; exact h2
  have hr1_ne2 : r₁ ≠ m + 1 := by
    intro h
    rw [h] at hmod_r1
    have h2 : (k'.val + (m + 1) + 1) % (m + 2) = (m + 2 + k.val - 1 + 1) % (m + 2) := by
      have : (k'.val + (m + 1) + 1) % (m + 2) = ((k'.val + (m + 1)) % (m + 2) + 1) % (m + 2) := by
        rw [Nat.add_mod ((k'.val + (m + 1)) % (m + 2)) 1, Nat.mod_mod, ← Nat.add_mod]
      rw [this, hmod_r1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show k'.val + (m + 1) + 1 = k'.val + (m + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk'lt, show m + 2 + k.val - 1 + 1 = (m + 2) + k.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hklt] at h2
    exact hne0 (Fin.ext h2)
  have hr2_lt : r₁ + 2 < m + 2 := by omega
  -- `k' + r₁ ≡ k - 1` mod `m + 2`, so shifting `hcross` by a multiple of `m + 2` gives a crossing
  -- between edges `r₁` and `r₁ + 2` of the `k'`-walk!
  have hdiff_div : ((m + 2 : ℕ) : ℤ) ∣ (((k'.val : ℤ) + r₁) - ((k.val : ℤ) - 1)) := by
    have hmod2 : ((k'.val : ℤ) + r₁) % ((m + 2 : ℕ) : ℤ) =
        ((k.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ) := by
      have hL : ((k'.val : ℤ) + r₁) % ((m + 2 : ℕ) : ℤ) =
          (((k'.val + r₁) % (m + 2) : ℕ) : ℤ) := by
        have h1 : ((k'.val : ℤ) + r₁) = ((k'.val + r₁ : ℕ) : ℤ) := by push_cast; rfl
        rw [h1, ← Int.natCast_emod]
      have hR : ((k.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ) =
          (((m + 2 + k.val - 1) % (m + 2) : ℕ) : ℤ) := by
        have h1 : ((k.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) = ((m + 2 + k.val - 1 : ℕ) : ℤ) := by omega
        rw [← Int.add_emod_right ((k.val : ℤ) - 1) ((m + 2 : ℕ) : ℤ), h1, ← Int.natCast_emod]
      rw [hL, hR, hmod_r1]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod2, sub_self, Int.zero_emod])
  rcases hdiff_div with ⟨q, hq⟩
  have hshift : ∀ d : ℤ, liftVert T σ pl ((k'.val : ℤ) + r₁ + d) =
      liftVert T σ pl ((k.val : ℤ) - 1 + d) + (0, (q : ℝ) * T.H) := by
    intro d
    have heq : (k'.val : ℤ) + r₁ + d = ((k.val : ℤ) - 1 + d) + ((m + 2 : ℕ) : ℤ) * q := by linarith
    rw [heq]; exact liftVert_add_mul_period T σ pl _ q
  rcases hcross with ⟨z, hz1, hz2⟩
  apply valid_no_cross_edges T σ pl k' hk' (r₁ := r₁) (r₂ := r₁ + 2) (by omega) hr2_lt
  refine ⟨z + (0, (q : ℝ) * T.H), ?_, ?_⟩
  · rcases hz1 with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have h0 := hshift 0; have h1 := hshift 1
    rw [add_zero, add_zero] at h0
    rw [show (k.val : ℤ) - 1 + 1 = (k.val : ℤ) by ring] at h1
    rw [h0, h1]
    have hb_eq : b = 1 - a := by linarith
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hb_eq]; ring)
  · rcases hz2 with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have h2 := hshift 2; have h3 := hshift 3
    rw [show (k.val : ℤ) - 1 + 2 = (k.val : ℤ) + 1 by ring] at h2
    rw [show (k.val : ℤ) - 1 + 3 = (k.val : ℤ) + 2 by ring] at h3
    have hc2 : (k'.val : ℤ) + ((r₁ + 2 : ℕ) : ℤ) = (k'.val : ℤ) + r₁ + 2 := by push_cast; ring
    have hc3 : (k'.val : ℤ) + ((r₁ + 2 : ℕ) : ℤ) + 1 = (k'.val : ℤ) + r₁ + 3 := by push_cast; ring
    rw [hc3, hc2]
    rw [h2, h3]
    have hb_eq : b = 1 - a := by linarith
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hb_eq]; ring)

/-- If both endpoints `{k, k + 1}` of a drop `t_q` are `IsSepLeft` (or both `IsSepRight`), then
their flanking rises `R_b` and `R_a` cross (`R_b ∩ R_a ≠ ∅`), killing every other slot. -/
lemma sep_flank_cross_of_both_drop_endpoints {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (hboth : (IsSepLeft T σ (.dist g₁ g₂ hne) k ∧
              IsSepLeft T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1))) ∨
             (IsSepRight T σ (.dist g₁ g₂ hne) k ∧
              IsSepRight T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1)))) :
    ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) - 1))
        (liftVert T σ (.dist g₁ g₂ hne) (k.val : ℤ)) ∧
      z ∈ segment ℝ (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 1))
        (liftVert T σ (.dist g₁ g₂ hne) ((k.val : ℤ) + 2)) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₁ : Fin (m + 2) := modFin m ((k.val : ℤ) + 1)
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_b : isRise σ pl ((k.val : ℤ) - 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨h, by rwa [sub_add_cancel]⟩
  have hr_a : isRise σ pl ((k.val : ℤ) + 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨hd, h⟩
  have hy_drop : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl (k.val : ℤ)).2 := by
    rw [liftVert_succ]; simp only [Prod.snd_add]; linarith [resStep_y_neg_of_isDrop T σ pl _ hd]
  have hy_rb : (liftVert T σ pl ((k.val : ℤ) - 1)).2 < (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by
    have h1 := liftVert_add_nat T σ pl ((k.val : ℤ) - 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    rw [show (k.val : ℤ) - 1 + ((2 : ℕ) : ℤ) = (k.val : ℤ) + 1 by push_cast; ring,
        show (k.val : ℤ) - 1 + ((0 : ℕ) : ℤ) = (k.val : ℤ) - 1 by simp,
        show (k.val : ℤ) - 1 + ((1 : ℕ) : ℤ) = (k.val : ℤ) by ring] at h1
    have hy := congrArg Prod.snd h1; simp only [Prod.snd_sub, Prod.snd_add] at hy
    have hrb := resStep_y_of_isRise T σ pl _ hr_b
    rcases resStep_y_of_isDrop T σ pl _ hd with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hy_ra : (liftVert T σ pl (k.val : ℤ)).2 < (liftVert T σ pl ((k.val : ℤ) + 2)).2 :=
    sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega) (by omega) (by omega)
  have hs2 : inSlab T σ pl k 2 :=
    ⟨hy_ra.le, (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  have hsm : inSlab T σ pl k₁ m :=
    ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le,
     (sep_y_lt_top T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
      (by omega) (by omega)).le⟩
  set q : ℤ := ((k.val : ℤ) + 1) / ((m + 2 : ℕ) : ℤ)
  have hk1_eq : (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (k₁.val : ℤ) := by
    have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
    have hnn := Int.emod_nonneg ((k.val : ℤ) + 1) hpos.ne'
    have hdiv := Int.mul_ediv_add_emod ((k.val : ℤ) + 1) ((m + 2 : ℕ) : ℤ)
    have hto : (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    change (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat
    dsimp only [q]; linarith [hdiv, hto]
  have hshift : ∀ d : ℤ, liftVert T σ pl ((k.val : ℤ) + 1 + d) = liftVert T σ pl ((k₁.val : ℤ) +
    d) + (0, (q : ℝ) * T.H) := by
    intro d
    have hq01 : q = 0 ∨ q = 1 := by
      have hklt := k.isLt; have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
      have h0 : 0 ≤ q := Int.ediv_nonneg (by omega) hpos.le
      have h1 : q < 2 := Int.ediv_lt_of_lt_mul hpos (by omega)
      omega
    rcases hq01 with hq0 | hq1
    · have heq : (k.val : ℤ) + 1 + d = (k₁.val : ℤ) + d := by
        rw [hq0, mul_zero, zero_add] at hk1_eq; omega
      rw [heq, hq0]; simp
    · have heq : (k.val : ℤ) + 1 + d = ((k₁.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ) := by
        rw [hq1, mul_one] at hk1_eq; omega
      rw [heq, liftVert_add_period, hq1]; simp
  have hshift_m : liftVert T σ pl ((k.val : ℤ) - 1) + (0, T.H) =
      liftVert T σ pl ((k₁.val : ℤ) + m) + (0, (q : ℝ) * T.H) := by
    have h1 := hshift (-2)
    have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 2)
    rw [show (k.val : ℤ) + 1 + -2 = (k.val : ℤ) - 1 by ring] at h1
    rw [show (k₁.val : ℤ) - 2 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + m by omega] at h2
    have h2' : liftVert T σ pl ((k₁.val : ℤ) + -2) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
      m) := by
      simpa [sub_eq_add_neg] using h2.symm
    rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
  have hshift_m1 : liftVert T σ pl (k.val : ℤ) + (0, T.H) =
      liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)) + (0, (q : ℝ) * T.H) := by
    have h1 := hshift (-1)
    have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 1)
    rw [show (k.val : ℤ) + 1 + -1 = (k.val : ℤ) by ring] at h1
    rw [show (k₁.val : ℤ) - 1 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + (m + 1 : ℕ) by omega] at h2
    have h2' : liftVert T σ pl ((k₁.val : ℤ) + -1) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
      (m + 1 : ℕ)) := by
      simpa [sub_eq_add_neg] using h2.symm
    rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
  have hshift_0 : liftVert T σ pl ((k.val : ℤ) + 1) + (0, T.H) =
      liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) + (0, (q : ℝ) * T.H) := by
    have h1 := hshift 0; rw [add_zero, add_zero] at h1
    rw [h1, liftVert_add_period]; ext
    · simp
    · simp; ring
  have hsegX_rb : segXAt (liftVert T σ pl ((k.val : ℤ) - 1))
    (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
      segXAt (liftVert T σ pl ((k₁.val : ℤ) + m)) (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)))
        (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
    unfold segXAt
    have hx1 := congrArg Prod.fst hshift_m; simp only [Prod.fst_add] at hx1
    have hx2 := congrArg Prod.fst hshift_m1; simp only [Prod.fst_add] at hx2
    have hy1 := congrArg Prod.snd hshift_m; simp only [Prod.snd_add] at hy1
    have hy2 := congrArg Prod.snd hshift_m1; simp only [Prod.snd_add] at hy2
    have hy0 := congrArg Prod.snd hshift_0; simp only [Prod.snd_add] at hy0
    rw [show (liftVert T σ pl ((k.val : ℤ) - 1)).1 = (liftVert T σ pl ((k₁.val : ℤ) +
      m)).1 by linarith,
        show (liftVert T σ pl (k.val : ℤ)).1 = (liftVert T σ pl ((k₁.val : ℤ) + (m +
          1 : ℕ))).1 by linarith,
        show (liftVert T σ pl ((k.val : ℤ) + 1)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
          (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 -
            (liftVert T σ pl ((k₁.val : ℤ) + m)).2 by linarith,
        show (liftVert T σ pl (k.val : ℤ)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
          (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 - (liftVert T σ pl ((k₁.val : ℤ) +
            m)).2 by linarith]
  have hxk1 : (liftVert T σ pl ((k.val : ℤ) + 1)).1 = (liftVert T σ pl (k₁.val : ℤ)).1 := by
    have := congrArg Prod.fst (hshift 0); simpa using this
  have hy_m1_gt : (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
      (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 := by
    have hy2 := congrArg Prod.snd hshift_m1; have hy0 := congrArg Prod.snd hshift_0
    simp only [Prod.snd_add] at hy2 hy0; linarith
  have htop1 : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1, (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have htop2 : liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k₁.val : ℤ)).1, (liftVert T σ pl ((k₁.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hsub_ra : (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
    2)) (liftVert T σ pl (k.val : ℤ)).2,
      (liftVert T σ pl (k.val : ℤ)).2) ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1))
        (liftVert T σ pl ((k.val : ℤ) + 2)) :=
    segXAt_mem_segment hy_drop.le hy_ra.le (by linarith)
  rcases hboth with ⟨hL0, hL1⟩ | ⟨hR0, hR1⟩
  · have hs_ra := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := (liftVert T σ pl (k.val : ℤ)).1) (yLo :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) (y₀ :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith) ⟨hy_drop.le, hy_ra.le⟩ ⟨le_rfl, by linarith [hs2.1, hs2.2]⟩ hs2
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL0.1 (r := 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + 1 + 1 = (k.val : ℤ) + 2 := by ring
          simpa only [Nat.cast_ofNat, Nat.cast_one, hc] using hz1,
          by rwa [htop1]⟩)
    have hs_rb := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k₁.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))) (x := (liftVert T σ pl (k₁.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k₁.val : ℤ)).2) (yHi := (liftVert T σ pl ((k₁.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith [hsm.2]) ⟨hsm.2, hy_m1_gt.le⟩ ⟨by linarith [hsm.1, hsm.2], le_rfl⟩ hsm
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k₁ hL1.1 (r := m) (by omega) (by omega)
        ⟨z, by simpa only [show (k₁.val : ℤ) + (m : ℕ) + 1 = (k₁.val : ℤ) + (m + 1 : ℕ) by omega]
          using hz1, by rwa [htop2]⟩)
    have hral := hs_ra.1 (hL0.2 2 (by omega) (by omega) hs2)
    have hrbl : segXAt (liftVert T σ pl ((k.val : ℤ) - 1)) (liftVert T σ pl (k.val : ℤ))
      (liftVert T σ pl ((k.val : ℤ) + 1)).2 <
        (liftVert T σ pl ((k.val : ℤ) + 1)).1 := by
      rw [hxk1, hsegX_rb]; exact hs_rb.1 (hL1.2 m (by omega) (by omega) hsm)
    obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
      (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
        2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2))
      (q₁ := liftVert T σ pl ((k.val : ℤ) - 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
      hy_drop hy_rb.le le_rfl (Or.inr ⟨hrbl.le, by rw [segXAt_right (by linarith)]; exact hral.le⟩)
    exact ⟨z, hz2, mem_segment_trans (left_mem_segment _ _ _) hsub_ra hz1⟩
  · have hs_ra := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := (liftVert T σ pl (k.val : ℤ)).1) (yLo :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) (y₀ :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith) ⟨hy_drop.le, hy_ra.le⟩ ⟨le_rfl, by linarith [hs2.1, hs2.2]⟩ hs2
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hR0.1 (r := 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + 1 + 1 = (k.val : ℤ) + 2 := by ring
          simpa only [Nat.cast_ofNat, Nat.cast_one, hc] using hz1,
          by rwa [htop1]⟩)
    have hs_rb := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k₁.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))) (x := (liftVert T σ pl (k₁.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k₁.val : ℤ)).2) (yHi := (liftVert T σ pl ((k₁.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith [hsm.2]) ⟨hsm.2, hy_m1_gt.le⟩ ⟨by linarith [hsm.1, hsm.2], le_rfl⟩ hsm
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k₁ hR1.1 (r := m) (by omega) (by omega)
        ⟨z, by simpa only [show (k₁.val : ℤ) + (m : ℕ) + 1 = (k₁.val : ℤ) + (m + 1 : ℕ) by omega]
          using hz1, by rwa [htop2]⟩)
    have hrar := hs_ra.2 (hR0.2 2 (by omega) (by omega) hs2)
    have hrbr : (liftVert T σ pl ((k.val : ℤ) + 1)).1 <
        segXAt (liftVert T σ pl ((k.val : ℤ) - 1)) (liftVert T σ pl (k.val : ℤ))
          (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by
      rw [hxk1, hsegX_rb]; exact hs_rb.2 (hR1.2 m (by omega) (by omega) hsm)
    obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
      (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
        2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2))
      (q₁ := liftVert T σ pl ((k.val : ℤ) - 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
      hy_drop hy_rb.le le_rfl (Or.inl ⟨hrbr.le, by rw [segXAt_right (by linarith)]; exact hrar.le⟩)
    exact ⟨z, hz2, mem_segment_trans (left_mem_segment _ _ _) hsub_ra hz1⟩

/-- **Lemma 1 (Universal Separated Bound)**: for every separated placement `pl = .dist g₁ g₂ hne`,
`(validSlots T σ pl).card ≤ 2`. -/
theorem separated_valid_le_two {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) :
    (validSlots T σ (.dist g₁ g₂ hne)).card ≤ 2 := by
  classical
  set pl := Placement.dist g₁ g₂ hne
  have hm := T.hm
  let L : Finset (Fin (m + 2)) := (validSlots T σ pl).filter fun k => IsSepLeft T σ pl k
  let R : Finset (Fin (m + 2)) := (validSlots T σ pl).filter fun k => IsSepRight T σ pl k
  have hsub : validSlots T σ pl ⊆ L ∪ R := by
    intro k hk
    rcases sep_valid_left_or_right T σ g₁ g₂ hne k hk with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hr⟩)
  -- Helper: if two distinct slots `k₁ ≠ k₂` are both in `L` (or both in `R`), then one is a drop
  -- start `k` and the other is `k + 1 mod (m + 2)`, hence `validSlots ⊆ {k, k + 1}`.
  have hpair : ∀ (side : Bool) (k₁ k₂ : Fin (m + 2)), k₁ ≠ k₂ →
      (if side then IsSepLeft T σ pl k₁ ∧ IsSepLeft T σ pl k₂
       else IsSepRight T σ pl k₁ ∧ IsSepRight T σ pl k₂) →
      (validSlots T σ pl).card ≤ 2 := by
    intro side k₁ k₂ hne12 hboth
    let r₁₂ : ℕ := (m + 2 + k₂.val - k₁.val) % (m + 2)
    let r₂₁ : ℕ := (m + 2 + k₁.val - k₂.val) % (m + 2)
    have hr12_pos : 1 ≤ r₁₂ := by
      have := k₁.isLt; have := k₂.isLt
      by_contra h0
      have hz : r₁₂ = 0 := by omega
      have : k₁.val = k₂.val := by
        by_cases hle : k₁.val ≤ k₂.val
        · have h1 : m + 2 + k₂.val - k₁.val = (m + 2) + (k₂.val - k₁.val) := by omega
          dsimp only [r₁₂, r₂₁] at hz; rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt
            (by omega)] at hz; omega
        · dsimp only [r₁₂, r₂₁] at hz; rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hne12 (Fin.ext this)
    have hr12_le : r₁₂ ≤ m + 1 := by
      have := Nat.mod_lt (m + 2 + k₂.val - k₁.val) (by omega : 0 < m + 2); omega
    have hr21_pos : 1 ≤ r₂₁ := by
      have := k₁.isLt; have := k₂.isLt
      by_contra h0
      have hz : r₂₁ = 0 := by omega
      have : k₂.val = k₁.val := by
        by_cases hle : k₂.val ≤ k₁.val
        · have h1 : m + 2 + k₁.val - k₂.val = (m + 2) + (k₁.val - k₂.val) := by omega
          dsimp only [r₁₂, r₂₁] at hz; rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt
            (by omega)] at hz; omega
        · dsimp only [r₁₂, r₂₁] at hz; rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hne12 (Fin.ext this.symm)
    have hr21_le : r₂₁ ≤ m + 1 := by
      have := Nat.mod_lt (m + 2 + k₁.val - k₂.val) (by omega : 0 < m + 2); omega
    have hx_eq1 : (liftVert T σ pl ((k₁.val : ℤ) + r₁₂)).1 = (liftVert T σ pl (k₂.val : ℤ)).1 := by
      have hk1 := k₁.isLt; have hk2 := k₂.isLt
      by_cases hle : k₁.val ≤ k₂.val
      · have hr : r₁₂ = k₂.val - k₁.val := by
          have h1 : m + 2 + k₂.val - k₁.val = (m + 2) + (k₂.val - k₁.val) := by omega
          dsimp only [r₁₂]; rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hr, show (k₁.val : ℤ) + ((k₂.val - k₁.val : ℕ) : ℤ) = (k₂.val : ℤ) by omega]
      · have hr : r₁₂ = m + 2 + k₂.val - k₁.val := Nat.mod_eq_of_lt (by omega)
        rw [hr, show (k₁.val : ℤ) + ((m + 2 + k₂.val - k₁.val : ℕ) : ℤ) =
          (k₂.val : ℤ) + ((m + 2 : ℕ) : ℤ) by omega, liftVert_add_period]; simp
    have hx_eq2 : (liftVert T σ pl ((k₂.val : ℤ) + r₂₁)).1 = (liftVert T σ pl (k₁.val : ℤ)).1 := by
      have hk1 := k₁.isLt; have hk2 := k₂.isLt
      by_cases hle : k₂.val ≤ k₁.val
      · have hr : r₂₁ = k₁.val - k₂.val := by
          have h1 : m + 2 + k₁.val - k₂.val = (m + 2) + (k₁.val - k₂.val) := by omega
          dsimp only [r₂₁]; rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hr, show (k₂.val : ℤ) + ((k₁.val - k₂.val : ℕ) : ℤ) = (k₁.val : ℤ) by omega]
      · have hr : r₂₁ = m + 2 + k₁.val - k₂.val := Nat.mod_eq_of_lt (by omega)
        rw [hr, show (k₂.val : ℤ) + ((m + 2 + k₁.val - k₂.val : ℕ) : ℤ) =
          (k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ) by omega, liftVert_add_period]; simp
    have hnot_both_slab : ¬ (inSlab T σ pl k₁ r₁₂ ∧ inSlab T σ pl k₂ r₂₁) := by
      rintro ⟨hs1, hs2⟩
      cases side
      · have h1 := hboth.1.2 r₁₂ hr12_pos hr12_le hs1
        have h2 := hboth.2.2 r₂₁ hr21_pos hr21_le hs2
        rw [hx_eq1] at h1; rw [hx_eq2] at h2; linarith
      · have h1 := hboth.1.2 r₁₂ hr12_pos hr12_le hs1
        have h2 := hboth.2.2 r₂₁ hr21_pos hr21_le hs2
        rw [hx_eq1] at h1; rw [hx_eq2] at h2; linarith
    -- Helper: if `¬ inSlab k r`, then either `k, k+1` are a drop pair (killing all other slots)
    -- or `k, k+3` is Case 1b (contradicted by `sep_not_both_step3`).
    have hkill : ∀ (a b : Fin (m + 2)),
        (if side then IsSepLeft T σ pl a ∧ IsSepLeft T σ pl b
         else IsSepRight T σ pl a ∧ IsSepRight T σ pl b) →
        let r := (m + 2 + b.val - a.val) % (m + 2)
        1 ≤ r → r ≤ m + 1 → ¬ inSlab T σ pl a r → (validSlots T σ pl).card ≤ 2 := by
      intro a b hab r hr1 hr2 hns
      have hmod_b : modFin m ((a.val : ℤ) + r) = b := by
        apply Fin.ext
        change (((a.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = b.val
        have ha := a.isLt; have hb := b.isLt
        have hnat : ((a.val : ℤ) + (r : ℤ)) = ((a.val + r : ℕ) : ℤ) := by push_cast; rfl
        rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
        have h1 : (a.val + r) % (m + 2) = (a.val + (m + 2 + b.val - a.val)) % (m + 2) := by
          dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show a.val + (m + 2 + b.val - a.val) = (m + 2) + b.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hb]
      by_cases hbot : (liftVert T σ pl ((a.val : ℤ) + r)).2 < (liftVert T σ pl (a.val : ℤ)).2
      · -- Either `r = 1 ∧ isDrop a`, or `r = 3 ∧ isDrop a ∧ isDrop (a + 2)`
        by_cases h1 : r = 1 ∧ isDrop σ pl (a.val : ℤ)
        · have hb_eq : b = modFin m ((a.val : ℤ) + 1) := by rw [← hmod_b, h1.1]; simp
          have hcross : ∃ z, z ∈ segment ℝ (liftVert T σ pl ((a.val : ℤ) - 1))
            (liftVert T σ pl (a.val : ℤ)) ∧
              z ∈ segment ℝ (liftVert T σ pl ((a.val : ℤ) + 1)) (liftVert T σ pl ((a.val : ℤ) +
                2)) := by
            apply sep_flank_cross_of_both_drop_endpoints T σ g₁ g₂ hne a h1.2
            cases side
            · right; exact ⟨hab.1, hb_eq ▸ hab.2⟩
            · left; exact ⟨hab.1, hb_eq ▸ hab.2⟩
          have hsub2 : validSlots T σ pl ⊆ {a, modFin m ((a.val : ℤ) + 1)} := fun k' hk' => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact sep_valid_subset_of_flank_cross T σ g₁ g₂ hne a hcross k' hk'
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        · by_cases h3 : r = 3 ∧ isDrop σ pl (a.val : ℤ) ∧ isDrop σ pl ((a.val : ℤ) + 2)
          · have hb_eq : b = modFin m ((a.val : ℤ) + 3) := by rw [← hmod_b, h3.1]; simp
            have hdip : (liftVert T σ pl ((a.val : ℤ) + 3)).2 <
              (liftVert T σ pl (a.val : ℤ)).2 := by simpa [h3.1] using hbot
            have hno3 := sep_not_both_step3 T σ g₁ g₂ hne a h3.2.1 h3.2.2 hdip
            cases side
            · exact absurd ⟨hab.1, hb_eq ▸ hab.2⟩ hno3.2
            · exact absurd ⟨hab.1, hb_eq ▸ hab.2⟩ hno3.1
          · have := sep_y_gt_bottom T σ g₁ g₂ hne (a.val : ℤ) hr1 hr2 h1 h3
            linarith
      · -- Otherwise `y > yTop`: either `r = m + 1` or `r = m - 1`.
        -- or `r = m - 1 ∧ isDrop (a - 1) ∧ isDrop (a - 3)`.
        have htop : (liftVert T σ pl ((a.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
          (liftVert T σ pl ((a.val : ℤ) + r)).2 := by
          by_contra hle; exact hns ⟨not_lt.mp hbot, not_lt.mp hle⟩
        by_cases h1 : r = m + 1 ∧ isDrop σ pl ((a.val : ℤ) - 1)
        · -- `b` is the drop start (`b = a - 1 mod (m + 2)`) and `a = b + 1 mod (m + 2)`!
          have hmod_ba : modFin m (b.val : ℤ) = modFin m ((a.val : ℤ) - 1) := by
            rw [modFin_val_self, ← hmod_b, h1.1]
            apply Fin.ext
            change (((a.val : ℤ) + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
              (((a.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ)).toNat
            rw [show (a.val : ℤ) + ((m + 1 : ℕ) : ℤ) = ((a.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) by
              push_cast; ring, Int.add_emod_right]
          have hd_b : isDrop σ pl (b.val : ℤ) := by
            unfold isDrop; rw [resIdx_congr_modFin σ pl hmod_ba]; exact h1.2
          have ha_eq : a = modFin m ((b.val : ℤ) + 1) := by
            apply Fin.ext
            change a.val = (((b.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat
            have ha := a.isLt
            have h1' : b.val = (a.val + (m + 1)) % (m + 2) := by
              have hval : b.val = (((a.val : ℤ) + ((m + 1 : ℕ) : ℤ)) % ((m +
                2 : ℕ) : ℤ)).toNat := by
                have hv := congrArg Fin.val hmod_b.symm; rw [h1.1] at hv; exact hv
              have hnat : ((a.val : ℤ) + ((m + 1 : ℕ) : ℤ)) = ((a.val + (m + 1) : ℕ) : ℤ) := by
                push_cast; rfl
              rw [hnat, ← Int.natCast_emod, Int.toNat_natCast] at hval; exact hval
            have hnat : ((b.val : ℤ) + 1) = ((b.val + 1 : ℕ) : ℤ) := by push_cast; rfl
            rw [hnat, ← Int.natCast_emod, Int.toNat_natCast, h1']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show a.val + (m + 1) + 1 = a.val + (m + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt ha]
          have hcross : ∃ z, z ∈ segment ℝ (liftVert T σ pl ((b.val : ℤ) - 1))
            (liftVert T σ pl (b.val : ℤ)) ∧
              z ∈ segment ℝ (liftVert T σ pl ((b.val : ℤ) + 1)) (liftVert T σ pl ((b.val : ℤ) +
                2)) := by
            apply sep_flank_cross_of_both_drop_endpoints T σ g₁ g₂ hne b hd_b
            cases side
            · right; exact ⟨hab.2, ha_eq ▸ hab.1⟩
            · left; exact ⟨hab.2, ha_eq ▸ hab.1⟩
          have hsub2 : validSlots T σ pl ⊆ {b, modFin m ((b.val : ℤ) + 1)} := fun k' hk' => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact sep_valid_subset_of_flank_cross T σ g₁ g₂ hne b hcross k' hk'
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        · by_cases h3 : r = m - 1 ∧ isDrop σ pl ((a.val : ℤ) - 1) ∧ isDrop σ pl ((a.val : ℤ) - 3)
          · -- `b = a - 3 mod (m + 2)`, so `a = b + 3 mod (m + 2)` and `V(b + 3).2 < V(b).2`!
            have hbm : (b.val : ℤ) % ((m + 2 : ℕ) : ℤ) = ((a.val : ℤ) - 3) % ((m + 2 : ℕ) : ℤ) := by
              have hbval : b.val = (((a.val : ℤ) + ((m - 1 : ℕ) : ℤ)) % ((m +
                2 : ℕ) : ℤ)).toNat := by
                have hv := congrArg Fin.val hmod_b.symm; rw [h3.1] at hv; exact hv
              have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
              have hnn := Int.emod_nonneg ((a.val : ℤ) + ((m - 1 : ℕ) : ℤ)) hpos.ne'
              have hlt := Int.emod_lt_of_pos ((a.val : ℤ) + ((m - 1 : ℕ) : ℤ)) hpos
              rw [hbval, Int.toNat_of_nonneg hnn, Int.emod_eq_of_lt hnn hlt]
              have : (a.val : ℤ) + ((m - 1 : ℕ) : ℤ) = ((a.val : ℤ) - 3) + ((m + 2 : ℕ) : ℤ) := by
                omega
              rw [this, Int.add_emod_right]
            have hdb0 : isDrop σ pl (b.val : ℤ) := by
              have hm0 : modFin m (b.val : ℤ) = modFin m ((a.val : ℤ) - 3) := by
                apply Fin.ext; change ((b.val : ℤ) % ((m + 2 : ℕ) : ℤ)).toNat =
                  (((a.val : ℤ) - 3) % ((m + 2 : ℕ) : ℤ)).toNat; rw [hbm]
              unfold isDrop; rw [resIdx_congr_modFin σ pl hm0]; exact h3.2.2
            have hdb2 : isDrop σ pl ((b.val : ℤ) + 2) := by
              have hbm2 : ((b.val : ℤ) + 2) % ((m + 2 : ℕ) : ℤ) =
                  ((a.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ) := by
                rw [Int.add_emod, hbm, ← Int.add_emod]; congr 1; ring
              have hm2 : modFin m ((b.val : ℤ) + 2) = modFin m ((a.val : ℤ) - 1) := by
                apply Fin.ext; change (((b.val : ℤ) + 2) % ((m + 2 : ℕ) : ℤ)).toNat =
                  (((a.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ)).toNat; rw [hbm2]
              unfold isDrop; rw [resIdx_congr_modFin σ pl hm2]; exact h3.2.1
            have ha_eq : a = modFin m ((b.val : ℤ) + 3) := by
              apply Fin.ext
              change a.val = (((b.val : ℤ) + 3) % ((m + 2 : ℕ) : ℤ)).toNat
              have ha := a.isLt
              have hbm3 : ((b.val : ℤ) + 3) % ((m + 2 : ℕ) : ℤ) =
                  (a.val : ℤ) % ((m + 2 : ℕ) : ℤ) := by
                rw [Int.add_emod, hbm, ← Int.add_emod]; congr 1; ring
              rw [hbm3, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
            have hdip_b : (liftVert T σ pl ((b.val : ℤ) + 3)).2 <
              (liftVert T σ pl (b.val : ℤ)).2 := by
              have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (((a.val : ℤ) + ((m - 1 : ℕ) : ℤ)) -
                (b.val : ℤ)) := by
                have hmod_ab : ((a.val : ℤ) + ((m - 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ) =
                    (b.val : ℤ) % ((m + 2 : ℕ) : ℤ) := by
                  rw [hbm]
                  have : (a.val : ℤ) + ((m - 1 : ℕ) : ℤ) = ((a.val : ℤ) - 3) + ((m +
                    2 : ℕ) : ℤ) := by
                    omega
                  rw [this, Int.add_emod_right]
                exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_ab, sub_self,
                  Int.zero_emod])
              rcases hdiv with ⟨q, hq⟩
              have hshift_b : ∀ d : ℤ, liftVert T σ pl ((a.val : ℤ) + ((m - 1 : ℕ) : ℤ) + d) =
                  liftVert T σ pl ((b.val : ℤ) + d) + (0, (q : ℝ) * T.H) := by
                intro d
                have heq : (a.val : ℤ) + ((m - 1 : ℕ) : ℤ) + d =
                    ((b.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ) * q := by linarith
                rw [heq]; exact liftVert_add_mul_period T σ pl _ q
              have h0 := congrArg Prod.snd (hshift_b 0)
              have h3' := congrArg Prod.snd (hshift_b 3)
              rw [add_zero, add_zero] at h0
              rw [show (a.val : ℤ) + ((m - 1 : ℕ) : ℤ) + 3 =
                (a.val : ℤ) + ((m + 2 : ℕ) : ℤ) by omega] at h3'
              simp only [Prod.snd_add] at h0 h3'
              rw [h3.1] at htop; linarith
            have hno3 := sep_not_both_step3 T σ g₁ g₂ hne b hdb0 hdb2 hdip_b
            cases side
            · exact absurd ⟨hab.2, ha_eq ▸ hab.1⟩ hno3.2
            · exact absurd ⟨hab.2, ha_eq ▸ hab.1⟩ hno3.1
          · have := sep_y_lt_top T σ g₁ g₂ hne (a.val : ℤ) hr1 hr2 h1 h3
            linarith
    by_cases hs1 : inSlab T σ pl k₁ r₁₂
    · have hns2 : ¬ inSlab T σ pl k₂ r₂₁ := fun hs2 => hnot_both_slab ⟨hs1, hs2⟩
      exact hkill k₂ k₁ (by cases side <;> exact ⟨hboth.2, hboth.1⟩) hr21_pos hr21_le hns2
    · exact hkill k₁ k₂ hboth hr12_pos hr12_le hs1
  by_cases hL : 2 ≤ L.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    exact hpair true k₁ k₂ hne12 ⟨(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
  · by_cases hR : 2 ≤ R.card
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      exact hpair false k₁ k₂ hne12 ⟨(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
    · calc (validSlots T σ pl).card ≤ (L ∪ R).card := Finset.card_le_card hsub
        _ ≤ L.card + R.card := Finset.card_union_le L R
        _ ≤ 2 := by omega

/-! ### Section 4: Crossing Criterion, Double-Crossing Zero & Same-Sign Deficits -/

/-- **Crossing Criterion (Direction 1)**: if a drop `t_q` at position `k` in a separated placement
is flanked by rises `R_a` (`k - 1`) and `R_b` (`k + 1`) with `slope R_a < slope t_q < slope R_b`,
then `R_a ∩ R_b ≠ ∅`, so `validSlots ⊆ {k, k + 1 mod (m + 2)}` and neither endpoint is `IsSepLeft`.
-/
lemma sep_cross_of_slope_lt_lt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (h1 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))))
    (h2 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1)))) :
    (∀ k' ∈ validSlots T σ (.dist g₁ g₂ hne), k' = k ∨ k' = modFin m ((k.val : ℤ) + 1)) ∧
    ¬ IsSepLeft T σ (.dist g₁ g₂ hne) k ∧
    ¬ IsSepLeft T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1)) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₁ : Fin (m + 2) := modFin m ((k.val : ℤ) + 1)
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_a : isRise σ pl ((k.val : ℤ) - 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨h, by rwa [sub_add_cancel]⟩
  have hr_b : isRise σ pl ((k.val : ℤ) + 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨hd, h⟩
  set Ra := resStep T σ pl (modFin m ((k.val : ℤ) - 1))
  set tq := resStep T σ pl (modFin m (k.val : ℤ))
  set Rb := resStep T σ pl (modFin m ((k.val : ℤ) + 1))
  have hRa_y : max T.δ₁ T.δ₂ < Ra.2 := resStep_y_of_isRise T σ pl _ hr_a
  have hRb_y : max T.δ₁ T.δ₂ < Rb.2 := resStep_y_of_isRise T σ pl _ hr_b
  have htq_y : tq.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ hd
  have hRa_pos : 0 < Ra.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRa_y
  have hRb_pos : 0 < Rb.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRb_y
  have hδ_lt_a : -tq.2 < Ra.2 := by
    rcases resStep_y_of_isDrop T σ pl (k.val : ℤ) hd with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hδ_lt_b : -tq.2 < Rb.2 := by
    rcases resStep_y_of_isDrop T σ pl (k.val : ℤ) hd with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hVk_sub : liftVert T σ pl (k.val : ℤ) = liftVert T σ pl ((k.val : ℤ) - 1) + Ra := by
    have := liftVert_succ T σ pl ((k.val : ℤ) - 1); rwa [sub_add_cancel] at this
  have hVk1 : liftVert T σ pl ((k.val : ℤ) + 1) = liftVert T σ pl (k.val : ℤ) + tq :=
    liftVert_succ T σ pl (k.val : ℤ)
  have hVk2 : liftVert T σ pl ((k.val : ℤ) + 2) = liftVert T σ pl ((k.val : ℤ) + 1) + Rb := by
    have := liftVert_succ T σ pl ((k.val : ℤ) + 1); rwa [add_assoc] at this
  -- Compute `segXAt Rb` at `y = V(k).2` and `segXAt Ra` at `y = V(k+1).2`:
  have hRb_at_k : segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
    2)) (liftVert T σ pl (k.val : ℤ)).2 =
      (liftVert T σ pl (k.val : ℤ)).1 + (-tq.2) * (slope Rb - slope tq) := by
    unfold segXAt slope
    rw [hVk2, hVk1]; simp only [Prod.fst_add, Prod.snd_add]
    have h1 : Rb.2 ≠ 0 := hRb_pos.ne'
    have h2 : tq.2 ≠ 0 := htq_y.ne
    field_simp [h1, h2]; ring
  have hRa_at_k1 : segXAt (liftVert T σ pl ((k.val : ℤ) - 1))
    (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
      (liftVert T σ pl ((k.val : ℤ) + 1)).1 + (-tq.2) * (slope tq - slope Ra) := by
    unfold segXAt slope
    rw [hVk1, hVk_sub]; simp only [Prod.fst_add, Prod.snd_add]
    have h1 : Ra.2 ≠ 0 := hRa_pos.ne'
    have h2 : tq.2 ≠ 0 := htq_y.ne
    field_simp [h1, h2]; ring
  have hRb_gt : (liftVert T σ pl (k.val : ℤ)).1 <
      segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) + 2))
        (liftVert T σ pl (k.val : ℤ)).2 := by
    rw [hRb_at_k]; nlinarith
  have hRa_gt : (liftVert T σ pl ((k.val : ℤ) + 1)).1 <
      segXAt (liftVert T σ pl ((k.val : ℤ) - 1)) (liftVert T σ pl (k.val : ℤ))
        (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by
    rw [hRa_at_k1]; nlinarith
  have hy_drop : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl (k.val : ℤ)).2 := by
    rw [hVk1]; simp only [Prod.snd_add]; linarith
  have hy_ra : (liftVert T σ pl ((k.val : ℤ) - 1)).2 < (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by
    rw [hVk1, hVk_sub]; simp only [Prod.snd_add]; linarith
  have hy_rb : (liftVert T σ pl (k.val : ℤ)).2 < (liftVert T σ pl ((k.val : ℤ) + 2)).2 := by
    rw [hVk2, hVk1]; simp only [Prod.snd_add]; linarith
  have hcross : ∃ z, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) - 1))
    (liftVert T σ pl (k.val : ℤ)) ∧
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) + 2)) := by
    have hsub_rb : (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
      2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2) ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1))
          (liftVert T σ pl ((k.val : ℤ) + 2)) :=
      segXAt_mem_segment hy_drop.le hy_rb.le (by linarith)
    obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
      (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
        2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2))
      (q₁ := liftVert T σ pl ((k.val : ℤ) - 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
      hy_drop hy_ra.le le_rfl (Or.inl ⟨hRa_gt.le, by
        rw [segXAt_right (by linarith)]; exact hRb_gt.le⟩)
    exact ⟨z, hz2, mem_segment_trans (left_mem_segment _ _ _) hsub_rb hz1⟩
  refine ⟨sep_valid_subset_of_flank_cross T σ g₁ g₂ hne k hcross, ?_, ?_⟩
  · intro hL0
    have hs2 : inSlab T σ pl k 2 :=
      ⟨hy_rb.le, (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have htop1 : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k.val : ℤ)).1, (liftVert T σ pl ((k.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have hs_rb := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := (liftVert T σ pl (k.val : ℤ)).1) (yLo :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) (y₀ :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith) ⟨hy_drop.le, hy_rb.le⟩ ⟨le_rfl, by linarith [hs2.1, hs2.2]⟩ hs2
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL0.1 (r := 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + 1 + 1 = (k.val : ℤ) + 2 := by ring
          simpa only [Nat.cast_ofNat, Nat.cast_one, hc] using hz1,
          by rwa [htop1]⟩)
    linarith [hs_rb.1 (hL0.2 2 (by omega) (by omega) hs2)]
  · intro hL1
    have hsm : inSlab T σ pl k₁ m :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    set q : ℤ := ((k.val : ℤ) + 1) / ((m + 2 : ℕ) : ℤ)
    have hk1_eq : (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (k₁.val : ℤ) := by
      have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
      have hnn := Int.emod_nonneg ((k.val : ℤ) + 1) hpos.ne'
      have hdiv := Int.mul_ediv_add_emod ((k.val : ℤ) + 1) ((m + 2 : ℕ) : ℤ)
      have hto : (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      change (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat
      dsimp only [q]; linarith [hdiv, hto]
    have hshift : ∀ d : ℤ, liftVert T σ pl ((k.val : ℤ) + 1 + d) =
        liftVert T σ pl ((k₁.val : ℤ) + d) + (0, (q : ℝ) * T.H) := by
      intro d
      have hq01 : q = 0 ∨ q = 1 := by
        have hklt := k.isLt; have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
        have h0 : 0 ≤ q := Int.ediv_nonneg (by omega) hpos.le
        have h1 : q < 2 := Int.ediv_lt_of_lt_mul hpos (by omega)
        omega
      rcases hq01 with hq0 | hq1
      · have heq : (k.val : ℤ) + 1 + d = (k₁.val : ℤ) + d := by
          rw [hq0, mul_zero, zero_add] at hk1_eq; omega
        rw [heq, hq0]; simp
      · have heq : (k.val : ℤ) + 1 + d = ((k₁.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ) := by
          rw [hq1, mul_one] at hk1_eq; omega
        rw [heq, liftVert_add_period, hq1]; simp
    have hshift_m : liftVert T σ pl ((k.val : ℤ) - 1) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + m) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-2)
      have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 2)
      rw [show (k.val : ℤ) + 1 + -2 = (k.val : ℤ) - 1 by ring] at h1
      rw [show (k₁.val : ℤ) - 2 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + m by omega] at h2
      have h2' : liftVert T σ pl ((k₁.val : ℤ) + -2) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
        m) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_m1 : liftVert T σ pl (k.val : ℤ) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-1)
      have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 1)
      rw [show (k.val : ℤ) + 1 + -1 = (k.val : ℤ) by ring] at h1
      rw [show (k₁.val : ℤ) - 1 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + (m + 1 : ℕ) by omega] at h2
      have h2' : liftVert T σ pl ((k₁.val : ℤ) + -1) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
        (m + 1 : ℕ)) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_0 : liftVert T σ pl ((k.val : ℤ) + 1) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift 0; rw [add_zero, add_zero] at h1
      rw [h1, liftVert_add_period]; ext
      · simp
      · simp; ring
    have hsegX_ra : segXAt (liftVert T σ pl ((k.val : ℤ) - 1))
      (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
        segXAt (liftVert T σ pl ((k₁.val : ℤ) + m)) (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)))
          (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      unfold segXAt
      have hx1 := congrArg Prod.fst hshift_m; simp only [Prod.fst_add] at hx1
      have hx2 := congrArg Prod.fst hshift_m1; simp only [Prod.fst_add] at hx2
      have hy1 := congrArg Prod.snd hshift_m; simp only [Prod.snd_add] at hy1
      have hy2 := congrArg Prod.snd hshift_m1; simp only [Prod.snd_add] at hy2
      have hy0 := congrArg Prod.snd hshift_0; simp only [Prod.snd_add] at hy0
      rw [show (liftVert T σ pl ((k.val : ℤ) - 1)).1 = (liftVert T σ pl ((k₁.val : ℤ) +
        m)).1 by linarith,
          show (liftVert T σ pl (k.val : ℤ)).1 = (liftVert T σ pl ((k₁.val : ℤ) + (m +
            1 : ℕ))).1 by linarith,
          show (liftVert T σ pl ((k.val : ℤ) + 1)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
            (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 -
              (liftVert T σ pl ((k₁.val : ℤ) + m)).2 by linarith,
          show (liftVert T σ pl (k.val : ℤ)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
            (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 - (liftVert T σ pl ((k₁.val : ℤ) +
              m)).2 by linarith]
    have hxk1 : (liftVert T σ pl ((k.val : ℤ) + 1)).1 = (liftVert T σ pl (k₁.val : ℤ)).1 := by
      have := congrArg Prod.fst (hshift 0); simpa using this
    have hy_m1_gt : (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
        (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 := by
      have hy2 := congrArg Prod.snd hshift_m1; have hy0 := congrArg Prod.snd hshift_0
      simp only [Prod.snd_add] at hy2 hy0; linarith
    have htop2 : liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k₁.val : ℤ)).1, (liftVert T σ pl ((k₁.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have hs_ra := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k₁.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))) (x := (liftVert T σ pl (k₁.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k₁.val : ℤ)).2) (yHi := (liftVert T σ pl ((k₁.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith [hsm.2]) ⟨hsm.2, hy_m1_gt.le⟩ ⟨by linarith [hsm.1, hsm.2], le_rfl⟩ hsm
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k₁ hL1.1 (r := m) (by omega) (by omega)
        ⟨z, by simpa only [show (k₁.val : ℤ) + (m : ℕ) + 1 = (k₁.val : ℤ) + (m + 1 : ℕ) by omega]
          using hz1, by rwa [htop2]⟩)
    have hlt := hs_ra.1 (hL1.2 m (by omega) (by omega) hsm)
    rw [← hsegX_ra, ← hxk1] at hlt; linarith

/-- **Crossing Criterion (Direction 2)**: mirror of `sep_cross_of_slope_lt_lt` when
`slope R_b < slope t_q < slope R_a`: `validSlots ⊆ {k, k + 1 mod (m + 2)}` and neither endpoint is
`IsSepRight`. -/
lemma sep_cross_of_slope_gt_gt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (h1 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))))
    (h2 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1)))) :
    (∀ k' ∈ validSlots T σ (.dist g₁ g₂ hne), k' = k ∨ k' = modFin m ((k.val : ℤ) + 1)) ∧
    ¬ IsSepRight T σ (.dist g₁ g₂ hne) k ∧
    ¬ IsSepRight T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1)) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₁ : Fin (m + 2) := modFin m ((k.val : ℤ) + 1)
  have hm := T.hm
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_a : isRise σ pl ((k.val : ℤ) - 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨h, by rwa [sub_add_cancel]⟩
  have hr_b : isRise σ pl ((k.val : ℤ) + 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨hd, h⟩
  set Ra := resStep T σ pl (modFin m ((k.val : ℤ) - 1))
  set tq := resStep T σ pl (modFin m (k.val : ℤ))
  set Rb := resStep T σ pl (modFin m ((k.val : ℤ) + 1))
  have hRa_y : max T.δ₁ T.δ₂ < Ra.2 := resStep_y_of_isRise T σ pl _ hr_a
  have hRb_y : max T.δ₁ T.δ₂ < Rb.2 := resStep_y_of_isRise T σ pl _ hr_b
  have htq_y : tq.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ hd
  have hRa_pos : 0 < Ra.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRa_y
  have hRb_pos : 0 < Rb.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRb_y
  have hδ_lt_a : -tq.2 < Ra.2 := by
    rcases resStep_y_of_isDrop T σ pl (k.val : ℤ) hd with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hδ_lt_b : -tq.2 < Rb.2 := by
    rcases resStep_y_of_isDrop T σ pl (k.val : ℤ) hd with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hVk_sub : liftVert T σ pl (k.val : ℤ) = liftVert T σ pl ((k.val : ℤ) - 1) + Ra := by
    have := liftVert_succ T σ pl ((k.val : ℤ) - 1); rwa [sub_add_cancel] at this
  have hVk1 : liftVert T σ pl ((k.val : ℤ) + 1) = liftVert T σ pl (k.val : ℤ) + tq :=
    liftVert_succ T σ pl (k.val : ℤ)
  have hVk2 : liftVert T σ pl ((k.val : ℤ) + 2) = liftVert T σ pl ((k.val : ℤ) + 1) + Rb := by
    have := liftVert_succ T σ pl ((k.val : ℤ) + 1); rwa [add_assoc] at this
  have hRb_at_k : segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
    2)) (liftVert T σ pl (k.val : ℤ)).2 =
      (liftVert T σ pl (k.val : ℤ)).1 + (-tq.2) * (slope Rb - slope tq) := by
    unfold segXAt slope
    rw [hVk2, hVk1]; simp only [Prod.fst_add, Prod.snd_add]
    have h1 : Rb.2 ≠ 0 := hRb_pos.ne'; have h2 : tq.2 ≠ 0 := htq_y.ne
    field_simp [h1, h2]; ring
  have hRa_at_k1 : segXAt (liftVert T σ pl ((k.val : ℤ) - 1))
    (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
      (liftVert T σ pl ((k.val : ℤ) + 1)).1 + (-tq.2) * (slope tq - slope Ra) := by
    unfold segXAt slope
    rw [hVk1, hVk_sub]; simp only [Prod.fst_add, Prod.snd_add]
    have h1 : Ra.2 ≠ 0 := hRa_pos.ne'; have h2 : tq.2 ≠ 0 := htq_y.ne
    field_simp [h1, h2]; ring
  have hRb_lt : segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
    2)) (liftVert T σ pl (k.val : ℤ)).2 <
      (liftVert T σ pl (k.val : ℤ)).1 := by rw [hRb_at_k]; nlinarith
  have hRa_lt : segXAt (liftVert T σ pl ((k.val : ℤ) - 1)) (liftVert T σ pl (k.val : ℤ))
    (liftVert T σ pl ((k.val : ℤ) + 1)).2 <
      (liftVert T σ pl ((k.val : ℤ) + 1)).1 := by rw [hRa_at_k1]; nlinarith
  have hy_drop : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl (k.val : ℤ)).2 := by
    rw [hVk1]; simp only [Prod.snd_add]; linarith
  have hy_ra : (liftVert T σ pl ((k.val : ℤ) - 1)).2 < (liftVert T σ pl ((k.val : ℤ) + 1)).2 := by
    rw [hVk1, hVk_sub]; simp only [Prod.snd_add]; linarith
  have hy_rb : (liftVert T σ pl (k.val : ℤ)).2 < (liftVert T σ pl ((k.val : ℤ) + 2)).2 := by
    rw [hVk2, hVk1]; simp only [Prod.snd_add]; linarith
  have hcross : ∃ z, z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) - 1))
    (liftVert T σ pl (k.val : ℤ)) ∧
      z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) + 2)) := by
    have hsub_rb : (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
      2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2) ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + 1))
          (liftVert T σ pl ((k.val : ℤ) + 2)) :=
      segXAt_mem_segment hy_drop.le hy_rb.le (by linarith)
    obtain ⟨z, hz1, hz2⟩ := seg_cross_of_x_le_ge
      (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := (segXAt (liftVert T σ pl ((k.val : ℤ) + 1)) (liftVert T σ pl ((k.val : ℤ) +
        2)) (liftVert T σ pl (k.val : ℤ)).2,
        (liftVert T σ pl (k.val : ℤ)).2))
      (q₁ := liftVert T σ pl ((k.val : ℤ) - 1)) (q₂ := liftVert T σ pl (k.val : ℤ))
      hy_drop hy_ra.le le_rfl (Or.inr ⟨hRa_lt.le, by
        rw [segXAt_right (by linarith)]; exact hRb_lt.le⟩)
    exact ⟨z, hz2, mem_segment_trans (left_mem_segment _ _ _) hsub_rb hz1⟩
  refine ⟨sep_valid_subset_of_flank_cross T σ g₁ g₂ hne k hcross, ?_, ?_⟩
  · intro hR0
    have hs2 : inSlab T σ pl k 2 :=
      ⟨hy_rb.le, (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have htop1 : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k.val : ℤ)).1, (liftVert T σ pl ((k.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have hs_rb := segXAt_same_side_of_no_cross_u (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2)) (x := (liftVert T σ pl (k.val : ℤ)).1) (yLo :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) (y₀ :=
        (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith) ⟨hy_drop.le, hy_rb.le⟩ ⟨le_rfl, by linarith [hs2.1, hs2.2]⟩ hs2
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hR0.1 (r := 1) (by omega) (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + 1 + 1 = (k.val : ℤ) + 2 := by ring
          simpa only [Nat.cast_ofNat, Nat.cast_one, hc] using hz1,
          by rwa [htop1]⟩)
    linarith [hs_rb.2 (hR0.2 2 (by omega) (by omega) hs2)]
  · intro hR1
    have hsm : inSlab T σ pl k₁ m :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k₁.val : ℤ) (r := m) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    set q : ℤ := ((k.val : ℤ) + 1) / ((m + 2 : ℕ) : ℤ)
    have hk1_eq : (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (k₁.val : ℤ) := by
      have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
      have hnn := Int.emod_nonneg ((k.val : ℤ) + 1) hpos.ne'
      have hdiv := Int.mul_ediv_add_emod ((k.val : ℤ) + 1) ((m + 2 : ℕ) : ℤ)
      have hto : (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      change (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) * q + (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat
      dsimp only [q]; linarith [hdiv, hto]
    have hshift : ∀ d : ℤ, liftVert T σ pl ((k.val : ℤ) + 1 + d) =
        liftVert T σ pl ((k₁.val : ℤ) + d) + (0, (q : ℝ) * T.H) := by
      intro d
      have hq01 : q = 0 ∨ q = 1 := by
        have hklt := k.isLt; have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
        have h0 : 0 ≤ q := Int.ediv_nonneg (by omega) hpos.le
        have h1 : q < 2 := Int.ediv_lt_of_lt_mul hpos (by omega)
        omega
      rcases hq01 with hq0 | hq1
      · have heq : (k.val : ℤ) + 1 + d = (k₁.val : ℤ) + d := by
          rw [hq0, mul_zero, zero_add] at hk1_eq; omega
        rw [heq, hq0]; simp
      · have heq : (k.val : ℤ) + 1 + d = ((k₁.val : ℤ) + d) + ((m + 2 : ℕ) : ℤ) := by
          rw [hq1, mul_one] at hk1_eq; omega
        rw [heq, liftVert_add_period, hq1]; simp
    have hshift_m : liftVert T σ pl ((k.val : ℤ) - 1) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + m) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-2)
      have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 2)
      rw [show (k.val : ℤ) + 1 + -2 = (k.val : ℤ) - 1 by ring] at h1
      rw [show (k₁.val : ℤ) - 2 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + m by omega] at h2
      have h2' : liftVert T σ pl ((k₁.val : ℤ) + -2) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
        m) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_m1 : liftVert T σ pl (k.val : ℤ) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift (-1)
      have h2 := liftVert_add_period T σ pl ((k₁.val : ℤ) - 1)
      rw [show (k.val : ℤ) + 1 + -1 = (k.val : ℤ) by ring] at h1
      rw [show (k₁.val : ℤ) - 1 + ((m + 2 : ℕ) : ℤ) = (k₁.val : ℤ) + (m + 1 : ℕ) by omega] at h2
      have h2' : liftVert T σ pl ((k₁.val : ℤ) + -1) + (0, T.H) = liftVert T σ pl ((k₁.val : ℤ) +
        (m + 1 : ℕ)) := by
        simpa [sub_eq_add_neg] using h2.symm
      rw [h1, add_assoc, add_comm (0, (q : ℝ) * T.H) (0, T.H), ← add_assoc, h2']
    have hshift_0 : liftVert T σ pl ((k.val : ℤ) + 1) + (0, T.H) =
        liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) + (0, (q : ℝ) * T.H) := by
      have h1 := hshift 0; rw [add_zero, add_zero] at h1
      rw [h1, liftVert_add_period]; ext
      · simp
      · simp; ring
    have hsegX_ra : segXAt (liftVert T σ pl ((k.val : ℤ) - 1))
      (liftVert T σ pl (k.val : ℤ)) (liftVert T σ pl ((k.val : ℤ) + 1)).2 =
        segXAt (liftVert T σ pl ((k₁.val : ℤ) + m)) (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ)))
          (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      unfold segXAt
      have hx1 := congrArg Prod.fst hshift_m; simp only [Prod.fst_add] at hx1
      have hx2 := congrArg Prod.fst hshift_m1; simp only [Prod.fst_add] at hx2
      have hy1 := congrArg Prod.snd hshift_m; simp only [Prod.snd_add] at hy1
      have hy2 := congrArg Prod.snd hshift_m1; simp only [Prod.snd_add] at hy2
      have hy0 := congrArg Prod.snd hshift_0; simp only [Prod.snd_add] at hy0
      rw [show (liftVert T σ pl ((k.val : ℤ) - 1)).1 = (liftVert T σ pl ((k₁.val : ℤ) +
        m)).1 by linarith,
          show (liftVert T σ pl (k.val : ℤ)).1 = (liftVert T σ pl ((k₁.val : ℤ) + (m +
            1 : ℕ))).1 by linarith,
          show (liftVert T σ pl ((k.val : ℤ) + 1)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
            (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 -
              (liftVert T σ pl ((k₁.val : ℤ) + m)).2 by linarith,
          show (liftVert T σ pl (k.val : ℤ)).2 - (liftVert T σ pl ((k.val : ℤ) - 1)).2 =
            (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 - (liftVert T σ pl ((k₁.val : ℤ) +
              m)).2 by linarith]
    have hxk1 : (liftVert T σ pl ((k.val : ℤ) + 1)).1 = (liftVert T σ pl (k₁.val : ℤ)).1 := by
      have := congrArg Prod.fst (hshift 0); simpa using this
    have hy_m1_gt : (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
        (liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))).2 := by
      have hy2 := congrArg Prod.snd hshift_m1; have hy0 := congrArg Prod.snd hshift_0
      simp only [Prod.snd_add] at hy2 hy0; linarith
    have htop2 : liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        ((liftVert T σ pl (k₁.val : ℤ)).1, (liftVert T σ pl ((k₁.val : ℤ) + ((m +
          2 : ℕ) : ℤ))).2) := by
      rw [liftVert_add_period]; ext <;> simp
    have hs_ra := segXAt_same_side_of_no_cross_u_top (p₁ := liftVert T σ pl ((k₁.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k₁.val : ℤ) + (m + 1 : ℕ))) (x := (liftVert T σ pl (k₁.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k₁.val : ℤ)).2) (yHi := (liftVert T σ pl ((k₁.val : ℤ) + ((m +
        2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k₁.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith [hsm.2]) ⟨hsm.2, hy_m1_gt.le⟩ ⟨by linarith [hsm.1, hsm.2], le_rfl⟩ hsm
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k₁ hR1.1 (r := m) (by omega) (by omega)
        ⟨z, by simpa only [show (k₁.val : ℤ) + (m : ℕ) + 1 = (k₁.val : ℤ) + (m + 1 : ℕ) by omega]
          using hz1, by rwa [htop2]⟩)
    have hgt := hs_ra.2 (hR1.2 m (by omega) (by omega) hsm)
    rw [← hsegX_ra, ← hxk1] at hgt; linarith

/-- **Double-Crossing Zero**: if two distinct drops `k₁, k₂` in a separated placement both satisfy
either slope-crossing condition, then `validSlots T σ pl = ∅`. -/
lemma sep_zero_of_double_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k₁ k₂ : Fin (m + 2))
    (hd1 : isDrop σ (.dist g₁ g₂ hne) (k₁.val : ℤ))
    (hd2 : isDrop σ (.dist g₁ g₂ hne) (k₂.val : ℤ))
    (hne12 : k₁ ≠ k₂)
    (hsub1 : ∀ k' ∈ validSlots T σ (.dist g₁ g₂ hne),
      k' = k₁ ∨ k' = modFin m ((k₁.val : ℤ) + 1))
    (hsub2 : ∀ k' ∈ validSlots T σ (.dist g₁ g₂ hne),
      k' = k₂ ∨ k' = modFin m ((k₂.val : ℤ) + 1)) :
    (validSlots T σ (.dist g₁ g₂ hne)).card = 0 := by
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hdisj1 : k₂ ≠ modFin m ((k₁.val : ℤ) + 1) := by
    intro h
    have hd1' : isDrop σ (.dist g₁ g₂ hne) ((k₁.val : ℤ) + 1) := by
      unfold isDrop; rw [resIdx_congr_modFin σ (.dist g₁ g₂ hne) (h.symm.trans (modFin_val_self
        k₂).symm)]; exact hd2
    exact hnadj (k₁.val : ℤ) ⟨hd1, hd1'⟩
  have hdisj2 : k₁ ≠ modFin m ((k₂.val : ℤ) + 1) := by
    intro h
    have hd2' : isDrop σ (.dist g₁ g₂ hne) ((k₂.val : ℤ) + 1) := by
      unfold isDrop; rw [resIdx_congr_modFin σ (.dist g₁ g₂ hne) (h.symm.trans (modFin_val_self
        k₁).symm)]; exact hd1
    exact hnadj (k₂.val : ℤ) ⟨hd2, hd2'⟩
  have hdisj3 : modFin m ((k₁.val : ℤ) + 1) ≠ modFin m ((k₂.val : ℤ) + 1) := by
    intro h
    apply hne12; apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    have hv : (((k₁.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat =
        (((k₂.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val h
    have hnat1 : ((k₁.val : ℤ) + 1) = ((k₁.val + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hnat2 : ((k₂.val : ℤ) + 1) = ((k₂.val + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hnat1, hnat2, ← Int.natCast_emod, ← Int.natCast_emod, Int.toNat_natCast,
      Int.toNat_natCast] at hv
    by_cases ha : k₁.val + 1 < m + 2 <;> by_cases hb : k₂.val + 1 < m + 2
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · have : k₂.val + 1 = m + 2 := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hv; omega
    · have : k₁.val + 1 = m + 2 := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k' hk'
  rcases hsub1 k' hk' with rfl | rfl <;> rcases hsub2 _ hk' with h | h
  · exact hne12 h
  · exact hdisj2 h
  · exact hdisj1 h.symm
  · exact hdisj3 h

/-- **Same-Sign Single-Crossing Deficit (Direction 1)**: if `slope R_a < slope t_q < slope R_b` at
drop `k`, then:
- `0 < R_a.1` kills `k` (giving `S ≤ 1`);
- `R_b.1 < 0` kills `k + 1` (giving `S ≤ 1`);
- `R_b.1 < 0 ∧ t_q.1 + R_b.1 < 0` kills BOTH `k` and `k + 1` (giving `S = 0`). -/
lemma sep_deficit_of_slope_lt_lt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (h1 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))))
    (h2 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1)))) :
    let Ra := resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1))
    let tq := resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))
    let Rb := resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1))
    (0 < Ra.1 → (validSlots T σ (.dist g₁ g₂ hne)).card ≤ 1) ∧
    (Rb.1 < 0 → (validSlots T σ (.dist g₁ g₂ hne)).card ≤ 1) ∧
    (Rb.1 < 0 → tq.1 + Rb.1 < 0 → (validSlots T σ (.dist g₁ g₂ hne)).card = 0) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₁ : Fin (m + 2) := modFin m ((k.val : ℤ) + 1)
  have hm := T.hm
  obtain ⟨hsub, hnotL0, hnotL1⟩ := sep_cross_of_slope_lt_lt T σ g₁ g₂ hne k hd h1 h2
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_a : isRise σ pl ((k.val : ℤ) - 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨h, by rwa [sub_add_cancel]⟩
  have hkill_k_of_Ra : 0 < (resStep T σ pl (modFin m ((k.val : ℤ) - 1))).1 →
      k ∉ validSlots T σ pl := by
    intro hpos hk
    have hR : IsSepRight T σ pl k :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k hk).resolve_left hnotL0
    have hsm1 : inSlab T σ pl k (m + 1) :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m + 1) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m + 1) (by omega) (by omega)
        (fun ⟨_, hd'⟩ => not_isDrop_and_isRise σ pl _ ⟨hd', hr_a⟩) (by omega)).le⟩
    have hgt := hR.2 (m + 1) (by omega) (by omega) hsm1
    have hstep : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)) + resStep T σ pl (modFin m ((k.val : ℤ) -
          1)) := by
      have hper : modFin m ((k.val : ℤ) + (m + 1 : ℕ)) = modFin m ((k.val : ℤ) - 1) := by
        apply Fin.ext
        change (((k.val : ℤ) + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          (((k.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ)).toNat
        rw [show (k.val : ℤ) + ((m + 1 : ℕ) : ℤ) = ((k.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) by
          push_cast; ring, Int.add_emod_right]
      rw [← hper, show (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) = ((k.val : ℤ) + (m + 1 : ℕ)) + 1 by
        push_cast; ring, liftVert_succ]
    have hxtop : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).1 =
      (liftVert T σ pl (k.val : ℤ)).1 := by
      rw [liftVert_add_period]; simp
    have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
    linarith
  have hkill_k1_of_Rb : (resStep T σ pl (modFin m ((k.val : ℤ) + 1))).1 < 0 →
      k₁ ∉ validSlots T σ pl := by
    intro hneg hk1
    have hR : IsSepRight T σ pl k₁ :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k₁ hk1).resolve_left hnotL1
    have hr_b : isRise σ pl (k₁.val : ℤ) := by
      have h1' : isRise σ pl ((k.val : ℤ) + 1) :=
        (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨hd, h⟩
      have hm1 : modFin m (k₁.val : ℤ) = modFin m ((k.val : ℤ) + 1) := modFin_val_self k₁
      unfold isRise; rwa [resIdx_congr_modFin σ pl hm1]
    have hs1 : inSlab T σ pl k₁ 1 :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₁.val : ℤ) (r := 1) (by omega) (by omega)
        (fun ⟨_, hd'⟩ => not_isDrop_and_isRise σ pl _ ⟨hd', hr_b⟩) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k₁.val : ℤ) (r := 1) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have hgt := hR.2 1 (by omega) (by omega) hs1
    have hstep : liftVert T σ pl ((k₁.val : ℤ) + 1) =
        liftVert T σ pl (k₁.val : ℤ) + resStep T σ pl (modFin m ((k.val : ℤ) + 1)) := by
      have hm1 : modFin m (k₁.val : ℤ) = modFin m ((k.val : ℤ) + 1) := by
        apply Fin.ext; unfold modFin; dsimp
        rw [Int.emod_eq_of_lt (by omega) (by have := k₁.isLt; omega), Int.toNat_natCast]; rfl
      rw [← hm1, liftVert_succ]
    have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
    rw [show (k₁.val : ℤ) + (1 : ℕ) = (k₁.val : ℤ) + 1 by simp] at hgt
    linarith
  have hkill_k_of_sum : (resStep T σ pl (modFin m (k.val : ℤ))).1 +
      (resStep T σ pl (modFin m ((k.val : ℤ) + 1))).1 < 0 → k ∉ validSlots T σ pl := by
    intro hneg hk
    have hR : IsSepRight T σ pl k :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k hk).resolve_left hnotL0
    have hs2 : inSlab T σ pl k 2 :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have hgt := hR.2 2 (by omega) (by omega) hs2
    have h2' := liftVert_add_nat T σ pl (k.val : ℤ) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2'
    have hx := congrArg Prod.fst h2'
    simp only [Prod.fst_sub, Prod.fst_add, Nat.cast_zero, add_zero, Nat.cast_one] at hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hpos
    have hsub1 : validSlots T σ pl ⊆ {k₁} := fun k' hk' => by
      simp only [Finset.mem_singleton]
      exact (hsub k' hk').resolve_left fun h => hkill_k_of_Ra hpos (by rwa [h] at hk')
    exact (Finset.card_le_card hsub1).trans (by simp)
  · intro hneg
    have hsub1 : validSlots T σ pl ⊆ {k} := fun k' hk' => by
      simp only [Finset.mem_singleton]
      exact (hsub k' hk').resolve_right fun h => hkill_k1_of_Rb hneg (by rwa [h] at hk')
    exact (Finset.card_le_card hsub1).trans (by simp)
  · intro hneg hsum
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k' hk'
    rcases hsub k' hk' with rfl | rfl
    · exact hkill_k_of_sum hsum hk'
    · exact hkill_k1_of_Rb hneg hk'

/-- **Same-Sign Single-Crossing Deficit (Direction 2)**: mirror of `sep_deficit_of_slope_lt_lt`
when `slope R_b < slope t_q < slope R_a`. -/
lemma sep_deficit_of_slope_gt_gt {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k : Fin (m + 2))
    (hd : isDrop σ (.dist g₁ g₂ hne) (k.val : ℤ))
    (h1 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))))
    (h2 : slope (resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))) <
          slope (resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1)))) :
    let Ra := resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) - 1))
    let tq := resStep T σ (.dist g₁ g₂ hne) (modFin m (k.val : ℤ))
    let Rb := resStep T σ (.dist g₁ g₂ hne) (modFin m ((k.val : ℤ) + 1))
    (Ra.1 < 0 → (validSlots T σ (.dist g₁ g₂ hne)).card ≤ 1) ∧
    (0 < Rb.1 → (validSlots T σ (.dist g₁ g₂ hne)).card ≤ 1) ∧
    (0 < Rb.1 → 0 < tq.1 + Rb.1 → (validSlots T σ (.dist g₁ g₂ hne)).card = 0) := by
  set pl := Placement.dist g₁ g₂ hne
  set k₁ : Fin (m + 2) := modFin m ((k.val : ℤ) + 1)
  have hm := T.hm
  obtain ⟨hsub, hnotR0, hnotR1⟩ := sep_cross_of_slope_gt_gt T σ g₁ g₂ hne k hd h1 h2
  have hnadj := sep_no_adj_drops σ g₁ g₂ hne
  have hr_a : isRise σ pl ((k.val : ℤ) - 1) :=
    (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨h, by rwa [sub_add_cancel]⟩
  have hkill_k_of_Ra : (resStep T σ pl (modFin m ((k.val : ℤ) - 1))).1 < 0 →
      k ∉ validSlots T σ pl := by
    intro hneg hk
    have hL : IsSepLeft T σ pl k :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k hk).resolve_right hnotR0
    have hsm1 : inSlab T σ pl k (m + 1) :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := m + 1) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := m + 1) (by omega) (by omega)
        (fun ⟨_, hd'⟩ => not_isDrop_and_isRise σ pl _ ⟨hd', hr_a⟩) (by omega)).le⟩
    have hlt := hL.2 (m + 1) (by omega) (by omega) hsm1
    have hstep : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)) + resStep T σ pl (modFin m ((k.val : ℤ) -
          1)) := by
      have hper : modFin m ((k.val : ℤ) + (m + 1 : ℕ)) = modFin m ((k.val : ℤ) - 1) := by
        apply Fin.ext
        change (((k.val : ℤ) + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          (((k.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ)).toNat
        rw [show (k.val : ℤ) + ((m + 1 : ℕ) : ℤ) = ((k.val : ℤ) - 1) + ((m + 2 : ℕ) : ℤ) by
          push_cast; ring, Int.add_emod_right]
      rw [← hper, show (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) = ((k.val : ℤ) + (m + 1 : ℕ)) + 1 by
        push_cast; ring, liftVert_succ]
    have hxtop : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).1 =
      (liftVert T σ pl (k.val : ℤ)).1 := by
      rw [liftVert_add_period]; simp
    have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
    linarith
  have hkill_k1_of_Rb : 0 < (resStep T σ pl (modFin m ((k.val : ℤ) + 1))).1 →
      k₁ ∉ validSlots T σ pl := by
    intro hpos hk1
    have hL : IsSepLeft T σ pl k₁ :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k₁ hk1).resolve_right hnotR1
    have hr_b : isRise σ pl (k₁.val : ℤ) := by
      have h1' : isRise σ pl ((k.val : ℤ) + 1) :=
        (isDrop_or_isRise σ pl _).resolve_left fun h => hnadj _ ⟨hd, h⟩
      have hm1 : modFin m (k₁.val : ℤ) = modFin m ((k.val : ℤ) + 1) := modFin_val_self k₁
      unfold isRise; rwa [resIdx_congr_modFin σ pl hm1]
    have hs1 : inSlab T σ pl k₁ 1 :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k₁.val : ℤ) (r := 1) (by omega) (by omega)
        (fun ⟨_, hd'⟩ => not_isDrop_and_isRise σ pl _ ⟨hd', hr_b⟩) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k₁.val : ℤ) (r := 1) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have hlt := hL.2 1 (by omega) (by omega) hs1
    have hstep : liftVert T σ pl ((k₁.val : ℤ) + 1) =
        liftVert T σ pl (k₁.val : ℤ) + resStep T σ pl (modFin m ((k.val : ℤ) + 1)) := by
      have hm1 : modFin m (k₁.val : ℤ) = modFin m ((k.val : ℤ) + 1) := by
        apply Fin.ext; unfold modFin; dsimp
        rw [Int.emod_eq_of_lt (by omega) (by have := k₁.isLt; omega), Int.toNat_natCast]; rfl
      rw [← hm1, liftVert_succ]
    have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
    rw [show (k₁.val : ℤ) + (1 : ℕ) = (k₁.val : ℤ) + 1 by simp] at hlt
    linarith
  have hkill_k_of_sum : 0 < (resStep T σ pl (modFin m (k.val : ℤ))).1 +
      (resStep T σ pl (modFin m ((k.val : ℤ) + 1))).1 → k ∉ validSlots T σ pl := by
    intro hpos hk
    have hL : IsSepLeft T σ pl k :=
      (sep_valid_left_or_right T σ g₁ g₂ hne k hk).resolve_right hnotR0
    have hs2 : inSlab T σ pl k 2 :=
      ⟨(sep_y_gt_bottom T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le,
       (sep_y_lt_top T σ g₁ g₂ hne (k.val : ℤ) (r := 2) (by omega) (by omega)
        (by omega) (by omega)).le⟩
    have hlt := hL.2 2 (by omega) (by omega) hs2
    have h2' := liftVert_add_nat T σ pl (k.val : ℤ) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2'
    have hx := congrArg Prod.fst h2'
    simp only [Prod.fst_sub, Prod.fst_add, Nat.cast_zero, add_zero, Nat.cast_one] at hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hneg
    have hsub1 : validSlots T σ pl ⊆ {k₁} := fun k' hk' => by
      simp only [Finset.mem_singleton]
      exact (hsub k' hk').resolve_left fun h => hkill_k_of_Ra hneg (by rwa [h] at hk')
    exact (Finset.card_le_card hsub1).trans (by simp)
  · intro hpos
    have hsub1 : validSlots T σ pl ⊆ {k} := fun k' hk' => by
      simp only [Finset.mem_singleton]
      exact (hsub k' hk').resolve_right fun h => hkill_k1_of_Rb hpos (by rwa [h] at hk')
    exact (Finset.card_le_card hsub1).trans (by simp)
  · intro hpos hsum
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k' hk'
    rcases hsub k' hk' with rfl | rfl
    · exact hkill_k_of_sum hsum hk'
    · exact hkill_k1_of_Rb hpos hk'

end IndividualDropSep

end Rwd
