/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Equivalences

/-!
# Periodic Lift, Fiber Insertions `Q^(k)`, Stretches `S^(k)`, and Parallelograms `Π_k`

Given `m` nonzero planar steps `e : Fin m → Plane` whose sum `S = ∑ i, e i` is nonzero
(representing the removed step `x = -S` of an `(m + 1)`-step list `s : StepList (m + 1)`), this
module defines:

1. The `m`-periodic vertex sequence `liftVert e : ℕ → Plane` with
   `liftVert e (j + m) = liftVert e j + S`, edges
   `liftEdge e j = closedSeg (liftVert e j) (liftVert e (j + 1))`, and insertion chords
   `chord e k = closedSeg (liftVert e (k + m)) (liftVert e k)`.
2. The `x`-insertion `(m + 1)`-gon `insertStepList` / `insertPerm` (`Q^(k)`), together with the
   exact translation equivalence relating `Q^(k)`'s edges to `liftEdge e (k + i)` and `chord e k`.
3. The stretched diagonal `diagEdge e k = closedSeg (liftVert e (k + m)) (liftVert e (k + 1))`.
4. The parallelogram `paraSet e k` (`Π_k`) and its interior `paraInt e k`, plus the
   **Parallelogram Interior Lemma** (`paraInt_chord_inter_edge`).
-/

@[expose] public section

namespace Rwd

namespace Fiber

section PeriodicLift

variable {m : ℕ} (e : Fin m → Plane)

/-- The total displacement `S = ∑ i, e i = -x` of one period of the `m`-step chain. -/
def periodSum : Plane :=
  ∑ i : Fin m, e i

/-- The `j`-th step in the `m`-periodic repetition of `e` (for `m > 0`). -/
def periodicStep (hm : 0 < m) (j : ℕ) : Plane :=
  e ⟨j % m, Nat.mod_lt j hm⟩

lemma periodicStep_add_m (hm : 0 < m) (j : ℕ) :
    periodicStep e hm (j + m) = periodicStep e hm j := by
  simp [periodicStep, Nat.add_mod_right]

/-- The `j`-th vertex `P_j` of the `m`-periodic lift (`P_0 = 0`, `P_{j+1} = P_j + e_{j mod m}`). -/
def liftVert (hm : 0 < m) : ℕ → Plane
  | 0 => 0
  | j + 1 => liftVert hm j + periodicStep e hm j

@[simp]
lemma liftVert_zero (hm : 0 < m) : liftVert e hm 0 = 0 := rfl

lemma liftVert_succ (hm : 0 < m) (j : ℕ) :
    liftVert e hm (j + 1) = liftVert e hm j + periodicStep e hm j := rfl

lemma liftVert_eq_sum (hm : 0 < m) (j : ℕ) :
    liftVert e hm j = ∑ r ∈ Finset.range j, periodicStep e hm r := by
  induction j with
  | zero => simp [liftVert]
  | succ k ih => rw [liftVert_succ, Finset.sum_range_succ, ih]

lemma liftVert_m (hm : 0 < m) : liftVert e hm m = periodSum e := by
  rw [liftVert_eq_sum, periodSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [periodicStep, Nat.mod_eq_of_lt i.isLt]

/-- Periodicity of the lifted vertices: `P_{j + m} = P_j + S`. -/
lemma liftVert_add_m (hm : 0 < m) (j : ℕ) :
    liftVert e hm (j + m) = liftVert e hm j + periodSum e := by
  induction j with
  | zero => simp [liftVert_m]
  | succ k ih =>
    rw [Nat.succ_add, liftVert_succ, liftVert_succ, ih, periodicStep_add_m]
    abel

/-- The `j`-th edge `E_j = [P_j, P_{j+1}]` of the `m`-periodic lift. -/
def liftEdge (hm : 0 < m) (j : ℕ) : Set Plane :=
  closedSeg (liftVert e hm j) (liftVert e hm (j + 1))

/-- The insertion chord `X_k = [P_{k+m}, P_k]` closing the `m`-edge subchain starting at `P_k`. -/
def chord (hm : 0 < m) (k : ℕ) : Set Plane :=
  closedSeg (liftVert e hm (k + m)) (liftVert e hm k)

/-- The stretched diagonal `Y_k = [P_{k+m}, P_{k+1}]` of the parallelogram `Π_k`. -/
def diagEdge (hm : 0 < m) (k : ℕ) : Set Plane :=
  closedSeg (liftVert e hm (k + m)) (liftVert e hm (k + 1))

lemma closedSeg_symm (a b : Plane) : closedSeg a b = closedSeg b a := by
  rw [closedSeg_eq_segment, closedSeg_eq_segment, segment_symm]

lemma closedSeg_translate (a b v : Plane) :
    (fun p => p + v) '' closedSeg a b = closedSeg (a + v) (b + v) := by
  ext q
  simp only [Set.mem_image, closedSeg]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨a + t • (b - a), ⟨t, ht, rfl⟩, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma disjoint_closedSeg_translate_iff (a b c d v : Plane) :
    Disjoint (closedSeg (a + v) (b + v)) (closedSeg (c + v) (d + v)) ↔
      Disjoint (closedSeg a b) (closedSeg c d) := by
  rw [← closedSeg_translate a b v, ← closedSeg_translate c d v]
  exact Set.disjoint_image_iff (add_left_injective v)

lemma liftEdge_add_m (hm : 0 < m) (j : ℕ) :
    liftEdge e hm (j + m) = (fun p => p + periodSum e) '' liftEdge e hm j := by
  have h1 : j + m + 1 = j + 1 + m := by omega
  simp only [liftEdge, h1, liftVert_add_m, closedSeg_translate]

lemma chord_add_m (hm : 0 < m) (k : ℕ) :
    chord e hm (k + m) = (fun p => p + periodSum e) '' chord e hm k := by
  simp only [chord, liftVert_add_m, closedSeg_translate]

/-! ### Constructing `Q^(k)` as a `StepList (m + 1)` Walk -/

/-- The `(m + 1)`-step list obtained by appending `x = -periodSum e` to `e : Fin m → Plane`. -/
def insertStepList (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) : StepList (m + 1) where
  steps := Fin.snoc e (-periodSum e)
  nonzero i := by
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using neg_ne_zero.mpr hS
    · intro j; simpa [Fin.snoc_castSucc] using he j
  sum_eq_zero := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, periodSum]

/-- The permutation of `Fin (m + 1)` that traverses `e_k, e_{k+1}, …, e_{k+m-1}` (mod `m`) and
closes with `x = -periodSum e` at index `m`. -/
def insertPerm (hm : 0 < m) (k : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun i :=
    if h : i.val < m then
      Fin.castSucc ⟨(k + i.val) % m, Nat.mod_lt _ hm⟩
    else
      Fin.last m
  invFun j :=
    if h : j.val < m then
      ⟨(j.val + m - k % m) % m, Nat.lt_succ_of_lt (Nat.mod_lt _ hm)⟩
    else
      Fin.last m
  left_inv i := by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Nat.mod_lt _ hm]
      ext
      dsimp only
      have hk : k % m < m := Nat.mod_lt k hm
      have h1 : (k + i.val) % m = (k % m + i.val) % m := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h]
      rw [h1]
      by_cases hlt : k % m + i.val < m
      · rw [Nat.mod_eq_of_lt hlt]
        have h2 : k % m + i.val + m - k % m = i.val + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h]
      · have h2 : (k % m + i.val) % m = k % m + i.val - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2]
        have h3 : k % m + i.val - m + m - k % m = i.val := by omega
        rw [h3, Nat.mod_eq_of_lt h]
    · have hi : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi
      simp
  right_inv j := by
    by_cases h : j.val < m
    · have hlt : (j.val + m - k % m) % m < m := Nat.mod_lt _ hm
      simp only [h, ↓reduceDIte, hlt]
      ext
      simp only [Fin.val_castSucc]
      have hk : k % m < m := Nat.mod_lt k hm
      have h1 : (k + (j.val + m - k % m) % m) % m = (k % m + (j.val + m - k % m)) % m := by
        calc (k + (j.val + m - k % m) % m) % m
            = (k % m + (j.val + m - k % m) % m % m) % m := Nat.add_mod _ _ _
          _ = (k % m % m + (j.val + m - k % m) % m) % m := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (k % m + (j.val + m - k % m)) % m := (Nat.add_mod _ _ _).symm
      rw [h1]
      have h2 : k % m + (j.val + m - k % m) = j.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · have hj : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj
      simp

lemma insertStepList_waypoint (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 0 < m)
    (k : ℕ) (r : ℕ) (hr : r ≤ m) :
    (insertStepList e he hS).waypoint (insertPerm hm k) r =
      liftVert e hm (k + r) - liftVert e hm k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrm : r < m := by omega
    let rf : Fin (m + 1) := ⟨r, by omega⟩
    have hw := (insertStepList e he hS).waypoint_succ (insertPerm hm k) rf
    have hstep : (insertStepList e he hS).steps (insertPerm hm k rf) =
        periodicStep e hm (k + r) := by
      have hp : insertPerm hm k rf = Fin.castSucc ⟨(k + r) % m, Nat.mod_lt _ hm⟩ := by
        simp [insertPerm, rf, hrm]
      rw [hp]
      simp only [insertStepList, periodicStep]
      exact Fin.snoc_castSucc (α := fun _ => Plane) (-periodSum e) e _
    rw [show r + 1 = rf.val + 1 from rfl, hw, hstep, ih (by omega), Nat.add_succ, liftVert_succ]
    abel

/-- Translating `closedStepSeg` of `Q^(k)` by `+ P_k` recovers `liftEdge e (k + r)` for `r < m`. -/
lemma insertStepList_closedStepSeg_lt (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 0 < m)
    (k : ℕ) (r : Fin (m + 1)) (hr : r.val < m) :
    (fun p => p + liftVert e hm k) ''
        (insertStepList e he hS).closedStepSeg (insertPerm hm k) r =
      liftEdge e hm (k + r.val) := by
  rw [StepList.closedStepSeg, closedSeg_translate]
  rw [insertStepList_waypoint e he hS hm k r.val (by omega),
    insertStepList_waypoint e he hS hm k (r.val + 1) (by omega)]
  simp only [sub_add_cancel, liftEdge, Nat.add_succ]

/-- Translating the closing `m`-th step of `Q^(k)` by `+ P_k` recovers `chord e k`. -/
lemma insertStepList_closedStepSeg_last (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 0 < m)
    (k : ℕ) :
    (fun p => p + liftVert e hm k) ''
        (insertStepList e he hS).closedStepSeg (insertPerm hm k) (Fin.last m) =
      chord e hm k := by
  rw [StepList.closedStepSeg, closedSeg_translate]
  have hw0 := insertStepList_waypoint e he hS hm k m le_rfl
  have hw1 : (insertStepList e he hS).waypoint (insertPerm hm k) (m + 1) = 0 :=
    (insertStepList e he hS).waypoint_self (insertPerm hm k)
  simp only [Fin.val_last, hw0, hw1, sub_add_cancel, zero_add, chord]

/-- Convenience predicate: gap `k` gives a simple `(m + 1)`-gon `Q^(k)`. -/
def IsSimpleGap (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 0 < m) (k : ℕ) : Prop :=
  (insertStepList e he hS).IsSimpleWalk (insertPerm hm k)

/-- If `Q^(k)` is simple (`m ≥ 2`), then any two non-adjacent edges `E_{k+i}, E_{k+j}`
(`0 ≤ i < j < m`, `j ≠ i + 1`) are disjoint. -/
lemma disjoint_liftEdge_of_isSimpleGap (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 2 ≤ m)
    {k : ℕ} (hsimp : IsSimpleGap e he hS (by omega) k)
    {i j : ℕ} (hi : i < j) (hj : j < m) (hnonadj : j ≠ i + 1) :
    Disjoint (liftEdge e (by omega) (k + i)) (liftEdge e (by omega) (k + j)) := by
  have hm0 : 0 < m := by omega
  have hchar := ((insertStepList e he hS).isSimpleWalk_iff_closedStepSeg_inter (by omega)
    (insertPerm hm0 k)).mp hsimp
  let fi : Fin (m + 1) := ⟨i, by omega⟩
  let fj : Fin (m + 1) := ⟨j, by omega⟩
  have hinter := hchar fi fj hi
  have hwrap : ¬ (fi.val = 0 ∧ fj.val + 1 = m + 1) := by
    intro h; dsimp [fi, fj] at h; omega
  have hna : fj.val ≠ fi.val + 1 := hnonadj
  simp only [hna, ↓reduceIte, hwrap] at hinter
  rw [← insertStepList_closedStepSeg_lt e he hS hm0 k fi (by dsimp [fi]; omega),
    ← insertStepList_closedStepSeg_lt e he hS hm0 k fj hj]
  rw [Set.disjoint_image_iff (add_left_injective _), Set.disjoint_iff_inter_eq_empty]
  exact hinter

/-- If `Q^(k)` is simple (`m ≥ 2`), then the chord `X_k` is disjoint from every non-adjacent edge
`E_{k+i}` (`1 ≤ i ≤ m - 2`). -/
lemma disjoint_liftEdge_chord_of_isSimpleGap (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0)
    (hm : 2 ≤ m) {k : ℕ} (hsimp : IsSimpleGap e he hS (by omega) k)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < m) :
    Disjoint (liftEdge e (by omega) (k + i)) (chord e (by omega) k) := by
  have hm0 : 0 < m := by omega
  have hchar := ((insertStepList e he hS).isSimpleWalk_iff_closedStepSeg_inter (by omega)
    (insertPerm hm0 k)).mp hsimp
  let fi : Fin (m + 1) := ⟨i, by omega⟩
  have hlt : fi < Fin.last m := by change i < m; omega
  have hinter := hchar fi (Fin.last m) hlt
  have hnonadj : (Fin.last m).val ≠ fi.val + 1 := by simp [fi]; omega
  have hwrap : ¬ (fi.val = 0 ∧ (Fin.last m).val + 1 = m + 1) := by simp [fi]; omega
  simp only [hnonadj, ↓reduceIte, hwrap] at hinter
  rw [← insertStepList_closedStepSeg_lt e he hS hm0 k fi (by dsimp [fi]; omega),
    ← insertStepList_closedStepSeg_last e he hS hm0 k]
  rw [Set.disjoint_image_iff (add_left_injective _), Set.disjoint_iff_inter_eq_empty]
  exact hinter

/-! ### Parallelogram `Π_k` and the 2-Line Parallelogram Interior Lemma -/

/-- The closed parallelogram `Π_k = {P_k + λ e_k + μ S : λ, μ ∈ [0, 1]}`. -/
def paraSet (hm : 0 < m) (k : ℕ) : Set Plane :=
  {p | ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
    p = liftVert e hm k + a • periodicStep e hm k + b • periodSum e}

/-- The open interior `int(Π_k) = {P_k + λ e_k + μ S : λ, μ ∈ (0, 1)}`. -/
def paraInt (hm : 0 < m) (k : ℕ) : Set Plane :=
  {p | ∃ a b : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ b ∈ Set.Ioo (0 : ℝ) 1 ∧
    p = liftVert e hm k + a • periodicStep e hm k + b • periodSum e}

/-- **Parallelogram Interior Lemma**: if a lifted vertex `P_s` lies in `int(Π_k)`, then the
insertion chord `X_s = [P_{s+m}, P_s]` intersects the translated edge `E_{k+m}` at an interior
point (in particular, they are not disjoint). -/
theorem paraInt_chord_inter_edge (hm : 0 < m) {k s : ℕ}
    (hs : liftVert e hm s ∈ paraInt e hm k) :
    ¬ Disjoint (chord e hm s) (liftEdge e hm (k + m)) := by
  rcases hs with ⟨a, b, ha, hb, heq⟩
  rw [Set.not_disjoint_iff]
  refine ⟨liftVert e hm s + (1 - b) • periodSum e, ?_, ?_⟩
  · refine ⟨b, ⟨hb.1.le, hb.2.le⟩, ?_⟩
    rw [liftVert_add_m]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · refine ⟨a, ⟨ha.1.le, ha.2.le⟩, ?_⟩
    rw [liftVert_succ, liftVert_add_m, periodicStep_add_m, heq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

end PeriodicLift

end Fiber

end Rwd
