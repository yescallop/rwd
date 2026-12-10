/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.UniversalDichotomy

/-!
# Theorem 2: Sharp Non-Simple Fiber Theorem (`n ≥ 5`, JCT-Free)

For any `m ≥ 4` (`n = m + 1 ≥ 5`) and any generic planar step list `e : Fin m → Plane` with
`S = ∑ i, e i ≠ 0` (representing `x = -S`):

- `fiber_card_le_sub_two_of_not_isSimpleStretch`: if the stretched `m`-gon `S^(k)` (replacing
  `e_k` by `e_k - S`) is NOT simple, then at most `m - 2` (`= n - 3`) of the `m` gaps
  `Q^(0), …, Q^(m-1)` are simple.
- `isSimpleStretch_of_fiber_card_eq`: contrapositively, `f_x(C) = m - 1 = n - 2` implies
  `S^(k)` is simple for every `k` (so `g_x(C) = m = n - 1`).

The proof is 100% elementary and JCT-free, combining `UniversalDichotomy`, a 1D convex-exit lemma
for the 4 linear inequalities of `Π_k`, and the 2-line Parallelogram Interior Lemma
`paraInt_chord_inter_edge`.
-/

@[expose] public section

namespace Rwd

namespace Fiber

section StretchAndExit

variable {m : ℕ} (e : Fin m → Plane)

/-- The stretched `m`-step list `S^(k)` obtained by keeping `e_{k+1}, …, e_{k+m-1}` (mod `m`)
and replacing `e_k` with the stretched step `e_k - S = P_{k+1} - P_{k+m}`. -/
def stretchStepList (hm : 2 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0) : StepList m where
  steps i :=
    if i.val + 1 < m then
      periodicStep e (by omega) (k + 1 + i.val)
    else
      periodicStep e (by omega) k - periodSum e
  nonzero i := by
    split_ifs
    · exact he _
    · exact hY
  sum_eq_zero := by
    have hm0 : 0 < m := by omega
    have hsplit : ∑ i : Fin m, (if i.val + 1 < m then periodicStep e hm0 (k + 1 + i.val)
        else periodicStep e hm0 k - periodSum e) =
        ∑ r ∈ Finset.range (m - 1), periodicStep e hm0 (k + 1 + r) +
          (periodicStep e hm0 k - periodSum e) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => if r + 1 < m then periodicStep e hm0 (k + 1 + r)
        else periodicStep e hm0 k - periodSum e)]
      have hrange : Finset.range m = Finset.range ((m - 1) + 1) := by congr 1; omega
      rw [hrange, Finset.sum_range_succ]
      have hlast : ¬ (m - 1 + 1 < m) := by omega
      rw [ite_eq_right (fun h => (hlast h).elim)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hr' : r + 1 < m := by omega
      simp only [hr', ↓reduceIte]
    rw [hsplit]
    have hsum_all : ∑ r ∈ Finset.range (m - 1), periodicStep e hm0 (k + 1 + r) +
        periodicStep e hm0 k = periodSum e := by
      have hvert : liftVert e hm0 (k + m) - liftVert e hm0 k = periodSum e := by
        rw [liftVert_add_m]; abel
      have hdecomp : liftVert e hm0 (k + m) - liftVert e hm0 k =
          ∑ r ∈ Finset.range (m - 1), periodicStep e hm0 (k + 1 + r) + periodicStep e hm0 k := by
        have hstep : ∀ t, liftVert e hm0 (k + 1 + t) - liftVert e hm0 (k + 1) =
            ∑ r ∈ Finset.range t, periodicStep e hm0 (k + 1 + r) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [Nat.add_succ, liftVert_succ, Finset.sum_range_succ, ← ih]
            abel
        have hkm : k + m = k + 1 + (m - 1) := by omega
        rw [hkm, ← hstep (m - 1), liftVert_succ]
        abel
      rw [← hdecomp, hvert]
    rw [← hsum_all]
    abel

/-- Predicate: the stretched `m`-gon `S^(k)` (traversed in canonical order `1`) is simple. -/
def IsSimpleStretch (hm : 2 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0) : Prop :=
  (stretchStepList e hm k he hY).IsSimpleWalk 1

lemma stretchStepList_waypoint (hm : 2 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0) (r : ℕ) (hr : r ≤ m - 1) :
    (stretchStepList e hm k he hY).waypoint 1 r =
      liftVert e (by omega) (k + 1 + r) - liftVert e (by omega) (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrm : r + 1 < m := by omega
    let rf : Fin m := ⟨r, by omega⟩
    have hw := (stretchStepList e hm k he hY).waypoint_succ 1 rf
    have hstep : (stretchStepList e hm k he hY).steps ((1 : Equiv.Perm (Fin m)) rf) =
        periodicStep e (by omega) (k + 1 + r) := by
      simp [stretchStepList, rf, hrm]
    rw [show r + 1 = rf.val + 1 from rfl, hw, hstep]
    dsimp [rf]
    rw [ih (by omega)]
    have h1 : liftVert e (by omega) (k + 1 + (r + 1)) =
        liftVert e (by omega) (k + 1 + r) + periodicStep e (by omega) (k + 1 + r) := by
      rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega]; rfl
    rw [h1]
    abel

lemma stretchStepList_closedStepSeg_lt (hm : 2 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0) (r : Fin m) (hr : r.val + 1 < m) :
    (fun p => p + liftVert e (by omega) (k + 1)) ''
        (stretchStepList e hm k he hY).closedStepSeg 1 r =
      liftEdge e (by omega) (k + 1 + r.val) := by
  rw [StepList.closedStepSeg, closedSeg_translate]
  rw [stretchStepList_waypoint e hm k he hY r.val (by omega),
    stretchStepList_waypoint e hm k he hY (r.val + 1) (by omega)]
  simp only [sub_add_cancel, liftEdge, Nat.add_succ]

lemma stretchStepList_closedStepSeg_last (hm : 2 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0) :
    (fun p => p + liftVert e (by omega) (k + 1)) ''
        (stretchStepList e hm k he hY).closedStepSeg 1 ⟨m - 1, by omega⟩ =
      diagEdge e (by omega) k := by
  rw [StepList.closedStepSeg, closedSeg_translate]
  have hw0 := stretchStepList_waypoint e hm k he hY (m - 1) le_rfl
  have hm_eq : m - 1 + 1 = m := by omega
  have hw1 : (stretchStepList e hm k he hY).waypoint 1 m = 0 :=
    (stretchStepList e hm k he hY).waypoint_self 1
  have hkm : k + 1 + (m - 1) = k + m := by omega
  simp only [hw0, hm_eq, hw1, hkm, sub_add_cancel, zero_add, diagEdge]

/-- Two consecutive segments `[a, b]` and `[b, c]` with `det2 (b - a) (c - b) ≠ 0` intersect only
at their shared endpoint `{b}`. -/
private lemma closedSeg_inter_adj_eq_singleton {a b c : Plane}
    (hdet : det2 (b - a) (c - b) ≠ 0) :
    closedSeg a b ∩ closedSeg b c = {b} := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, heq⟩⟩
    have hdiff : (1 - t₁) • (b - a) + t₂ • (c - b) = 0 := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> linarith
    have hd1 : det2 ((1 - t₁) • (b - a) + t₂ • (c - b)) (c - b) = 0 := by
      rw [hdiff]; simp [det2]
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at hd1
    have ht1 : t₁ = 1 := by
      rcases mul_eq_zero.mp hd1 with h | h
      · linarith
      · exact (hdet h).elim
    subst ht1
    simp
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨right_mem_closedSeg a b, left_mem_closedSeg b c⟩

/-- **Non-Simple Stretch Dichotomy**: if `S^(k)` fails to be simple (`m ≥ 4`) and adjacent steps
of `S^(k)` are non-collinear, then either two non-adjacent edges of `Γ_k` intersect, or the
diagonal `Y_k` intersects a non-adjacent edge `E_{k+i}` (`2 ≤ i ≤ m - 2`). -/
lemma not_isSimpleStretch_cases (hm : 4 ≤ m) (k : ℕ) (he : ∀ i, e i ≠ 0)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0)
    (hdet_adj : ∀ r : Fin m, r.val + 2 < m →
      det2 (periodicStep e (by omega) (k + 1 + r.val))
        (periodicStep e (by omega) (k + 1 + (r.val + 1))) ≠ 0)
    (hdet_Y1 : det2 (periodicStep e (by omega) (k + m - 1))
      (periodicStep e (by omega) k - periodSum e) ≠ 0)
    (hdet_Y2 : det2 (periodicStep e (by omega) k - periodSum e)
      (periodicStep e (by omega) (k + 1)) ≠ 0)
    (hnot : ¬ IsSimpleStretch e (by omega) k he hY) :
    (∃ i j, 1 ≤ i ∧ i + 2 ≤ j ∧ j ≤ m - 1 ∧
      ¬ Disjoint (liftEdge e (by omega) (k + i)) (liftEdge e (by omega) (k + j))) ∨
    (∃ i, 2 ≤ i ∧ i ≤ m - 2 ∧
      ¬ Disjoint (liftEdge e (by omega) (k + i)) (diagEdge e (by omega) k)) := by
  have hm0 : 0 < m := by omega
  let st := stretchStepList e (by omega) k he hY
  rw [IsSimpleStretch, st.isSimpleWalk_iff_closedStepSeg_inter (by omega) 1] at hnot
  push Not at hnot
  obtain ⟨r₁, r₂, hlt, hne⟩ := hnot
  by_cases hadj : r₂.val = r₁.val + 1
  · exfalso
    apply hne
    simp only [hadj, ↓reduceIte]
    have hseg1 : st.closedStepSeg 1 r₁ =
        closedSeg (st.waypoint 1 r₁.val) (st.waypoint 1 r₂.val) := by
      simp [StepList.closedStepSeg, hadj]
    have hseg2 : st.closedStepSeg 1 r₂ =
        closedSeg (st.waypoint 1 r₂.val) (st.waypoint 1 (r₂.val + 1)) := rfl
    rw [hseg1, hseg2, ← hadj]
    apply closedSeg_inter_adj_eq_singleton
    have hw1 : st.waypoint 1 r₂.val - st.waypoint 1 r₁.val =
        st.steps ((1 : Equiv.Perm (Fin m)) r₁) := by
      rw [hadj]; exact st.waypoint_succ_sub 1 r₁
    have hw2 : st.waypoint 1 (r₂.val + 1) - st.waypoint 1 r₂.val =
        st.steps ((1 : Equiv.Perm (Fin m)) r₂) := st.waypoint_succ_sub 1 r₂
    rw [hw1, hw2]
    by_cases hr2 : r₂.val + 1 < m
    · have h1 : st.steps ((1 : Equiv.Perm (Fin m)) r₁) = periodicStep e hm0 (k + 1 + r₁.val) := by
        simp [st, stretchStepList, show r₁.val + 1 < m by omega]
      have h2 : st.steps ((1 : Equiv.Perm (Fin m)) r₂) =
          periodicStep e hm0 (k + 1 + (r₁.val + 1)) := by
        have hr2' : r₁.val + 1 + 1 < m := by omega
        simp [st, stretchStepList, hadj, hr2']
      rw [h1, h2]
      exact hdet_adj r₁ (by omega)
    · have hr1_eq : r₁.val = m - 2 := by omega
      have h1 : st.steps ((1 : Equiv.Perm (Fin m)) r₁) = periodicStep e hm0 (k + m - 1) := by
        have hlt1 : r₁.val + 1 < m := by omega
        simp only [st, stretchStepList, Equiv.Perm.coe_one, id_eq, hlt1, ↓reduceIte]
        congr 1; omega
      have h2 : st.steps ((1 : Equiv.Perm (Fin m)) r₂) =
          periodicStep e hm0 k - periodSum e := by
        simp [st, stretchStepList, hr2]
      rw [h1, h2]
      exact hdet_Y1
  · by_cases hwrap : r₁.val = 0 ∧ r₂.val + 1 = m
    · exfalso
      apply hne
      rw [ite_eq_right (fun h => (hadj h).elim)]
      simp only [hwrap, and_self, ↓reduceIte]
      have hr2 : r₂ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hseg1 : st.closedStepSeg 1 r₁ = closedSeg 0 (st.waypoint 1 1) := by
        simp [StepList.closedStepSeg, hwrap.1]
      have hseg2 : st.closedStepSeg 1 r₂ = closedSeg (st.waypoint 1 (m - 1)) 0 := by
        simp [StepList.closedStepSeg, hr2, show m - 1 + 1 = m by omega]
      rw [Set.inter_comm, hseg1, hseg2]
      apply closedSeg_inter_adj_eq_singleton
      have hw1 : st.waypoint 1 1 - 0 = st.steps ((1 : Equiv.Perm (Fin m)) r₁) := by
        have := st.waypoint_succ_sub 1 r₁
        simpa [hwrap.1] using this
      have hw2 : 0 - st.waypoint 1 (m - 1) = st.steps ((1 : Equiv.Perm (Fin m)) r₂) := by
        have := st.waypoint_succ_sub 1 r₂
        simpa [hr2, show m - 1 + 1 = m by omega] using this
      rw [hw1, hw2]
      have h1 : st.steps ((1 : Equiv.Perm (Fin m)) r₁) = periodicStep e hm0 (k + 1) := by
        simp [st, stretchStepList, hwrap.1, show 1 < m by omega]
      have h2 : st.steps ((1 : Equiv.Perm (Fin m)) r₂) =
          periodicStep e hm0 k - periodSum e := by
        simp [st, stretchStepList, show ¬ (r₂.val + 1 < m) by omega]
      rw [h1, h2]
      exact hdet_Y2
    · simp only [hadj, ↓reduceIte, hwrap] at hne
      have hnd : ¬ Disjoint (st.closedStepSeg 1 r₁) (st.closedStepSeg 1 r₂) := by
        rw [Set.disjoint_iff_inter_eq_empty]; exact hne
      by_cases hr2 : r₂.val + 1 < m
      · left
        refine ⟨r₁.val + 1, r₂.val + 1, by omega, by omega, by omega, ?_⟩
        rw [show k + (r₁.val + 1) = k + 1 + r₁.val by omega,
          show k + (r₂.val + 1) = k + 1 + r₂.val by omega,
          ← stretchStepList_closedStepSeg_lt e (by omega) k he hY r₁ (by omega),
          ← stretchStepList_closedStepSeg_lt e (by omega) k he hY r₂ hr2,
          Set.disjoint_image_iff (add_left_injective _)]
        exact hnd
      · right
        have hr2_eq : r₂ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hr1_ge : 1 ≤ r₁.val := by
          by_contra h0; exact hwrap ⟨by omega, by omega⟩
        refine ⟨r₁.val + 1, by omega, by omega, ?_⟩
        rw [show k + (r₁.val + 1) = k + 1 + r₁.val by omega,
          ← stretchStepList_closedStepSeg_lt e (by omega) k he hY r₁ (by omega),
          ← stretchStepList_closedStepSeg_last e (by omega) k he hY,
          ← hr2_eq, Set.disjoint_image_iff (add_left_injective _)]
        exact hnd

/-! ### 1D Convex Exit Lemma for the Parallelogram `Π_k` -/

/-- Pure 1D linear-algebra exit lemma: if `(a, b) ∈ (0, 1)²` and `(c, d) ∉ (0, 1)²`, then some
point on the segment from `(a, b)` to `(c, d)` lies on the boundary of `[0, 1]²`. -/
private lemma exists_boundary_on_seg (a b c d : ℝ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hout : ¬ (0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1)) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      let x := a + t * (c - a)
      let y := b + t * (d - b)
      (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) ∧ (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) := by
  let t1 : ℝ := if c ≤ 0 then a / (a - c) else 2
  let t2 : ℝ := if 1 ≤ c then (1 - a) / (c - a) else 2
  let t3 : ℝ := if d ≤ 0 then b / (b - d) else 2
  let t4 : ℝ := if 1 ≤ d then (1 - b) / (d - b) else 2
  let t : ℝ := min (min t1 t2) (min t3 t4)
  have ht1_pos : 0 < t1 := by
    dsimp [t1]; split_ifs with h
    · exact div_pos ha.1 (by linarith)
    · norm_num
  have ht2_pos : 0 < t2 := by
    dsimp [t2]; split_ifs with h
    · exact div_pos (by linarith) (by linarith)
    · norm_num
  have ht3_pos : 0 < t3 := by
    dsimp [t3]; split_ifs with h
    · exact div_pos hb.1 (by linarith)
    · norm_num
  have ht4_pos : 0 < t4 := by
    dsimp [t4]; split_ifs with h
    · exact div_pos (by linarith) (by linarith)
    · norm_num
  have ht_pos : 0 < t := lt_min (lt_min ht1_pos ht2_pos) (lt_min ht3_pos ht4_pos)
  have ht_le_t1 : t ≤ t1 := le_trans (min_le_left (min t1 t2) (min t3 t4)) (min_le_left t1 t2)
  have ht_le_t2 : t ≤ t2 := le_trans (min_le_left (min t1 t2) (min t3 t4)) (min_le_right t1 t2)
  have ht_le_t3 : t ≤ t3 := le_trans (min_le_right (min t1 t2) (min t3 t4)) (min_le_left t3 t4)
  have ht_le_t4 : t ≤ t4 := le_trans (min_le_right (min t1 t2) (min t3 t4)) (min_le_right t3 t4)
  have ht_le1 : t ≤ 1 := by
    have hcase : c ≤ 0 ∨ 1 ≤ c ∨ d ≤ 0 ∨ 1 ≤ d := by
      by_contra h; push Not at h; exact hout ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    rcases hcase with h | h | h | h
    · refine le_trans ht_le_t1 ?_
      dsimp [t1]; simp only [h, ↓reduceIte]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · refine le_trans ht_le_t2 ?_
      dsimp [t2]; simp only [h, ↓reduceIte]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · refine le_trans ht_le_t3 ?_
      dsimp [t3]; simp only [h, ↓reduceIte]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · refine le_trans ht_le_t4 ?_
      dsimp [t4]; simp only [h, ↓reduceIte]
      exact (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨t, ⟨ht_pos.le, ht_le1⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · by_cases h : c ≤ 0
    · have hle : t ≤ a / (a - c) := by simpa [t1, h] using ht_le_t1
      have hmul : t * (a - c) ≤ a := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · nlinarith [ht_pos.le, ht_le1]
  · by_cases h : 1 ≤ c
    · have hle : t ≤ (1 - a) / (c - a) := by simpa [t2, h] using ht_le_t2
      have hmul : t * (c - a) ≤ 1 - a := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · nlinarith [ht_pos.le, ht_le1]
  · by_cases h : d ≤ 0
    · have hle : t ≤ b / (b - d) := by simpa [t3, h] using ht_le_t3
      have hmul : t * (b - d) ≤ b := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · nlinarith [ht_pos.le, ht_le1]
  · by_cases h : 1 ≤ d
    · have hle : t ≤ (1 - b) / (d - b) := by simpa [t4, h] using ht_le_t4
      have hmul : t * (d - b) ≤ 1 - b := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · nlinarith [ht_pos.le, ht_le1]
  · have hmin_eq : t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 := by
      rcases min_choice (min t1 t2) (min t3 t4) with h | h
      · rcases min_choice t1 t2 with h1 | h1 <;> [exact Or.inl (h.trans h1);
          exact Or.inr (Or.inl (h.trans h1))]
      · rcases min_choice t3 t4 with h2 | h2 <;> [exact Or.inr (Or.inr (Or.inl (h.trans h2)));
          exact Or.inr (Or.inr (Or.inr (h.trans h2)))]
    rcases hmin_eq with h | h | h | h
    · have hc : c ≤ 0 := by
        by_contra h'; dsimp [t1] at h
        rw [ite_eq_right (fun hc' => (h' hc').elim)] at h; linarith
      have ht_eq : t = a / (a - c) := by
        simpa [t1, hc] using h
      left; rw [ht_eq]; have hne : a - c ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hc : 1 ≤ c := by
        by_contra h'; dsimp [t2] at h
        rw [ite_eq_right (fun hc' => (h' hc').elim)] at h; linarith
      have ht_eq : t = (1 - a) / (c - a) := by
        simpa [t2, hc] using h
      right; left; rw [ht_eq]; have hne : c - a ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hd : d ≤ 0 := by
        by_contra h'; dsimp [t3] at h
        rw [ite_eq_right (fun hd' => (h' hd').elim)] at h; linarith
      have ht_eq : t = b / (b - d) := by
        simpa [t3, hd] using h
      right; right; left; rw [ht_eq]; have hne : b - d ≠ 0 := by linarith
      field_simp [hne]; ring
    · have hd : 1 ≤ d := by
        by_contra h'; dsimp [t4] at h
        rw [ite_eq_right (fun hd' => (h' hd').elim)] at h; linarith
      have ht_eq : t = (1 - b) / (d - b) := by
        simpa [t4, hd] using h
      right; right; right; rw [ht_eq]; have hne : d - b ≠ 0 := by linarith
      field_simp [hne]; ring

/-- If a segment `closedSeg u v` intersects the diagonal `Y_k` and is disjoint from all 4 boundary
edges `E_k, X_{k+1}, E_{k+m}, X_k` of `Π_k`, then BOTH endpoints `u, v` lie in `paraInt e hm k`. -/
lemma endpoints_mem_paraInt_of_inter_diag (hm : 0 < m) {k : ℕ}
    (hdet : det2 (periodicStep e hm k) (periodSum e) ≠ 0)
    {u v : Plane}
    (hinter : ¬ Disjoint (closedSeg u v) (diagEdge e hm k))
    (hEk : Disjoint (closedSeg u v) (liftEdge e hm k))
    (hXk1 : Disjoint (closedSeg u v) (chord e hm (k + 1)))
    (hEkm : Disjoint (closedSeg u v) (liftEdge e hm (k + m)))
    (hXk : Disjoint (closedSeg u v) (chord e hm k)) :
    u ∈ paraInt e hm k ∧ v ∈ paraInt e hm k := by
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 (periodicStep e hm k) (periodSum e) hdet
  have hmem_bdry : ∀ p : Plane,
      (0 ≤ (A.symm (p - liftVert e hm k)).1 ∧ (A.symm (p - liftVert e hm k)).1 ≤ 1 ∧
        0 ≤ (A.symm (p - liftVert e hm k)).2 ∧ (A.symm (p - liftVert e hm k)).2 ≤ 1) →
      ((A.symm (p - liftVert e hm k)).1 = 0 ∨ (A.symm (p - liftVert e hm k)).1 = 1 ∨
        (A.symm (p - liftVert e hm k)).2 = 0 ∨ (A.symm (p - liftVert e hm k)).2 = 1) →
      p ∈ liftEdge e hm k ∨ p ∈ chord e hm (k + 1) ∨
        p ∈ liftEdge e hm (k + m) ∨ p ∈ chord e hm k := by
    intro p hc hbd
    set c := A.symm (p - liftVert e hm k)
    have hp : p = liftVert e hm k + c.1 • periodicStep e hm k + c.2 • periodSum e := by
      have hA : A c = p - liftVert e hm k := A.apply_symm_apply _
      have hA' : c.1 • periodicStep e hm k + c.2 • periodSum e = p - liftVert e hm k := hA
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        have h1 := congrArg Prod.fst hA' <;> have h2 := congrArg Prod.snd hA' <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 <;> linarith
    rcases hbd with h | h | h | h
    · right; right; right
      refine ⟨1 - c.2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [liftVert_add_m, hp, h, zero_smul, add_zero]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · right; left
      refine ⟨1 - c.2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [liftVert_add_m, liftVert_succ, hp, h, one_smul]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · left
      refine ⟨c.1, ⟨hc.1, hc.2.1⟩, ?_⟩
      rw [liftVert_succ, hp, h, zero_smul, add_zero]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · right; right; left
      refine ⟨c.1, ⟨hc.1, hc.2.1⟩, ?_⟩
      rw [liftVert_succ, liftVert_add_m, periodicStep_add_m, hp, h, one_smul]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  rw [Set.not_disjoint_iff] at hinter
  obtain ⟨z0, hz_uv, ⟨s, hs, hzs⟩⟩ := hinter
  have hz_eq : z0 = liftVert e hm k + s • periodicStep e hm k + (1 - s) • periodSum e := by
    rw [← hzs, liftVert_add_m, liftVert_succ]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hAz : A.symm (z0 - liftVert e hm k) = (s, 1 - s) := by
    apply A.injective
    rw [A.apply_symm_apply, linearEquivOfDet2_apply, hz_eq]
    abel
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
    have hmem : z0 ∈ liftEdge e hm (k + m) := by
      have : z0 = liftVert e hm (k + m) := by rw [← hzs]; simp [hs0]
      rw [this]; exact left_mem_closedSeg _ _
    exact Set.disjoint_left.mp hEkm hz_uv hmem
  have hs_lt1 : s < 1 := by
    by_contra hge
    have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp hge)
    have hmem : z0 ∈ liftEdge e hm k := by
      have : z0 = liftVert e hm (k + 1) := by rw [← hzs]; simp [hs1]
      rw [this]; exact right_mem_closedSeg _ _
    exact Set.disjoint_left.mp hEk hz_uv hmem
  have hmem_int : ∀ w : Plane, closedSeg z0 w ⊆ closedSeg u v → w ∈ paraInt e hm k := by
    intro w hsub
    set cw := A.symm (w - liftVert e hm k)
    have hcw_in : 0 < cw.1 ∧ cw.1 < 1 ∧ 0 < cw.2 ∧ cw.2 < 1 := by
      by_contra hout
      obtain ⟨t, ht, hbox, hbd⟩ := exists_boundary_on_seg s (1 - s) cw.1 cw.2
        ⟨hs_pos, hs_lt1⟩ ⟨by linarith, by linarith⟩ hout
      let p : Plane := z0 + t • (w - z0)
      have hp_uv : p ∈ closedSeg u v := hsub ⟨t, ht, rfl⟩
      have hAp : A.symm (p - liftVert e hm k) =
          (s + t * (cw.1 - s), (1 - s) + t * (cw.2 - (1 - s))) := by
        have hlin : p - liftVert e hm k =
            (1 - t) • (z0 - liftVert e hm k) + t • (w - liftVert e hm k) := by
          dsimp [p]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hlin, map_add, map_smul, map_smul, hAz]
        ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      have hbd_hit := hmem_bdry p (by rw [hAp]; exact hbox) (by rw [hAp]; exact hbd)
      rcases hbd_hit with h | h | h | h
      · exact Set.disjoint_left.mp hEk hp_uv h
      · exact Set.disjoint_left.mp hXk1 hp_uv h
      · exact Set.disjoint_left.mp hEkm hp_uv h
      · exact Set.disjoint_left.mp hXk hp_uv h
    refine ⟨cw.1, cw.2, ⟨hcw_in.1, hcw_in.2.1⟩, ⟨hcw_in.2.2.1, hcw_in.2.2.2⟩, ?_⟩
    have hA : A cw = w - liftVert e hm k := A.apply_symm_apply _
    have hA' : cw.1 • periodicStep e hm k + cw.2 • periodSum e = w - liftVert e hm k := hA
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      have h1 := congrArg Prod.fst hA' <;> have h2 := congrArg Prod.snd hA' <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 <;> linarith
  have hsub_u : closedSeg z0 u ⊆ closedSeg u v := by
    rcases hz_uv with ⟨tz, htz, hzeq⟩
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz * (1 - t), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzeq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hsub_v : closedSeg z0 v ⊆ closedSeg u v := by
    rcases hz_uv with ⟨tz, htz, hzeq⟩
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz + t * (1 - tz), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzeq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  exact ⟨hmem_int u hsub_u, hmem_int v hsub_v⟩

end StretchAndExit

/-! ### Theorem 2: Sharp Non-Simple Fiber Theorem (`n ≥ 5`, JCT-Free) -/

/-- Helper: `(k + a) % m ≠ (k + b) % m` whenever `a, b < m` and `a ≠ b`. -/
private lemma add_mod_ne_of_lt {m k a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (k + a) % m ≠ (k + b) % m := by
  have hm0 : 0 < m := by omega
  intro heq
  have h1 : (k % m + a) % m = (k % m + b) % m := by
    calc (k % m + a) % m = (k % m + a % m) % m := by rw [Nat.mod_eq_of_lt ha]
      _ = (k + a) % m := (Nat.add_mod k a m).symm
      _ = (k + b) % m := heq
      _ = (k % m + b % m) % m := Nat.add_mod k b m
      _ = (k % m + b) % m := by rw [Nat.mod_eq_of_lt hb]
  have hkm : k % m < m := Nat.mod_lt k hm0
  by_cases hlt1 : k % m + a < m <;> by_cases hlt2 : k % m + b < m
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2 : (k % m + b) % m = k % m + b - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
  · have h2 : (k % m + a) % m = k % m + a - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2a : (k % m + a) % m = k % m + a - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (k % m + b) % m = k % m + b - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

/-- Helper: if `k % m` is a strict extremum of `j ↦ det2 S P_j`, then any edge `E_{k+i}` with
`1 ≤ i` and `i + 1 < m` is disjoint from the chord `X_k = [P_{k+m}, P_k]`. -/
private lemma disjoint_chord_of_extremum {m : ℕ} (e : Fin m → Plane) (hm : 4 ≤ m)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < m)
    (hext : (∀ j, j < m → j ≠ k % m →
        det2 (periodSum e) (liftVert e (by omega) (k % m)) <
          det2 (periodSum e) (liftVert e (by omega) j)) ∨
      (∀ j, j < m → j ≠ k % m →
        det2 (periodSum e) (liftVert e (by omega) j) <
          det2 (periodSum e) (liftVert e (by omega) (k % m)))) :
    Disjoint (liftEdge e (by omega) (k + i)) (chord e (by omega) k) := by
  have hm0 : 0 < m := by omega
  set S := periodSum e
  have hdet_wrap : ∀ j, det2 S (liftVert e hm0 j) = det2 S (liftVert e hm0 (j % m)) := by
    intro j
    have hdiv := Nat.div_add_mod j m
    conv_lhs => rw [← hdiv]
    generalize j / m = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_right_comm, liftVert_add_m, det2_add_right, det2_self, add_zero, ih]
  have hne1 : (k + i) % m ≠ k % m := by
    simpa using add_mod_ne_of_lt (k := k) (a := i) (b := 0) (by omega) hm0 (by omega)
  have hne2 : (k + i + 1) % m ≠ k % m := by
    rw [Nat.add_assoc]
    simpa using add_mod_ne_of_lt (k := k) (a := i + 1) (b := 0) hi2 hm0 (by omega)
  rw [Set.disjoint_iff]
  rintro p ⟨⟨t₁, ht₁, hp1⟩, ⟨t₂, ht₂, hp2⟩⟩
  have hdet_chord : det2 S (liftVert e hm0 (k + m) +
      t₂ • (liftVert e hm0 k - liftVert e hm0 (k + m))) = det2 S (liftVert e hm0 (k % m)) := by
    rw [liftVert_add_m, det2_add_right, det2_add_right, det2_smul_right, det2_sub_right,
      det2_add_right, det2_self, hdet_wrap k]
    ring
  have hdet_edge : det2 S (liftVert e hm0 (k + i) +
      t₁ • (liftVert e hm0 (k + i + 1) - liftVert e hm0 (k + i))) =
      (1 - t₁) * det2 S (liftVert e hm0 ((k + i) % m)) +
        t₁ * det2 S (liftVert e hm0 ((k + i + 1) % m)) := by
    rw [det2_add_right, det2_smul_right, det2_sub_right, hdet_wrap (k + i), hdet_wrap (k + i + 1)]
    ring
  have heq_det : det2 S (liftVert e hm0 (k % m)) =
      (1 - t₁) * det2 S (liftVert e hm0 ((k + i) % m)) +
        t₁ * det2 S (liftVert e hm0 ((k + i + 1) % m)) := by
    calc det2 S (liftVert e hm0 (k % m))
        = det2 S (liftVert e hm0 (k + m) + t₂ • (liftVert e hm0 k - liftVert e hm0 (k + m))) :=
          hdet_chord.symm
      _ = det2 S p := congrArg (det2 S) hp2
      _ = det2 S (liftVert e hm0 (k + i) +
            t₁ • (liftVert e hm0 (k + i + 1) - liftVert e hm0 (k + i))) :=
          congrArg (det2 S) hp1.symm
      _ = (1 - t₁) * det2 S (liftVert e hm0 ((k + i) % m)) +
            t₁ * det2 S (liftVert e hm0 ((k + i + 1) % m)) := hdet_edge
  rcases hext with hMin | hMax
  · have h1 := hMin _ (Nat.mod_lt _ hm0) hne1
    have h2 := hMin _ (Nat.mod_lt _ hm0) hne2
    rcases eq_or_lt_of_le ht₁.1 with rfl | ht0 <;> nlinarith [ht₁.2]
  · have h1 := hMax _ (Nat.mod_lt _ hm0) hne1
    have h2 := hMax _ (Nat.mod_lt _ hm0) hne2
    rcases eq_or_lt_of_le ht₁.1 with rfl | ht0 <;> nlinarith [ht₁.2]

/-- **Theorem 2 (Sharp Non-Simple Fiber Theorem, `n ≥ 5`, JCT-Free)**:
For `m ≥ 4` (`n = m + 1 ≥ 5`), under unique `det2 S` extrema and non-collinearity of adjacent
steps in `S^(k)` (plus `det2 e_k S ≠ 0`), if the stretched `m`-gon `S^(k)` is NOT simple, then
at most `m - 2` (`= n - 3`) of the `m` gaps `Q^(0), …, Q^(m-1)` are simple. -/
theorem fiber_card_le_sub_two_of_not_isSimpleStretch {m : ℕ} (e : Fin m → Plane)
    (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 4 ≤ m) (k : ℕ)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0)
    (hdet_kS : det2 (periodicStep e (by omega) k) (periodSum e) ≠ 0)
    (hdet_adj : ∀ r : Fin m, r.val + 2 < m →
      det2 (periodicStep e (by omega) (k + 1 + r.val))
        (periodicStep e (by omega) (k + 1 + (r.val + 1))) ≠ 0)
    (hdet_Y1 : det2 (periodicStep e (by omega) (k + m - 1))
      (periodicStep e (by omega) k - periodSum e) ≠ 0)
    (hdet_Y2 : det2 (periodicStep e (by omega) k - periodSum e)
      (periodicStep e (by omega) (k + 1)) ≠ 0)
    {kMin kMax : ℕ} (hkMin : kMin < m) (hkMax : kMax < m) (hne_ext : kMin ≠ kMax)
    (hMin : ∀ j, j < m → j ≠ kMin →
      det2 (periodSum e) (liftVert e (by omega) kMin) <
        det2 (periodSum e) (liftVert e (by omega) j))
    (hMax : ∀ j, j < m → j ≠ kMax →
      det2 (periodSum e) (liftVert e (by omega) j) <
        det2 (periodSum e) (liftVert e (by omega) kMax))
    (hnot : ¬ IsSimpleStretch e (by omega) k he hY) :
    letI : DecidablePred (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val) :=
      Classical.decPred _
    (Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val)).card ≤ m - 2 := by
  classical
  have hm0 : 0 < m := by omega
  set S_fin := Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS hm0 r.val)
  have hgap_mod : ∀ r, IsSimpleGap e he hS hm0 (r % m) ↔ IsSimpleGap e he hS hm0 r := by
    intro r
    have hperm : insertPerm hm0 (r % m) = insertPerm hm0 r := by
      ext i
      by_cases hi : i.val < m
      · have h1 : (insertPerm hm0 (r % m) i).val = (r % m + i.val) % m := by simp [insertPerm, hi]
        have h2 : (insertPerm hm0 r i).val = (r + i.val) % m := by simp [insertPerm, hi]
        rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hil; simp [insertPerm]
    simp [IsSimpleGap, hperm]
  have htwo_bad : ∀ a b : ℕ, a < m → b < m → a ≠ b →
      ¬ IsSimpleGap e he hS hm0 a → ¬ IsSimpleGap e he hS hm0 b → S_fin.card ≤ m - 2 := by
    intro a b ha hb hab hna hnb
    let fa : Fin m := ⟨a, ha⟩
    let fb : Fin m := ⟨b, hb⟩
    have hfab : fa ≠ fb := fun h => hab (congrArg Fin.val h)
    have hsub : S_fin ⊆ (Finset.univ.erase fa).erase fb := by
      intro r hr
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => hnb (by simpa [S_fin, fb, h] using hr),
        fun h => hna (by simpa [S_fin, fa, h] using hr), Finset.mem_univ r⟩
    calc S_fin.card ≤ ((Finset.univ.erase fa).erase fb).card := Finset.card_le_card hsub
      _ = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
  have hk_ne_k1 : k % m ≠ (k + 1) % m := by
    simpa using add_mod_ne_of_lt (k := k) (a := 0) (b := 1) hm0 (by omega) (by omega)
  rcases not_isSimpleStretch_cases e hm k he hY hdet_adj hdet_Y1 hdet_Y2 hnot with
    ⟨i, j, hi1, hij, hj, hinter⟩ | ⟨i, hi1, hi2, hinter⟩
  · -- Case 1: two non-adjacent edges of `Γ_k` intersect → both `Q^(k)` and `Q^(k+1)` fail
    have hbad_k : ¬ IsSimpleGap e he hS hm0 (k % m) := by
      rw [hgap_mod]; intro h
      exact hinter (disjoint_liftEdge_of_isSimpleGap e he hS (by omega) h
        (i := i) (j := j) (by omega) (by omega) (by omega))
    have hbad_k1 : ¬ IsSimpleGap e he hS hm0 ((k + 1) % m) := by
      rw [hgap_mod]; intro h
      have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) h
        (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega)
      rw [show k + 1 + (i - 1) = k + i by omega, show k + 1 + (j - 1) = k + j by omega] at hd
      exact hinter hd
    exact htwo_bad (k % m) ((k + 1) % m) (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0)
      hk_ne_k1 hbad_k hbad_k1
  · -- Case 2: `Y_k` intersects `E_{k+i}` (`2 ≤ i ≤ m - 2`)
    by_contra hgt
    have hcard_le : S_fin.card ≤ m - 1 :=
      (fiber_card_le_and_dichotomy e he hS (by omega) hkMin hkMax hne_ext hMin hMax).1
    have hcard_eq : S_fin.card = m - 1 := by omega
    have huniq_bad : ∀ a b : ℕ, a < m → b < m →
        ¬ IsSimpleGap e he hS hm0 a → ¬ IsSimpleGap e he hS hm0 b → a = b := by
      intro a b ha hb hna hnb
      by_contra hab
      exact hgt (htwo_bad a b ha hb hab hna hnb)
    have hbad_is_ext : ∀ r : ℕ, ¬ IsSimpleGap e he hS hm0 r →
        r % m = kMin ∨ r % m = kMax := by
      intro r hbad
      have hbad' : ¬ IsSimpleGap e he hS hm0 (r % m) := by rwa [hgap_mod]
      by_contra hneither
      push Not at hneither
      have hMin_simp : IsSimpleGap e he hS hm0 kMin := by
        by_contra hb; exact hneither.1 (huniq_bad _ _ (Nat.mod_lt _ hm0) hkMin hbad' hb)
      have hMax_simp : IsSimpleGap e he hS hm0 kMax := by
        by_contra hb; exact hneither.2 (huniq_bad _ _ (Nat.mod_lt _ hm0) hkMax hbad' hb)
      have h2 : S_fin.card = 2 :=
        (fiber_card_le_and_dichotomy e he hS (by omega) hkMin hkMax hne_ext hMin hMax).2
          hMin_simp hMax_simp
      omega
    -- 1. `Disjoint E_{k+i} E_k` and `Disjoint E_{k+i} X_k`
    have hEk_Xk : Disjoint (liftEdge e hm0 (k + i)) (liftEdge e hm0 k) ∧
        Disjoint (liftEdge e hm0 (k + i)) (chord e hm0 k) := by
      by_cases hSk : IsSimpleGap e he hS hm0 k
      · exact ⟨(disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk
            (i := 0) (j := i) (by omega) (by omega) (by omega)).symm,
          disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSk (by omega) (by omega)⟩
      · have hSkm1 : IsSimpleGap e he hS hm0 (k + (m - 1)) := by
          rw [← hgap_mod]
          by_contra hbad
          exact add_mod_ne_of_lt (k := k) (a := 0) (b := m - 1) hm0 (by omega) (by omega)
            (huniq_bad _ _ (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (by rwa [hgap_mod]) hbad)
        have hEk : Disjoint (liftEdge e hm0 (k + i)) (liftEdge e hm0 k) := by
          have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSkm1
            (i := 1) (j := i + 1) (by omega) (by omega) (by omega)
          rw [show k + (m - 1) + 1 = k + m by omega,
            show k + (m - 1) + (i + 1) = (k + i) + m by omega,
            liftEdge_add_m, liftEdge_add_m,
            Set.disjoint_image_iff (add_left_injective _)] at hd
          exact hd.symm
        have hXk : Disjoint (liftEdge e hm0 (k + i)) (chord e hm0 k) := by
          apply disjoint_chord_of_extremum e hm (by omega) (by omega)
          rcases hbad_is_ext k hSk with heq | heq
          · left; rw [heq]; exact hMin
          · right; rw [heq]; exact hMax
        exact ⟨hEk, hXk⟩
    -- 2. `Disjoint E_{k+i} E_{k+m}` and `Disjoint E_{k+i} X_{k+1}`
    have hEkm_Xk1 : Disjoint (liftEdge e hm0 (k + i)) (liftEdge e hm0 (k + m)) ∧
        Disjoint (liftEdge e hm0 (k + i)) (chord e hm0 (k + 1)) := by
      by_cases hSk1 : IsSimpleGap e he hS hm0 (k + 1)
      · have hEkm : Disjoint (liftEdge e hm0 (k + i)) (liftEdge e hm0 (k + m)) := by
          have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk1
            (i := i - 1) (j := m - 1) (by omega) (by omega) (by omega)
          rwa [show k + 1 + (i - 1) = k + i by omega,
            show k + 1 + (m - 1) = k + m by omega] at hd
        have hXk1 : Disjoint (liftEdge e hm0 (k + i)) (chord e hm0 (k + 1)) := by
          have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSk1
            (i := i - 1) (by omega) (by omega)
          rwa [show k + 1 + (i - 1) = k + i by omega] at hd
        exact ⟨hEkm, hXk1⟩
      · have hSk2 : IsSimpleGap e he hS hm0 (k + 2) := by
          rw [← hgap_mod]
          by_contra hbad
          exact add_mod_ne_of_lt (k := k) (a := 1) (b := 2) (by omega) (by omega) (by omega)
            (huniq_bad _ _ (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (by rwa [hgap_mod]) hbad)
        have hEkm : Disjoint (liftEdge e hm0 (k + i)) (liftEdge e hm0 (k + m)) := by
          have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk2
            (i := i - 2) (j := m - 2) (by omega) (by omega) (by omega)
          rwa [show k + 2 + (i - 2) = k + i by omega,
            show k + 2 + (m - 2) = k + m by omega] at hd
        have hXk1 : Disjoint (liftEdge e hm0 (k + i)) (chord e hm0 (k + 1)) := by
          have hd := disjoint_chord_of_extremum e hm (k := k + 1) (i := i - 1)
            (by omega) (by omega) (by
              rcases hbad_is_ext (k + 1) hSk1 with heq | heq
              · left; rw [heq]; exact hMin
              · right; rw [heq]; exact hMax)
          rwa [show k + 1 + (i - 1) = k + i by omega] at hd
        exact ⟨hEkm, hXk1⟩
    -- 3. Both endpoints `P_{k+i}, P_{k+i+1}` lie in `int(Π_k)`
    obtain ⟨hPi_int, hPi1_int⟩ := endpoints_mem_paraInt_of_inter_diag e hm0 hdet_kS hinter
      hEk_Xk.1 hEkm_Xk1.2 hEkm_Xk1.1 hEk_Xk.2
    -- 4. By the Parallelogram Interior Lemma, BOTH `Q^(k+i)` AND `Q^(k+i+1)` fail
    have hbad_i : ¬ IsSimpleGap e he hS hm0 ((k + i) % m) := by
      rw [hgap_mod]; intro h
      have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) h
        (i := m - i) (by omega) (by omega)
      rw [show k + i + (m - i) = k + m by omega] at hd
      exact paraInt_chord_inter_edge e hm0 hPi_int hd.symm
    have hbad_i1 : ¬ IsSimpleGap e he hS hm0 ((k + (i + 1)) % m) := by
      rw [hgap_mod]; intro h
      have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) h
        (i := m - (i + 1)) (by omega) (by omega)
      rw [show k + (i + 1) + (m - (i + 1)) = k + m by omega] at hd
      have hPi1' : liftVert e hm0 (k + (i + 1)) ∈ paraInt e hm0 k := by
        rwa [show k + (i + 1) = k + i + 1 by omega]
      exact paraInt_chord_inter_edge e hm0 hPi1' hd.symm
    exact add_mod_ne_of_lt (k := k) (a := i) (b := i + 1) (by omega) (by omega) (by omega)
      (huniq_bad _ _ (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) hbad_i hbad_i1)

/-- **Theorem 2 (Contrapositive Form)**: if `f_x(C) = m - 1` (`= n - 2`, the maximum possible),
then `S^(k)` is simple. -/
theorem isSimpleStretch_of_fiber_card_eq {m : ℕ} (e : Fin m → Plane)
    (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 4 ≤ m) (k : ℕ)
    (hY : periodicStep e (by omega) k - periodSum e ≠ 0)
    (hdet_kS : det2 (periodicStep e (by omega) k) (periodSum e) ≠ 0)
    (hdet_adj : ∀ r : Fin m, r.val + 2 < m →
      det2 (periodicStep e (by omega) (k + 1 + r.val))
        (periodicStep e (by omega) (k + 1 + (r.val + 1))) ≠ 0)
    (hdet_Y1 : det2 (periodicStep e (by omega) (k + m - 1))
      (periodicStep e (by omega) k - periodSum e) ≠ 0)
    (hdet_Y2 : det2 (periodicStep e (by omega) k - periodSum e)
      (periodicStep e (by omega) (k + 1)) ≠ 0)
    {kMin kMax : ℕ} (hkMin : kMin < m) (hkMax : kMax < m) (hne_ext : kMin ≠ kMax)
    (hMin : ∀ j, j < m → j ≠ kMin →
      det2 (periodSum e) (liftVert e (by omega) kMin) <
        det2 (periodSum e) (liftVert e (by omega) j))
    (hMax : ∀ j, j < m → j ≠ kMax →
      det2 (periodSum e) (liftVert e (by omega) j) <
        det2 (periodSum e) (liftVert e (by omega) kMax))
    (hcard : letI : DecidablePred (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val) :=
        Classical.decPred _
      (Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val)).card = m - 1) :
    IsSimpleStretch e (by omega) k he hY := by
  by_contra hnot
  have hle := fiber_card_le_sub_two_of_not_isSimpleStretch e he hS hm k hY hdet_kS hdet_adj
    hdet_Y1 hdet_Y2 hkMin hkMax hne_ext hMin hMax hnot
  omega

end Fiber

end Rwd
