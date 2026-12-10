/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.NonSimpleFiber

/-!
# Adjacency Implication Lemma (`n ≥ 5`, JCT-Free)

This module proves **Lemma 1** of the `f_x = n - 3` Fiber Theorem (valid for all `m ≥ 4`,
`n = m + 1 ≥ 5`, arbitrary depth, arbitrary planar directions and weights, 100% JCT-free):

- `fiber_card_le_two_of_adj_simple_not_stretch`: if `Q^(k)` and `Q^(k + 1)` are BOTH simple
  while the stretched `m`-gon `S^(k)` fails to be simple, then every interior vertex
  `P_{k+2}, …, P_{k+m-1}` lies in `paraInt e hm k`, so by `paraInt_chord_inter_edge` every gap
  `Q^(k+2), …, Q^(k+m-1)` fails, forcing `f_x(C) ≤ 2`.
- `isSimpleStretch_of_adj_simple`: contrapositively, whenever `f_x(C) ≥ 3`,
  `(IsSimpleGap k ∧ IsSimpleGap (k + 1)) → IsSimpleStretch k`.
-/

@[expose] public section

namespace Rwd

namespace Fiber

/-- Propagation lemma: if a segment `closedSeg u v` is disjoint from all 4 boundary edges of `Π_k`
and `u ∈ paraInt e hm k`, then `v ∈ paraInt e hm k`. -/
private lemma mem_paraInt_of_seg_disjoint_bdry {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) {k : ℕ}
    (hdet : det2 (periodicStep e hm k) (periodSum e) ≠ 0)
    {u v : Plane} (hu : u ∈ paraInt e hm k)
    (hEk : Disjoint (closedSeg u v) (liftEdge e hm k))
    (hXk1 : Disjoint (closedSeg u v) (chord e hm (k + 1)))
    (hEkm : Disjoint (closedSeg u v) (liftEdge e hm (k + m)))
    (hXk : Disjoint (closedSeg u v) (chord e hm k)) :
    v ∈ paraInt e hm k := by
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 (periodicStep e hm k) (periodSum e) hdet
  rcases hu with ⟨a, b, ha, hb, hu_eq⟩
  have hAu : A.symm (u - liftVert e hm k) = (a, b) := by
    apply A.injective
    rw [A.apply_symm_apply, linearEquivOfDet2_apply, hu_eq]
    abel
  set cv := A.symm (v - liftVert e hm k)
  have hcv_in : 0 < cv.1 ∧ cv.1 < 1 ∧ 0 < cv.2 ∧ cv.2 < 1 := by
    by_contra hout
    -- Find minimum positive exit time `t ∈ (0, 1]` from `(a, b) ∈ (0, 1)²` to `cv ∉ (0, 1)²`
    let t1 : ℝ := if cv.1 ≤ 0 then a / (a - cv.1) else 2
    let t2 : ℝ := if 1 ≤ cv.1 then (1 - a) / (cv.1 - a) else 2
    let t3 : ℝ := if cv.2 ≤ 0 then b / (b - cv.2) else 2
    let t4 : ℝ := if 1 ≤ cv.2 then (1 - b) / (cv.2 - b) else 2
    let t : ℝ := min (min t1 t2) (min t3 t4)
    have ht1_pos : 0 < t1 := by
      dsimp [t1]; split_ifs with h
      · exact div_pos ha.1 (sub_pos.mpr (lt_of_le_of_lt h ha.1))
      · norm_num
    have ht2_pos : 0 < t2 := by
      dsimp [t2]; split_ifs with h
      · exact div_pos (by linarith [ha.2]) (by linarith [ha.2])
      · norm_num
    have ht3_pos : 0 < t3 := by
      dsimp [t3]; split_ifs with h
      · exact div_pos hb.1 (sub_pos.mpr (lt_of_le_of_lt h hb.1))
      · norm_num
    have ht4_pos : 0 < t4 := by
      dsimp [t4]; split_ifs with h
      · exact div_pos (by linarith [hb.2]) (by linarith [hb.2])
      · norm_num
    have ht_pos : 0 < t := lt_min (lt_min ht1_pos ht2_pos) (lt_min ht3_pos ht4_pos)
    have ht_le_t1 : t ≤ t1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have ht_le_t2 : t ≤ t2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_le_t3 : t ≤ t3 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_le_t4 : t ≤ t4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have ht_le1 : t ≤ 1 := by
      have hcase : cv.1 ≤ 0 ∨ 1 ≤ cv.1 ∨ cv.2 ≤ 0 ∨ 1 ≤ cv.2 := by
        by_contra h; push Not at h; exact hout ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      rcases hcase with h | h | h | h
      · refine le_trans ht_le_t1 ?_
        dsimp [t1]; simp only [h, ↓reduceIte]
        exact (div_le_one (sub_pos.mpr (lt_of_le_of_lt h ha.1))).mpr (by linarith)
      · refine le_trans ht_le_t2 ?_
        dsimp [t2]; simp only [h, ↓reduceIte]
        exact (div_le_one (by linarith [ha.2])).mpr (by linarith)
      · refine le_trans ht_le_t3 ?_
        dsimp [t3]; simp only [h, ↓reduceIte]
        exact (div_le_one (sub_pos.mpr (lt_of_le_of_lt h hb.1))).mpr (by linarith)
      · refine le_trans ht_le_t4 ?_
        dsimp [t4]; simp only [h, ↓reduceIte]
        exact (div_le_one (by linarith [hb.2])).mpr (by linarith)
    let p : Plane := u + t • (v - u)
    have hp_uv : p ∈ closedSeg u v := ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
    have hAp : A.symm (p - liftVert e hm k) = (a + t * (cv.1 - a), b + t * (cv.2 - b)) := by
      have hlin : p - liftVert e hm k =
          (1 - t) • (u - liftVert e hm k) + t • (v - liftVert e hm k) := by
        dsimp [p]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hlin, map_add, map_smul, map_smul, hAu]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    set x : ℝ := a + t * (cv.1 - a)
    set y : ℝ := b + t * (cv.2 - b)
    have hx0 : 0 ≤ x := by
      by_cases h : cv.1 ≤ 0
      · have hle : t ≤ a / (a - cv.1) := by simpa [t1, h] using ht_le_t1
        have hmul : t * (a - cv.1) ≤ a := (le_div_iff₀ (by linarith [ha.1])).mp hle
        dsimp [x]; linarith
      · dsimp [x]; nlinarith [ht_pos.le, ht_le1, ha.1]
    have hx1 : x ≤ 1 := by
      by_cases h : 1 ≤ cv.1
      · have hle : t ≤ (1 - a) / (cv.1 - a) := by simpa [t2, h] using ht_le_t2
        have hmul : t * (cv.1 - a) ≤ 1 - a := (le_div_iff₀ (by linarith [ha.2])).mp hle
        dsimp [x]; linarith
      · dsimp [x]; nlinarith [ht_pos.le, ht_le1, ha.2]
    have hy0 : 0 ≤ y := by
      by_cases h : cv.2 ≤ 0
      · have hle : t ≤ b / (b - cv.2) := by simpa [t3, h] using ht_le_t3
        have hmul : t * (b - cv.2) ≤ b := (le_div_iff₀ (by linarith [hb.1])).mp hle
        dsimp [y]; linarith
      · dsimp [y]; nlinarith [ht_pos.le, ht_le1, hb.1]
    have hy1 : y ≤ 1 := by
      by_cases h : 1 ≤ cv.2
      · have hle : t ≤ (1 - b) / (cv.2 - b) := by simpa [t4, h] using ht_le_t4
        have hmul : t * (cv.2 - b) ≤ 1 - b := (le_div_iff₀ (by linarith [hb.2])).mp hle
        dsimp [y]; linarith
      · dsimp [y]; nlinarith [ht_pos.le, ht_le1, hb.2]
    have hp_eq : p = liftVert e hm k + x • periodicStep e hm k + y • periodSum e := by
      have hA : A (x, y) = p - liftVert e hm k := by rw [← hAp, A.apply_symm_apply]
      have hA' : x • periodicStep e hm k + y • periodSum e = p - liftVert e hm k := hA
      have h1 := congrArg Prod.fst hA'
      have h2 := congrArg Prod.snd hA'
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    have hmin_eq : t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 := by
      rcases min_choice (min t1 t2) (min t3 t4) with h | h
      · rcases min_choice t1 t2 with h1 | h1
        · exact Or.inl (h.trans h1)
        · exact Or.inr (Or.inl (h.trans h1))
      · rcases min_choice t3 t4 with h2 | h2
        · exact Or.inr (Or.inr (Or.inl (h.trans h2)))
        · exact Or.inr (Or.inr (Or.inr (h.trans h2)))
    rcases hmin_eq with h | h | h | h
    · have hc : cv.1 ≤ 0 := by
        by_contra h'; dsimp [t1] at h; simp only [h', ↓reduceIte] at h; linarith
      have ht_eq : t = a / (a - cv.1) := by dsimp [t1] at h; simpa [hc] using h
      have hx_eq : x = 0 := by
        dsimp [x]; rw [ht_eq]; field_simp [(by linarith [ha.1] : a - cv.1 ≠ 0)]; ring
      have hmem : p ∈ chord e hm k := by
        refine ⟨1 - y, ⟨by linarith, by linarith⟩, ?_⟩
        rw [liftVert_add_m, hp_eq, hx_eq, zero_smul, add_zero]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact Set.disjoint_left.mp hXk hp_uv hmem
    · have hc : 1 ≤ cv.1 := by
        by_contra h'; dsimp [t2] at h; simp only [h', ↓reduceIte] at h; linarith
      have ht_eq : t = (1 - a) / (cv.1 - a) := by dsimp [t2] at h; simpa [hc] using h
      have hx_eq : x = 1 := by
        dsimp [x]; rw [ht_eq]; field_simp [(by linarith [ha.2] : cv.1 - a ≠ 0)]; ring
      have hmem : p ∈ chord e hm (k + 1) := by
        refine ⟨1 - y, ⟨by linarith, by linarith⟩, ?_⟩
        rw [liftVert_add_m, liftVert_succ, hp_eq, hx_eq, one_smul]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact Set.disjoint_left.mp hXk1 hp_uv hmem
    · have hd : cv.2 ≤ 0 := by
        by_contra h'; dsimp [t3] at h; simp only [h', ↓reduceIte] at h; linarith
      have ht_eq : t = b / (b - cv.2) := by dsimp [t3] at h; simpa [hd] using h
      have hy_eq : y = 0 := by
        dsimp [y]; rw [ht_eq]; field_simp [(by linarith [hb.1] : b - cv.2 ≠ 0)]; ring
      have hmem : p ∈ liftEdge e hm k := by
        refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
        rw [liftVert_succ, hp_eq, hy_eq, zero_smul, add_zero]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact Set.disjoint_left.mp hEk hp_uv hmem
    · have hd : 1 ≤ cv.2 := by
        by_contra h'; dsimp [t4] at h; simp only [h', ↓reduceIte] at h; linarith
      have ht_eq : t = (1 - b) / (cv.2 - b) := by dsimp [t4] at h; simpa [hd] using h
      have hy_eq : y = 1 := by
        dsimp [y]; rw [ht_eq]; field_simp [(by linarith [hb.2] : cv.2 - b ≠ 0)]; ring
      have hmem : p ∈ liftEdge e hm (k + m) := by
        refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
        rw [liftVert_succ, liftVert_add_m, periodicStep_add_m, hp_eq, hy_eq, one_smul]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact Set.disjoint_left.mp hEkm hp_uv hmem
  refine ⟨cv.1, cv.2, ⟨hcv_in.1, hcv_in.2.1⟩, ⟨hcv_in.2.2.1, hcv_in.2.2.2⟩, ?_⟩
  have hA : A cv = v - liftVert e hm k := A.apply_symm_apply _
  have hA' : cv.1 • periodicStep e hm k + cv.2 • periodSum e = v - liftVert e hm k := hA
  have h1 := congrArg Prod.fst hA'
  have h2 := congrArg Prod.snd hA'
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> linarith

/-- **Adjacency Implication Lemma (Contrapositive Form, `m ≥ 4`, JCT-Free)**:
if `Q^(k)` and `Q^(k + 1)` are BOTH simple while `S^(k)` fails to be simple, then every gap
`r ∉ {k % m, (k + 1) % m}` fails, so `f_x(C) ≤ 2`. -/
theorem fiber_card_le_two_of_adj_simple_not_stretch {m : ℕ} (e : Fin m → Plane)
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
    (hSk : IsSimpleGap e he hS (by omega) k)
    (hSk1 : IsSimpleGap e he hS (by omega) (k + 1))
    (hnot : ¬ IsSimpleStretch e (by omega) k he hY) :
    letI : DecidablePred (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val) :=
      Classical.decPred _
    (Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val)).card ≤ 2 := by
  classical
  have hm0 : 0 < m := by omega
  rcases not_isSimpleStretch_cases e hm k he hY hdet_adj hdet_Y1 hdet_Y2 hnot with
    ⟨i, j, hi1, hij, hj, hinter⟩ | ⟨i, hi1, hi2, hinter⟩
  · -- Impossible: `Q^(k)` is simple, so `E_{k+i}, E_{k+j}` are disjoint!
    exact (hinter (disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk
      (i := i) (j := j) (by omega) (by omega) (by omega))).elim
  · -- Every edge `E_{k+r}` (`2 ≤ r ≤ m - 2`) is disjoint from all 4 boundary edges of `Π_k`
    have hbdry : ∀ r, 2 ≤ r → r ≤ m - 2 →
        Disjoint (liftEdge e hm0 (k + r)) (liftEdge e hm0 k) ∧
        Disjoint (liftEdge e hm0 (k + r)) (chord e hm0 (k + 1)) ∧
        Disjoint (liftEdge e hm0 (k + r)) (liftEdge e hm0 (k + m)) ∧
        Disjoint (liftEdge e hm0 (k + r)) (chord e hm0 k) := by
      intro r hr1 hr2
      refine ⟨(disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk
          (i := 0) (j := r) (by omega) (by omega) (by omega)).symm,
        ?_, ?_,
        disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSk (by omega) (by omega)⟩
      · have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSk1
          (i := r - 1) (by omega) (by omega)
        rwa [show k + 1 + (r - 1) = k + r by omega] at hd
      · have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hSk1
          (i := r - 1) (j := m - 1) (by omega) (by omega) (by omega)
        rwa [show k + 1 + (r - 1) = k + r by omega,
          show k + 1 + (m - 1) = k + m by omega] at hd
    -- `P_{k+i} ∈ int(Π_k)`
    obtain ⟨hPi_int, _⟩ := endpoints_mem_paraInt_of_inter_diag e hm0 hdet_kS hinter
      (hbdry i hi1 hi2).1 (hbdry i hi1 hi2).2.1 (hbdry i hi1 hi2).2.2.1 (hbdry i hi1 hi2).2.2.2
    -- Propagate forward to `P_{k+r}` for `i ≤ r ≤ m - 1`
    have hfwd : ∀ d, i + d ≤ m - 1 → liftVert e hm0 (k + (i + d)) ∈ paraInt e hm0 k := by
      intro d hd
      induction d with
      | zero => simpa using hPi_int
      | succ d ih =>
        have hprev := ih (by omega)
        have hb := hbdry (i + d) (by omega) (by omega)
        have hseg : liftEdge e hm0 (k + (i + d)) =
            closedSeg (liftVert e hm0 (k + (i + d))) (liftVert e hm0 (k + (i + (d + 1)))) := by
          unfold liftEdge; rfl
        rw [hseg] at hb
        exact mem_paraInt_of_seg_disjoint_bdry e hm0 hdet_kS hprev hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    -- Propagate backward to `P_{k+r}` for `2 ≤ r ≤ i`
    have hbwd : ∀ d, d ≤ i - 2 → liftVert e hm0 (k + (i - d)) ∈ paraInt e hm0 k := by
      intro d hd
      induction d with
      | zero => simpa using hPi_int
      | succ d ih =>
        have hprev := ih (by omega)
        have hb := hbdry (i - (d + 1)) (by omega) (by omega)
        have hseg : liftEdge e hm0 (k + (i - (d + 1))) =
            closedSeg (liftVert e hm0 (k + (i - d))) (liftVert e hm0 (k + (i - (d + 1)))) := by
          rw [closedSeg_symm]; unfold liftEdge
          rw [show k + (i - (d + 1)) + 1 = k + (i - d) by omega]
        rw [hseg] at hb
        exact mem_paraInt_of_seg_disjoint_bdry e hm0 hdet_kS hprev hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    -- Every `P_{k+r}` (`2 ≤ r ≤ m - 1`) lies in `int(Π_k)`, killing `Q^(k+r)`!
    have hall_bad : ∀ r, 2 ≤ r → r ≤ m - 1 → ¬ IsSimpleGap e he hS hm0 (k + r) := by
      intro r hr1 hr2 hSr
      have hPr : liftVert e hm0 (k + r) ∈ paraInt e hm0 k := by
        by_cases hle : i ≤ r
        · have := hfwd (r - i) (by omega)
          rwa [show i + (r - i) = r by omega] at this
        · have := hbwd (i - r) (by omega)
          rwa [show i - (i - r) = r by omega] at this
      have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSr
        (i := m - r) (by omega) (by omega)
      rw [show k + r + (m - r) = k + m by omega] at hd
      exact paraInt_chord_inter_edge e hm0 hPr hd.symm
    -- Every simple gap in `Fin m` must be `k % m` or `(k + 1) % m`
    have hgap_mod : ∀ r, IsSimpleGap e he hS hm0 (r % m) ↔ IsSimpleGap e he hS hm0 r := by
      intro r
      have hperm : insertPerm hm0 (r % m) = insertPerm hm0 r := by
        ext x
        by_cases hx : x.val < m
        · have h1 : (insertPerm hm0 (r % m) x).val = (r % m + x.val) % m := by simp [insertPerm, hx]
          have h2 : (insertPerm hm0 r x).val = (r + x.val) % m := by simp [insertPerm, hx]
          rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        · have hxl : x = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hxl; simp [insertPerm]
      simp [IsSimpleGap, hperm]
    let fk : Fin m := ⟨k % m, Nat.mod_lt _ hm0⟩
    let fk1 : Fin m := ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩
    have hsub :
        Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS hm0 r.val) ⊆ {fk, fk1} := by
      intro r hr
      rw [Finset.mem_filter] at hr
      let d : ℕ := (r.val + m - k % m) % m
      have hd_lt : d < m := Nat.mod_lt _ hm0
      have hd_mod : (k + d) % m = r.val := by
        dsimp [d]
        have hkm : k % m < m := Nat.mod_lt k hm0
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : (k + (r.val + m - k % m)) % m = (k % m + (r.val + m - k % m)) % m := by
          calc (k + (r.val + m - k % m)) % m
              = (k % m + (r.val + m - k % m) % m) % m := Nat.add_mod _ _ _
            _ = (k % m % m + (r.val + m - k % m) % m) % m := by rw [Nat.mod_mod k m]
            _ = (k % m + (r.val + m - k % m)) % m := (Nat.add_mod _ _ _).symm
        rw [h1, show k % m + (r.val + m - k % m) = r.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      by_cases hd0 : d = 0
      · rw [Finset.mem_insert]; left; apply Fin.ext
        simpa [fk, hd0] using hd_mod.symm
      · by_cases hd1 : d = 1
        · rw [Finset.mem_insert, Finset.mem_singleton]; right; apply Fin.ext
          simpa [fk1, hd1] using hd_mod.symm
        · exfalso
          apply hall_bad d (by omega) (by omega)
          rw [← hgap_mod, hd_mod]
          exact hr.2
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

/-- **Adjacency Implication Lemma (`m ≥ 4`, `n ≥ 5`, JCT-Free)**:
whenever `f_x(C) ≥ 3`, if both `Q^(k)` and `Q^(k + 1)` are simple, then `S^(k)` is simple. -/
theorem isSimpleStretch_of_adj_simple {m : ℕ} (e : Fin m → Plane)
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
    (hcard : letI : DecidablePred (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val) :=
        Classical.decPred _
      3 ≤ (Finset.univ.filter (fun r : Fin m => IsSimpleGap e he hS (by omega) r.val)).card)
    (hSk : IsSimpleGap e he hS (by omega) k)
    (hSk1 : IsSimpleGap e he hS (by omega) (k + 1)) :
    IsSimpleStretch e (by omega) k he hY := by
  by_contra hnot
  have hle := fiber_card_le_two_of_adj_simple_not_stretch e he hS hm k hY hdet_kS hdet_adj
    hdet_Y1 hdet_Y2 hSk hSk1 hnot
  omega

end Fiber

end Rwd
