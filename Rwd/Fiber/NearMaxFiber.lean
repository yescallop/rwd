/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.AdjacencyImplication

/-!
# Theorem 3 (Step 3 & Adjacent-Bad-Gap Closure): `f_x = n - 3 → g_x ∈ {n - 3, n - 2}` (`n ≥ 6`)

This module proves the **5-line determinant exclusion** (`triangle_interior_contradiction`) and
**Theorem 3 Step 3** (`not_both_outer_stretches_fail`) for adjacent bad gaps `{1, 2}` with shared
distance-`(m - 2)` crossing `E_2 ∩ E_m ≠ ∅` (`m ≥ 5`, `n = m + 1 ≥ 6`, arbitrary depth, arbitrary
planar directions and weights, 100% JCT-free):

1. `triangle_interior_contradiction`: pure 5-line linear-algebra lemma showing that
   `P_2 ∈ lowerTriInt e hm 0`, `P_{m+1} ∈ upperTriInt e hm 2`, and `E_2 ∩ E_m ≠ ∅` are mutually
   inconsistent (`(1 - t) u' v + t (b - c v) < u'`).
2. `exists_endpoint_mem_lowerTriInt` & `exists_endpoint_mem_upperTriInt`: if an edge `[u, v]`
   intersects `Y_k` at an interior point (`u, v ∉ Y_k`) while avoiding the two legs of the lower
   (resp. upper) triangle of `Π_k`, then one of `u, v` lies in the open interior of that triangle.
3. `not_both_outer_stretches_fail`: when `Q^(r)` is simple for all `r ∉ {1, 2} (mod m)` and
   `E_2 ∩ E_m ≠ ∅`, `S^(0)` and `S^(2)` cannot BOTH fail to be simple.
-/

@[expose] public section

namespace Rwd

namespace Fiber

/-- Open lower triangle `int(△(P_k, P_{k+1}, P_{k+m}))`: `u, v > 0`, `u + v < 1`. -/
def lowerTriInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (k : ℕ) : Set Plane :=
  {p | ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧
    p = liftVert e hm k + u • periodicStep e hm k + v • periodSum e}

/-- Open upper triangle `int(△(P_{k+1}, P_{k+m+1}, P_{k+m}))`: `u, v < 1`, `u + v > 1`. -/
def upperTriInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (k : ℕ) : Set Plane :=
  {p | ∃ u v : ℝ, u < 1 ∧ v < 1 ∧ 1 < u + v ∧
    p = liftVert e hm k + u • periodicStep e hm k + v • periodSum e}

lemma lowerTriInt_subset_paraInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (k : ℕ) :
    lowerTriInt e hm k ⊆ paraInt e hm k := by
  rintro p ⟨u, v, hu, hv, huv, rfl⟩
  exact ⟨u, v, ⟨hu, by linarith⟩, ⟨hv, by linarith⟩, rfl⟩

lemma upperTriInt_subset_paraInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (k : ℕ) :
    upperTriInt e hm k ⊆ paraInt e hm k := by
  rintro p ⟨u, v, hu, hv, huv, rfl⟩
  exact ⟨u, v, ⟨by linarith, hu⟩, ⟨by linarith, hv⟩, rfl⟩

/-- **5-Line Determinant Contradiction**: if `P_2 ∈ lowerTriInt e hm 0`,
`P_{m+1} ∈ upperTriInt e hm 2`, `det2 e_0 S ≠ 0`, and `E_2 ∩ E_m ≠ ∅`, then `False`. -/
theorem triangle_interior_contradiction {m : ℕ} (e : Fin m → Plane) (hm : 0 < m)
    (hdet : det2 (periodicStep e hm 0) (periodSum e) ≠ 0)
    (hP2 : liftVert e hm 2 ∈ lowerTriInt e hm 0)
    (hPm1 : liftVert e hm (m + 1) ∈ upperTriInt e hm 2)
    (hinter : ¬ Disjoint (liftEdge e hm 2) (liftEdge e hm m)) :
    False := by
  rcases hP2 with ⟨u, v, hu, hv, huv, hP2_eq⟩
  rcases hPm1 with ⟨u', v', hu', hv', huv', hPm1_eq⟩
  set b : ℝ := 1 - v'
  set c : ℝ := 1 - u'
  have hb_lt : b < u' := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  set e0 : Plane := periodicStep e hm 0
  set S : Plane := periodSum e
  set d : ℝ := det2 e0 S
  have hP0 : liftVert e hm 0 = 0 := liftVert_zero e hm
  have hP1 : liftVert e hm 1 = e0 := by rw [liftVert_succ, hP0, zero_add]
  have hPm1_lhs : liftVert e hm (m + 1) = e0 + S := by
    rw [show m + 1 = 1 + m by omega, liftVert_add_m, hP1]
  have hLP2 : det2 e0 (liftVert e hm 2) = v * d := by
    rw [hP2_eq, hP0, zero_add, det2_add_right, det2_smul_right, det2_smul_right, det2_self,
      mul_zero, zero_add]
  have hLP3 : u' * det2 e0 (liftVert e hm 3) = (b - c * v) * d := by
    have h3 : periodicStep e hm 2 = liftVert e hm 3 - liftVert e hm 2 := by
      rw [liftVert_succ]; abel
    have hdet_eq := congrArg (det2 e0) (hPm1_lhs.symm.trans hPm1_eq)
    rw [h3, det2_add_right, det2_self, zero_add, det2_add_right, det2_add_right,
      det2_smul_right, det2_smul_right, det2_sub_right, hLP2] at hdet_eq
    have hd_eq : det2 e0 S = d := rfl
    rw [hd_eq] at hdet_eq
    dsimp [b, c]
    nlinarith
  rw [Set.not_disjoint_iff] at hinter
  obtain ⟨q, ⟨t, ht, hq1⟩, ⟨s, hs, hq2⟩⟩ := hinter
  have hLq_Em : det2 e0 q = d := by
    have hPm_eq : liftVert e hm m = S := liftVert_m e hm
    have hstep_m : periodicStep e hm m = e0 := by
      have := periodicStep_add_m e hm 0
      simpa [e0] using this
    rw [← hq2, liftVert_succ, hPm_eq, hstep_m]
    have hsub : S + e0 - S = e0 := by abel
    rw [hsub, det2_add_right, det2_smul_right, det2_self, mul_zero, add_zero]
  have hLq_E2 : det2 e0 q = (1 - t) * (v * d) + t * det2 e0 (liftVert e hm 3) := by
    rw [← hq1, det2_add_right, det2_smul_right, det2_sub_right, hLP2]
    ring
  have hcomb : (u' - ((1 - t) * u' * v + t * (b - c * v))) * d = 0 := by
    have h1 : u' * det2 e0 q = (1 - t) * u' * (v * d) + t * (u' * det2 e0 (liftVert e hm 3)) := by
      rw [hLq_E2]; ring
    rw [hLq_Em, hLP3] at h1
    linarith
  have hzero : u' = (1 - t) * u' * v + t * (b - c * v) := by
    rcases mul_eq_zero.mp hcomb with h | h
    · linarith
    · exact (hdet h).elim
  have hu'_pos : 0 < u' := by linarith
  have hv_lt1 : v < 1 := by linarith
  have h1 : (1 - t) * u' * v ≤ (1 - t) * u' := by
    have h1t : 0 ≤ (1 - t) * u' := mul_nonneg (by linarith [ht.2]) hu'_pos.le
    nlinarith
  have h2 : b - c * v < u' := by nlinarith
  by_cases ht0 : t = 0
  · subst ht0; nlinarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    nlinarith

/-- If a segment `closedSeg u v` intersects `diagEdge e hm k` at an interior point (`u, v ∉ Y_k`),
is non-parallel to `Y_k`, and is disjoint from the two lower legs `E_k` and `X_k`, then one of
`u, v` lies in `lowerTriInt e hm k`. -/
lemma exists_endpoint_mem_lowerTriInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) {k : ℕ}
    (hdet_kS : det2 (periodicStep e hm k) (periodSum e) ≠ 0)
    {u v : Plane}
    (hdet_uvY : det2 (v - u) (liftVert e hm (k + 1) - liftVert e hm (k + m)) ≠ 0)
    (hu_not : u ∉ diagEdge e hm k) (hv_not : v ∉ diagEdge e hm k)
    (hinter : ¬ Disjoint (closedSeg u v) (diagEdge e hm k))
    (hEk : Disjoint (closedSeg u v) (liftEdge e hm k))
    (hXk : Disjoint (closedSeg u v) (chord e hm k)) :
    u ∈ lowerTriInt e hm k ∨ v ∈ lowerTriInt e hm k := by
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 (periodicStep e hm k) (periodSum e) hdet_kS
  rw [Set.not_disjoint_iff] at hinter
  obtain ⟨z0, hz_uv, hz_Y⟩ := hinter
  rcases hz_Y with ⟨s, hs, hzeqY⟩
  have hz_eq : z0 = liftVert e hm k + s • periodicStep e hm k + (1 - s) • periodSum e := by
    rw [← hzeqY, liftVert_add_m, liftVert_succ]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hAz : A.symm (z0 - liftVert e hm k) = (s, 1 - s) := by
    apply A.injective
    rw [A.apply_symm_apply, linearEquivOfDet2_apply, hz_eq]
    abel
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
    have hmem : z0 ∈ chord e hm k := by
      have : z0 = liftVert e hm (k + m) := by rw [← hzeqY]; simp [hs0]
      rw [this]; exact left_mem_closedSeg _ _
    exact Set.disjoint_left.mp hXk hz_uv hmem
  have hs_lt1 : s < 1 := by
    by_contra hge
    have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp hge)
    have hmem : z0 ∈ liftEdge e hm k := by
      have : z0 = liftVert e hm (k + 1) := by rw [← hzeqY]; simp [hs1]
      rw [this]; exact right_mem_closedSeg _ _
    exact Set.disjoint_left.mp hEk hz_uv hmem
  set cu := A.symm (u - liftVert e hm k)
  set cv := A.symm (v - liftVert e hm k)
  rcases hz_uv with ⟨tz, htz, hzequv⟩
  have htz_pos : 0 < tz := by
    by_contra hle
    have h0 : tz = 0 := le_antisymm (not_lt.mp hle) htz.1
    have hzu : u = z0 := by rw [← hzequv, h0]; simp
    exact hu_not (hzu ▸ ⟨s, hs, hzeqY⟩)
  have htz_lt1 : tz < 1 := by
    by_contra hge
    have h1 : tz = 1 := le_antisymm htz.2 (not_lt.mp hge)
    have hzv : v = z0 := by rw [← hzequv, h1]; simp
    exact hv_not (hzv ▸ ⟨s, hs, hzeqY⟩)
  have hlin_z : (1 - tz) * (cu.1 + cu.2) + tz * (cv.1 + cv.2) = 1 := by
    have h1 : A.symm (z0 - liftVert e hm k) = (1 - tz) • cu + tz • cv := by
      have hsub : z0 - liftVert e hm k =
          (1 - tz) • (u - liftVert e hm k) + tz • (v - liftVert e hm k) := by
        rw [← hzequv]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hsub, map_add, map_smul, map_smul]
    rw [hAz] at h1
    have hf := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hf hsnd
    linarith
  have hsum_ne : cu.1 + cu.2 ≠ cv.1 + cv.2 := by
    intro heq
    apply hdet_uvY
    have hY_vec : liftVert e hm (k + 1) - liftVert e hm (k + m) =
        periodicStep e hm k - periodSum e := by
      rw [liftVert_succ, liftVert_add_m]; abel
    have huv_vec : v - u = (cv.1 - cu.1) • periodicStep e hm k +
        (cv.2 - cu.2) • periodSum e := by
      have h1 : A (cv - cu) = v - u := by
        rw [map_sub, A.apply_symm_apply, A.apply_symm_apply]; abel
      rw [← h1, linearEquivOfDet2_apply]
      rfl
    rw [huv_vec, hY_vec, det2_add_left, det2_sub_right, det2_sub_right, det2_smul_left,
      det2_smul_left, det2_smul_left, det2_smul_left, det2_self, det2_self,
      det2_swap (periodSum e) (periodicStep e hm k)]
    have hcc : cv.1 - cu.1 = -(cv.2 - cu.2) := by linarith
    rw [hcc]; ring
  have hmem_tri : ∀ w : Plane, closedSeg z0 w ⊆ closedSeg u v →
      (A.symm (w - liftVert e hm k)).1 + (A.symm (w - liftVert e hm k)).2 < 1 →
      w ∈ lowerTriInt e hm k := by
    intro w hsub hw_sum
    set cw := A.symm (w - liftVert e hm k)
    have hpos : 0 < cw.1 ∧ 0 < cw.2 := by
      by_contra hout
      let t1 : ℝ := if cw.1 ≤ 0 then s / (s - cw.1) else 2
      let t2 : ℝ := if cw.2 ≤ 0 then (1 - s) / ((1 - s) - cw.2) else 2
      let t : ℝ := min t1 t2
      have ht1_pos : 0 < t1 := by
        dsimp [t1]; split_ifs with h
        · exact div_pos hs_pos (by linarith)
        · norm_num
      have ht2_pos : 0 < t2 := by
        dsimp [t2]; split_ifs with h
        · exact div_pos (by linarith) (by linarith)
        · norm_num
      have ht_pos : 0 < t := lt_min ht1_pos ht2_pos
      have ht_le_t1 : t ≤ t1 := min_le_left t1 t2
      have ht_le_t2 : t ≤ t2 := min_le_right t1 t2
      have ht_le1 : t ≤ 1 := by
        have hcase : cw.1 ≤ 0 ∨ cw.2 ≤ 0 := by
          by_contra h; push Not at h; exact hout h
        rcases hcase with h | h
        · refine le_trans ht_le_t1 ?_
          dsimp [t1]; simp only [h, ↓reduceIte]; exact (div_le_one (by linarith)).mpr (by linarith)
        · refine le_trans ht_le_t2 ?_
          dsimp [t2]; simp only [h, ↓reduceIte]; exact (div_le_one (by linarith)).mpr (by linarith)
      let p : Plane := z0 + t • (w - z0)
      have hp_uv : p ∈ closedSeg u v := hsub ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
      set x : ℝ := s + t * (cw.1 - s)
      set y : ℝ := (1 - s) + t * (cw.2 - (1 - s))
      have hAp : A.symm (p - liftVert e hm k) = (x, y) := by
        have hlin : p - liftVert e hm k =
            (1 - t) • (z0 - liftVert e hm k) + t • (w - liftVert e hm k) := by
          dsimp [p]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hlin, map_add, map_smul, map_smul, hAz]
        ext <;> simp only [x, y, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      have hx0 : 0 ≤ x := by
        by_cases h : cw.1 ≤ 0
        · have hle : t ≤ s / (s - cw.1) := by simpa [t1, h] using ht_le_t1
          have hmul : t * (s - cw.1) ≤ s := (le_div_iff₀ (by linarith)).mp hle
          dsimp [x]; linarith
        · dsimp [x]; nlinarith [ht_pos.le, ht_le1]
      have hy0 : 0 ≤ y := by
        by_cases h : cw.2 ≤ 0
        · have hle : t ≤ (1 - s) / ((1 - s) - cw.2) := by simpa [t2, h] using ht_le_t2
          have hmul : t * ((1 - s) - cw.2) ≤ 1 - s := (le_div_iff₀ (by linarith)).mp hle
          dsimp [y]; linarith
        · dsimp [y]; nlinarith [ht_pos.le, ht_le1]
      have hxy1 : x + y ≤ 1 := by dsimp [x, y]; nlinarith [ht_pos.le, hw_sum]
      have hp_eq : p = liftVert e hm k + x • periodicStep e hm k + y • periodSum e := by
        have hA : A (x, y) = p - liftVert e hm k := by rw [← hAp, A.apply_symm_apply]
        have hA' : x • periodicStep e hm k + y • periodSum e = p - liftVert e hm k := hA
        have h1 := congrArg Prod.fst hA'
        have h2 := congrArg Prod.snd hA'
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> linarith
      have hmin_eq : t = t1 ∨ t = t2 := min_choice t1 t2
      rcases hmin_eq with h | h
      · have hc : cw.1 ≤ 0 := by
          by_contra h'; dsimp [t1] at h; simp only [h', ↓reduceIte] at h; linarith
        have ht_eq : t = s / (s - cw.1) := by dsimp [t1] at h; simpa [hc] using h
        have hx_eq : x = 0 := by
          dsimp [x]; rw [ht_eq]; field_simp [(by linarith : s - cw.1 ≠ 0)]; ring
        have hmem : p ∈ chord e hm k := by
          refine ⟨1 - y, ⟨by linarith, by linarith⟩, ?_⟩
          rw [liftVert_add_m, hp_eq, hx_eq, zero_smul, add_zero]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        exact Set.disjoint_left.mp hXk hp_uv hmem
      · have hd : cw.2 ≤ 0 := by
          by_contra h'; dsimp [t2] at h; simp only [h', ↓reduceIte] at h; linarith
        have ht_eq : t = (1 - s) / ((1 - s) - cw.2) := by dsimp [t2] at h; simpa [hd] using h
        have hy_eq : y = 0 := by
          dsimp [y]; rw [ht_eq]; field_simp [(by linarith : (1 - s) - cw.2 ≠ 0)]; ring
        have hmem : p ∈ liftEdge e hm k := by
          refine ⟨x, ⟨hx0, by linarith⟩, ?_⟩
          rw [liftVert_succ, hp_eq, hy_eq, zero_smul, add_zero]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        exact Set.disjoint_left.mp hEk hp_uv hmem
    refine ⟨cw.1, cw.2, hpos.1, hpos.2, hw_sum, ?_⟩
    have hA : A cw = w - liftVert e hm k := A.apply_symm_apply _
    have hA' : cw.1 • periodicStep e hm k + cw.2 • periodSum e = w - liftVert e hm k := hA
    have h1 := congrArg Prod.fst hA'
    have h2 := congrArg Prod.snd hA'
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> linarith
  have hsub_u : closedSeg z0 u ⊆ closedSeg u v := by
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz * (1 - t), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzequv]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hsub_v : closedSeg z0 v ⊆ closedSeg u v := by
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz + t * (1 - tz), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzequv]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  by_cases hu_lt : cu.1 + cu.2 < 1
  · exact Or.inl (hmem_tri u hsub_u hu_lt)
  · have hv_lt : cv.1 + cv.2 < 1 := by
      by_contra hv_ge
      have h1 : 1 ≤ cu.1 + cu.2 := not_lt.mp hu_lt
      have h2 : 1 ≤ cv.1 + cv.2 := not_lt.mp hv_ge
      rcases eq_or_lt_of_le h1 with heq1 | hgt1
      · rcases eq_or_lt_of_le h2 with heq2 | hgt2
        · exact hsum_ne (heq1.symm.trans heq2)
        · nlinarith
      · nlinarith
    exact Or.inr (hmem_tri v hsub_v hv_lt)

/-- Symmetric upper-triangle version: if `closedSeg u v` intersects `diagEdge e hm k` at an
interior point (`u, v ∉ Y_k`), is non-parallel to `Y_k`, and is disjoint from the two upper legs
`E_{k+m}` and `X_{k+1}`, then one of `u, v` lies in `upperTriInt e hm k`. -/
lemma exists_endpoint_mem_upperTriInt {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) {k : ℕ}
    (hdet_kS : det2 (periodicStep e hm k) (periodSum e) ≠ 0)
    {u v : Plane}
    (hdet_uvY : det2 (v - u) (liftVert e hm (k + 1) - liftVert e hm (k + m)) ≠ 0)
    (hu_not : u ∉ diagEdge e hm k) (hv_not : v ∉ diagEdge e hm k)
    (hinter : ¬ Disjoint (closedSeg u v) (diagEdge e hm k))
    (hEkm : Disjoint (closedSeg u v) (liftEdge e hm (k + m)))
    (hXk1 : Disjoint (closedSeg u v) (chord e hm (k + 1))) :
    u ∈ upperTriInt e hm k ∨ v ∈ upperTriInt e hm k := by
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 (periodicStep e hm k) (periodSum e) hdet_kS
  rw [Set.not_disjoint_iff] at hinter
  obtain ⟨z0, hz_uv, hz_Y⟩ := hinter
  rcases hz_Y with ⟨s, hs, hzeqY⟩
  have hz_eq : z0 = liftVert e hm k + s • periodicStep e hm k + (1 - s) • periodSum e := by
    rw [← hzeqY, liftVert_add_m, liftVert_succ]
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
      have : z0 = liftVert e hm (k + m) := by rw [← hzeqY]; simp [hs0]
      rw [this]; exact left_mem_closedSeg _ _
    exact Set.disjoint_left.mp hEkm hz_uv hmem
  have hs_lt1 : s < 1 := by
    by_contra hge
    have hs1 : s = 1 := le_antisymm hs.2 (not_lt.mp hge)
    have hmem : z0 ∈ chord e hm (k + 1) := by
      have : z0 = liftVert e hm (k + 1) := by rw [← hzeqY]; simp [hs1]
      rw [this]; exact right_mem_closedSeg _ _
    exact Set.disjoint_left.mp hXk1 hz_uv hmem
  set cu := A.symm (u - liftVert e hm k)
  set cv := A.symm (v - liftVert e hm k)
  rcases hz_uv with ⟨tz, htz, hzequv⟩
  have htz_pos : 0 < tz := by
    by_contra hle
    have h0 : tz = 0 := le_antisymm (not_lt.mp hle) htz.1
    have hzu : u = z0 := by rw [← hzequv, h0]; simp
    exact hu_not (hzu ▸ ⟨s, hs, hzeqY⟩)
  have htz_lt1 : tz < 1 := by
    by_contra hge
    have h1 : tz = 1 := le_antisymm htz.2 (not_lt.mp hge)
    have hzv : v = z0 := by rw [← hzequv, h1]; simp
    exact hv_not (hzv ▸ ⟨s, hs, hzeqY⟩)
  have hlin_z : (1 - tz) * (cu.1 + cu.2) + tz * (cv.1 + cv.2) = 1 := by
    have h1 : A.symm (z0 - liftVert e hm k) = (1 - tz) • cu + tz • cv := by
      have hsub : z0 - liftVert e hm k =
          (1 - tz) • (u - liftVert e hm k) + tz • (v - liftVert e hm k) := by
        rw [← hzequv]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hsub, map_add, map_smul, map_smul]
    rw [hAz] at h1
    have hf := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hf hsnd
    linarith
  have hsum_ne : cu.1 + cu.2 ≠ cv.1 + cv.2 := by
    intro heq
    apply hdet_uvY
    have hY_vec : liftVert e hm (k + 1) - liftVert e hm (k + m) =
        periodicStep e hm k - periodSum e := by
      rw [liftVert_succ, liftVert_add_m]; abel
    have huv_vec : v - u = (cv.1 - cu.1) • periodicStep e hm k +
        (cv.2 - cu.2) • periodSum e := by
      have h1 : A (cv - cu) = v - u := by
        rw [map_sub, A.apply_symm_apply, A.apply_symm_apply]; abel
      rw [← h1, linearEquivOfDet2_apply]
      rfl
    rw [huv_vec, hY_vec, det2_add_left, det2_sub_right, det2_sub_right, det2_smul_left,
      det2_smul_left, det2_smul_left, det2_smul_left, det2_self, det2_self,
      det2_swap (periodSum e) (periodicStep e hm k)]
    have hcc : cv.1 - cu.1 = -(cv.2 - cu.2) := by linarith
    rw [hcc]; ring
  have hmem_tri : ∀ w : Plane, closedSeg z0 w ⊆ closedSeg u v →
      1 < (A.symm (w - liftVert e hm k)).1 + (A.symm (w - liftVert e hm k)).2 →
      w ∈ upperTriInt e hm k := by
    intro w hsub hw_sum
    set cw := A.symm (w - liftVert e hm k)
    have hlt1 : cw.1 < 1 ∧ cw.2 < 1 := by
      by_contra hout
      let t1 : ℝ := if 1 ≤ cw.1 then (1 - s) / (cw.1 - s) else 2
      let t2 : ℝ := if 1 ≤ cw.2 then s / (cw.2 - (1 - s)) else 2
      let t : ℝ := min t1 t2
      have ht1_pos : 0 < t1 := by
        dsimp [t1]; split_ifs with h
        · exact div_pos (by linarith) (by linarith)
        · norm_num
      have ht2_pos : 0 < t2 := by
        dsimp [t2]; split_ifs with h
        · exact div_pos hs_pos (by linarith)
        · norm_num
      have ht_pos : 0 < t := lt_min ht1_pos ht2_pos
      have ht_le_t1 : t ≤ t1 := min_le_left t1 t2
      have ht_le_t2 : t ≤ t2 := min_le_right t1 t2
      have ht_le1 : t ≤ 1 := by
        have hcase : 1 ≤ cw.1 ∨ 1 ≤ cw.2 := by
          by_contra h; push Not at h; exact hout h
        rcases hcase with h | h
        · refine le_trans ht_le_t1 ?_
          dsimp [t1]; simp only [h, ↓reduceIte]; exact (div_le_one (by linarith)).mpr (by linarith)
        · refine le_trans ht_le_t2 ?_
          dsimp [t2]; simp only [h, ↓reduceIte]; exact (div_le_one (by linarith)).mpr (by linarith)
      let p : Plane := z0 + t • (w - z0)
      have hp_uv : p ∈ closedSeg u v := hsub ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
      set x : ℝ := s + t * (cw.1 - s)
      set y : ℝ := (1 - s) + t * (cw.2 - (1 - s))
      have hAp : A.symm (p - liftVert e hm k) = (x, y) := by
        have hlin : p - liftVert e hm k =
            (1 - t) • (z0 - liftVert e hm k) + t • (w - liftVert e hm k) := by
          dsimp [p]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hlin, map_add, map_smul, map_smul, hAz]
        ext <;> simp only [x, y, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      have hx1 : x ≤ 1 := by
        by_cases h : 1 ≤ cw.1
        · have hle : t ≤ (1 - s) / (cw.1 - s) := by simpa [t1, h] using ht_le_t1
          have hmul : t * (cw.1 - s) ≤ 1 - s := (le_div_iff₀ (by linarith)).mp hle
          dsimp [x]; linarith
        · dsimp [x]; nlinarith [ht_pos.le, ht_le1]
      have hy1 : y ≤ 1 := by
        by_cases h : 1 ≤ cw.2
        · have hle : t ≤ s / (cw.2 - (1 - s)) := by simpa [t2, h] using ht_le_t2
          have hmul : t * (cw.2 - (1 - s)) ≤ s := (le_div_iff₀ (by linarith)).mp hle
          dsimp [y]; linarith
        · dsimp [y]; nlinarith [ht_pos.le, ht_le1]
      have hxy1 : 1 ≤ x + y := by dsimp [x, y]; nlinarith [ht_pos.le, hw_sum]
      have hp_eq : p = liftVert e hm k + x • periodicStep e hm k + y • periodSum e := by
        have hA : A (x, y) = p - liftVert e hm k := by rw [← hAp, A.apply_symm_apply]
        have hA' : x • periodicStep e hm k + y • periodSum e = p - liftVert e hm k := hA
        have h1 := congrArg Prod.fst hA'
        have h2 := congrArg Prod.snd hA'
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> linarith
      have hmin_eq : t = t1 ∨ t = t2 := min_choice t1 t2
      rcases hmin_eq with h | h
      · have hc : 1 ≤ cw.1 := by
          by_contra h'; dsimp [t1] at h; simp only [h', ↓reduceIte] at h; linarith
        have ht_eq : t = (1 - s) / (cw.1 - s) := by dsimp [t1] at h; simpa [hc] using h
        have hx_eq : x = 1 := by
          dsimp [x]; rw [ht_eq]; field_simp [(by linarith : cw.1 - s ≠ 0)]; ring
        have hmem : p ∈ chord e hm (k + 1) := by
          refine ⟨1 - y, ⟨by linarith, by linarith⟩, ?_⟩
          rw [liftVert_add_m, liftVert_succ, hp_eq, hx_eq, one_smul]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        exact Set.disjoint_left.mp hXk1 hp_uv hmem
      · have hd : 1 ≤ cw.2 := by
          by_contra h'; dsimp [t2] at h; simp only [h', ↓reduceIte] at h; linarith
        have ht_eq : t = s / (cw.2 - (1 - s)) := by dsimp [t2] at h; simpa [hd] using h
        have hy_eq : y = 1 := by
          dsimp [y]; rw [ht_eq]; field_simp [(by linarith : cw.2 - (1 - s) ≠ 0)]; ring
        have hmem : p ∈ liftEdge e hm (k + m) := by
          refine ⟨x, ⟨by linarith, hx1⟩, ?_⟩
          rw [liftVert_succ, liftVert_add_m, periodicStep_add_m, hp_eq, hy_eq, one_smul]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        exact Set.disjoint_left.mp hEkm hp_uv hmem
    refine ⟨cw.1, cw.2, hlt1.1, hlt1.2, hw_sum, ?_⟩
    have hA : A cw = w - liftVert e hm k := A.apply_symm_apply _
    have hA' : cw.1 • periodicStep e hm k + cw.2 • periodSum e = w - liftVert e hm k := hA
    have h1 := congrArg Prod.fst hA'
    have h2 := congrArg Prod.snd hA'
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> linarith
  have hsub_u : closedSeg z0 u ⊆ closedSeg u v := by
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz * (1 - t), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzequv]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hsub_v : closedSeg z0 v ⊆ closedSeg u v := by
    rintro p ⟨t, ht, rfl⟩
    refine ⟨tz + t * (1 - tz), ⟨by nlinarith [htz.1, htz.2, ht.1, ht.2],
      by nlinarith [htz.1, htz.2, ht.1, ht.2]⟩, ?_⟩
    rw [← hzequv]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  by_cases hu_gt : 1 < cu.1 + cu.2
  · exact Or.inl (hmem_tri u hsub_u hu_gt)
  · have hv_gt : 1 < cv.1 + cv.2 := by
      by_contra hv_le
      have h1 : cu.1 + cu.2 ≤ 1 := not_lt.mp hu_gt
      have h2 : cv.1 + cv.2 ≤ 1 := not_lt.mp hv_le
      rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · rcases eq_or_lt_of_le h2 with heq2 | hlt2
        · exact hsum_ne (heq1.trans heq2.symm)
        · nlinarith
      · nlinarith
    exact Or.inr (hmem_tri v hsub_v hv_gt)

/-- **Theorem 3 (Step 3 — Outer Stretches Cannot Both Fail, `m ≥ 5`, `n ≥ 6`, JCT-Free)**:
if the two bad gaps are `{1, 2}` (so `Q^(r)` is simple for all `r` with `r % m ∉ {1, 2}`) with
shared crossing `E_2 ∩ E_m ≠ ∅`, then under generic position `S^(0)` and `S^(2)` cannot BOTH
fail to be simple. -/
theorem not_both_outer_stretches_fail {m : ℕ} (e : Fin m → Plane)
    (he : ∀ i, e i ≠ 0) (hS : periodSum e ≠ 0) (hm : 5 ≤ m)
    (hY0 : periodicStep e (by omega) 0 - periodSum e ≠ 0)
    (hY2 : periodicStep e (by omega) 2 - periodSum e ≠ 0)
    (hdet0 : det2 (periodicStep e (by omega) 0) (periodSum e) ≠ 0)
    (hdet2 : det2 (periodicStep e (by omega) 2) (periodSum e) ≠ 0)
    (hdet_adj0 : ∀ r : Fin m, r.val + 2 < m →
      det2 (periodicStep e (by omega) (1 + r.val))
        (periodicStep e (by omega) (1 + (r.val + 1))) ≠ 0)
    (hdet_Y0_1 : det2 (periodicStep e (by omega) (m - 1))
      (periodicStep e (by omega) 0 - periodSum e) ≠ 0)
    (hdet_Y0_2 : det2 (periodicStep e (by omega) 0 - periodSum e)
      (periodicStep e (by omega) 1) ≠ 0)
    (hdet_adj2 : ∀ r : Fin m, r.val + 2 < m →
      det2 (periodicStep e (by omega) (3 + r.val))
        (periodicStep e (by omega) (3 + (r.val + 1))) ≠ 0)
    (hdet_Y2_1 : det2 (periodicStep e (by omega) (2 + m - 1))
      (periodicStep e (by omega) 2 - periodSum e) ≠ 0)
    (hdet_Y2_2 : det2 (periodicStep e (by omega) 2 - periodSum e)
      (periodicStep e (by omega) 3) ≠ 0)
    (hdet_eY0 : ∀ i, 2 ≤ i → i ≤ m - 2 →
      det2 (liftVert e (by omega) (i + 1) - liftVert e (by omega) i)
        (liftVert e (by omega) 1 - liftVert e (by omega) m) ≠ 0)
    (hdet_eY2 : ∀ i, 2 ≤ i → i ≤ m - 2 →
      det2 (liftVert e (by omega) (2 + i + 1) - liftVert e (by omega) (2 + i))
        (liftVert e (by omega) 3 - liftVert e (by omega) (2 + m)) ≠ 0)
    (hvert_notY0 : ∀ r, 2 ≤ r → r ≤ m - 1 → liftVert e (by omega) r ∉ diagEdge e (by omega) 0)
    (hvert_notY2 : ∀ r, 4 ≤ r → r ≤ m + 1 → liftVert e (by omega) r ∉ diagEdge e (by omega) 2)
    (hSimp_other : ∀ r, r % m ≠ 1 → r % m ≠ 2 → IsSimpleGap e he hS (by omega) r)
    (hcross : ¬ Disjoint (liftEdge e (by omega) 2) (liftEdge e (by omega) m))
    (hnot0 : ¬ IsSimpleStretch e (by omega) 0 he hY0)
    (hnot2 : ¬ IsSimpleStretch e (by omega) 2 he hY2) :
    False := by
  have hm0 : 0 < m := by omega
  have hQ0 : IsSimpleGap e he hS hm0 0 :=
    hSimp_other 0 (by rw [Nat.zero_mod]; omega) (by rw [Nat.zero_mod]; omega)
  have hQ3 : IsSimpleGap e he hS hm0 3 :=
    hSimp_other 3 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  -- 1. From `¬ IsSimpleStretch 0` and `hQ0`, deduce `P_2 ∈ lowerTriInt e hm0 0`
  have hP2_in : liftVert e hm0 2 ∈ lowerTriInt e hm0 0 := by
    rcases not_isSimpleStretch_cases e (by omega) 0 he hY0
        (by simpa using hdet_adj0) (by simpa using hdet_Y0_1) (by simpa using hdet_Y0_2) hnot0 with
      ⟨i, j, hi1, hij, hj, hinter⟩ | ⟨i, hi1, hi2, hinter⟩
    · have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hQ0
        (i := i) (j := j) (by omega) (by omega) (by omega)
      exact (hinter (by simpa using hd)).elim
    · have hEk : Disjoint (liftEdge e hm0 i) (liftEdge e hm0 0) := by
        have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hQ0
          (i := 0) (j := i) (by omega) (by omega) (by omega)
        exact (by simpa using hd : Disjoint (liftEdge e hm0 0) (liftEdge e hm0 i)).symm
      have hXk : Disjoint (liftEdge e hm0 i) (chord e hm0 0) := by
        have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hQ0
          (i := i) (by omega) (by omega)
        simpa using hd
      have hmem := exists_endpoint_mem_lowerTriInt e hm0 (k := 0) hdet0
        (by simpa using hdet_eY0 i hi1 hi2) (hvert_notY0 i hi1 (by omega))
        (hvert_notY0 (i + 1) (by omega) (by omega)) (by simpa [liftEdge] using hinter) hEk hXk
      -- Any endpoint `P_r ∈ lowerTriInt e hm0 0 ⊆ paraInt e hm0 0` (`2 ≤ r ≤ m - 1`) kills `Q^(r)`
      have hkill : ∀ r, 2 ≤ r → r ≤ m - 1 → liftVert e hm0 r ∈ lowerTriInt e hm0 0 → r = 2 := by
        intro r hr1 hr2 hr_in
        by_contra hne2
        have hSr : IsSimpleGap e he hS hm0 r :=
          hSimp_other r (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSr
          (i := m - r) (by omega) (by omega)
        rw [show r + (m - r) = 0 + m by omega] at hd
        exact paraInt_chord_inter_edge e hm0 (lowerTriInt_subset_paraInt e hm0 0 hr_in) hd.symm
      rcases hmem with h1 | h2
      · have heq := hkill i hi1 (by omega) h1; rwa [← heq]
      · have heq := hkill (i + 1) (by omega) (by omega) h2; omega
  -- 2. From `¬ IsSimpleStretch 2` and `hQ3`, deduce `P_{m+1} ∈ upperTriInt e hm0 2`
  have hPm1_in : liftVert e hm0 (m + 1) ∈ upperTriInt e hm0 2 := by
    rcases not_isSimpleStretch_cases e (by omega) 2 he hY2
        hdet_adj2 hdet_Y2_1 hdet_Y2_2 hnot2 with
      ⟨i, j, hi1, hij, hj, hinter⟩ | ⟨i, hi1, hi2, hinter⟩
    · have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hQ3
        (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega)
      rw [show 3 + (i - 1) = 2 + i by omega, show 3 + (j - 1) = 2 + j by omega] at hd
      exact (hinter hd).elim
    · have hEkm : Disjoint (liftEdge e hm0 (2 + i)) (liftEdge e hm0 (2 + m)) := by
        have hd := disjoint_liftEdge_of_isSimpleGap e he hS (by omega) hQ3
          (i := i - 1) (j := m - 1) (by omega) (by omega) (by omega)
        rwa [show 3 + (i - 1) = 2 + i by omega, show 3 + (m - 1) = 2 + m by omega] at hd
      have hXk1 : Disjoint (liftEdge e hm0 (2 + i)) (chord e hm0 3) := by
        have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hQ3
          (i := i - 1) (by omega) (by omega)
        rwa [show 3 + (i - 1) = 2 + i by omega] at hd
      have hmem := exists_endpoint_mem_upperTriInt e hm0 (k := 2) hdet2
        (hdet_eY2 i hi1 hi2) (hvert_notY2 (2 + i) (by omega) (by omega))
        (hvert_notY2 (2 + i + 1) (by omega) (by omega)) hinter hEkm hXk1
      have hkill : ∀ r, 4 ≤ r → r ≤ m + 1 → liftVert e hm0 r ∈ upperTriInt e hm0 2 → r = m + 1 := by
        intro r hr1 hr2 hr_in
        by_contra hnem1
        have hr_lt : r ≤ m := by omega
        have hmod1 : r % m ≠ 1 := by
          by_cases hrm : r < m
          · rw [Nat.mod_eq_of_lt hrm]; omega
          · rw [show r = m by omega, Nat.mod_self]; omega
        have hmod2 : r % m ≠ 2 := by
          by_cases hrm : r < m
          · rw [Nat.mod_eq_of_lt hrm]; omega
          · rw [show r = m by omega, Nat.mod_self]; omega
        have hSr : IsSimpleGap e he hS hm0 r := hSimp_other r hmod1 hmod2
        have hd := disjoint_liftEdge_chord_of_isSimpleGap e he hS (by omega) hSr
          (i := 2 + m - r) (by omega) (by omega)
        rw [show r + (2 + m - r) = 2 + m by omega] at hd
        exact paraInt_chord_inter_edge e hm0 (upperTriInt_subset_paraInt e hm0 2 hr_in) hd.symm
      rcases hmem with h1 | h2
      · have heq := hkill (2 + i) (by omega) (by omega) h1; omega
      · have heq := hkill (2 + i + 1) (by omega) (by omega) h2; rwa [← heq]
  -- 3. Apply the 5-line determinant contradiction!
  exact triangle_interior_contradiction e hm0 hdet0 hP2_in hPm1_in hcross

end Fiber

end Rwd
