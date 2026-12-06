/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.SparseConeDichotomy
public import Rwd.ConicalTail.GeneralConicalTailClosure

/-!
# Filtered Conical-Tail Closure for `x`-Separated General-Position Step Lists

Strengthens `Rwd.XSparseConeTailClosure` by allowing:
- **Arbitrarily many tiny steps** in `posLow s d t` and `posHigh s d t` (filtered to
  `P_L := posLow.filter (x_min ≤ x)` and `P_H := posHigh.filter (x_min ≤ x)`, with the dropped
  tiny steps routed into unconstrained core noise `H \ (P_H ∪ P_L)`),
- **Arbitrary huge outlier steps** in `negMid s d t` (filtered to
  `A_small := negMid.filter (-x ≤ x_max)`, with the dropped huge steps `A_big` also routed into
  unconstrained core noise `H := univ \ A_small`).

* **`treatProb_le_two_div_of_xsep_sparseCone_filteredTail`**:
  For ANY `x`-separated general-position `StepList n` (`3 ≤ d`, `3 * d ≤ n`, `s.HasClosedDepth d`),
  ANY trim `t` (`2 * t + 2 ≤ n - d`), ANY `R ≥ 1, K ≥ 1`, and ANY thresholds `x_min > 0, x_max ≥ 0`,
  letting `A_small := (negMid s d t).filter (-(s.steps ·).1 ≤ x_max)`,
  `P_L := (posLow s d t).filter (x_min ≤ (s.steps ·).1)`,
  `P_H := (posHigh s d t).filter (x_min ≤ (s.steps ·).1)`,
  `H := Finset.univ \ A_small`, and `c_min := min P_L.card P_H.card`:
  if `H.card ≤ 2 * A_small.card`, `H.card ≤ (K + 1) * c_min`,
  `16 * (2 * R^2 + 1) ≤ c_min`, `120 * (2 * R^2 + 1) * (K + 1)^2 * log (n + 2) ≤ c_min`, and
  `(A_small.card : ℝ) * x_max ≤ R^2 * (H.card : ℝ) * x_min`,
  then `s.treatProb ≤ 2 / ((n : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

namespace XSparseConeFilteredTail

open StepList PosStepRankEnergy SparseConeDichotomy GeneralConicalTailClosure

/-- Explicit `GL₂(ℝ)` shear + swap `(x, y) ↦ (y - m₀ * x, x)`. -/
private def shearSwap (m₀ : ℝ) : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (p.2 - m₀ * p.1, p.1)
      map_add' := fun _ _ => by ext <;> simp; ring
      map_smul' := fun _ _ => by ext <;> simp; ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => (q.2, q.1 + m₀ * q.2)
      map_add' := fun _ _ => by ext <;> simp; ring
      map_smul' := fun _ _ => by ext <;> simp; ring }
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun _ => by ext <;> simp [f, g])
    (LinearMap.ext fun _ => by ext <;> simp [f, g])

/-- Horizontal reflection `(x, y) ↦ (-x, y)`. -/
private def flipX : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun _ _ => by ext <;> simp [add_comm]
      map_smul' := fun _ _ => by ext <;> simp }
  LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun _ => by ext <;> simp [f])
    (LinearMap.ext fun _ => by ext <;> simp [f])

/-- **Filtered Conical-Tail `2 / (n - 1)` Theorem for `x`-Separated General-Position Step Lists**:
Closes ANY `x`-separated general-position `StepList n` (`3 ≤ d`, `3 * d ≤ n`, `s.HasClosedDepth d`)
whose filtered middle tail `A_small := (negMid s d t).filter (-x ≤ x_max)` and filtered core cones
`P_L := (posLow s d t).filter (x_min ≤ x)`, `P_H := (posHigh s d t).filter (x_min ≤ x)` satisfy
the `|A_small|`-free scale and cardinality conditions (routing all dropped tiny core steps and
dropped huge tail outliers into unconstrained core noise `H := univ \ A_small`). -/
theorem treatProb_le_two_div_of_xsep_sparseCone_filteredTail {n d t R K : ℕ}
    (hd3 : 3 ≤ d) (h3d : 3 * d ≤ n) (hR1 : 1 ≤ R) (hK1 : 1 ≤ K)
    (ht_mid : 2 * t + 2 ≤ n - d)
    (s : StepList n) (hgp : s.IsGeneralPosition) (hdepth : s.HasClosedDepth d)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    {x_min x_max : ℝ} (hxmin : 0 < x_min) (hxmax : 0 ≤ x_max)
    (hcond :
      open scoped Classical in
      let A_small := (negMid s d t).filter fun u => -(s.steps u).1 ≤ x_max
      let H := Finset.univ \ A_small
      let P_L := (posLow s d t).filter fun p => x_min ≤ (s.steps p).1
      let P_H := (posHigh s d t).filter fun p => x_min ≤ (s.steps p).1
      let c_min := min P_L.card P_H.card
      H.card ≤ 2 * A_small.card ∧
      H.card ≤ (K + 1) * c_min ∧
      16 * (2 * R ^ 2 + 1) ≤ c_min ∧
      120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (((K + 1) ^ 2 : ℕ) : ℝ) *
        Real.log ((n : ℝ) + 2) ≤ (c_min : ℝ) ∧
      (A_small.card : ℝ) * x_max ≤ (R : ℝ) ^ 2 * (H.card : ℝ) * x_min) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  dsimp only at hcond
  obtain ⟨hH_le_2A, hm_K, hc_min, hc_log, hscale⟩ := hcond
  have hn4 : 4 ≤ n := by omega
  have hdn : d ≤ n := by omega
  let A_mid : Finset (Fin n) := negMid s d t
  let A_small : Finset (Fin n) := A_mid.filter fun u => -(s.steps u).1 ≤ x_max
  let H : Finset (Fin n) := Finset.univ \ A_small
  let P_L : Finset (Fin n) := (posLow s d t).filter fun p => x_min ≤ (s.steps p).1
  let P_H : Finset (Fin n) := (posHigh s d t).filter fun p => x_min ≤ (s.steps p).1
  have hA_eq : Finset.univ \ H = A_small := by ext x; simp [H]
  have hH_le_2A' : H.card ≤ 2 * (Finset.univ \ H).card := by rw [hA_eq]; exact hH_le_2A
  -- `P_L` and `P_H` are disjoint subsets of `H`
  have hpos_not_Asmall : ∀ p ∈ posIndices n d, p ∉ A_small := fun p hp hpA => by
    have h1 : p.val < d := (Finset.mem_filter.mp hp).2
    have h2 : d ≤ p.val :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).1).2
    omega
  have hB_sub : P_H ⊆ H := fun p hp =>
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, hpos_not_Asmall p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1⟩
  have hC_sub : P_L ⊆ H := fun p hp =>
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, hpos_not_Asmall p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1⟩
  have hBC_disj : Disjoint P_H P_L := by
    rw [Finset.disjoint_left]; intro p hpH hpL
    have hpH' := (Finset.mem_filter.mp hpH).1
    have hpL' := (Finset.mem_filter.mp hpL).1
    have hp := (Finset.mem_filter.mp hpL').1
    have h1 := (Finset.mem_filter.mp hpL').2
    have h2 := (Finset.mem_filter.mp hpH').2
    have hsum := card_negLeft_add_card_negRight hn4 hdn s hgp hp
    omega
  -- Slope interval `[m_lo, m_hi]` on `A_mid = negMid s d t` (which contains `A_small`)
  have hAmid_card : A_mid.card = n - d - 2 * t :=
    (card_negBot_negMid_negTop (by omega) hdn (by omega) s hgp hdown).2.1
  have hAmid_ge2 : 2 ≤ A_mid.card := by omega
  let S_sl : Finset ℝ := A_mid.image s.negSlope
  have hinj : Set.InjOn s.negSlope (A_mid : Set (Fin n)) :=
    (s.negSlope_injOn (by omega) hgp hdown).mono (fun u hu => (Finset.mem_filter.mp hu).1)
  have hS_card : S_sl.card = A_mid.card := Finset.card_image_of_injOn hinj
  have hS_ne : S_sl.Nonempty := Finset.card_pos.mp (by omega)
  let m_lo : ℝ := S_sl.min' hS_ne
  let m_hi : ℝ := S_sl.max' hS_ne
  have hm_lo_mem : m_lo ∈ S_sl := Finset.min'_mem S_sl hS_ne
  have hm_hi_mem : m_hi ∈ S_sl := Finset.max'_mem S_sl hS_ne
  have hm_lt : m_lo < m_hi := by
    have hle : m_lo ≤ m_hi := Finset.min'_le S_sl m_hi hm_hi_mem
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsub : S_sl ⊆ {m_lo} := fun x hx => by
      rw [Finset.mem_singleton]
      have h1 : m_lo ≤ x := Finset.min'_le S_sl x hx
      have h2 : x ≤ m_hi := Finset.le_max' S_sl x hx
      linarith
    have hle1 := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle1
    omega
  obtain ⟨u_lo, hu_loA, hu_lo_sl⟩ := Finset.mem_image.mp hm_lo_mem
  obtain ⟨u_hi, hu_hiA, hu_hi_sl⟩ := Finset.mem_image.mp hm_hi_mem
  let m₀ : ℝ := (m_lo + m_hi) / 2
  let δ : ℝ := (m_hi - m_lo) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let L : Plane ≃ₗ[ℝ] Plane := shearSwap m₀
  have ⟨_, hH_det, hL_det⟩ :=
    threeCone_posLow_posHigh_negMid (t := t) hn4 hdn (by omega) s hgp hup hdown
  -- Exact cone conditions in `L`-coordinates on `P_H`, `P_L`, and `A_small`
  have hB_cone : ∀ p ∈ P_H,
      x_min ≤ (L (s.steps p)).2 ∧ δ * (L (s.steps p)).2 < (L (s.steps p)).1 := fun p hp => by
    have hpH := (Finset.mem_filter.mp hp).1
    have hpx := (Finset.mem_filter.mp hp).2
    have hxp : 0 < (s.steps p).1 := hup p (Finset.mem_filter.mp (Finset.mem_filter.mp hpH).1).2
    have hxu : (s.steps u_hi).1 < 0 :=
      hdown u_hi (Finset.mem_filter.mp (Finset.mem_filter.mp hu_hiA).1).2
    have hdet : 0 < det2 (s.steps p) (s.steps u_hi) := hH_det p hpH u_hi hu_hiA
    have hdet_eq : det2 (s.steps p) (s.steps u_hi) =
        (-(s.steps u_hi).1) * ((s.steps p).2 - m_hi * (s.steps p).1) := by
      rw [← hu_hi_sl]; simp only [det2, negSlope]; field_simp [hxu.ne]; ring
    have hpos_u : 0 < -(s.steps u_hi).1 := neg_pos.mpr hxu
    have hgt : m_hi * (s.steps p).1 < (s.steps p).2 := by nlinarith
    change x_min ≤ (s.steps p).1 ∧ δ * (s.steps p).1 < (s.steps p).2 - m₀ * (s.steps p).1
    refine ⟨hpx, ?_⟩
    have : (m₀ + δ) * (s.steps p).1 = m_hi * (s.steps p).1 := by dsimp only [m₀, δ]; ring
    linarith
  have hC_cone : ∀ p ∈ P_L,
      x_min ≤ (L (s.steps p)).2 ∧ (L (s.steps p)).1 < -δ * (L (s.steps p)).2 := fun p hp => by
    have hpL := (Finset.mem_filter.mp hp).1
    have hpx := (Finset.mem_filter.mp hp).2
    have hxp : 0 < (s.steps p).1 := hup p (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).1).2
    have hxu : (s.steps u_lo).1 < 0 :=
      hdown u_lo (Finset.mem_filter.mp (Finset.mem_filter.mp hu_loA).1).2
    have hdet : 0 < det2 (s.steps u_lo) (s.steps p) := hL_det u_lo hu_loA p hpL
    have hdet_eq : det2 (s.steps u_lo) (s.steps p) =
        (-(s.steps u_lo).1) * (m_lo * (s.steps p).1 - (s.steps p).2) := by
      rw [← hu_lo_sl]; simp only [det2, negSlope]; field_simp [hxu.ne]; ring
    have hpos_u : 0 < -(s.steps u_lo).1 := neg_pos.mpr hxu
    have hlt : (s.steps p).2 < m_lo * (s.steps p).1 := by nlinarith
    change x_min ≤ (s.steps p).1 ∧ (s.steps p).2 - m₀ * (s.steps p).1 < -δ * (s.steps p).1
    refine ⟨hpx, ?_⟩
    have : (m₀ - δ) * (s.steps p).1 = m_lo * (s.steps p).1 := by dsimp only [m₀, δ]; ring
    linarith
  have hA_cone : ∀ u : Fin n, u ∉ H →
      0 < -(L (s.steps u)).2 ∧ -(L (s.steps u)).2 ≤ x_max ∧
      |(L (s.steps u)).1| ≤ δ * (-(L (s.steps u)).2) := fun u hu_not => by
    have huSmall : u ∈ A_small := by
      have : u ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not⟩
      rwa [hA_eq] at this
    have huMid : u ∈ A_mid := (Finset.mem_filter.mp huSmall).1
    have hux_le : -(s.steps u).1 ≤ x_max := (Finset.mem_filter.mp huSmall).2
    have hxu : (s.steps u).1 < 0 :=
      hdown u (Finset.mem_filter.mp (Finset.mem_filter.mp huMid).1).2
    have hpos_u : 0 < -(s.steps u).1 := neg_pos.mpr hxu
    have hsl_mem : s.negSlope u ∈ S_sl := Finset.mem_image.mpr ⟨u, huMid, rfl⟩
    have hlo : m_lo ≤ s.negSlope u := Finset.min'_le S_sl _ hsl_mem
    have hhi : s.negSlope u ≤ m_hi := Finset.le_max' S_sl _ hsl_mem
    have hy_eq : (s.steps u).2 = s.negSlope u * (s.steps u).1 := by
      simp only [negSlope]; field_simp [hxu.ne]
    change 0 < -(s.steps u).1 ∧ -(s.steps u).1 ≤ x_max ∧
      |(s.steps u).2 - m₀ * (s.steps u).1| ≤ δ * (-(s.steps u).1)
    refine ⟨hpos_u, hux_le, ?_⟩
    rw [hy_eq, abs_le]
    have h1 : m₀ - δ = m_lo := by dsimp only [m₀, δ]; ring
    have h2 : m₀ + δ = m_hi := by dsimp only [m₀, δ]; ring
    constructor <;> nlinarith
  have hscale' : ((Finset.univ \ H).card : ℝ) * x_max ≤ (R : ℝ) ^ 2 * (H.card : ℝ) * x_min := by
    rw [hA_eq]; exact hscale
  by_cases hord : P_L.card ≤ P_H.card
  · rw [min_eq_left hord] at hm_K hc_min hc_log
    exact treatProb_le_two_div_of_conicalTail_boundedRatio hd3 h3d hR1 hK1 s hdepth L
      hδ hxmin hxmax H P_H P_L hB_sub hC_sub hBC_disj hord hm_K hH_le_2A' hc_min hc_log
      hscale' hB_cone hC_cone hA_cone
  · have hord' : P_H.card ≤ P_L.card := by omega
    rw [min_eq_right hord'] at hm_K hc_min hc_log
    let L' : Plane ≃ₗ[ℝ] Plane := L.trans flipX
    exact treatProb_le_two_div_of_conicalTail_boundedRatio hd3 h3d hR1 hK1 s hdepth L'
      hδ hxmin hxmax H P_L P_H hC_sub hB_sub hBC_disj.symm hord' hm_K hH_le_2A' hc_min hc_log
      hscale'
      (fun p hp => by
        have ⟨h1, h2⟩ := hC_cone p hp
        change x_min ≤ (L (s.steps p)).2 ∧ δ * (L (s.steps p)).2 < -(L (s.steps p)).1
        exact ⟨h1, by linarith⟩)
      (fun p hp => by
        have ⟨h1, h2⟩ := hB_cone p hp
        change x_min ≤ (L (s.steps p)).2 ∧ -(L (s.steps p)).1 < -δ * (L (s.steps p)).2
        exact ⟨h1, by linarith⟩)
      (fun u hu_not => by
        have ⟨h1, h2, h3⟩ := hA_cone u hu_not
        change 0 < -(L (s.steps u)).2 ∧ -(L (s.steps u)).2 ≤ x_max ∧
          |-(L (s.steps u)).1| ≤ δ * (-(L (s.steps u)).2)
        rw [abs_neg]; exact ⟨h1, h2, h3⟩)

end XSparseConeFilteredTail

end Rwd
