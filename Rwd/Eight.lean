/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Seven

/-!
# Exact Confirmation of `MainConjecture` for `n = 8` (`p*(8) = 2 / 7`)

This file proves `p*(8) = 2 / 7` (`treatProb_eight_le`, `maxTreatProb_eight`) via an elementary,
zero-turning-number argument:

* **4-Step Corner-Rectangle Crossing Lemma (`StepList.not_isSimpleWalk_of_cornerRectangle4`)**:
  for every `n ≥ 4`, if consecutive steps `u, v` are flanked by single steps `w_L, w_R`
  given by strict positive combinations of `-u, -v` with a coefficient exceeding one on each flank,
  then `γ_{s, π}` is not simple.
* **4-Extremum Monotone Classification Lemma (`StepList.not_isSimpleWalk_of_fourExtremum`)**:
  for every `n ≥ 4`, if a linear functional `ℓ` partitions a cyclic walk into two strictly
  ascending blocks `U₁, U₂` and two strictly descending blocks `D₁, D₂` in cyclic order
  `(U₁, D₁, U₂, D₂)`, then the four extremum turn signs must be `3`-vs-`1` (sum `±2`); all `8`
  patterns of sum `0` or `±4` force a self-intersection by pure 1D IVT.
* **Algebraic 8-Ray Chirotope Classification (`StepList.IsChirotopeEightA`,
  `StepList.IsChirotopeEightB`, `exists_relabel_isChirotopeEight`)**: every general-position
  `8`-step list with `¬ s.HasClosedDepthTwo` relabels (pure cyclic relabeling, zero reflection
  needed) to one of two tournaments `T₁` (`(1, 2, 3, 3)`) or `T₂` (`(1, 1, 3, 3)`).
* **Kernel-Verified Finite Certificates (`≤ 720 / 2520`)**: pure kernel verification over the `20`
  origin-enclosing triples, `50` Corner-Rectangle `4`-step rules, and `140` `4`-vector
  Grassmann-Plücker inequalities certifies `p(s) ≤ 2 / 7` on both chirotopes.
* **Updated Band Reductions**: `mainConjecture_iff_ge_nine_and_not_hasClosedDepthTwo` and
  `mainConjecture_iff_ge_nine_intermediate_depth` (`n ≥ 9`, `3 ≤ d ≤ ⌊4 √(n log n)⌋`).
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### 4-step Corner-Rectangle Crossing Lemma -/

/-- **4-Step Corner-Rectangle Crossing Lemma**: for `n ≥ 4`, if consecutive steps
`u = s_{π 1}` and `v = s_{π 2}` are flanked by `wL = s_{π 0}` and `wR = s_{π 3}` in the open cone
`(-u, -v)` (i.e., `-wL = aL • u + bL • v`, `-wR = aR • u + bR • v` with `aL, bL, aR, bR > 0`) and
each flank has a coefficient exceeding one (`1 < aL ∨ 1 < bL` and `1 < aR ∨ 1 < bR`), then
`γ_{s, π}` is not simple. -/
theorem not_isSimpleWalk_of_cornerRectangle4 {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) {aL bL aR bR : ℝ}
    (haL : 0 < aL) (hbL : 0 < bL) (haR : 0 < aR) (hbR : 0 < bR)
    (houtL : 1 < aL ∨ 1 < bL) (houtR : 1 < aR ∨ 1 < bR)
    (hwL : -s.steps (π ⟨0, by omega⟩) =
      aL • s.steps (π ⟨1, by omega⟩) + bL • s.steps (π ⟨2, by omega⟩))
    (hwR : -s.steps (π ⟨3, by omega⟩) =
      aR • s.steps (π ⟨1, by omega⟩) + bR • s.steps (π ⟨2, by omega⟩)) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  have hn0 : 0 < n := by omega
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  let wL : Plane := s.steps (π ⟨0, by omega⟩)
  let u : Plane := s.steps (π ⟨1, by omega⟩)
  let v : Plane := s.steps (π ⟨2, by omega⟩)
  let wR : Plane := s.steps (π ⟨3, by omega⟩)
  have hwL' : wL = (-aL) • u + (-bL) • v := by
    have h := congrArg Neg.neg hwL
    rw [neg_neg, neg_add, ← neg_smul, ← neg_smul] at h
    exact h
  have hwR' : wR = (-aR) • u + (-bR) • v := by
    have h := congrArg Neg.neg hwR
    rw [neg_neg, neg_add, ← neg_smul, ← neg_smul] at h
    exact h
  have hwp0 : s.waypoint π 0 = 0 := s.waypoint_zero π
  have hwp1 : s.waypoint π 1 = wL := by
    have h := s.waypoint_succ π ⟨0, by omega⟩; simpa [hwp0, wL] using h
  have hwp2 : s.waypoint π 2 = wL + u := by
    have h := s.waypoint_succ π ⟨1, by omega⟩; rw [hwp1] at h; exact h
  have hwp3 : s.waypoint π 3 = wL + u + v := by
    have h := s.waypoint_succ π ⟨2, by omega⟩; rw [hwp2] at h; exact h
  -- Express `walk` on segments `0, 1, 2, 3` relative to `waypoint 2 = wL + u`.
  have hseg0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      s.walk π (1 - τ) = (wL + u) + (τ * aL - 1) • u + (τ * bL) • v := by
    intro τ hτ
    have hmem : 1 - τ ∈ Set.Icc (((⟨0, by omega⟩ : Fin n).val : ℝ))
        (((⟨0, by omega⟩ : Fin n).val : ℝ) + 1) := by
      simp only [CharP.cast_eq_zero, zero_add, Set.mem_Icc]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [s.walk_eq_on_Icc π ⟨0, by omega⟩ hmem, hwp0, zero_add]
    have hsub : 1 - τ - ((⟨0, by omega⟩ : Fin n).val : ℝ) = 1 - τ := by simp
    rw [hsub]
    change (1 - τ) • wL = (wL + u) + (τ * aL - 1) • u + (τ * bL) • v
    ext <;> simp [hwL'] <;> ring
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s.walk π (1 + t) = (wL + u) + (t - 1) • u := by
    intro t ht
    have hmem : 1 + t ∈ Set.Icc (((⟨1, by omega⟩ : Fin n).val : ℝ))
        (((⟨1, by omega⟩ : Fin n).val : ℝ) + 1) := by
      simp only [Nat.cast_one, Set.mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left]
      exact ⟨ht.1, ht.2⟩
    rw [s.walk_eq_on_Icc π ⟨1, by omega⟩ hmem, hwp1]
    have hsub : 1 + t - ((⟨1, by omega⟩ : Fin n).val : ℝ) = t := by simp
    rw [hsub]
    change wL + t • u = (wL + u) + (t - 1) • u
    ext <;> simp <;> ring
  have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s.walk π (2 + t) = (wL + u) + t • v := by
    intro t ht
    have hmem : 2 + t ∈ Set.Icc (((⟨2, by omega⟩ : Fin n).val : ℝ))
        (((⟨2, by omega⟩ : Fin n).val : ℝ) + 1) := by
      simp only [Nat.cast_ofNat, Set.mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left]
      exact ⟨ht.1, ht.2⟩
    rw [s.walk_eq_on_Icc π ⟨2, by omega⟩ hmem, hwp2]
    have hsub : 2 + t - ((⟨2, by omega⟩ : Fin n).val : ℝ) = t := by simp
    rw [hsub]
  have hseg3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s.walk π (3 + t) = (wL + u) + (-(t * aR)) • u + (1 - t * bR) • v := by
    intro t ht
    have hmem : 3 + t ∈ Set.Icc (((⟨3, by omega⟩ : Fin n).val : ℝ))
        (((⟨3, by omega⟩ : Fin n).val : ℝ) + 1) := by
      simp only [Nat.cast_ofNat, Set.mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left]
      exact ⟨ht.1, ht.2⟩
    rw [s.walk_eq_on_Icc π ⟨3, by omega⟩ hmem, hwp3]
    have hsub : 3 + t - ((⟨3, by omega⟩ : Fin n).val : ℝ) = t := by simp
    rw [hsub]
    change wL + u + v + t • wR = (wL + u) + (-(t * aR)) • u + (1 - t * bR) • v
    ext <;> simp [hwR'] <;> ring
  -- Case 1: `aL > 1` and `bL ≤ aL` → Segment 0 hits Segment 2 (`v`).
  by_cases hc1 : 1 < aL ∧ bL ≤ aL
  · let τ : ℝ := 1 / aL
    let t : ℝ := bL / aL
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos one_pos haL).le, (div_le_one haL).mpr hc1.1.le⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos hbL haL).le, (div_le_one haL).mpr hc1.2⟩
    have heq : s.walk π (1 - τ) = s.walk π (2 + t) := by
      rw [hseg0 τ hτ, hseg2 t ht]
      have h1 : τ * aL - 1 = 0 := by dsimp [τ]; field_simp [haL.ne']; ring
      have h2 : τ * bL = t := by dsimp [τ, t]; ring
      rw [h1, zero_smul, add_zero, h2]
    have hlt_n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1m : 1 - τ ∈ Set.Ico (0 : ℝ) n := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have h2p : 2 + t ∈ Set.Ico (0 : ℝ) n := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hteq := hinj h1m h2p heq
    linarith [hτ.1, ht.1]
  -- Case 2: `bR > 1` and `aR ≤ bR` → Segment 3 hits Segment 1 (`u`).
  · by_cases hc2 : 1 < bR ∧ aR ≤ bR
    · let t : ℝ := 1 / bR
      let τ : ℝ := 1 - aR / bR
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos one_pos hbR).le, (div_le_one hbR).mpr hc2.1.le⟩
      have hτ : τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [τ]; linarith [(div_le_one hbR).mpr hc2.2],
         by dsimp [τ]; linarith [(div_pos haR hbR).le]⟩
      have heq : s.walk π (1 + τ) = s.walk π (3 + t) := by
        rw [hseg1 τ hτ, hseg3 t ht]
        have h1 : 1 - t * bR = 0 := by dsimp [t]; field_simp [hbR.ne']; ring
        have h2 : -(t * aR) = τ - 1 := by dsimp [t, τ]; ring
        rw [h1, zero_smul, add_zero, h2]
      have hlt_n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ht_lt1 : t < 1 := (div_lt_one hbR).mpr hc2.1
      have h1p : 1 + τ ∈ Set.Ico (0 : ℝ) n := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h3p : 3 + t ∈ Set.Ico (0 : ℝ) n := ⟨by linarith [ht.1], by linarith [ht_lt1]⟩
      have hteq := hinj h1p h3p heq
      linarith [hτ.2, ht.1]
    -- Case 3: `bL > 1, bL > aL` and `aR > 1, aR > bR` → Segment 0 hits Segment 3!
    · have hbL_gt1 : 1 < bL := by
        rcases houtL with h1 | h2
        · have : aL < bL := lt_of_not_ge fun hle => hc1 ⟨h1, hle⟩
          linarith
        · exact h2
      have haL_lt_bL : aL < bL := by
        by_contra hle; push Not at hle
        exact hc1 ⟨by linarith, hle⟩
      have haR_gt1 : 1 < aR := by
        rcases houtR with h1 | h2
        · exact h1
        · have : bR < aR := lt_of_not_ge fun hle => hc2 ⟨h2, hle⟩
          linarith
      have hbR_lt_aR : bR < aR := by
        by_contra hle; push Not at hle
        exact hc2 ⟨by linarith, hle⟩
      let Δ : ℝ := aR * bL - aL * bR
      have hΔ : 0 < Δ := by dsimp [Δ]; nlinarith
      let τ : ℝ := (aR - bR) / Δ
      let t : ℝ := (bL - aL) / Δ
      have hτ_pos : 0 < τ := div_pos (by linarith) hΔ
      have ht_pos : 0 < t := div_pos (by linarith) hΔ
      have hτ_lt1 : τ < 1 := by
        rw [div_lt_one hΔ]; dsimp [Δ]; nlinarith
      have ht_lt1 : t < 1 := by
        rw [div_lt_one hΔ]; dsimp [Δ]; nlinarith
      have heq : s.walk π (1 - τ) = s.walk π (3 + t) := by
        rw [hseg0 τ ⟨hτ_pos.le, hτ_lt1.le⟩, hseg3 t ⟨ht_pos.le, ht_lt1.le⟩]
        have hΔ' : Δ ≠ 0 := hΔ.ne'
        have hτΔ : τ * Δ = aR - bR := div_mul_cancel₀ _ hΔ'
        have htΔ : t * Δ = bL - aL := div_mul_cancel₀ _ hΔ'
        have h1 : τ * aL - 1 = -(t * aR) := by
          apply mul_right_cancel₀ hΔ'
          linear_combination aL * hτΔ + aR * htΔ
        have h2 : τ * bL = 1 - t * bR := by
          apply mul_right_cancel₀ hΔ'
          linear_combination bL * hτΔ + bR * htΔ
        rw [h1, h2]
      have hlt_n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1m : 1 - τ ∈ Set.Ico (0 : ℝ) n := ⟨by linarith, by linarith⟩
      have h3p : 3 + t ∈ Set.Ico (0 : ℝ) n := ⟨by linarith, by linarith⟩
      have hteq := hinj h1m h3p heq
      linarith

/-! ### 4-Extremum Monotone Classification Lemma (1D IVT) -/

/-- Helper: if `f : ℝ → ℝ` is strictly increasing on each unit interval `[r, r + 1]`
for `a ≤ r < b`, then `f` is strictly increasing on `[a, b]`. -/
private lemma strictMonoOn_Icc_of_unit_steps_eight {a b : ℕ} {f : ℝ → ℝ}
    (hstep : ∀ r : ℕ, a ≤ r → r < b → StrictMonoOn f (Set.Icc (r : ℝ) (r + 1))) :
    StrictMonoOn f (Set.Icc (a : ℝ) b) := by
  have hwp : ∀ r₁ r₂ : ℕ, a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ b → f r₁ ≤ f r₂ := by
    intro r₁ r₂ ha1 h12 h2b
    induction h12 with
    | refl => exact le_rfl
    | @step r hle ih =>
      have hs := hstep r (le_trans ha1 hle) (by omega)
        (a := (r : ℝ)) (b := (r : ℝ) + 1) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith)
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact le_trans (ih (by omega)) hs.le
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx.1
  have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg a) hy.1
  have hx_lt : x < (b : ℝ) := lt_of_lt_of_le hxy hy.2
  have hkx_lt : Nat.floor x < b := (Nat.floor_lt hx0).mpr hx_lt
  have hkx_ge : a ≤ Nat.floor x := Nat.le_floor hx.1
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · have h1 := hstep (Nat.floor x) hkx_ge hkx_lt
      ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
      ⟨by linarith, le_rfl⟩ (Nat.lt_floor_add_one x)
    have h2 : f ((Nat.floor x + 1 : ℕ) : ℝ) ≤ f (b : ℝ) :=
      hwp (Nat.floor x + 1) b (by omega) (by omega) le_rfl
    have hcast : ((Nat.floor x + 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at h2
    exact lt_of_lt_of_le h1 h2
  · have hky_lt : Nat.floor y < b := (Nat.floor_lt hy0).mpr hy_lt
    have hky_ge : a ≤ Nat.floor y := Nat.le_floor hy.1
    have hle_k : Nat.floor x ≤ Nat.floor y := Nat.floor_mono hxy.le
    rcases eq_or_lt_of_le hle_k with heq | hlt
    · exact hstep (Nat.floor x) hkx_ge hkx_lt
        ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
        ⟨heq ▸ Nat.floor_le hy0, heq ▸ (Nat.lt_floor_add_one y).le⟩ hxy
    · have h1 := hstep (Nat.floor x) hkx_ge hkx_lt
        ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
        ⟨by linarith, le_rfl⟩ (Nat.lt_floor_add_one x)
      have h2 : f ((Nat.floor x + 1 : ℕ) : ℝ) ≤ f (Nat.floor y : ℝ) :=
        hwp (Nat.floor x + 1) (Nat.floor y) (by omega) (by omega) hky_lt.le
      have hcast : ((Nat.floor x + 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at h2
      have h3 : f (Nat.floor y : ℝ) ≤ f y := by
        rcases eq_or_lt_of_le (Nat.floor_le hy0) with heq' | hlt'
        · rw [heq']
        · exact (hstep (Nat.floor y) hky_ge hky_lt
            ⟨le_rfl, by linarith⟩ ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩ hlt').le
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3

/-- Abstract 1D-IVT persistence: if `f` is continuous on `[a, b]`, never vanishes on `[a, b]`,
and is positive at some `z₀ ∈ [a, b]`, then `f z > 0` for all `z ∈ [a, b]`. -/
private lemma pos_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b z₀ : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hz₀ : z₀ ∈ Set.Icc a b) (hpos : 0 < f z₀)
    (hne : ∀ z ∈ Set.Icc a b, f z ≠ 0) :
    ∀ z ∈ Set.Icc a b, 0 < f z := by
  intro z hz
  by_contra hle
  push Not at hle
  have hneg : f z < 0 := lt_of_le_of_ne hle (hne z hz)
  rcases le_total z z₀ with hzz₀ | hz₀z
  · have hsub : Set.Icc z z₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc hz.1 hz₀.2
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hzz₀ (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne c (hsub hc) hc0
  · have hsub : Set.Icc z₀ z ⊆ Set.Icc a b := Set.Icc_subset_Icc hz₀.1 hz.2
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hz₀z (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne c (hsub hc) hc0

/-- Abstract 1D-IVT core for the 4-Extremum Monotone Classification Lemma, assuming `y0 ≤ y2`
and `τ0 = +1` (sign patterns `(+,+,+,+)`, `(+,+,-,-)`, `(+,-,-,+)`, `(+,-,+,-)`). -/
private lemma fourExtremum_core_pos {y0 y1 y2 y3 : ℝ}
    (hy02 : y0 ≤ y2) (hy21 : y2 < y1) (hy23 : y2 < y3)
    {xU1 xD1 xU2 xD2 : ℝ → ℝ}
    (hcU1 : ContinuousOn xU1 (Set.Icc y0 y1))
    (hcD1 : ContinuousOn xD1 (Set.Icc y2 y1))
    (hcU2 : ContinuousOn xU2 (Set.Icc y2 y3))
    (hcD2 : ContinuousOn xD2 (Set.Icc y0 y3))
    (hmeet1 : xU1 y1 = xD1 y1) (hmeet2 : xD1 y2 = xU2 y2) (hmeet3 : xU2 y3 = xD2 y3)
    -- Disjointness of distinct chains on their shared intervals (away from shared endpoints)
    (hD2U1_ne : ∀ z ∈ Set.Ioc y0 (min y1 y3), xD2 z ≠ xU1 z)
    (hD1U1_ne : ∀ z ∈ Set.Ico y2 y1, xD1 z ≠ xU1 z)
    (hD1U2_ne : ∀ z ∈ Set.Ioc y2 (min y1 y3), xD1 z ≠ xU2 z)
    (hD2U2_ne : ∀ z ∈ Set.Ico y2 y3, xD2 z ≠ xU2 z)
    (hD1D2_ne : ∀ z ∈ Set.Icc y2 (min y1 y3), xD1 z ≠ xD2 z)
    (hU1U2_ne : ∀ z ∈ Set.Icc y2 (min y1 y3), xU1 z ≠ xU2 z)
    -- Local strict order near each extremum (given by `τ0 = +1` and `s1, s2, s3 : Bool`)
    (hloc0 : ∃ z ∈ Set.Ioc y0 (min y1 y3), xD2 z < xU1 z)
    (s1 s2 s3 : Bool)
    (hloc1 : ∃ z ∈ Set.Ico y2 y1, if s1 then xD1 z < xU1 z else xU1 z < xD1 z)
    (hloc2 : ∃ z ∈ Set.Ioc y2 (min y1 y3), if s2 then xD1 z < xU2 z else xU2 z < xD1 z)
    (hloc3 : ∃ z ∈ Set.Ico y2 y3, if s3 then xD2 z < xU2 z else xU2 z < xD2 z)
    (hpat : (s1 = true ∧ s2 = true ∧ s3 = true) ∨ (s1 = true ∧ s2 = false ∧ s3 = false) ∨
      (s1 = false ∧ s2 = false ∧ s3 = true) ∨ (s1 = false ∧ s2 = true ∧ s3 = false)) :
    False := by
  have hy2_lt_m : y2 < min y1 y3 := lt_min hy21 hy23
  have hm_le1 : min y1 y3 ≤ y1 := min_le_left _ _
  have hm_le3 : min y1 y3 ≤ y3 := min_le_right _ _
  -- Persistence helpers on open-at-one-end intervals
  have h0_all : ∀ z ∈ Set.Ioc y0 (min y1 y3), xD2 z < xU1 z := by
    obtain ⟨z0, hz0, hlt0⟩ := hloc0
    intro z hz
    let a := min z z0
    have ha_gt : y0 < a := lt_min hz.1 hz0.1
    have hsub : Set.Icc a (min y1 y3) ⊆ Set.Ioc y0 (min y1 y3) :=
      fun w hw => ⟨lt_of_lt_of_le ha_gt hw.1, hw.2⟩
    have hcont : ContinuousOn (fun w => xU1 w - xD2 w) (Set.Icc a (min y1 y3)) :=
      (hcU1.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le1⟩)).sub
        (hcD2.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le3⟩))
    have hpos := pos_of_continuousOn_ne_zero hcont ⟨min_le_right _ _, hz0.2⟩ (by linarith)
      (fun w hw heq => hD2U1_ne w (hsub hw) (by linarith)) z ⟨min_le_left _ _, hz.2⟩
    linarith
  have h1_all : ∀ z ∈ Set.Ico y2 y1, if s1 then xD1 z < xU1 z else xU1 z < xD1 z := by
    obtain ⟨z0, hz0, hlt0⟩ := hloc1
    intro z hz
    let b := max z z0
    have hb_lt : b < y1 := max_lt hz.2 hz0.2
    have hsub : Set.Icc y2 b ⊆ Set.Ico y2 y1 := fun w hw => ⟨hw.1, lt_of_le_of_lt hw.2 hb_lt⟩
    cases s1 with
    | true =>
      have hcont : ContinuousOn (fun w => xU1 w - xD1 w) (Set.Icc y2 b) :=
        (hcU1.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hy02.trans hw.1, (hsub hw).2.le⟩)).sub
          (hcD1.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hw.1, (hsub hw).2.le⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨hz0.1, le_max_right _ _⟩ (by simpa using hlt0)
        (fun w hw heq => hD1U1_ne w (hsub hw) (by linarith)) z ⟨hz.1, le_max_left _ _⟩
      simpa using sub_pos.mp hpos
    | false =>
      have hcont : ContinuousOn (fun w => xD1 w - xU1 w) (Set.Icc y2 b) :=
        (hcD1.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hw.1, (hsub hw).2.le⟩)).sub
          (hcU1.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hy02.trans hw.1, (hsub hw).2.le⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨hz0.1, le_max_right _ _⟩ (by simpa using hlt0)
        (fun w hw heq => hD1U1_ne w (hsub hw) (by linarith)) z ⟨hz.1, le_max_left _ _⟩
      simpa using sub_pos.mp hpos
  have h2_all : ∀ z ∈ Set.Ioc y2 (min y1 y3), if s2 then xD1 z < xU2 z else xU2 z < xD1 z := by
    obtain ⟨z0, hz0, hlt0⟩ := hloc2
    intro z hz
    let a := min z z0
    have ha_gt : y2 < a := lt_min hz.1 hz0.1
    have hsub : Set.Icc a (min y1 y3) ⊆ Set.Ioc y2 (min y1 y3) :=
      fun w hw => ⟨lt_of_lt_of_le ha_gt hw.1, hw.2⟩
    cases s2 with
    | true =>
      have hcont : ContinuousOn (fun w => xU2 w - xD1 w) (Set.Icc a (min y1 y3)) :=
        (hcU2.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le3⟩)).sub
          (hcD1.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le1⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨min_le_right _ _, hz0.2⟩ (by simpa using hlt0)
        (fun w hw heq => hD1U2_ne w (hsub hw) (by linarith)) z ⟨min_le_left _ _, hz.2⟩
      simpa using sub_pos.mp hpos
    | false =>
      have hcont : ContinuousOn (fun w => xD1 w - xU2 w) (Set.Icc a (min y1 y3)) :=
        (hcD1.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le1⟩)).sub
          (hcU2.mono (fun w hw => ⟨(hsub hw).1.le, hw.2.trans hm_le3⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨min_le_right _ _, hz0.2⟩ (by simpa using hlt0)
        (fun w hw heq => hD1U2_ne w (hsub hw) (by linarith)) z ⟨min_le_left _ _, hz.2⟩
      simpa using sub_pos.mp hpos
  have h3_all : ∀ z ∈ Set.Ico y2 y3, if s3 then xD2 z < xU2 z else xU2 z < xD2 z := by
    obtain ⟨z0, hz0, hlt0⟩ := hloc3
    intro z hz
    let b := max z z0
    have hb_lt : b < y3 := max_lt hz.2 hz0.2
    have hsub : Set.Icc y2 b ⊆ Set.Ico y2 y3 := fun w hw => ⟨hw.1, lt_of_le_of_lt hw.2 hb_lt⟩
    cases s3 with
    | true =>
      have hcont : ContinuousOn (fun w => xU2 w - xD2 w) (Set.Icc y2 b) :=
        (hcU2.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hw.1, (hsub hw).2.le⟩)).sub
          (hcD2.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hy02.trans hw.1, (hsub hw).2.le⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨hz0.1, le_max_right _ _⟩ (by simpa using hlt0)
        (fun w hw heq => hD2U2_ne w (hsub hw) (by linarith)) z ⟨hz.1, le_max_left _ _⟩
      simpa using sub_pos.mp hpos
    | false =>
      have hcont : ContinuousOn (fun w => xD2 w - xU2 w) (Set.Icc y2 b) :=
        (hcD2.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hy02.trans hw.1, (hsub hw).2.le⟩)).sub
          (hcU2.mono (fun w (hw : w ∈ Set.Icc y2 b) => ⟨hw.1, (hsub hw).2.le⟩))
      have hpos := pos_of_continuousOn_ne_zero hcont ⟨hz0.1, le_max_right _ _⟩ (by simpa using hlt0)
        (fun w hw heq => hD2U2_ne w (hsub hw) (by linarith)) z ⟨hz.1, le_max_left _ _⟩
      simpa using sub_pos.mp hpos
  -- Two crossing helpers on `[y2, min y1 y3]`
  have hcrossD : (xD2 y2 < xD1 y2 ∧ xD1 (min y1 y3) < xD2 (min y1 y3)) ∨
      (xD1 y2 < xD2 y2 ∧ xD2 (min y1 y3) < xD1 (min y1 y3)) → False := by
    have hcont : ContinuousOn (fun w => xD1 w - xD2 w) (Set.Icc y2 (min y1 y3)) :=
      (hcD1.mono (Set.Icc_subset_Icc le_rfl hm_le1)).sub
        (hcD2.mono (Set.Icc_subset_Icc hy02 hm_le3))
    rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hy2_lt_m.le hcont
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact hD1D2_ne c hc (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hy2_lt_m.le hcont
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact hD1D2_ne c hc (sub_eq_zero.mp hc0)
  have hcrossU : (xU1 y2 < xU2 y2 ∧ xU2 (min y1 y3) < xU1 (min y1 y3)) ∨
      (xU2 y2 < xU1 y2 ∧ xU1 (min y1 y3) < xU2 (min y1 y3)) → False := by
    have hcont : ContinuousOn (fun w => xU1 w - xU2 w) (Set.Icc y2 (min y1 y3)) :=
      (hcU1.mono (Set.Icc_subset_Icc hy02 hm_le1)).sub
        (hcU2.mono (Set.Icc_subset_Icc le_rfl hm_le3))
    rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hy2_lt_m.le hcont
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact hU1U2_ne c hc (sub_eq_zero.mp hc0)
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hy2_lt_m.le hcont
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact hU1U2_ne c hc (sub_eq_zero.mp hc0)
  rcases hpat with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- Case `(+, +, +, +)`
    rcases le_or_gt y3 y1 with h31 | h13
    · have hm : min y1 y3 = y3 := min_eq_right h31
      have hlo : xD2 y2 < xD1 y2 := by
        have := h3_all y2 ⟨le_rfl, hy23⟩; simp only [↓reduceIte] at this; linarith
      have hhi : xD1 (min y1 y3) < xD2 (min y1 y3) := by
        have := h2_all (min y1 y3) ⟨hy2_lt_m, le_rfl⟩
        simp only [↓reduceIte, hm] at this ⊢; linarith
      exact hcrossD (Or.inl ⟨hlo, hhi⟩)
    · have hm : min y1 y3 = y1 := min_eq_left h13.le
      have hlo : xU2 y2 < xU1 y2 := by
        have := h1_all y2 ⟨le_rfl, hy21⟩; simp only [↓reduceIte] at this; linarith
      have hhi : xU1 (min y1 y3) < xU2 (min y1 y3) := by
        have := h2_all (min y1 y3) ⟨hy2_lt_m, le_rfl⟩
        simp only [↓reduceIte, hm] at this ⊢; linarith
      exact hcrossU (Or.inr ⟨hlo, hhi⟩)
  · -- Case `(+, +, -, -)`
    have hlo : xD1 y2 < xD2 y2 := by
      have := h3_all y2 ⟨le_rfl, hy23⟩; simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith
    rcases le_or_gt y3 y1 with h31 | h13
    · have hm : min y1 y3 = y3 := min_eq_right h31
      have hhi : xD2 (min y1 y3) < xD1 (min y1 y3) := by
        have := h2_all (min y1 y3) ⟨hy2_lt_m, le_rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hm] at this ⊢; linarith
      exact hcrossD (Or.inr ⟨hlo, hhi⟩)
    · have hm : min y1 y3 = y1 := min_eq_left h13.le
      have hhi : xD2 (min y1 y3) < xD1 (min y1 y3) := by
        have := h0_all (min y1 y3) ⟨lt_of_le_of_lt hy02 hy2_lt_m, le_rfl⟩
        rw [hm] at this ⊢; linarith
      exact hcrossD (Or.inr ⟨hlo, hhi⟩)
  · -- Case `(+, -, -, +)`
    have hlo : xU1 y2 < xU2 y2 := by
      have := h1_all y2 ⟨le_rfl, hy21⟩; simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith
    rcases le_or_gt y3 y1 with h31 | h13
    · have hm : min y1 y3 = y3 := min_eq_right h31
      have hhi : xU2 (min y1 y3) < xU1 (min y1 y3) := by
        have := h0_all (min y1 y3) ⟨lt_of_le_of_lt hy02 hy2_lt_m, le_rfl⟩
        rw [hm] at this ⊢; linarith
      exact hcrossU (Or.inl ⟨hlo, hhi⟩)
    · have hm : min y1 y3 = y1 := min_eq_left h13.le
      have hhi : xU2 (min y1 y3) < xU1 (min y1 y3) := by
        have := h2_all (min y1 y3) ⟨hy2_lt_m, le_rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hm] at this ⊢; linarith
      exact hcrossU (Or.inl ⟨hlo, hhi⟩)
  · -- Case `(+, -, +, -)`
    let z : ℝ := (y2 + min y1 y3) / 2
    have hz_gt2 : y2 < z := by dsimp [z]; linarith
    have hz_ltm : z < min y1 y3 := by dsimp [z]; linarith
    have h0 := h0_all z ⟨lt_of_le_of_lt hy02 hz_gt2, hz_ltm.le⟩
    have h1 := h1_all z ⟨hz_gt2.le, lt_of_lt_of_le hz_ltm hm_le1⟩
    have h2 := h2_all z ⟨hz_gt2, hz_ltm.le⟩
    have h3 := h3_all z ⟨hz_gt2.le, lt_of_lt_of_le hz_ltm hm_le3⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
    linarith

private lemma fourExtremum_core {a0 a1 a2 a3 : ℝ} (ha02 : a0 ≤ a2) (ha21 : a2 < a1)
    (ha23 : a2 < a3) {fU1 fD1 fU2 fD2 : ℝ → ℝ}
    (cU1 : ContinuousOn fU1 (Set.Icc a0 a1)) (cD1 : ContinuousOn fD1 (Set.Icc a2 a1))
    (cU2 : ContinuousOn fU2 (Set.Icc a2 a3)) (cD2 : ContinuousOn fD2 (Set.Icc a0 a3))
    (m1 : fU1 a1 = fD1 a1) (m2 : fD1 a2 = fU2 a2) (m3 : fU2 a3 = fD2 a3)
    (n0 : ∀ z ∈ Set.Ioc a0 (min a1 a3), fD2 z ≠ fU1 z)
    (n1 : ∀ z ∈ Set.Ico a2 a1, fD1 z ≠ fU1 z)
    (n2 : ∀ z ∈ Set.Ioc a2 (min a1 a3), fD1 z ≠ fU2 z)
    (n3 : ∀ z ∈ Set.Ico a2 a3, fD2 z ≠ fU2 z)
    (nD : ∀ z ∈ Set.Icc a2 (min a1 a3), fD1 z ≠ fD2 z)
    (nU : ∀ z ∈ Set.Icc a2 (min a1 a3), fU1 z ≠ fU2 z)
    (q0 q1 q2 q3 : Bool)
    (l0 : ∃ z ∈ Set.Ioc a0 (min a1 a3), if q0 then fD2 z < fU1 z else fU1 z < fD2 z)
    (l1 : ∃ z ∈ Set.Ico a2 a1, if q1 then fD1 z < fU1 z else fU1 z < fD1 z)
    (l2 : ∃ z ∈ Set.Ioc a2 (min a1 a3), if q2 then fD1 z < fU2 z else fU2 z < fD1 z)
    (l3 : ∃ z ∈ Set.Ico a2 a3, if q3 then fD2 z < fU2 z else fU2 z < fD2 z)
    (hq : (q0 != q1) = (q2 != q3)) : False := by
  cases q0 with
  | true =>
    have hpat : (q1 = true ∧ q2 = true ∧ q3 = true) ∨ (q1 = true ∧ q2 = false ∧ q3 = false) ∨
        (q1 = false ∧ q2 = false ∧ q3 = true) ∨ (q1 = false ∧ q2 = true ∧ q3 = false) := by
      cases q1 <;> cases q2 <;> cases q3 <;> simp at hq ⊢
    exact fourExtremum_core_pos ha02 ha21 ha23 cU1 cD1 cU2 cD2 m1 m2 m3 n0 n1 n2 n3 nD nU
      (by simpa using l0) q1 q2 q3 l1 l2 l3 hpat
  | false =>
    have hpat : ((!q1) = true ∧ (!q2) = true ∧ (!q3) = true) ∨
        ((!q1) = true ∧ (!q2) = false ∧ (!q3) = false) ∨
        ((!q1) = false ∧ (!q2) = false ∧ (!q3) = true) ∨
        ((!q1) = false ∧ (!q2) = true ∧ (!q3) = false) := by
      cases q1 <;> cases q2 <;> cases q3 <;> simp at hq ⊢
    refine fourExtremum_core_pos ha02 ha21 ha23 cU1.neg cD1.neg cU2.neg cD2.neg
      (by simp [m1]) (by simp [m2]) (by simp [m3])
      (fun z hz h => n0 z hz (neg_inj.mp h)) (fun z hz h => n1 z hz (neg_inj.mp h))
      (fun z hz h => n2 z hz (neg_inj.mp h)) (fun z hz h => n3 z hz (neg_inj.mp h))
      (fun z hz h => nD z hz (neg_inj.mp h)) (fun z hz h => nU z hz (neg_inj.mp h))
      ?_ (!q1) (!q2) (!q3) ?_ ?_ ?_ hpat
    · obtain ⟨z, hz, hlt⟩ := l0; exact ⟨z, hz, by simpa using hlt⟩
    · obtain ⟨z, hz, hlt⟩ := l1; refine ⟨z, hz, ?_⟩; cases q1 <;> simpa using hlt
    · obtain ⟨z, hz, hlt⟩ := l2; refine ⟨z, hz, ?_⟩; cases q2 <;> simpa using hlt
    · obtain ⟨z, hz, hlt⟩ := l3; refine ⟨z, hz, ?_⟩; cases q3 <;> simpa using hlt

private lemma fourExtremum_loc_min {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (ℓ : Plane →ₗ[ℝ] ℝ) (w : Plane)
    (hℓ_eq : ∀ v : Plane, ℓ v = w.1 * v.1 + w.2 * v.2) (hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2)
    (j_prev j_next : Fin n) (tPrev tNext : ℝ → ℝ) (yMin yTop : ℝ)
    (hlt : yMin < yTop)
    (ha_pos : 0 < ℓ (s.steps (π j_next))) (hb_neg : ℓ (s.steps (π j_prev)) < 0)
    (hwalk : ∀ ε, 0 < ε → ε < yTop - yMin →
      ε ≤ ℓ (s.steps (π j_next)) → ε ≤ -ℓ (s.steps (π j_prev)) →
      s.walk π (tNext (yMin + ε)) =
        s.waypoint π j_next.val + (ε / ℓ (s.steps (π j_next))) • s.steps (π j_next) ∧
      s.walk π (tPrev (yMin + ε)) =
        s.waypoint π j_next.val - (ε / (-ℓ (s.steps (π j_prev)))) • s.steps (π j_prev))
    (b : Bool)
    (hdet : if b then 0 < det2 (s.steps (π j_prev)) (s.steps (π j_next))
      else det2 (s.steps (π j_prev)) (s.steps (π j_next)) < 0) :
    ∃ z ∈ Set.Ioc yMin yTop,
      if b then det2 (s.walk π (tPrev z)) w < det2 (s.walk π (tNext z)) w
      else det2 (s.walk π (tNext z)) w < det2 (s.walk π (tPrev z)) w := by
  let a := s.steps (π j_next)
  let bv := s.steps (π j_prev)
  let ε := min (yTop - yMin) (min (ℓ a) (-ℓ bv)) / 2
  have hε_pos : 0 < ε :=
    div_pos (lt_min (by linarith) (lt_min ha_pos (by linarith))) (by norm_num)
  have hε_top : ε < yTop - yMin := by
    have : ε ≤ (yTop - yMin) / 2 := by
      dsimp [ε]; linarith [min_le_left (yTop - yMin) (min (ℓ a) (-ℓ bv))]
    linarith
  have hε_a : ε ≤ ℓ a := by
    dsimp [ε]
    linarith [min_le_right (yTop - yMin) (min (ℓ a) (-ℓ bv)), min_le_left (ℓ a) (-ℓ bv)]
  have hε_b : ε ≤ -ℓ bv := by
    dsimp [ε]
    linarith [min_le_right (yTop - yMin) (min (ℓ a) (-ℓ bv)), min_le_right (ℓ a) (-ℓ bv)]
  obtain ⟨hN, hP⟩ := hwalk ε hε_pos hε_top hε_a hε_b
  have hdiff : det2 (s.walk π (tNext (yMin + ε))) w - det2 (s.walk π (tPrev (yMin + ε))) w =
      ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 bv a) / (ℓ a * (-ℓ bv)) := by
    rw [hN, hP]
    have h1 : ℓ a ≠ 0 := ha_pos.ne'
    have h2 : ℓ bv ≠ 0 := hb_neg.ne
    dsimp only [det2, a, bv] at h1 h2 ⊢
    rw [hℓ_eq (s.steps (π j_next))] at h1 ⊢
    rw [hℓ_eq (s.steps (π j_prev))] at h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    field_simp [h1, h2]; ring
  refine ⟨yMin + ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hden : 0 < ℓ a * (-ℓ bv) := mul_pos ha_pos (by linarith)
  cases b with
  | true =>
    simp only [↓reduceIte] at hdet ⊢
    have hpos : 0 < ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 bv a) / (ℓ a * (-ℓ bv)) :=
      div_pos (mul_pos hε_pos (mul_pos hw_sq hdet)) hden
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hdet ⊢
    have hneg : ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 bv a) / (ℓ a * (-ℓ bv)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos (mul_neg_of_pos_of_neg hw_sq hdet)) hden
    linarith

private lemma fourExtremum_loc_max {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (ℓ : Plane →ₗ[ℝ] ℝ) (w : Plane)
    (hℓ_eq : ∀ v : Plane, ℓ v = w.1 * v.1 + w.2 * v.2) (hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2)
    (j_prev j_next : Fin n) (tPrev tNext : ℝ → ℝ) (yBot yMax : ℝ)
    (hlt : yBot < yMax)
    (ha_pos : 0 < ℓ (s.steps (π j_prev))) (hb_neg : ℓ (s.steps (π j_next)) < 0)
    (hwalk : ∀ ε, 0 < ε → ε < yMax - yBot →
      ε ≤ ℓ (s.steps (π j_prev)) → ε ≤ -ℓ (s.steps (π j_next)) →
      s.walk π (tPrev (yMax - ε)) =
        s.waypoint π j_next.val - (ε / ℓ (s.steps (π j_prev))) • s.steps (π j_prev) ∧
      s.walk π (tNext (yMax - ε)) =
        s.waypoint π j_next.val + (ε / (-ℓ (s.steps (π j_next)))) • s.steps (π j_next))
    (b : Bool)
    (hdet : if b then 0 < det2 (s.steps (π j_prev)) (s.steps (π j_next))
      else det2 (s.steps (π j_prev)) (s.steps (π j_next)) < 0) :
    ∃ z ∈ Set.Ico yBot yMax,
      if b then det2 (s.walk π (tNext z)) w < det2 (s.walk π (tPrev z)) w
      else det2 (s.walk π (tPrev z)) w < det2 (s.walk π (tNext z)) w := by
  let a := s.steps (π j_prev)
  let bv := s.steps (π j_next)
  let ε := min (yMax - yBot) (min (ℓ a) (-ℓ bv)) / 2
  have hε_pos : 0 < ε :=
    div_pos (lt_min (by linarith) (lt_min ha_pos (by linarith))) (by norm_num)
  have hε_bot : ε < yMax - yBot := by
    have : ε ≤ (yMax - yBot) / 2 := by
      dsimp [ε]; linarith [min_le_left (yMax - yBot) (min (ℓ a) (-ℓ bv))]
    linarith
  have hε_a : ε ≤ ℓ a := by
    dsimp [ε]
    linarith [min_le_right (yMax - yBot) (min (ℓ a) (-ℓ bv)), min_le_left (ℓ a) (-ℓ bv)]
  have hε_b : ε ≤ -ℓ bv := by
    dsimp [ε]
    linarith [min_le_right (yMax - yBot) (min (ℓ a) (-ℓ bv)), min_le_right (ℓ a) (-ℓ bv)]
  obtain ⟨hP, hN⟩ := hwalk ε hε_pos hε_bot hε_a hε_b
  have hdiff : det2 (s.walk π (tPrev (yMax - ε))) w - det2 (s.walk π (tNext (yMax - ε))) w =
      ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 a bv) / (ℓ a * (-ℓ bv)) := by
    rw [hP, hN]
    have h1 : ℓ a ≠ 0 := ha_pos.ne'
    have h2 : ℓ bv ≠ 0 := hb_neg.ne
    dsimp only [det2, a, bv] at h1 h2 ⊢
    rw [hℓ_eq (s.steps (π j_prev))] at h1 ⊢
    rw [hℓ_eq (s.steps (π j_next))] at h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    field_simp [h1, h2]; ring
  refine ⟨yMax - ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hden : 0 < ℓ a * (-ℓ bv) := mul_pos ha_pos (by linarith)
  cases b with
  | true =>
    simp only [↓reduceIte] at hdet ⊢
    have hpos : 0 < ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 a bv) / (ℓ a * (-ℓ bv)) :=
      div_pos (mul_pos hε_pos (mul_pos hw_sq hdet)) hden
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hdet ⊢
    have hneg : ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 a bv) / (ℓ a * (-ℓ bv)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos (mul_neg_of_pos_of_neg hw_sq hdet)) hden
    linarith

/-- **4-Extremum Monotone Classification Lemma (Pure 1D IVT)**: for `n ≥ 4`, if a linear functional
`ℓ` partitions `γ_{s, π}` into two ascending blocks `[0, p1)`, `[p2, p3)` (`ℓ > 0`) and two
descending blocks `[p1, p2)`, `[p3, n)` (`ℓ < 0`) with `0 < p1 < p2 < p3 < n`, and the four
extremum turnaround determinants `d0, d1, d2, d3` are nonzero with an even number (`0`, `2`, or `4`)
of positive signs, then `γ_{s, π}` is not simple. -/
theorem not_isSimpleWalk_of_fourExtremum {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (p1 p2 p3 : ℕ)
    (hp1 : 1 ≤ p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp3n : p3 < n)
    (ℓ : Plane →ₗ[ℝ] ℝ)
    (hU1 : ∀ i : Fin n, i.val < p1 → 0 < ℓ (s.steps (π i)))
    (hD1 : ∀ i : Fin n, p1 ≤ i.val → i.val < p2 → ℓ (s.steps (π i)) < 0)
    (hU2 : ∀ i : Fin n, p2 ≤ i.val → i.val < p3 → 0 < ℓ (s.steps (π i)))
    (hD2 : ∀ i : Fin n, p3 ≤ i.val → ℓ (s.steps (π i)) < 0)
    (b0 b1 b2 b3 : Bool)
    (hd0 : if b0 then 0 < det2 (s.steps (π ⟨n - 1, by omega⟩)) (s.steps (π ⟨0, by omega⟩))
      else det2 (s.steps (π ⟨n - 1, by omega⟩)) (s.steps (π ⟨0, by omega⟩)) < 0)
    (hd1 : if b1 then 0 < det2 (s.steps (π ⟨p1 - 1, by omega⟩)) (s.steps (π ⟨p1, by omega⟩))
      else det2 (s.steps (π ⟨p1 - 1, by omega⟩)) (s.steps (π ⟨p1, by omega⟩)) < 0)
    (hd2 : if b2 then 0 < det2 (s.steps (π ⟨p2 - 1, by omega⟩)) (s.steps (π ⟨p2, by omega⟩))
      else det2 (s.steps (π ⟨p2 - 1, by omega⟩)) (s.steps (π ⟨p2, by omega⟩)) < 0)
    (hd3 : if b3 then 0 < det2 (s.steps (π ⟨p3 - 1, by omega⟩)) (s.steps (π ⟨p3, by omega⟩))
      else det2 (s.steps (π ⟨p3 - 1, by omega⟩)) (s.steps (π ⟨p3, by omega⟩)) < 0)
    (heven : (b0 != b1) = (b2 != b3)) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  have hn0 : 0 < n := by omega
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  let w : Plane := (ℓ (1, 0), ℓ (0, 1))
  have hℓ_eq : ∀ v : Plane, ℓ v = w.1 * v.1 + w.2 * v.2 := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [w]; ring
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have h0 : 0 < ℓ (s.steps (π ⟨0, hn0⟩)) := hU1 ⟨0, hn0⟩ (by dsimp; omega)
    by_contra hle
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    rw [hℓ_eq, h1, h2] at h0; linarith
  let y : Plane → ℝ := fun v => ℓ v
  let ξ : Plane → ℝ := fun v => det2 v w
  have hxy_inj : ∀ u v : Plane, ξ u = ξ v → y u = y v → u = v := by
    intro u v hξ hy
    have h1 : w.1 * (u.1 - v.1) + w.2 * (u.2 - v.2) = 0 := by
      dsimp only [y] at hy; rw [hℓ_eq, hℓ_eq] at hy; linarith
    have h2 : w.2 * (u.1 - v.1) - w.1 * (u.2 - v.2) = 0 := by
      dsimp only [ξ, det2] at hξ; linarith
    have hd1 : (w.1 ^ 2 + w.2 ^ 2) * (u.1 - v.1) = 0 := by
      calc (w.1 ^ 2 + w.2 ^ 2) * (u.1 - v.1)
          = w.1 * (w.1 * (u.1 - v.1) + w.2 * (u.2 - v.2)) +
            w.2 * (w.2 * (u.1 - v.1) - w.1 * (u.2 - v.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hd2 : (w.1 ^ 2 + w.2 ^ 2) * (u.2 - v.2) = 0 := by
      calc (w.1 ^ 2 + w.2 ^ 2) * (u.2 - v.2)
          = w.2 * (w.1 * (u.1 - v.1) + w.2 * (u.2 - v.2)) -
            w.1 * (w.2 * (u.1 - v.1) - w.1 * (u.2 - v.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    ext <;> nlinarith
  let yw : ℝ → ℝ := fun t => y (s.walk π t)
  have hyw_cont : Continuous yw := by
    have : yw = fun t => w.1 * (s.walk π t).1 + w.2 * (s.walk π t).2 := by
      funext t; exact hℓ_eq (s.walk π t)
    rw [this]; have hc := s.continuous_walk π; fun_prop
  have hξ_cont : Continuous ξ := by
    change Continuous (fun v : Plane => v.1 * w.2 - v.2 * w.1); fun_prop
  have hyw_0 : yw 0 = 0 := by simp [yw, y]
  have hyw_n : yw (n : ℝ) = 0 := by dsimp only [yw, y]; rw [s.walk_n π, map_zero]
  -- Monotonicity on each of the 4 blocks
  have hU1_mono : StrictMonoOn yw (Set.Icc (0 : ℝ) p1) := by
    simpa using strictMonoOn_Icc_of_unit_steps_eight (a := 0) (b := p1) (f := yw)
      fun r _ hrb x hx z hz hxz => by
        let idx : Fin n := ⟨r, by omega⟩
        change ℓ (s.walk π x) < ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hpos := hU1 idx hrb; nlinarith
  have hD1_anti : StrictAntiOn yw (Set.Icc (p1 : ℝ) p2) := by
    have hm := strictMonoOn_Icc_of_unit_steps_eight (a := p1) (b := p2) (f := fun t => -yw t)
      fun r hr1 hr2 x hx z hz hxz => by
        let idx : Fin n := ⟨r, by omega⟩
        change -ℓ (s.walk π x) < -ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hneg := hD1 idx hr1 hr2; nlinarith
    intro x hx z hz hxz; linarith [hm hx hz hxz]
  have hU2_mono : StrictMonoOn yw (Set.Icc (p2 : ℝ) p3) := by
    exact strictMonoOn_Icc_of_unit_steps_eight (a := p2) (b := p3) (f := yw)
      fun r hr1 hr2 x hx z hz hxz => by
        let idx : Fin n := ⟨r, by omega⟩
        change ℓ (s.walk π x) < ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hpos := hU2 idx hr1 hr2; nlinarith
  have hD2_anti : StrictAntiOn yw (Set.Icc (p3 : ℝ) n) := by
    have hm := strictMonoOn_Icc_of_unit_steps_eight (a := p3) (b := n) (f := fun t => -yw t)
      fun r hr1 hr2 x hx z hz hxz => by
        let idx : Fin n := ⟨r, hr2⟩
        change -ℓ (s.walk π x) < -ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hneg := hD2 idx hr1; nlinarith
    intro x hx z hz hxz; linarith [hm hx hz hxz]
  set y0 : ℝ := yw 0
  set y1 : ℝ := yw p1
  set y2 : ℝ := yw p2
  set y3 : ℝ := yw p3
  have hy01 : y0 < y1 := hU1_mono ⟨le_rfl, Nat.cast_nonneg p1⟩ ⟨Nat.cast_nonneg p1, le_rfl⟩
    (by exact_mod_cast hp1)
  have hy21 : y2 < y1 := hD1_anti ⟨le_rfl, by exact_mod_cast hp12.le⟩
    ⟨by exact_mod_cast hp12.le, le_rfl⟩ (by exact_mod_cast hp12)
  have hy23 : y2 < y3 := hU2_mono ⟨le_rfl, by exact_mod_cast hp23.le⟩
    ⟨by exact_mod_cast hp23.le, le_rfl⟩ (by exact_mod_cast hp23)
  have hy03 : y0 < y3 := by
    have := hD2_anti ⟨le_rfl, by exact_mod_cast hp3n.le⟩
      ⟨by exact_mod_cast hp3n.le, le_rfl⟩ (by exact_mod_cast hp3n)
    dsimp [y0, y3]; rwa [hyw_n, ← hyw_0] at this
  -- Build homeomorphism inverses for all 4 chains via a helper
  have mkHomeoUp : ∀ {a b : ℝ}, a ≤ b → StrictMonoOn yw (Set.Icc a b) →
      ∃ e : Set.Icc a b ≃ₜ Set.Icc (yw a) (yw b), ∀ t, (e t).val = yw t.val := by
    intro a b hab hm
    have himg : yw '' Set.Icc a b = Set.Icc (yw a) (yw b) :=
      hyw_cont.continuousOn.image_Icc_of_monotoneOn hab hm.monotoneOn
    have hbij : Function.Bijective (fun t : Set.Icc a b =>
        (⟨yw t.val, himg ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc (yw a) (yw b))) := by
      refine ⟨fun t1 t2 h => Subtype.ext (hm.injOn t1.property t2.property
        (congrArg Subtype.val h)), ?_⟩
      rintro ⟨z, hz⟩; rw [← himg] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact ⟨⟨t, ht⟩, rfl⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _), fun _ => rfl⟩
  have mkHomeoDn : ∀ {a b : ℝ}, a ≤ b → StrictAntiOn yw (Set.Icc a b) →
      ∃ e : Set.Icc a b ≃ₜ Set.Icc (yw b) (yw a), ∀ t, (e t).val = yw t.val := by
    intro a b hab ha
    have himg : yw '' Set.Icc a b = Set.Icc (yw b) (yw a) :=
      hyw_cont.continuousOn.image_Icc_of_antitoneOn hab ha.antitoneOn
    have hbij : Function.Bijective (fun t : Set.Icc a b =>
        (⟨yw t.val, himg ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc (yw b) (yw a))) := by
      refine ⟨fun t1 t2 h => Subtype.ext (ha.injOn t1.property t2.property
        (congrArg Subtype.val h)), ?_⟩
      rintro ⟨z, hz⟩; rw [← himg] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact ⟨⟨t, ht⟩, rfl⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _), fun _ => rfl⟩
  obtain ⟨eU1, heU1⟩ := mkHomeoUp (Nat.cast_nonneg p1) hU1_mono
  obtain ⟨eD1, heD1⟩ := mkHomeoDn (by exact_mod_cast hp12.le) hD1_anti
  obtain ⟨eU2, heU2⟩ := mkHomeoUp (by exact_mod_cast hp23.le) hU2_mono
  obtain ⟨eD2, heD2⟩ := mkHomeoDn (by exact_mod_cast hp3n.le) hD2_anti
  -- Clamped continuous functions `tU1, tD1, tU2, tD2 : ℝ → ℝ`
  let cl (a b : ℝ) (hab : a ≤ b) (z : ℝ) : Set.Icc a b :=
    ⟨max a (min b z), le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl_cont : ∀ {a b : ℝ} (hab : a ≤ b), Continuous (cl a b hab) := fun hab =>
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl_eq : ∀ {a b : ℝ} (hab : a ≤ b) {z : ℝ} (hz : z ∈ Set.Icc a b),
      (cl a b hab z).val = z := fun _ _ hz => by
    simp [cl, min_eq_right hz.2, max_eq_right hz.1]
  have hy0_eq_n : yw (n : ℝ) = y0 := by rw [hyw_n, hyw_0]
  let tU1 : ℝ → ℝ := fun z => (eU1.symm (cl y0 y1 hy01.le z)).val
  let tD1 : ℝ → ℝ := fun z => (eD1.symm (cl y2 y1 hy21.le z)).val
  let tU2 : ℝ → ℝ := fun z => (eU2.symm (cl y2 y3 hy23.le z)).val
  let tD2 : ℝ → ℝ := fun z =>
    (eD2.symm (cl (yw n) y3 (by rw [hy0_eq_n]; exact hy03.le) z)).val
  let xU1 : ℝ → ℝ := fun z => ξ (s.walk π (tU1 z))
  let xD1 : ℝ → ℝ := fun z => ξ (s.walk π (tD1 z))
  let xU2 : ℝ → ℝ := fun z => ξ (s.walk π (tU2 z))
  let xD2 : ℝ → ℝ := fun z => ξ (s.walk π (tD2 z))
  have hcU1 : ContinuousOn xU1 (Set.Icc y0 y1) :=
    ((hξ_cont.comp (s.continuous_walk π)).comp
      ((continuous_subtypeVal.comp eU1.symm.continuous).comp (hcl_cont hy01.le))).continuousOn
  have hcD1 : ContinuousOn xD1 (Set.Icc y2 y1) :=
    ((hξ_cont.comp (s.continuous_walk π)).comp
      ((continuous_subtypeVal.comp eD1.symm.continuous).comp (hcl_cont hy21.le))).continuousOn
  have hcU2 : ContinuousOn xU2 (Set.Icc y2 y3) :=
    ((hξ_cont.comp (s.continuous_walk π)).comp
      ((continuous_subtypeVal.comp eU2.symm.continuous).comp (hcl_cont hy23.le))).continuousOn
  have hcD2 : ContinuousOn xD2 (Set.Icc y0 y3) :=
    ((hξ_cont.comp (s.continuous_walk π)).comp
      ((continuous_subtypeVal.comp eD2.symm.continuous).comp
        (hcl_cont (by rw [hy0_eq_n]; exact hy03.le)))).continuousOn
  -- Evaluation identities `yw (tC z) = z` and unique-value characterization
  have hy_tU1 : ∀ z ∈ Set.Icc y0 y1, yw (tU1 z) = z := fun z hz => by
    have h1 := heU1 (eU1.symm (cl y0 y1 hy01.le z))
    rw [eU1.apply_symm_apply] at h1; exact h1.symm.trans (hcl_eq hy01.le hz)
  have hy_tD1 : ∀ z ∈ Set.Icc y2 y1, yw (tD1 z) = z := fun z hz => by
    have h1 := heD1 (eD1.symm (cl y2 y1 hy21.le z))
    rw [eD1.apply_symm_apply] at h1; exact h1.symm.trans (hcl_eq hy21.le hz)
  have hy_tU2 : ∀ z ∈ Set.Icc y2 y3, yw (tU2 z) = z := fun z hz => by
    have h1 := heU2 (eU2.symm (cl y2 y3 hy23.le z))
    rw [eU2.apply_symm_apply] at h1; exact h1.symm.trans (hcl_eq hy23.le hz)
  have hy_tD2 : ∀ z ∈ Set.Icc y0 y3, yw (tD2 z) = z := fun z hz => by
    have hle : yw (n : ℝ) ≤ y3 := by rw [hy0_eq_n]; exact hy03.le
    have h1 := heD2 (eD2.symm (cl (yw n) y3 hle z))
    rw [eD2.apply_symm_apply] at h1
    exact h1.symm.trans (hcl_eq hle (by rw [hy0_eq_n]; exact hz))
  have htU1_mem : ∀ z, tU1 z ∈ Set.Icc (0 : ℝ) p1 := fun z => (eU1.symm _).property
  have htD1_mem : ∀ z, tD1 z ∈ Set.Icc (p1 : ℝ) p2 := fun z => (eD1.symm _).property
  have htU2_mem : ∀ z, tU2 z ∈ Set.Icc (p2 : ℝ) p3 := fun z => (eU2.symm _).property
  have htD2_mem : ∀ z, tD2 z ∈ Set.Icc (p3 : ℝ) n := fun z => (eD2.symm _).property
  have htU1_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) p1 → tU1 (yw t) = t := fun {t} ht => by
    have hyz : yw t ∈ Set.Icc y0 y1 :=
      ⟨hU1_mono.monotoneOn ⟨le_rfl, Nat.cast_nonneg p1⟩ ht ht.1,
       hU1_mono.monotoneOn ht ⟨Nat.cast_nonneg p1, le_rfl⟩ ht.2⟩
    exact hU1_mono.injOn (htU1_mem _) ht (hy_tU1 _ hyz)
  have htD1_eq : ∀ {t : ℝ}, t ∈ Set.Icc (p1 : ℝ) p2 → tD1 (yw t) = t := fun {t} ht => by
    have hyz : yw t ∈ Set.Icc y2 y1 :=
      ⟨hD1_anti.antitoneOn ht ⟨by exact_mod_cast hp12.le, le_rfl⟩ ht.2,
       hD1_anti.antitoneOn ⟨le_rfl, by exact_mod_cast hp12.le⟩ ht ht.1⟩
    exact hD1_anti.injOn (htD1_mem _) ht (hy_tD1 _ hyz)
  have htU2_eq : ∀ {t : ℝ}, t ∈ Set.Icc (p2 : ℝ) p3 → tU2 (yw t) = t := fun {t} ht => by
    have hyz : yw t ∈ Set.Icc y2 y3 :=
      ⟨hU2_mono.monotoneOn ⟨le_rfl, by exact_mod_cast hp23.le⟩ ht ht.1,
       hU2_mono.monotoneOn ht ⟨by exact_mod_cast hp23.le, le_rfl⟩ ht.2⟩
    exact hU2_mono.injOn (htU2_mem _) ht (hy_tU2 _ hyz)
  have htD2_eq : ∀ {t : ℝ}, t ∈ Set.Icc (p3 : ℝ) n → tD2 (yw t) = t := fun {t} ht => by
    have hyz : yw t ∈ Set.Icc y0 y3 :=
      ⟨by rw [← hy0_eq_n]; exact hD2_anti.antitoneOn ht ⟨by exact_mod_cast hp3n.le, le_rfl⟩ ht.2,
       hD2_anti.antitoneOn ⟨le_rfl, by exact_mod_cast hp3n.le⟩ ht ht.1⟩
    exact hD2_anti.injOn (htD2_mem _) ht (hy_tD2 _ hyz)
  -- Endpoint meetings
  have hmeet0 : xD2 y0 = xU1 y0 := by
    dsimp only [xD2, xU1]
    rw [show tU1 y0 = 0 from htU1_eq ⟨le_rfl, Nat.cast_nonneg p1⟩,
      show tD2 y0 = n from by rw [← hy0_eq_n]; exact htD2_eq ⟨by exact_mod_cast hp3n.le, le_rfl⟩,
      s.walk_zero, s.walk_n]
  have hmeet1 : xU1 y1 = xD1 y1 := by
    dsimp only [xU1, xD1]
    rw [show tU1 y1 = p1 from htU1_eq ⟨Nat.cast_nonneg p1, le_rfl⟩,
      show tD1 y1 = p1 from htD1_eq ⟨le_rfl, by exact_mod_cast hp12.le⟩]
  have hmeet2 : xD1 y2 = xU2 y2 := by
    dsimp only [xD1, xU2]
    rw [show tD1 y2 = p2 from htD1_eq ⟨by exact_mod_cast hp12.le, le_rfl⟩,
      show tU2 y2 = p2 from htU2_eq ⟨le_rfl, by exact_mod_cast hp23.le⟩]
  have hmeet3 : xU2 y3 = xD2 y3 := by
    dsimp only [xU2, xD2]
    rw [show tU2 y3 = p3 from htU2_eq ⟨by exact_mod_cast hp23.le, le_rfl⟩,
      show tD2 y3 = p3 from htD2_eq ⟨le_rfl, by exact_mod_cast hp3n.le⟩]
  -- Helper: injectivity of `walk` on `[0, n)` gives `xC1 z ≠ xC2 z` whenever `tC1 z ≠ tC2 z`
  -- and both lie in `[0, n)`.
  have hne_of_tne : ∀ {t1 t2 : ℝ}, t1 ∈ Set.Ico (0 : ℝ) n → t2 ∈ Set.Ico (0 : ℝ) n →
      t1 ≠ t2 → yw t1 = yw t2 → ξ (s.walk π t1) ≠ ξ (s.walk π t2) := fun ht1 ht2 hne hy hξ =>
    hne (hinj ht1 ht2 (hxy_inj _ _ hξ hy))
  have htD2_lt_n : ∀ {z : ℝ}, y0 < z → z ≤ y3 → tD2 z < (n : ℝ) := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htD2_mem z).2 fun heq => by
      have : yw (tD2 z) = y0 := by rw [heq, hy0_eq_n]
      linarith [hy_tD2 z ⟨hz1.le, hz2⟩]
  have htU1_lt_p1 : ∀ {z : ℝ}, y0 ≤ z → z < y1 → tU1 z < (p1 : ℝ) := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htU1_mem z).2 fun heq => by
      have : yw (tU1 z) = y1 := by rw [heq]
      linarith [hy_tU1 z ⟨hz1, hz2.le⟩]
  have htD1_gt_p1 : ∀ {z : ℝ}, y2 ≤ z → z < y1 → (p1 : ℝ) < tD1 z := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htD1_mem z).1 fun heq => by
      have : yw (tD1 z) = y1 := by rw [← heq]
      linarith [hy_tD1 z ⟨hz1, hz2.le⟩]
  have htD1_lt_p2 : ∀ {z : ℝ}, y2 < z → z ≤ y1 → tD1 z < (p2 : ℝ) := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htD1_mem z).2 fun heq => by
      have : yw (tD1 z) = y2 := by rw [heq]
      linarith [hy_tD1 z ⟨hz1.le, hz2⟩]
  have htU2_gt_p2 : ∀ {z : ℝ}, y2 < z → z ≤ y3 → (p2 : ℝ) < tU2 z := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htU2_mem z).1 fun heq => by
      have : yw (tU2 z) = y2 := by rw [← heq]
      linarith [hy_tU2 z ⟨hz1.le, hz2⟩]
  have htU2_lt_p3 : ∀ {z : ℝ}, y2 ≤ z → z < y3 → tU2 z < (p3 : ℝ) := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htU2_mem z).2 fun heq => by
      have : yw (tU2 z) = y3 := by rw [heq]
      linarith [hy_tU2 z ⟨hz1, hz2.le⟩]
  have htD2_gt_p3 : ∀ {z : ℝ}, y0 ≤ z → z < y3 → (p3 : ℝ) < tD2 z := fun {z} hz1 hz2 =>
    lt_of_le_of_ne (htD2_mem z).1 fun heq => by
      have : yw (tD2 z) = y3 := by rw [← heq]
      linarith [hy_tD2 z ⟨hz1, hz2.le⟩]
  -- Non-intersection of the 6 pairs of chains
  have hp1_lt_p2 : (p1 : ℝ) < p2 := by exact_mod_cast hp12
  have hp2_lt_p3 : (p2 : ℝ) < p3 := by exact_mod_cast hp23
  have hp3_lt_n : (p3 : ℝ) < n := by exact_mod_cast hp3n
  have hD2U1_ne : ∀ z ∈ Set.Ioc y0 (min y1 y3), xD2 z ≠ xU1 z := fun z hz =>
    hne_of_tne ⟨le_trans (Nat.cast_nonneg p3) (htD2_mem z).1,
      htD2_lt_n hz.1 (hz.2.trans (min_le_right _ _))⟩
      ⟨(htU1_mem z).1, lt_of_le_of_lt (htU1_mem z).2 (by linarith)⟩
      (by linarith [(htU1_mem z).2, (htD2_mem z).1])
      ((hy_tD2 z ⟨hz.1.le, hz.2.trans (min_le_right _ _)⟩).trans
        (hy_tU1 z ⟨hz.1.le, hz.2.trans (min_le_left _ _)⟩).symm)
  have hD1U1_ne : ∀ z ∈ Set.Ico (max y0 y2) y1, xD1 z ≠ xU1 z := fun z hz =>
    hne_of_tne ⟨le_trans (Nat.cast_nonneg p1) (htD1_mem z).1,
      lt_of_le_of_lt (htD1_mem z).2 (by linarith)⟩
      ⟨(htU1_mem z).1, lt_of_le_of_lt (htU1_mem z).2 (by linarith)⟩
      (by linarith [htU1_lt_p1 (le_trans (le_max_left _ _) hz.1) hz.2,
        htD1_gt_p1 (le_trans (le_max_right _ _) hz.1) hz.2])
      ((hy_tD1 z ⟨le_trans (le_max_right _ _) hz.1, hz.2.le⟩).trans
        (hy_tU1 z ⟨le_trans (le_max_left _ _) hz.1, hz.2.le⟩).symm)
  have hD1U2_ne : ∀ z ∈ Set.Ioc y2 (min y1 y3), xD1 z ≠ xU2 z := fun z hz =>
    hne_of_tne ⟨le_trans (Nat.cast_nonneg p1) (htD1_mem z).1,
      lt_of_le_of_lt (htD1_mem z).2 (by linarith)⟩
      ⟨le_trans (Nat.cast_nonneg p2) (htU2_mem z).1, lt_of_le_of_lt (htU2_mem z).2 (by linarith)⟩
      (by linarith [htD1_lt_p2 hz.1 (hz.2.trans (min_le_left _ _)),
        htU2_gt_p2 hz.1 (hz.2.trans (min_le_right _ _))])
      ((hy_tD1 z ⟨hz.1.le, hz.2.trans (min_le_left _ _)⟩).trans
        (hy_tU2 z ⟨hz.1.le, hz.2.trans (min_le_right _ _)⟩).symm)
  have hD2U2_ne : ∀ z ∈ Set.Ico (max y0 y2) y3, xD2 z ≠ xU2 z := fun z hz => by
    by_cases hz0 : z = y0
    · subst hz0
      have htU2_p : tU2 y0 ∈ Set.Ico (0 : ℝ) n :=
        ⟨le_trans (Nat.cast_nonneg p2) (htU2_mem y0).1, lt_of_le_of_lt (htU2_mem y0).2 hp3_lt_n⟩
      have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) n := ⟨le_rfl, by exact_mod_cast hn0⟩
      have hne0 : (0 : ℝ) ≠ tU2 y0 := by
        linarith [(htU2_mem y0).1, (by exact_mod_cast hp1 : (1 : ℝ) ≤ p1)]
      have hwalk := hne_of_tne h0_mem htU2_p hne0
        (hy_tU2 y0 ⟨(le_max_right _ _).trans hz.1, hz.2.le⟩).symm
      rw [show xD2 y0 = ξ (s.walk π 0) by
        dsimp only [xD2]
        rw [show tD2 y0 = n from by
            rw [← hy0_eq_n]; exact htD2_eq ⟨by exact_mod_cast hp3n.le, le_rfl⟩,
          s.walk_n, ← s.walk_zero]]
      exact hwalk
    · have hz_gt0 : y0 < z := lt_of_le_of_ne ((le_max_left _ _).trans hz.1) (Ne.symm hz0)
      exact hne_of_tne ⟨le_trans (Nat.cast_nonneg p3) (htD2_mem z).1, htD2_lt_n hz_gt0 hz.2.le⟩
        ⟨le_trans (Nat.cast_nonneg p2) (htU2_mem z).1, lt_of_le_of_lt (htU2_mem z).2 hp3_lt_n⟩
        (by linarith [htU2_lt_p3 ((le_max_right _ _).trans hz.1) hz.2,
          htD2_gt_p3 ((le_max_left _ _).trans hz.1) hz.2])
        ((hy_tD2 z ⟨(le_max_left _ _).trans hz.1, hz.2.le⟩).trans
          (hy_tU2 z ⟨(le_max_right _ _).trans hz.1, hz.2.le⟩).symm)
  have hD1D2_ne : ∀ z ∈ Set.Icc (max y0 y2) (min y1 y3), xD1 z ≠ xD2 z := fun z hz => by
    by_cases hz0 : z = y0
    · subst hz0
      have htD1_p : tD1 y0 ∈ Set.Ico (0 : ℝ) n :=
        ⟨le_trans (Nat.cast_nonneg p1) (htD1_mem y0).1,
         lt_of_le_of_lt (htD1_mem y0).2 (by linarith)⟩
      have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) n := ⟨le_rfl, by exact_mod_cast hn0⟩
      have hne0 : tD1 y0 ≠ 0 := by
        linarith [(htD1_mem y0).1, (by exact_mod_cast hp1 : (1 : ℝ) ≤ p1)]
      have hwalk := hne_of_tne htD1_p h0_mem hne0
        (hy_tD1 y0 ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩)
      rw [show xD2 y0 = ξ (s.walk π 0) by
        dsimp only [xD2]
        rw [show tD2 y0 = n from by
            rw [← hy0_eq_n]; exact htD2_eq ⟨by exact_mod_cast hp3n.le, le_rfl⟩,
          s.walk_n, ← s.walk_zero]]
      exact hwalk
    · have hz_gt0 : y0 < z := lt_of_le_of_ne ((le_max_left _ _).trans hz.1) (Ne.symm hz0)
      exact hne_of_tne ⟨le_trans (Nat.cast_nonneg p1) (htD1_mem z).1,
        lt_of_le_of_lt (htD1_mem z).2 (by linarith)⟩
        ⟨le_trans (Nat.cast_nonneg p3) (htD2_mem z).1,
         htD2_lt_n hz_gt0 (hz.2.trans (min_le_right _ _))⟩
        (by linarith [(htD1_mem z).2, (htD2_mem z).1])
        ((hy_tD1 z ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩).trans
          (hy_tD2 z ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩).symm)
  have hU1U2_ne : ∀ z ∈ Set.Icc (max y0 y2) (min y1 y3), xU1 z ≠ xU2 z := fun z hz =>
    hne_of_tne ⟨(htU1_mem z).1, lt_of_le_of_lt (htU1_mem z).2 (by linarith)⟩
      ⟨le_trans (Nat.cast_nonneg p2) (htU2_mem z).1, lt_of_le_of_lt (htU2_mem z).2 hp3_lt_n⟩
      (by linarith [(htU1_mem z).2, (htU2_mem z).1])
      ((hy_tU1 z ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩).trans
        (hy_tU2 z ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩).symm)
  -- Instantiate the 4 local order facts
  have hloc0 : ∃ z ∈ Set.Ioc y0 (min y1 y3), if b0 then xD2 z < xU1 z else xU1 z < xD2 z := by
    apply fourExtremum_loc_min s π ℓ w hℓ_eq hw_sq ⟨n - 1, by omega⟩ ⟨0, hn0⟩ tD2 tU1 y0
      (min y1 y3)
      (lt_min hy01 hy03) (hU1 ⟨0, hn0⟩ (by dsimp; omega)) (hD2 ⟨n - 1, by omega⟩ (by dsimp; omega))
      _ b0 hd0
    intro ε hε _ hεa hεb
    let a := s.steps (π ⟨0, hn0⟩)
    let bv := s.steps (π ⟨n - 1, by omega⟩)
    have ha_pos : 0 < y a := hU1 ⟨0, hn0⟩ (by dsimp; omega)
    have hb_neg : y bv < 0 := hD2 ⟨n - 1, by omega⟩ (by dsimp; omega)
    let tN := ε / y a
    let tP := (n : ℝ) - ε / (-y bv)
    have htN_Icc : tN ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos hε ha_pos).le, (div_le_one ha_pos).mpr hεa⟩
    have hcast_n : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    have htP_Icc : tP ∈ Set.Icc (((n - 1 : ℕ) : ℝ)) (n : ℝ) :=
      ⟨by dsimp [tP]; linarith [(div_le_one (by linarith : 0 < -y bv)).mpr hεb],
       by dsimp [tP]; linarith [(div_pos hε (by linarith : 0 < -y bv)).le]⟩
    have hwN : s.walk π tN = s.waypoint π 0 + (ε / y a) • a := by
      rw [s.walk_eq_on_Icc π ⟨0, hn0⟩ ⟨by simpa using htN_Icc.1, by simpa using htN_Icc.2⟩]
      simp [tN, a]
    have hwP : s.walk π tP = s.waypoint π 0 - (ε / (-y bv)) • bv := by
      rw [s.walk_eq_on_Icc π ⟨n - 1, by omega⟩
        ⟨htP_Icc.1, by change tP ≤ ((n - 1 : ℕ) : ℝ) + 1; rw [hcast_n]; exact htP_Icc.2⟩]
      have hlast : s.waypoint π (n - 1) = -bv := by
        have hs := s.waypoint_succ π ⟨n - 1, by omega⟩
        rw [show n - 1 + 1 = n by omega, s.waypoint_self] at hs
        exact eq_neg_of_add_eq_zero_left hs.symm
      rw [hlast, show tP - ((n - 1 : ℕ) : ℝ) = 1 - ε / (-y bv) by dsimp [tP]; linarith,
        sub_smul, one_smul, s.waypoint_zero]
      change -bv + (bv - (ε / (-y bv)) • bv) = 0 - (ε / (-y bv)) • bv; abel
    have hyN : yw tN = y0 + ε := by
      dsimp [yw, y, y0]; rw [hwN, s.walk_zero, s.waypoint_zero, zero_add, map_zero, zero_add,
        map_smul, smul_eq_mul]; have h1 : ℓ a ≠ 0 := ha_pos.ne'; dsimp [y]; field_simp [h1]
    have hyP : yw tP = y0 + ε := by
      dsimp [yw, y, y0]; rw [hwP, s.walk_zero, s.waypoint_zero, map_zero, zero_add, zero_sub,
        map_neg, map_smul, smul_eq_mul]; have h2 : ℓ bv ≠ 0 := hb_neg.ne; dsimp [y]; field_simp [h2]
    have htN_eq : tU1 (y0 + ε) = tN := by
      rw [← hyN]; exact htU1_eq ⟨htN_Icc.1, htN_Icc.2.trans (by exact_mod_cast hp1)⟩
    have htP_eq : tD2 (y0 + ε) = tP := by
      rw [← hyP]
      exact htD2_eq ⟨le_trans (by exact_mod_cast (show p3 ≤ n - 1 by omega)) htP_Icc.1, htP_Icc.2⟩
    rw [htN_eq, htP_eq]; exact ⟨hwN, hwP⟩
  have hloc1 : ∃ z ∈ Set.Ico (max y0 y2) y1, if b1 then xD1 z < xU1 z else xU1 z < xD1 z := by
    apply fourExtremum_loc_max s π ℓ w hℓ_eq hw_sq ⟨p1 - 1, by omega⟩ ⟨p1, by omega⟩ tU1 tD1
      (max y0 y2) y1
      (max_lt hy01 hy21) (hU1 ⟨p1 - 1, by omega⟩ (by dsimp; omega))
      (hD1 ⟨p1, by omega⟩ le_rfl (by dsimp; omega)) _ b1 hd1
    intro ε hε _ hεa hεb
    let a := s.steps (π ⟨p1 - 1, by omega⟩)
    let bv := s.steps (π ⟨p1, by omega⟩)
    have ha_pos : 0 < y a := hU1 ⟨p1 - 1, by omega⟩ (by dsimp; omega)
    have hb_neg : y bv < 0 := hD1 ⟨p1, by omega⟩ le_rfl (by dsimp; omega)
    let tP := (p1 : ℝ) - ε / y a
    let tN := (p1 : ℝ) + ε / (-y bv)
    have hcast_p1 : ((p1 - 1 : ℕ) : ℝ) + 1 = (p1 : ℝ) := by rw [Nat.cast_sub hp1]; norm_num
    have htP_Icc : tP ∈ Set.Icc (((p1 - 1 : ℕ) : ℝ)) (p1 : ℝ) :=
      ⟨by dsimp [tP]; linarith [(div_le_one ha_pos).mpr hεa],
       by dsimp [tP]; linarith [(div_pos hε ha_pos).le]⟩
    have htN_Icc : tN ∈ Set.Icc (p1 : ℝ) ((p1 : ℝ) + 1) :=
      ⟨by dsimp [tN]; linarith [(div_pos hε (by linarith : 0 < -y bv)).le],
       by dsimp [tN]; linarith [(div_le_one (by linarith : 0 < -y bv)).mpr hεb]⟩
    have hwP : s.walk π tP = s.waypoint π p1 - (ε / y a) • a := by
      rw [s.walk_eq_on_Icc π ⟨p1 - 1, by omega⟩
        ⟨htP_Icc.1, by change tP ≤ ((p1 - 1 : ℕ) : ℝ) + 1; rw [hcast_p1]; exact htP_Icc.2⟩]
      have hs := s.waypoint_succ π ⟨p1 - 1, by omega⟩
      rw [show p1 - 1 + 1 = p1 by omega] at hs
      rw [show tP - ((p1 - 1 : ℕ) : ℝ) = 1 - ε / y a by dsimp [tP]; linarith,
        hs, sub_smul, one_smul]
      change s.waypoint π (p1 - 1) + (a - (ε / y a) • a) =
        s.waypoint π (p1 - 1) + a - (ε / y a) • a; abel
    have hwN : s.walk π tN = s.waypoint π p1 + (ε / (-y bv)) • bv := by
      rw [s.walk_eq_on_Icc π ⟨p1, by omega⟩ htN_Icc,
        show tN - (p1 : ℝ) = ε / (-y bv) by dsimp [tN]; ring]
    have hyP : yw tP = y1 - ε := by
      dsimp [yw, y, y1]; rw [hwP, s.walk_nat π (by omega), map_sub, map_smul, smul_eq_mul]
      have h1 : ℓ a ≠ 0 := ha_pos.ne'; dsimp [y]; field_simp [h1]
    have hyN : yw tN = y1 - ε := by
      dsimp [yw, y, y1]; rw [hwN, s.walk_nat π (by omega), map_add, map_smul, smul_eq_mul]
      have h2 : ℓ bv ≠ 0 := hb_neg.ne; dsimp [y]; field_simp [h2]; ring
    have htP_eq : tU1 (y1 - ε) = tP := by
      rw [← hyP]; exact htU1_eq ⟨le_trans (Nat.cast_nonneg _) htP_Icc.1, htP_Icc.2⟩
    have htN_eq : tD1 (y1 - ε) = tN := by
      rw [← hyN]
      exact htD1_eq ⟨htN_Icc.1, htN_Icc.2.trans (by exact_mod_cast (show p1 + 1 ≤ p2 by omega))⟩
    rw [htP_eq, htN_eq]; exact ⟨hwP, hwN⟩
  have hloc2 : ∃ z ∈ Set.Ioc y2 (min y1 y3), if b2 then xD1 z < xU2 z else xU2 z < xD1 z := by
    apply fourExtremum_loc_min s π ℓ w hℓ_eq hw_sq ⟨p2 - 1, by omega⟩ ⟨p2, by omega⟩ tD1 tU2 y2
      (min y1 y3)
      (lt_min hy21 hy23) (hU2 ⟨p2, by omega⟩ le_rfl (by dsimp; omega))
      (hD1 ⟨p2 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) _ b2 hd2
    intro ε hε _ hεa hεb
    let a := s.steps (π ⟨p2, by omega⟩)
    let bv := s.steps (π ⟨p2 - 1, by omega⟩)
    have ha_pos : 0 < y a := hU2 ⟨p2, by omega⟩ le_rfl (by dsimp; omega)
    have hb_neg : y bv < 0 := hD1 ⟨p2 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    let tN := (p2 : ℝ) + ε / y a
    let tP := (p2 : ℝ) - ε / (-y bv)
    have hcast_p2 : ((p2 - 1 : ℕ) : ℝ) + 1 = (p2 : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    have htN_Icc : tN ∈ Set.Icc (p2 : ℝ) ((p2 : ℝ) + 1) :=
      ⟨by dsimp [tN]; linarith [(div_pos hε ha_pos).le],
       by dsimp [tN]; linarith [(div_le_one ha_pos).mpr hεa]⟩
    have htP_Icc : tP ∈ Set.Icc (((p2 - 1 : ℕ) : ℝ)) (p2 : ℝ) :=
      ⟨by dsimp [tP]; linarith [(div_le_one (by linarith : 0 < -y bv)).mpr hεb],
       by dsimp [tP]; linarith [(div_pos hε (by linarith : 0 < -y bv)).le]⟩
    have hwN : s.walk π tN = s.waypoint π p2 + (ε / y a) • a := by
      rw [s.walk_eq_on_Icc π ⟨p2, by omega⟩ htN_Icc,
        show tN - (p2 : ℝ) = ε / y a by dsimp [tN]; ring]
    have hwP : s.walk π tP = s.waypoint π p2 - (ε / (-y bv)) • bv := by
      rw [s.walk_eq_on_Icc π ⟨p2 - 1, by omega⟩
        ⟨htP_Icc.1, by change tP ≤ ((p2 - 1 : ℕ) : ℝ) + 1; rw [hcast_p2]; exact htP_Icc.2⟩]
      have hs := s.waypoint_succ π ⟨p2 - 1, by omega⟩
      rw [show p2 - 1 + 1 = p2 by omega] at hs
      rw [show tP - ((p2 - 1 : ℕ) : ℝ) = 1 - ε / (-y bv) by dsimp [tP]; linarith,
        hs, sub_smul, one_smul]
      change s.waypoint π (p2 - 1) + (bv - (ε / (-y bv)) • bv) =
        s.waypoint π (p2 - 1) + bv - (ε / (-y bv)) • bv; abel
    have hyN : yw tN = y2 + ε := by
      dsimp [yw, y, y2]; rw [hwN, s.walk_nat π (by omega), map_add, map_smul, smul_eq_mul]
      have h1 : ℓ a ≠ 0 := ha_pos.ne'; dsimp [y]; field_simp [h1]
    have hyP : yw tP = y2 + ε := by
      dsimp [yw, y, y2]; rw [hwP, s.walk_nat π (by omega), map_sub, map_smul, smul_eq_mul]
      have h2 : ℓ bv ≠ 0 := hb_neg.ne; dsimp [y]; field_simp [h2]; ring
    have htN_eq : tU2 (y2 + ε) = tN := by
      rw [← hyN]
      exact htU2_eq ⟨htN_Icc.1, htN_Icc.2.trans (by exact_mod_cast (show p2 + 1 ≤ p3 by omega))⟩
    have htP_eq : tD1 (y2 + ε) = tP := by
      rw [← hyP]
      exact htD1_eq ⟨le_trans (by exact_mod_cast (show p1 ≤ p2 - 1 by omega)) htP_Icc.1, htP_Icc.2⟩
    rw [htN_eq, htP_eq]; exact ⟨hwN, hwP⟩
  have hloc3 : ∃ z ∈ Set.Ico (max y0 y2) y3, if b3 then xD2 z < xU2 z else xU2 z < xD2 z := by
    apply fourExtremum_loc_max s π ℓ w hℓ_eq hw_sq ⟨p3 - 1, by omega⟩ ⟨p3, by omega⟩ tU2 tD2
      (max y0 y2) y3
      (max_lt hy03 hy23) (hU2 ⟨p3 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      (hD2 ⟨p3, by omega⟩ le_rfl) _ b3 hd3
    intro ε hε _ hεa hεb
    let a := s.steps (π ⟨p3 - 1, by omega⟩)
    let bv := s.steps (π ⟨p3, by omega⟩)
    have ha_pos : 0 < y a := hU2 ⟨p3 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hb_neg : y bv < 0 := hD2 ⟨p3, by omega⟩ le_rfl
    let tP := (p3 : ℝ) - ε / y a
    let tN := (p3 : ℝ) + ε / (-y bv)
    have hcast_p3 : ((p3 - 1 : ℕ) : ℝ) + 1 = (p3 : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    have htP_Icc : tP ∈ Set.Icc (((p3 - 1 : ℕ) : ℝ)) (p3 : ℝ) :=
      ⟨by dsimp [tP]; linarith [(div_le_one ha_pos).mpr hεa],
       by dsimp [tP]; linarith [(div_pos hε ha_pos).le]⟩
    have htN_Icc : tN ∈ Set.Icc (p3 : ℝ) ((p3 : ℝ) + 1) :=
      ⟨by dsimp [tN]; linarith [(div_pos hε (by linarith : 0 < -y bv)).le],
       by dsimp [tN]; linarith [(div_le_one (by linarith : 0 < -y bv)).mpr hεb]⟩
    have hwP : s.walk π tP = s.waypoint π p3 - (ε / y a) • a := by
      rw [s.walk_eq_on_Icc π ⟨p3 - 1, by omega⟩
        ⟨htP_Icc.1, by change tP ≤ ((p3 - 1 : ℕ) : ℝ) + 1; rw [hcast_p3]; exact htP_Icc.2⟩]
      have hs := s.waypoint_succ π ⟨p3 - 1, by omega⟩
      rw [show p3 - 1 + 1 = p3 by omega] at hs
      rw [show tP - ((p3 - 1 : ℕ) : ℝ) = 1 - ε / y a by dsimp [tP]; linarith,
        hs, sub_smul, one_smul]
      change s.waypoint π (p3 - 1) + (a - (ε / y a) • a) =
        s.waypoint π (p3 - 1) + a - (ε / y a) • a; abel
    have hwN : s.walk π tN = s.waypoint π p3 + (ε / (-y bv)) • bv := by
      rw [s.walk_eq_on_Icc π ⟨p3, by omega⟩ htN_Icc,
        show tN - (p3 : ℝ) = ε / (-y bv) by dsimp [tN]; ring]
    have hyP : yw tP = y3 - ε := by
      dsimp [yw, y, y3]; rw [hwP, s.walk_nat π (by omega), map_sub, map_smul, smul_eq_mul]
      have h1 : ℓ a ≠ 0 := ha_pos.ne'; dsimp [y]; field_simp [h1]
    have hyN : yw tN = y3 - ε := by
      dsimp [yw, y, y3]; rw [hwN, s.walk_nat π (by omega), map_add, map_smul, smul_eq_mul]
      have h2 : ℓ bv ≠ 0 := hb_neg.ne; dsimp [y]; field_simp [h2]; ring
    have htP_eq : tU2 (y3 - ε) = tP := by
      rw [← hyP]
      exact htU2_eq ⟨le_trans (by exact_mod_cast (show p2 ≤ p3 - 1 by omega)) htP_Icc.1, htP_Icc.2⟩
    have htN_eq : tD2 (y3 - ε) = tN := by
      rw [← hyN]
      exact htD2_eq ⟨htN_Icc.1, htN_Icc.2.trans (by exact_mod_cast (show p3 + 1 ≤ n by omega))⟩
    rw [htP_eq, htN_eq]; exact ⟨hwP, hwN⟩
  -- Reduce to `y0 ≤ y2` via `fourExtremum_core`
  rcases le_or_gt y0 y2 with h02 | h20
  · have hmax : max y0 y2 = y2 := max_eq_right h02
    rw [hmax] at hD1U1_ne hD2U2_ne hD1D2_ne hU1U2_ne hloc1 hloc3
    exact fourExtremum_core h02 hy21 hy23 hcU1 hcD1 hcU2 hcD2 hmeet1 hmeet2 hmeet3
      hD2U1_ne hD1U1_ne hD1U2_ne hD2U2_ne hD1D2_ne hU1U2_ne b0 b1 b2 b3
      hloc0 hloc1 hloc2 hloc3 heven
  · have hmax : max y0 y2 = y0 := max_eq_left h20.le
    rw [hmax] at hD1U1_ne hD2U2_ne hD1D2_ne hU1U2_ne hloc1 hloc3
    have hmin_comm : min y3 y1 = min y1 y3 := min_comm y3 y1
    exact fourExtremum_core h20.le hy03 hy01 hcU2 hcD2 hcU1 hcD1 hmeet3 hmeet0 hmeet1
      (by rw [hmin_comm]; exact hD1U2_ne) hD2U2_ne
      (by rw [hmin_comm]; exact hD2U1_ne) hD1U1_ne
      (by rw [hmin_comm]; exact fun z hz h => hD1D2_ne z hz h.symm)
      (by rw [hmin_comm]; exact fun z hz h => hU1U2_ne z hz h.symm)
      b2 b3 b0 b1 (by rw [hmin_comm]; exact hloc2) hloc3
      (by rw [hmin_comm]; exact hloc0) hloc1 heven.symm

/-! ### Algebraic classification of depth-`≥ 3` `8`-ray chirotopes -/

/-- Determinant sign table for Chirotope `T₁` (`(c₁, c₂, c₃, c₄) = (1, 2, 3, 3)`,
cyclic out-degrees `(4, 4, 4, 4, 3, 3, 3, 3)`). -/
def detPosEightA (i j : Fin 8) : Bool :=
  let d := (j - i).val
  if i.val < 4 then d == 1 || d == 2 || d == 3 || d == 4
  else d == 1 || d == 2 || d == 3

/-- Determinant sign table for Chirotope `T₂` (`(c₁, c₂, c₃, c₄) = (1, 1, 3, 3)`,
cyclic out-degrees `(4, 4, 3, 4, 3, 3, 4, 3)`). -/
def detPosEightB (i j : Fin 8) : Bool :=
  let d := (j - i).val
  if i.val == 0 || i.val == 1 || i.val == 3 || i.val == 6 then
    d == 1 || d == 2 || d == 3 || d == 4
  else d == 1 || d == 2 || d == 3

/-- An `8`-step list realizes Chirotope `T₁` (`(1, 2, 3, 3)`). -/
def IsChirotopeEightA (s : StepList 8) : Prop :=
  ∀ i j : Fin 8, detPosEightA i j = true → 0 < det2 (s.steps i) (s.steps j)

/-- An `8`-step list realizes Chirotope `T₂` (`(1, 1, 3, 3)`). -/
def IsChirotopeEightB (s : StepList 8) : Prop :=
  ∀ i j : Fin 8, detPosEightB i j = true → 0 < det2 (s.steps i) (s.steps j)

end StepList

/-- Helper tournament table indexed by the 3 remaining cross-edge bits `(M 1 5, M 2 6, M 3 7)`. -/
private def mBoolEight (b15 b26 b37 : Bool) (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => true
  | 5, 0 | 6, 0 | 7, 0 => true
  | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 4 => true
  | 5, 6 | 5, 7 | 6, 7 => true
  | 4, 5 | 4, 6 | 4, 7 => true
  | 6, 1 | 7, 1 | 2, 5 | 7, 2 | 3, 5 | 3, 6 => true
  | 1, 5 => b15
  | 5, 1 => !b15
  | 2, 6 => b26
  | 6, 2 => !b26
  | 3, 7 => b37
  | 7, 3 => !b37
  | _, _ => false

private lemma mBoolEight_sound (M : Fin 8 → Fin 8 → Prop)
    (h01 : M 0 1) (h02 : M 0 2) (h03 : M 0 3) (h04 : M 0 4)
    (h50 : M 5 0) (h60 : M 6 0) (h70 : M 7 0)
    (h12 : M 1 2) (h13 : M 1 3) (h14 : M 1 4) (h23 : M 2 3) (h24 : M 2 4) (h34 : M 3 4)
    (h56 : M 5 6) (h57 : M 5 7) (h67 : M 6 7)
    (h45 : M 4 5) (h46 : M 4 6) (h47 : M 4 7)
    (h61 : M 6 1) (h71 : M 7 1) (h25 : M 2 5) (h72 : M 7 2) (h35 : M 3 5) (h36 : M 3 6)
    (b15 b26 b37 : Bool)
    (hb15 : if b15 then M 1 5 else M 5 1) (hb26 : if b26 then M 2 6 else M 6 2)
    (hb37 : if b37 then M 3 7 else M 7 3)
    (i j : Fin 8) (hij : mBoolEight b15 b26 b37 i j = true) : M i j := by
  fin_cases i <;> fin_cases j <;> simp only [mBoolEight] at hij
  all_goals
    first
    | exact absurd hij Bool.false_ne_true
    | assumption
    | (cases b15 <;> first | exact absurd hij Bool.false_ne_true | exact hb15)
    | (cases b26 <;> first | exact absurd hij Bool.false_ne_true | exact hb26)
    | (cases b37 <;> first | exact absurd hij Bool.false_ne_true | exact hb37)

private lemma mBoolEight_shift_exists : ∀ b15 b26 b37 : Bool,
    ∃ (isA : Bool) (k : Fin 8), ∀ i j : Fin 8,
      (if isA then StepList.detPosEightA i j else StepList.detPosEightB i j) = true →
      mBoolEight b15 b26 b37 (i + k) (j + k) = true := by
  decide

/-- **Algebraic classification of depth-`≥ 3` `8`-ray chirotopes**: every general-position
`8`-step list with `¬ s.HasClosedDepthTwo` relabels (pure cyclic relabeling, zero reflection
needed) to `IsChirotopeEightA` (`T₁`) or `IsChirotopeEightB` (`T₂`). -/
theorem exists_relabel_isChirotopeEight (s : StepList 8) (hnd2 : ¬ s.HasClosedDepthTwo)
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 8),
      (s.relabel σ).IsChirotopeEightA ∨ (s.relabel σ).IsChirotopeEightB := by
  classical
  have hnoncol : ¬ ∀ i j : Fin 8, det2 (s.steps i) (s.steps j) = 0 := fun h =>
    hnd 0 1 (by decide) (h 0 1)
  have hnd2' : ¬ s.HasClosedDepth 2 := fun h => hnd2 ((s.hasClosedDepth_two_iff).mp h)
  let T : Fin 8 → Fin 8 → Prop := fun i j => 0 < det2 (s.steps i) (s.steps j)
  have hT_irrefl : ∀ i : Fin 8, ¬ T i i := fun i => by simp [T]
  have hT_asym : ∀ i j : Fin 8, T i j → ¬ T j i := fun i j hij hji => by
    dsimp [T] at hij hji; rw [det2_swap] at hji; linarith
  have hT_total : ∀ i j : Fin 8, i ≠ j → T i j ∨ T j i := fun i j hij => by
    rcases lt_or_gt_of_ne (hnd i j hij) with hlt | hgt
    · right; dsimp [T]; rw [det2_swap]; linarith
    · left; exact hgt
  let out : Fin 8 → Finset (Fin 8) := fun i => Finset.univ.filter fun j => T i j
  have hout_bounds : ∀ i : Fin 8, (out i).card = 3 ∨ (out i).card = 4 := by
    intro i
    have hge : 3 ≤ (out i).card :=
      s.card_pos_det2_ge_of_not_hasClosedDepth hnoncol hnd2' i
    have hsub : out i ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr
        ⟨fun hji => hT_irrefl i (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    let neg : Finset (Fin 8) := Finset.univ.erase i \ out i
    have hneg_ge : 3 ≤ neg.card := by
      let ℓ : Plane →ₗ[ℝ] ℝ := -det2Linear (s.steps i)
      have hneg_iff : ∀ j : Fin 8, j ∈ neg ↔ 0 < ℓ (s.steps j) := by
        intro j
        simp only [neg, out, ℓ, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and, LinearMap.neg_apply, det2Linear_apply, T]
        constructor
        · rintro ⟨hji, hnot⟩
          have hlt : det2 (s.steps i) (s.steps j) < 0 :=
            lt_of_le_of_ne (not_lt.mp hnot) (hnd i j hji.symm)
          linarith
        · intro hpos
          refine ⟨fun hji => by subst hji; rw [det2_self] at hpos; linarith, by linarith⟩
      by_contra hlt; push Not at hlt
      have hneg_ne : neg.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hℓ_sum : ∑ j : Fin 8, det2 (s.steps i) (s.steps j) = 0 := by
          have h0 := congrArg (det2Linear (s.steps i)) s.sum_eq_zero
          simpa [map_sum, det2Linear_apply] using h0
        have hall_ge : ∀ j : Fin 8, 0 ≤ det2 (s.steps i) (s.steps j) := fun j => by
          by_contra hj
          have : j ∈ neg := (hneg_iff j).mpr (by simp [ℓ]; linarith)
          rw [hemp] at this; exact Finset.notMem_empty j this
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (out i).card)
        have hpos_sum : 0 < ∑ j : Fin 8, det2 (s.steps i) (s.steps j) :=
          Finset.sum_pos' (fun j _ => hall_ge j)
            ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
        linarith
      obtain ⟨a, ha⟩ := hneg_ne
      apply hnd2'
      refine ⟨neg, ℓ, by omega, ⟨a, ha, (hneg_iff a).mp ha⟩, fun j hj => ?_⟩
      exact not_lt.mp fun hpos => hj ((hneg_iff j).mpr hpos)
    have hsum : (out i).card + neg.card = 7 := by
      have h1 : neg.card = (Finset.univ.erase i).card - (out i).card :=
        Finset.card_sdiff_of_subset hsub
      have h2 : (Finset.univ.erase i).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hle : (out i).card ≤ 7 := h2 ▸ Finset.card_le_card hsub
      omega
    omega
  -- Sum of out-degrees is `28`, so some vertex `r₀` has `(out r₀).card = 4`.
  have hex4 : ∃ r₀ : Fin 8, (out r₀).card = 4 := by
    by_contra hall
    push Not at hall
    have hall3 : ∀ i : Fin 8, (out i).card = 3 := fun i => (hout_bounds i).resolve_right (hall i)
    have hsum_out : ∑ i : Fin 8, (out i).card = 24 := by
      simp [hall3]
    have hsum_pairs : ∑ i : Fin 8, (out i).card + ∑ i : Fin 8, (out i).card = 56 := by
      have hcard_off : ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1 ≠ p.2).card =
          56 := by decide
      let E1 := (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => T p.1 p.2
      let E2 := (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => T p.2 p.1
      have hE1 : E1.card = ∑ i : Fin 8, (out i).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
      have hE2 : E2.card = E1.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      have hunion : E1 ∪ E2 =
          (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1 ≠ p.2 := by
        ext ⟨a, b⟩
        simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (h | h) rfl <;> exact hT_irrefl _ h
        · exact hT_total a b
      have hdisj : Disjoint E1 E2 :=
        Finset.disjoint_filter.mpr fun p _ h1 h2 => hT_asym p.1 p.2 h1 h2
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_off, hE2, hE1] at htot
      omega
    omega
  obtain ⟨r₀, hr₀⟩ := hex4
  -- Grassmann-Plücker transitivity on `out r₀` and `in r₀`, and double monotonicity on cross-edges
  have htrans_pos : ∀ a b c : Fin 8, T r₀ a → T r₀ b → T r₀ c → T a b → T b c → T a c := by
    intro a b c h0a h0b h0c hab hbc
    have hg := det2_grassmann (s.steps r₀) (s.steps a) (s.steps b) (s.steps c)
    dsimp only [T] at h0a h0b h0c hab hbc ⊢
    nlinarith [mul_pos h0a hbc, mul_pos h0c hab]
  have htrans_neg : ∀ a b c : Fin 8, T a r₀ → T b r₀ → T c r₀ → T a b → T b c → T a c := by
    intro a b c ha0 hb0 hc0 hab hbc
    have hg := det2_grassmann (s.steps r₀) (s.steps a) (s.steps b) (s.steps c)
    dsimp only [T] at ha0 hb0 hc0 hab hbc ⊢
    rw [det2_swap (s.steps a) (s.steps r₀), det2_swap (s.steps b) (s.steps r₀),
      det2_swap (s.steps c) (s.steps r₀)] at hg
    nlinarith [mul_pos ha0 hbc, mul_pos hc0 hab]
  have hmono_A : ∀ a a' b : Fin 8, T r₀ a → T r₀ a' → T b r₀ → T a a' → T a b → T a' b := by
    intro a a' b h0a h0a' hb0 haa' hab
    have hg := det2_grassmann (s.steps r₀) (s.steps a) (s.steps a') (s.steps b)
    dsimp only [T] at h0a h0a' hb0 haa' hab ⊢
    rw [det2_swap (s.steps b) (s.steps r₀)] at hg
    nlinarith [mul_pos h0a' hab, mul_pos hb0 haa']
  have hmono_B : ∀ a b' b : Fin 8, T r₀ a → T b' r₀ → T b r₀ → T b' b → T a b → T a b' := by
    intro a b' b h0a hb'0 hb0 hb'b hab
    have hg := det2_grassmann (s.steps r₀) (s.steps a) (s.steps b') (s.steps b)
    dsimp only [T] at h0a hb'0 hb0 hb'b hab ⊢
    rw [det2_swap (s.steps b') (s.steps r₀), det2_swap (s.steps b) (s.steps r₀)] at hg
    nlinarith [mul_pos h0a hb'b, mul_pos hb'0 hab]
  -- Helper: any transitive tournament on 3 distinct vertices forms a chain `x → y → z`.
  have chain3 : ∀ (S : Finset (Fin 8)), S.card = 3 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T a b → T b c → T a c) →
      ∃ x y z : Fin 8, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T x y ∧ T y z ∧ T x z ∧ S = {x, y, z} := by
    intro S hcard htr
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ ({a, b, c} : Finset (Fin 8)) := by simp
    have hb : b ∈ ({a, b, c} : Finset (Fin 8)) := by simp
    have hc : c ∈ ({a, b, c} : Finset (Fin 8)) := by simp
    rcases hT_total a b hab with h1 | h1 <;>
      rcases hT_total b c hbc with h2 | h2 <;>
      rcases hT_total a c hac with h3 | h3
    · exact ⟨a, b, c, hab, hac, hbc, h1, h2, h3, rfl⟩
    · exact absurd (htr a ha b hb c hc h1 h2) (hT_asym c a h3)
    · exact ⟨a, c, b, hac, hab, hbc.symm, h3, h2, h1, by ext u; simp; tauto⟩
    · exact ⟨c, a, b, hac.symm, hbc.symm, hab, h3, h1, h2, by ext u; simp; tauto⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, h1, h3, h2, by ext u; simp; tauto⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, h2, h3, h1, by ext u; simp; tauto⟩
    · exact absurd (htr c hc b hb a ha h2 h1) (hT_asym a c h3)
    · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, h2, h1, h3, by ext u; simp; tauto⟩
  -- Helper: any transitive tournament on 4 distinct vertices forms a chain `x → y → z → w`.
  have chain4 : ∀ (S : Finset (Fin 8)), S.card = 4 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T a b → T b c → T a c) →
      ∃ x y z w : Fin 8, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
        T x y ∧ T x z ∧ T x w ∧ T y z ∧ T y w ∧ T z w ∧ S = {x, y, z, w} := by
    intro S hcard htr
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard3 : (S.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu, hcard]
    obtain ⟨a, b, c, hab, hac, hbc, hTab, hTbc, hTac, her⟩ :=
      chain3 (S.erase u) hcard3 fun x hx y hy z hz =>
        htr x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z
          (Finset.mem_of_mem_erase hz)
    have ha : a ∈ S := Finset.mem_of_mem_erase (by rw [her]; simp)
    have hb : b ∈ S := Finset.mem_of_mem_erase (by rw [her]; simp)
    have hc : c ∈ S := Finset.mem_of_mem_erase (by rw [her]; simp)
    have hua : u ≠ a := fun h => (Finset.notMem_erase u S) (by rw [her, h]; simp)
    have hub : u ≠ b := fun h => (Finset.notMem_erase u S) (by rw [her, h]; simp)
    have huc : u ≠ c := fun h => (Finset.notMem_erase u S) (by rw [her, h]; simp)
    have hS_eq : S = {u, a, b, c} := by
      have := Finset.insert_erase hu; rw [her] at this; exact this.symm
    rcases hT_total u a hua with h1 | h1
    · exact ⟨u, a, b, c, hua, hub, huc, hab, hac, hbc, h1, htr u hu a ha b hb h1 hTab,
        htr u hu a ha c hc h1 hTac, hTab, hTac, hTbc, hS_eq⟩
    · rcases hT_total u b hub with h2 | h2
      · exact ⟨a, u, b, c, hua.symm, hab, hac, hub, huc, hbc, h1, hTab, hTac, h2,
          htr u hu b hb c hc h2 hTbc, hTbc, by rw [hS_eq]; ext v; simp; tauto⟩
      · rcases hT_total u c huc with h3 | h3
        · exact ⟨a, b, u, c, hab, hua.symm, hac, hub.symm, hbc, huc, hTab, h1, hTac, h2, hTbc, h3,
            by rw [hS_eq]; ext v; simp; tauto⟩
        · exact ⟨a, b, c, u, hab, hac, hua.symm, hbc, hub.symm, huc.symm, hTab, hTac, h1, hTbc,
            h2, h3, by rw [hS_eq]; ext v; simp; tauto⟩
  -- Build chains `r₁ → r₂ → r₃ → r₄` in `out r₀` and `r₅ → r₆ → r₇` in `in r₀`
  obtain ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34,
      hT12, hT13, hT14, hT23, hT24, hT34, hout0⟩ :=
    chain4 (out r₀) hr₀ fun a ha b hb c hc =>
      htrans_pos a b c (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hc).2
  have hT01 : T r₀ r₁ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₁ ∈ out r₀)).2
  have hT02 : T r₀ r₂ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₂ ∈ out r₀)).2
  have hT03 : T r₀ r₃ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₃ ∈ out r₀)).2
  have hT04 : T r₀ r₄ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₄ ∈ out r₀)).2
  let in0 : Finset (Fin 8) := Finset.univ.erase r₀ \ out r₀
  have hin0_card : in0.card = 3 := by
    have hsub : out r₀ ⊆ Finset.univ.erase r₀ := fun j hj =>
      Finset.mem_erase.mpr
        ⟨fun hj0 => hT_irrefl r₀ (hj0 ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_fin, hr₀]
  have hin0_T : ∀ x ∈ in0, T x r₀ := fun x hx => by
    have hx0 : x ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
    have hnot : ¬ T r₀ x := fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    exact (hT_total r₀ x hx0.symm).resolve_left hnot
  obtain ⟨r₅, r₆, r₇, h56, h57, h67, hT56, hT67, hT57, hin0⟩ :=
    chain3 in0 hin0_card fun a ha b hb c hc =>
      htrans_neg a b c (hin0_T a ha) (hin0_T b hb) (hin0_T c hc)
  have hT50 : T r₅ r₀ := hin0_T r₅ (by rw [hin0]; simp)
  have hT60 : T r₆ r₀ := hin0_T r₆ (by rw [hin0]; simp)
  have hT70 : T r₇ r₀ := hin0_T r₇ (by rw [hin0]; simp)
  let r : Fin 8 → Fin 8 := ![r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇]
  have hr_inj : Function.Injective r := by
    have hdisj : ∀ a ∈ ({r₁, r₂, r₃, r₄} : Finset (Fin 8)),
        ∀ b ∈ ({r₅, r₆, r₇} : Finset (Fin 8)), a ≠ b := fun a ha b hb hab => by
      subst hab; exact (Finset.mem_sdiff.mp (hin0 ▸ hb)).2 (hout0 ▸ ha)
    have h0ne : ∀ x ∈ ({r₁, r₂, r₃, r₄} : Finset (Fin 8)), r₀ ≠ x := fun x hx heq => by
      subst heq; exact hT_irrefl r₀ (Finset.mem_filter.mp (hout0 ▸ hx)).2
    have h0ne' : ∀ x ∈ ({r₅, r₆, r₇} : Finset (Fin 8)), r₀ ≠ x := fun x hx heq => by
      subst heq; exact hT_irrefl r₀ (hin0_T r₀ (hin0 ▸ hx))
    have h01 : r₀ ≠ r₁ := h0ne r₁ (by simp)
    have h02 : r₀ ≠ r₂ := h0ne r₂ (by simp)
    have h03 : r₀ ≠ r₃ := h0ne r₃ (by simp)
    have h04 : r₀ ≠ r₄ := h0ne r₄ (by simp)
    have h05 : r₀ ≠ r₅ := h0ne' r₅ (by simp)
    have h06 : r₀ ≠ r₆ := h0ne' r₆ (by simp)
    have h07 : r₀ ≠ r₇ := h0ne' r₇ (by simp)
    have h15 : r₁ ≠ r₅ := hdisj r₁ (by simp) r₅ (by simp)
    have h16 : r₁ ≠ r₆ := hdisj r₁ (by simp) r₆ (by simp)
    have h17 : r₁ ≠ r₇ := hdisj r₁ (by simp) r₇ (by simp)
    have h25 : r₂ ≠ r₅ := hdisj r₂ (by simp) r₅ (by simp)
    have h26 : r₂ ≠ r₆ := hdisj r₂ (by simp) r₆ (by simp)
    have h27 : r₂ ≠ r₇ := hdisj r₂ (by simp) r₇ (by simp)
    have h35 : r₃ ≠ r₅ := hdisj r₃ (by simp) r₅ (by simp)
    have h36 : r₃ ≠ r₆ := hdisj r₃ (by simp) r₆ (by simp)
    have h37 : r₃ ≠ r₇ := hdisj r₃ (by simp) r₇ (by simp)
    have h45 : r₄ ≠ r₅ := hdisj r₄ (by simp) r₅ (by simp)
    have h46 : r₄ ≠ r₆ := hdisj r₄ (by simp) r₆ (by simp)
    have h47 : r₄ ≠ r₇ := hdisj r₄ (by simp) r₇ (by simp)
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [r, h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm, h05, h05.symm,
        h06, h06.symm, h07, h07.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm,
        h15, h15.symm, h16, h16.symm, h17, h17.symm, h23, h23.symm, h24, h24.symm,
        h25, h25.symm, h26, h26.symm, h27, h27.symm, h34, h34.symm, h35, h35.symm,
        h36, h36.symm, h37, h37.symm, h45, h45.symm, h46, h46.symm, h47, h47.symm,
        h56, h56.symm, h57, h57.symm, h67, h67.symm] at hxy ⊢
  let ρ : Equiv.Perm (Fin 8) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr_inj)
  -- Define `M i j := T (ρ i) (ρ j)` and deduce the 8 valid cross-edge patterns `(c1, c2, c3, 3)`.
  let M : Fin 8 → Fin 8 → Prop := fun i j => T (ρ i) (ρ j)
  have hM_asym : ∀ i j, M i j → ¬ M j i := fun i j => hT_asym (ρ i) (ρ j)
  have hM_tot : ∀ i j, i ≠ j → M i j ∨ M j i :=
    fun i j hij => hT_total (ρ i) (ρ j) (ρ.injective.ne hij)
  have hM_deg : ∀ i : Fin 8,
      (Finset.univ.filter fun j : Fin 8 => M i j).card = 3 ∨
      (Finset.univ.filter fun j : Fin 8 => M i j).card = 4 := by
    intro i
    have hcard : (Finset.univ.filter fun j : Fin 8 => M i j).card = (out (ρ i)).card := by
      refine Finset.card_bij (fun j _ => ρ j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact ρ.injective h
      · intro y hy
        exact ⟨ρ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [M] using (Finset.mem_filter.mp hy).2⟩, by simp⟩
    rw [hcard]; exact hout_bounds (ρ i)
  -- Fixed edges of `M`:
  have hM01 : M 0 1 := hT01
  have hM02 : M 0 2 := hT02
  have hM03 : M 0 3 := hT03
  have hM04 : M 0 4 := hT04
  have hM50 : M 5 0 := hT50
  have hM60 : M 6 0 := hT60
  have hM70 : M 7 0 := hT70
  have hM12 : M 1 2 := hT12
  have hM13 : M 1 3 := hT13
  have hM14 : M 1 4 := hT14
  have hM23 : M 2 3 := hT23
  have hM24 : M 2 4 := hT24
  have hM34 : M 3 4 := hT34
  have hM56 : M 5 6 := hT56
  have hM57 : M 5 7 := hT57
  have hM67 : M 6 7 := hT67
  -- Cross-edge double monotonicity in `M`:
  have hMA : ∀ i i' j : Fin 8, M 0 i → M 0 i' → M j 0 → M i i' → M i j → M i' j :=
    fun i i' j => hmono_A (ρ i) (ρ i') (ρ j)
  have hMB : ∀ i j' j : Fin 8, M 0 i → M j' 0 → M j 0 → M j' j → M i j → M i j' :=
    fun i j' j => hmono_B (ρ i) (ρ j') (ρ j)
  -- `r_4` loses to `0, 1, 2, 3`, so `r_4` must beat `5, 6, 7` (`c_4 = 3`).
  have hM45 : M 4 5 := by
    by_contra h
    have hsub : (Finset.univ.filter fun j : Fin 8 => M 4 j) ⊆ {6, 7} := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact absurd hm (hM_asym 0 4 hM04)
      · exact absurd hm (hM_asym 1 4 hM14)
      · exact absurd hm (hM_asym 2 4 hM24)
      · exact absurd hm (hM_asym 3 4 hM34)
      · exact absurd hm (hT_irrefl (ρ 4))
      · exact absurd hm h
      · simp
      · simp
    have hle := Finset.card_le_card hsub
    have h2 : ({6, 7} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    rcases hM_deg 4 with h3 | h4 <;> omega
  have hM46 : M 4 6 := by
    by_contra h
    have hsub : (Finset.univ.filter fun j : Fin 8 => M 4 j) ⊆ {5, 7} := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact absurd hm (hM_asym 0 4 hM04)
      · exact absurd hm (hM_asym 1 4 hM14)
      · exact absurd hm (hM_asym 2 4 hM24)
      · exact absurd hm (hM_asym 3 4 hM34)
      · exact absurd hm (hT_irrefl (ρ 4))
      · simp
      · exact absurd hm h
      · simp
    have hle := Finset.card_le_card hsub
    have h2 : ({5, 7} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    rcases hM_deg 4 with h3 | h4 <;> omega
  have hM47 : M 4 7 := by
    by_contra h
    have hsub : (Finset.univ.filter fun j : Fin 8 => M 4 j) ⊆ {5, 6} := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact absurd hm (hM_asym 0 4 hM04)
      · exact absurd hm (hM_asym 1 4 hM14)
      · exact absurd hm (hM_asym 2 4 hM24)
      · exact absurd hm (hM_asym 3 4 hM34)
      · exact absurd hm (hT_irrefl (ρ 4))
      · simp
      · simp
      · exact absurd hm h
    have hle := Finset.card_le_card hsub
    have h2 : ({5, 6} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    rcases hM_deg 4 with h3 | h4 <;> omega
  -- `c_1 ≤ 1`: `1` already beats `2, 3, 4` (3 vertices), so `1` cannot beat both `5` and `6`.
  have hnotM16 : ¬ M 1 6 := by
    intro h16
    have h15 : M 1 5 := hMB 1 5 6 hM01 hM50 hM60 hM56 h16
    have hsub : ({2, 3, 4, 5, 6} : Finset (Fin 8)) ⊆ Finset.univ.filter fun j => M 1 j := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact hM12
      · exact hM13
      · exact hM14
      · exact h15
      · exact h16
    have hle := Finset.card_le_card hsub
    have h5 : ({2, 3, 4, 5, 6} : Finset (Fin 8)).card = 5 := by decide
    rcases hM_deg 1 with h3 | h4 <;> omega
  have hnotM17 : ¬ M 1 7 := fun h17 => hnotM16 (hMB 1 6 7 hM01 hM60 hM70 hM67 h17)
  -- `c_2 ∈ {1, 2}`: `2` beats `3, 4` (2 vertices), so `2` must beat `5` and cannot beat `7`.
  have hM25 : M 2 5 := by
    by_contra h25
    have h26 : ¬ M 2 6 := fun h => h25 (hMB 2 5 6 hM02 hM50 hM60 hM56 h)
    have h27 : ¬ M 2 7 := fun h => h25 (hMB 2 5 7 hM02 hM50 hM70 hM57 h)
    have hsub : (Finset.univ.filter fun j : Fin 8 => M 2 j) ⊆ {3, 4} := by
      intro j hj; have hm := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact absurd hm (hM_asym 0 2 hM02)
      · exact absurd hm (hM_asym 1 2 hM12)
      · exact absurd hm (hT_irrefl (ρ 2))
      · simp
      · simp
      · exact absurd hm h25
      · exact absurd hm h26
      · exact absurd hm h27
    have hle := Finset.card_le_card hsub
    have h2 : ({3, 4} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    rcases hM_deg 2 with h3 | h4 <;> omega
  have hnotM27 : ¬ M 2 7 := by
    intro h27
    have h26 : M 2 6 := hMB 2 6 7 hM02 hM60 hM70 hM67 h27
    have hsub : ({3, 4, 5, 6, 7} : Finset (Fin 8)) ⊆ Finset.univ.filter fun j => M 2 j := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact hM23
      · exact hM24
      · exact hM25
      · exact h26
      · exact h27
    have hle := Finset.card_le_card hsub
    have h5 : ({3, 4, 5, 6, 7} : Finset (Fin 8)).card = 5 := by decide
    rcases hM_deg 2 with h3 | h4 <;> omega
  -- `c_3 ∈ {2, 3}`: `3` beats `4` (1 vertex), so `3` must beat `5` and `6`.
  have hM35 : M 3 5 := hMA 2 3 5 hM02 hM03 hM50 hM23 hM25
  have hM36 : M 3 6 := by
    by_contra h36
    have h37 : ¬ M 3 7 := fun h => h36 (hMB 3 6 7 hM03 hM60 hM70 hM67 h)
    have hsub : (Finset.univ.filter fun j : Fin 8 => M 3 j) ⊆ {4, 5} := by
      intro j hj; have hm := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact absurd hm (hM_asym 0 3 hM03)
      · exact absurd hm (hM_asym 1 3 hM13)
      · exact absurd hm (hM_asym 2 3 hM23)
      · exact absurd hm (hT_irrefl (ρ 3))
      · simp
      · simp
      · exact absurd hm h36
      · exact absurd hm h37
    have hle := Finset.card_le_card hsub
    have h2 : ({4, 5} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    rcases hM_deg 3 with h3 | h4 <;> omega
  -- Now only 3 bits remain: `M 1 5`, `M 2 6`, `M 3 7` (8 combinations).
  -- Each shifts cyclically by `k ∈ Fin 8` to `IsChirotopeEightA` or `IsChirotopeEightB`!
  have hM61 : M 6 1 := (hM_tot 1 6 (by decide)).resolve_left hnotM16
  have hM71 : M 7 1 := (hM_tot 1 7 (by decide)).resolve_left hnotM17
  have hM72 : M 7 2 := (hM_tot 2 7 (by decide)).resolve_left hnotM27
  have hb15 : ∃ b15 : Bool, if b15 then M 1 5 else M 5 1 := by
    by_cases h : M 1 5
    · exact ⟨true, h⟩
    · exact ⟨false, (hM_tot 1 5 (by decide)).resolve_left h⟩
  have hb26 : ∃ b26 : Bool, if b26 then M 2 6 else M 6 2 := by
    by_cases h : M 2 6
    · exact ⟨true, h⟩
    · exact ⟨false, (hM_tot 2 6 (by decide)).resolve_left h⟩
  have hb37 : ∃ b37 : Bool, if b37 then M 3 7 else M 7 3 := by
    by_cases h : M 3 7
    · exact ⟨true, h⟩
    · exact ⟨false, (hM_tot 3 7 (by decide)).resolve_left h⟩
  obtain ⟨b15, h15⟩ := hb15
  obtain ⟨b26, h26⟩ := hb26
  obtain ⟨b37, h37⟩ := hb37
  obtain ⟨isA, k, hk⟩ := mBoolEight_shift_exists b15 b26 b37
  refine ⟨ρ * Equiv.addRight k, ?_⟩
  cases isA with
  | true =>
    left
    intro i j hij
    exact mBoolEight_sound M hM01 hM02 hM03 hM04 hM50 hM60 hM70 hM12 hM13 hM14 hM23 hM24 hM34
      hM56 hM57 hM67 hM45 hM46 hM47 hM61 hM71 hM25 hM72 hM35 hM36 b15 b26 b37 h15 h26 h37
      (i + k) (j + k) (hk i j hij)
  | false =>
    right
    intro i j hij
    exact mBoolEight_sound M hM01 hM02 hM03 hM04 hM50 hM60 hM70 hM12 hM13 hM14 hM23 hM24 hM34
      hM56 hM57 hM67 hM45 hM46 hM47 hM61 hM71 hM25 hM72 hM35 hM36 b15 b26 b37 h15 h26 h37
      (i + k) (j + k) (hk i j hij)


/-! ### Strong general-position perturbation for `n = 8` -/

/-- Explicit zero-sum perturbation direction for `n = 8` whose `28` pairwise determinants
are all nonzero with pairwise distinct absolute values. -/
private def perturbDirEightZ : Fin 8 → ℤ × ℤ :=
  ![(6, 4), (-4, -5), (7, -5), (6, 5), (-5, 7), (7, -6), (-3, 5), (-14, -5)]

private def perturbDirEight (i : Fin 8) : Plane :=
  ((perturbDirEightZ i).1, (perturbDirEightZ i).2)

private lemma sum_perturbDirEight : ∑ i : Fin 8, perturbDirEight i = 0 := by
  rw [Fin.sum_univ_eight]
  ext <;> norm_num [perturbDirEight, perturbDirEightZ]

private lemma det2_perturbDirEight_eq (i j : Fin 8) :
    det2 (perturbDirEight i) (perturbDirEight j) =
      (((perturbDirEightZ i).1 * (perturbDirEightZ j).2 -
        (perturbDirEightZ i).2 * (perturbDirEightZ j).1 : ℤ) : ℝ) := by
  simp [det2, perturbDirEight]

private lemma perturbDirEightZ_ne :
    ∀ i j : Fin 8, i ≠ j →
      (perturbDirEightZ i).1 * (perturbDirEightZ j).2 -
        (perturbDirEightZ i).2 * (perturbDirEightZ j).1 ≠ 0 := by
  decide

private lemma perturbDirEightZ_add_sub_ne :
    ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      ((perturbDirEightZ i).1 * (perturbDirEightZ j).2 -
        (perturbDirEightZ i).2 * (perturbDirEightZ j).1) +
      ((perturbDirEightZ k).1 * (perturbDirEightZ l).2 -
        (perturbDirEightZ k).2 * (perturbDirEightZ l).1) ≠ 0 ∧
      ((perturbDirEightZ i).1 * (perturbDirEightZ j).2 -
        (perturbDirEightZ i).2 * (perturbDirEightZ j).1) -
      ((perturbDirEightZ k).1 * (perturbDirEightZ l).2 -
        (perturbDirEightZ k).2 * (perturbDirEightZ l).1) ≠ 0 := by
  decide

private lemma det2_perturbDirEight_ne {i j : Fin 8} (hij : i ≠ j) :
    det2 (perturbDirEight i) (perturbDirEight j) ≠ 0 := by
  rw [det2_perturbDirEight_eq]
  exact_mod_cast perturbDirEightZ_ne i j hij

private lemma det2_perturbDirEight_add_ne {i j k l : Fin 8} (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) :
    det2 (perturbDirEight i) (perturbDirEight j) +
      det2 (perturbDirEight k) (perturbDirEight l) ≠ 0 := by
  rw [det2_perturbDirEight_eq, det2_perturbDirEight_eq, ← Int.cast_add]
  exact_mod_cast (perturbDirEightZ_add_sub_ne i j k l hij hkl hne).1

private lemma det2_perturbDirEight_sub_ne {i j k l : Fin 8} (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) :
    det2 (perturbDirEight i) (perturbDirEight j) -
      det2 (perturbDirEight k) (perturbDirEight l) ≠ 0 := by
  rw [det2_perturbDirEight_eq, det2_perturbDirEight_eq, ← Int.cast_sub]
  exact_mod_cast (perturbDirEightZ_add_sub_ne i j k l hij hkl hne).2

/-- A real quadratic `c2 * t^2 + c1 * t + c0 = 0` with `c2 ≠ 0` has finitely many roots. -/
private lemma finite_quad_roots (c2 c1 c0 : ℝ) (hc2 : c2 ≠ 0) :
    {t : ℝ | c2 * t ^ 2 + c1 * t + c0 = 0}.Finite := by
  let disc : ℝ := c1 ^ 2 - 4 * c2 * c0
  let roots : Set ℝ := {(-c1 + Real.sqrt disc) / (2 * c2), (-c1 - Real.sqrt disc) / (2 * c2)}
  refine (Set.toFinite roots).subset fun t ht => ?_
  have hquad : c2 * t ^ 2 + c1 * t + c0 = 0 := ht
  have hsq : (2 * c2 * t + c1) ^ 2 = disc := by
    dsimp only [disc]; linear_combination 4 * c2 * hquad
  have hdisc_nonneg : 0 ≤ disc := hsq ▸ sq_nonneg _
  have habs : 2 * c2 * t + c1 = Real.sqrt disc ∨ 2 * c2 * t + c1 = -Real.sqrt disc :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, Real.sq_sqrt hdisc_nonneg])
  rcases habs with hpos | hneg
  · left; field_simp [hc2]; linarith
  · right; rw [Set.mem_singleton_iff]; field_simp [hc2]; linarith

/-- Strong general-position perturbation for `n = 8`: there exists `s' : StepList 8` with
`s.treatProb ≤ s'.treatProb`, no collinear pair, and all `28` pairwise `|det2|` distinct. -/
private lemma exists_perturb_strong_eight (s : StepList 8) :
    ∃ s' : StepList 8, s.treatProb ≤ s'.treatProb ∧
      (∀ i j : Fin 8, i ≠ j → det2 (s'.steps i) (s'.steps j) ≠ 0) ∧
      (∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
        |det2 (s'.steps i) (s'.steps j)| ≠ |det2 (s'.steps k) (s'.steps l)|) := by
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  let p := perturbDirEight
  let badZero (i : Fin 8) : Set ℝ := {t : ℝ | s.steps i + t • p i = 0}
  have hbadZero_fin : ∀ i : Fin 8, (badZero i).Finite := by
    intro i
    have hp1 : (p i).1 ≠ 0 := by fin_cases i <;> norm_num [p, perturbDirEight, perturbDirEightZ]
    refine (Set.finite_singleton (-(s.steps i).1 / (p i).1)).subset fun t ht => ?_
    have hx := congrArg Prod.fst ht
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx
    rw [Set.mem_singleton_iff]; field_simp [hp1]; linarith
  let badDet (q : Fin 8 × Fin 8) : Set ℝ :=
    if q.1 = q.2 then ∅
    else {t : ℝ | det2 (s.steps q.1 + t • p q.1) (s.steps q.2 + t • p q.2) = 0}
  have hbadDet_fin : ∀ q : Fin 8 × Fin 8, (badDet q).Finite := by
    rintro ⟨i, j⟩
    dsimp only [badDet]
    split_ifs with hij
    · exact Set.finite_empty
    · have hfin := finite_quad_roots (det2 (p i) (p j))
        (det2 (s.steps i) (p j) + det2 (p i) (s.steps j))
        (det2 (s.steps i) (s.steps j)) (det2_perturbDirEight_ne hij)
      refine hfin.subset fun t ht => ?_
      change det2 (s.steps i + t • p i) (s.steps j + t • p j) = 0 at ht
      change _ = 0
      rw [← ht]
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  let badEq (q : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) : Set ℝ :=
    if q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ q.1 ≠ q.2 then
      {t : ℝ | det2 (s.steps q.1.1 + t • p q.1.1) (s.steps q.1.2 + t • p q.1.2) +
          det2 (s.steps q.2.1 + t • p q.2.1) (s.steps q.2.2 + t • p q.2.2) = 0} ∪
      {t : ℝ | det2 (s.steps q.1.1 + t • p q.1.1) (s.steps q.1.2 + t • p q.1.2) -
          det2 (s.steps q.2.1 + t • p q.2.1) (s.steps q.2.2 + t • p q.2.2) = 0}
    else ∅
  have hbadEq_fin : ∀ q : (Fin 8 × Fin 8) × (Fin 8 × Fin 8), (badEq q).Finite := by
    rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩
    dsimp only [badEq]
    split_ifs with h
    · refine Set.Finite.union ?_ ?_
      · have hfin := finite_quad_roots
          (det2 (p i) (p j) + det2 (p k) (p l))
          ((det2 (s.steps i) (p j) + det2 (p i) (s.steps j)) +
            (det2 (s.steps k) (p l) + det2 (p k) (s.steps l)))
          (det2 (s.steps i) (s.steps j) + det2 (s.steps k) (s.steps l))
          (det2_perturbDirEight_add_ne h.1 h.2.1 h.2.2)
        refine hfin.subset fun t ht => ?_
        change det2 (s.steps i + t • p i) (s.steps j + t • p j) +
            det2 (s.steps k + t • p k) (s.steps l + t • p l) = 0 at ht
        change _ = 0; rw [← ht]
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · have hfin := finite_quad_roots
          (det2 (p i) (p j) - det2 (p k) (p l))
          ((det2 (s.steps i) (p j) + det2 (p i) (s.steps j)) -
            (det2 (s.steps k) (p l) + det2 (p k) (s.steps l)))
          (det2 (s.steps i) (s.steps j) - det2 (s.steps k) (s.steps l))
          (det2_perturbDirEight_sub_ne h.1 h.2.1 h.2.2)
        refine hfin.subset fun t ht => ?_
        change det2 (s.steps i + t • p i) (s.steps j + t • p j) -
            det2 (s.steps k + t • p k) (s.steps l + t • p l) = 0 at ht
        change _ = 0; rw [← ht]
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    · exact Set.finite_empty
  let badAll : Set ℝ :=
    ((⋃ i : Fin 8, badZero i) ∪ (⋃ q : Fin 8 × Fin 8, badDet q)) ∪
      (⋃ q : (Fin 8 × Fin 8) × (Fin 8 × Fin 8), badEq q)
  have hbadAll_fin : badAll.Finite :=
    ((Set.finite_iUnion hbadZero_fin).union (Set.finite_iUnion hbadDet_fin)).union
      (Set.finite_iUnion hbadEq_fin)
  have hIoo_inf : (Set.Ioo (0 : ℝ) (δ / 15)).Infinite :=
    Set.Ioo_infinite (div_pos hδ (by norm_num))
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hIoo_inf.sdiff hbadAll_fin).nonempty
  have ht_nz : ∀ i : Fin 8, s.steps i + t • p i ≠ 0 := fun i hi =>
    ht_good (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)))
  have ht_det : ∀ i j : Fin 8, i ≠ j →
      det2 (s.steps i + t • p i) (s.steps j + t • p j) ≠ 0 := by
    intro i j hij h0
    apply ht_good
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(i, j), ?_⟩))
    dsimp only [badDet]; simp only [hij, ↓reduceIte]; exact h0
  have ht_eq : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i + t • p i) (s.steps j + t • p j)| ≠
        |det2 (s.steps k + t • p k) (s.steps l + t • p l)| := by
    intro i j k l hij hkl hne habs
    apply ht_good
    refine Or.inr (Set.mem_iUnion.mpr ⟨((i, j), (k, l)), ?_⟩)
    dsimp only [badEq]
    split_ifs with hcond
    · rcases abs_eq_abs.mp habs with heq | heq
      · right; change _ - _ = 0; linarith
      · left; change _ + _ = 0; linarith
    · exact absurd ⟨hij, hkl, hne⟩ hcond
  let s' : StepList 8 :=
    { steps := fun i => s.steps i + t • p i
      nonzero := ht_nz
      sum_eq_zero := by
        rw [Finset.sum_add_distrib, s.sum_eq_zero, zero_add, ← Finset.smul_sum,
          sum_perturbDirEight, smul_zero] }
  refine ⟨s', hclose s' fun i => ?_, ht_det, ht_eq⟩
  have hb1 : |(p i).1| ≤ 14 := by fin_cases i <;> norm_num [p, perturbDirEight, perturbDirEightZ]
  have hb2 : |(p i).2| ≤ 14 := by fin_cases i <;> norm_num [p, perturbDirEight, perturbDirEightZ]
  constructor
  · change |(s.steps i).1 + t * (p i).1 - (s.steps i).1| < δ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_Ioo.1]
    nlinarith [ht_Ioo.1, ht_Ioo.2, hb1, hb2]
  · change |(s.steps i).2 + t * (p i).2 - (s.steps i).2| < δ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_Ioo.1]
    nlinarith [ht_Ioo.1, ht_Ioo.2, hb1, hb2]

/-! ### SWAR `pop1296` and soundness -/

private def p216 : Nat := 2 ^ 216

private def mk6 (a5 a4 a3 a2 a1 a0 : Nat) : Nat :=
  ((((a5 * p216 + a4) * p216 + a3) * p216 + a2) * p216 + a1) * p216 + a0

private def p256 : Nat := 2 ^ 256
private def p1280 : Nat := p256 * p256 * p256 * p256 * p256

private def m55 : Nat := mk6
  0x555555555555555555555555555555555555555555555555555555
  0x555555555555555555555555555555555555555555555555555555
  0x555555555555555555555555555555555555555555555555555555
  0x555555555555555555555555555555555555555555555555555555
  0x555555555555555555555555555555555555555555555555555555
  0x555555555555555555555555555555555555555555555555555555

private def m33 : Nat := mk6
  0x333333333333333333333333333333333333333333333333333333
  0x333333333333333333333333333333333333333333333333333333
  0x333333333333333333333333333333333333333333333333333333
  0x333333333333333333333333333333333333333333333333333333
  0x333333333333333333333333333333333333333333333333333333
  0x333333333333333333333333333333333333333333333333333333

private def m0f : Nat := mk6
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

private def m00ff : Nat := mk6
  0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff

private def m0001 : Nat := mk6
  0x000100010001000100010001000100010001000100010001000100
  0x010001000100010001000100010001000100010001000100010001
  0x000100010001000100010001000100010001000100010001000100
  0x010001000100010001000100010001000100010001000100010001
  0x000100010001000100010001000100010001000100010001000100
  0x010001000100010001000100010001000100010001000100010001

private def pop1296 (x : Nat) : Nat :=
  let x := x - ((x / 2) &&& m55)
  let x := (x &&& m33) + ((x / 4) &&& m33)
  let x := (x + (x / 16)) &&& m0f
  let x := (x + (x / 256)) &&& m00ff
  ((x * m0001) / p1280) &&& 0xffff

private def repByte8 (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => repByte8 b n * 256 + b

private def repWord16 (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => repWord16 w n * 65536 + w

private def popByte8 (b : Nat) : Nat :=
  let b := b - ((b / 2) &&& 0x55)
  let b := (b &&& 0x33) + ((b / 4) &&& 0x33)
  (b + (b / 16)) &&& 0x0f

private def bitCount8 (k x : Nat) : Nat :=
  ∑ j ∈ Finset.range k, if x.testBit j then 1 else 0

private lemma popByte8_check_all :
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let b := hi * 16 + lo
        (popByte8 b == bitCount8 8 b) && (popByte8 b ≤ 8))) = true := by
  decide

private lemma popByte8_eq (b : Fin 256) : popByte8 b.val = bitCount8 8 b.val := by
  have h := popByte8_check_all
  rw [List.all_eq_true] at h
  have h1 := h (b.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, beq_iff_eq, show b.val / 16 * 16 + b.val % 16 = b.val by omega] at h2
  exact h2.1

private lemma popByte8_le (b : Fin 256) : popByte8 b.val ≤ 8 := by
  have h := popByte8_check_all
  rw [List.all_eq_true] at h
  have h1 := h (b.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show b.val / 16 * 16 + b.val % 16 = b.val by omega] at h2
  exact of_decide_eq_true h2.2

private def swar1' (n x : Nat) : Nat := x - ((x / 2) &&& repByte8 0x55 n)
private def swar2' (n x : Nat) : Nat :=
  (x &&& repByte8 0x33 n) + ((x / 4) &&& repByte8 0x33 n)
private def swar3' (n x : Nat) : Nat := (x + (x / 16)) &&& repByte8 0x0f n

private lemma testBit_mul_256_add' (q r j : Nat) (hr : r < 256) :
    (q * 256 + r).testBit j = if j < 8 then r.testBit j else q.testBit (j - 8) := by
  have h256 : (256 : Nat) = 2 ^ 8 := by norm_num
  rw [h256, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr j]

private lemma land_mul_256_add' (q1 r1 q2 r2 : Nat) (hr1 : r1 < 256) (hr2 : r2 < 256) :
    (q1 * 256 + r1) &&& (q2 * 256 + r2) = (q1 &&& q2) * 256 + (r1 &&& r2) := by
  have hr12 : (r1 &&& r2) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_mul_256_add' _ _ j hr1, testBit_mul_256_add' _ _ j hr2,
    testBit_mul_256_add' _ _ j hr12]
  split_ifs <;> rw [Nat.testBit_and]

private lemma testBit_mul_65536_add' (q r j : Nat) (hr : r < 65536) :
    (q * 65536 + r).testBit j = if j < 16 then r.testBit j else q.testBit (j - 16) := by
  have h65536 : (65536 : Nat) = 2 ^ 16 := by norm_num
  rw [h65536, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr j]

private lemma land_mul_65536_add' (q1 r1 q2 r2 : Nat) (hr1 : r1 < 65536) (hr2 : r2 < 65536) :
    (q1 * 65536 + r1) &&& (q2 * 65536 + r2) = (q1 &&& q2) * 65536 + (r1 &&& r2) := by
  have hr12 : (r1 &&& r2) < 65536 := Nat.lt_of_le_of_lt Nat.and_le_left hr1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_mul_65536_add' _ _ j hr1, testBit_mul_65536_add' _ _ j hr2,
    testBit_mul_65536_add' _ _ j hr12]
  split_ifs <;> rw [Nat.testBit_and]

private lemma swar1'_step (n q r : Nat) (hr : r < 256) :
    swar1' (n + 1) (q * 256 + r) = swar1' n q * 256 + (r - ((r / 2) &&& 0x55)) := by
  have hland : ((q * 256 + r) / 2) &&& (repByte8 0x55 n * 256 + 0x55) =
      ((q / 2) &&& repByte8 0x55 n) * 256 + ((r / 2) &&& 0x55) := by
    have hlt : ((r / 2) &&& 0x55) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, ← Nat.shiftRight_eq_div_pow _ 1, Nat.testBit_shiftRight,
      testBit_mul_256_add' _ _ (1 + j) hr,
      testBit_mul_256_add' _ _ j (by norm_num : (0x55 : Nat) < 256),
      testBit_mul_256_add' _ _ j hlt]
    split_ifs with h1 h2
    · rw [Nat.testBit_and, ← Nat.shiftRight_eq_div_pow _ 1, Nat.testBit_shiftRight]
    · omega
    · have hj7 : j = 7 := by omega
      subst hj7
      simp [Nat.testBit_and, show (0x55 : Nat).testBit 7 = false by decide]
    · rw [Nat.testBit_and, ← Nat.shiftRight_eq_div_pow _ 1, Nat.testBit_shiftRight,
        show 1 + j - 8 = 1 + (j - 8) by omega]
  have hle_q : ((q / 2) &&& repByte8 0x55 n) ≤ q := le_trans Nat.and_le_left (Nat.div_le_self q 2)
  have hle_r : ((r / 2) &&& 0x55) ≤ r := le_trans Nat.and_le_left (Nat.div_le_self r 2)
  dsimp only [swar1', repByte8]
  rw [hland]; omega

private lemma swar2'_step (n q r : Nat) (hr : r < 256) :
    swar2' (n + 1) (q * 256 + r) =
      swar2' n q * 256 + ((r &&& 0x33) + ((r / 4) &&& 0x33)) := by
  have h1 : (q * 256 + r) &&& (repByte8 0x33 n * 256 + 0x33) =
      (q &&& repByte8 0x33 n) * 256 + (r &&& 0x33) :=
    land_mul_256_add' q r (repByte8 0x33 n) 0x33 hr (by norm_num)
  have h2 : ((q * 256 + r) / 4) &&& (repByte8 0x33 n * 256 + 0x33) =
      ((q / 4) &&& repByte8 0x33 n) * 256 + ((r / 4) &&& 0x33) := by
    have hlt : ((r / 4) &&& 0x33) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_mul_256_add' _ _ j hlt,
      show (q * 256 + r) / 4 = (q * 256 + r) >>> 2 by rw [Nat.shiftRight_eq_div_pow],
      Nat.testBit_shiftRight, testBit_mul_256_add' _ _ (2 + j) hr,
      testBit_mul_256_add' _ _ j (by norm_num : (0x33 : Nat) < 256)]
    split_ifs with h1' h2'
    · rw [Nat.testBit_and, show r / 4 = r >>> 2 by rw [Nat.shiftRight_eq_div_pow],
        Nat.testBit_shiftRight]
    · omega
    · have hj : j = 6 ∨ j = 7 := by omega
      rcases hj with rfl | rfl <;>
        simp [Nat.testBit_and, show (0x33 : Nat).testBit 6 = false by decide,
          show (0x33 : Nat).testBit 7 = false by decide]
    · rw [Nat.testBit_and, show q / 4 = q >>> 2 by rw [Nat.shiftRight_eq_div_pow],
        Nat.testBit_shiftRight, show 2 + j - 8 = 2 + (j - 8) by omega]
  dsimp only [swar2', repByte8]
  rw [h1, h2]; ring

private lemma swar2'_byte_check_all :
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let r := hi * 16 + lo
        let a := r - ((r / 2) &&& 0x55)
        let b := (a &&& 0x33) + ((a / 4) &&& 0x33)
        (b ≤ 0x44) && (b % 16 ≤ 4))) = true := by
  decide

private lemma swar2'_byte_le (r : Fin 256) :
    let a := r.val - ((r.val / 2) &&& 0x55)
    let b := (a &&& 0x33) + ((a / 4) &&& 0x33)
    b ≤ 0x44 ∧ b % 16 ≤ 4 := by
  have h := swar2'_byte_check_all
  rw [List.all_eq_true] at h
  have h1 := h (r.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (r.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show r.val / 16 * 16 + r.val % 16 = r.val by omega] at h2
  exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩

private lemma swar2'_mod16_le (n x : Nat) :
    swar2' n (swar1' n x) % 16 ≤ 4 := by
  cases n with
  | zero => simp [swar2', repByte8]
  | succ m =>
    have hdiv : x = (x / 256) * 256 + x % 256 := by omega
    have hr : x % 256 < 256 := Nat.mod_lt x (by norm_num)
    rw [hdiv, swar1'_step m (x / 256) (x % 256) hr]
    have ha : x % 256 - ((x % 256 / 2) &&& 0x55) < 256 := by omega
    rw [swar2'_step m _ _ ha]
    have hmod : ∀ A B : Nat, (A * 256 + B) % 16 = B % 16 := fun A B => by omega
    rw [hmod]
    exact (swar2'_byte_le ⟨x % 256, hr⟩).2

private lemma swar3'_step (n q r : Nat) (hq : q % 16 ≤ 4) (hr : r ≤ 0x44) :
    swar3' (n + 1) (q * 256 + r) = swar3' n q * 256 + ((r + (r / 16)) &&& 0x0f) := by
  have hsr : (q * 256 + r) / 16 = (q / 16) * 256 + ((q % 16) * 16 + (r / 16)) := by omega
  have hlow_lt : (q % 16) * 16 + (r + (r / 16)) < 256 := by omega
  have hsum : (q * 256 + r) + ((q * 256 + r) / 16) =
      (q + (q / 16)) * 256 + ((q % 16) * 16 + (r + (r / 16))) := by rw [hsr]; ring
  have h15 : (0x0f : Nat) = 2 ^ 4 - 1 := by norm_num
  have hlow_and : ((q % 16) * 16 + (r + (r / 16))) &&& 0x0f = (r + (r / 16)) &&& 0x0f := by
    rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]; omega
  dsimp only [swar3', repByte8]
  rw [hsum, land_mul_256_add' _ _ _ _ hlow_lt (by norm_num), hlow_and]

private lemma swar3'_eq_sum : ∀ (n x : Nat), x < 256 ^ n →
    swar3' n (swar2' n (swar1' n x)) =
      ∑ k ∈ Finset.range n, popByte8 ((x / 256 ^ k) % 256) * 256 ^ k
  | 0, x, hx => by have hx0 : x = 0 := by rw [pow_zero] at hx; omega
                   subst hx0; rfl
  | n + 1, x, hx => by
    have hdiv : x = (x / 256) * 256 + x % 256 := by omega
    have hr : x % 256 < 256 := Nat.mod_lt x (by norm_num)
    have hq_lt : x / 256 < 256 ^ n := by rw [pow_succ'] at hx; exact Nat.div_lt_of_lt_mul hx
    have ha_lt : x % 256 - ((x % 256 / 2) &&& 0x55) < 256 := by omega
    have hb_le := (swar2'_byte_le ⟨x % 256, hr⟩).1
    have hq_mod := swar2'_mod16_le n (x / 256)
    conv_lhs => rw [hdiv]
    rw [swar1'_step n (x / 256) (x % 256) hr, swar2'_step n _ _ ha_lt,
      swar3'_step n _ _ hq_mod hb_le, swar3'_eq_sum n (x / 256) hq_lt,
      Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, Nat.div_one, mul_one]
    dsimp only [popByte8]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 256 (256 ^ k), mul_assoc]

/-- Pairwise 16-bit lane fold: if `c k ≤ 8` for all `k < 2 * m`, then masking `(y + y / 256)`
with `repWord16 0x00ff m` sums adjacent byte pairs into each 16-bit lane. -/
private lemma swar4_eq_sum : ∀ (m : Nat) (c : Nat → Nat), (∀ k < 2 * m, c k ≤ 8) →
    let y := ∑ k ∈ Finset.range (2 * m), c k * 256 ^ k
    (y + y / 256) &&& repWord16 0x00ff m =
      ∑ j ∈ Finset.range m, (c (2 * j) + c (2 * j + 1)) * 65536 ^ j
  | 0, _, _ => by simp [repWord16]
  | m + 1, c, hc => by
    let c' : Nat → Nat := fun k => c (k + 2)
    have hc' : ∀ k < 2 * m, c' k ≤ 8 := fun k hk => hc (k + 2) (by omega)
    let q : Nat := ∑ k ∈ Finset.range (2 * m), c' k * 256 ^ k
    have hy : ∑ k ∈ Finset.range (2 * (m + 1)), c k * 256 ^ k =
        q * 65536 + (c 0 + c 1 * 256) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ',
        Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hq_mul : ∑ k ∈ Finset.range (2 * m), c (k + 1 + 1) * 256 ^ (k + 1 + 1) = q * 65536 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [c']
        rw [show k + 1 + 1 = k + 2 by omega, pow_add, show (256 : Nat) ^ 2 = 65536 by norm_num,
          mul_assoc]
      rw [hq_mul]; ring
    have hc0 : c 0 ≤ 8 := hc 0 (by omega)
    have hc1 : c 1 ≤ 8 := hc 1 (by omega)
    have hq_mod : q % 256 ≤ 8 := by
      cases m with
      | zero => simp [q]
      | succ m' =>
        have hq0 : q = (∑ k ∈ Finset.range (2 * m' + 1), c' (k + 1) * 256 ^ k) * 256 + c' 0 := by
          dsimp only [q]
          rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by omega, Finset.sum_range_succ',
            Finset.sum_mul]
          simp only [pow_zero, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ', mul_comm 256 (256 ^ k), mul_assoc]
        have hc'0 : c' 0 ≤ 8 := hc' 0 (by omega)
        rw [hq0]; omega
    have hdiv : (q * 65536 + (c 0 + c 1 * 256)) / 256 =
        (q / 256) * 65536 + ((q % 256) * 256 + c 1) := by omega
    have hsum : (q * 65536 + (c 0 + c 1 * 256)) + (q * 65536 + (c 0 + c 1 * 256)) / 256 =
        (q + q / 256) * 65536 + ((c 1 + q % 256) * 256 + (c 0 + c 1)) := by rw [hdiv]; ring
    have hlow_lt : (c 1 + q % 256) * 256 + (c 0 + c 1) < 65536 := by omega
    have hff : (0x00ff : Nat) = 2 ^ 8 - 1 := by norm_num
    have hlow_and : ((c 1 + q % 256) * 256 + (c 0 + c 1)) &&& 0x00ff = c 0 + c 1 := by
      rw [hff, Nat.and_two_pow_sub_one_eq_mod]; omega
    dsimp only
    rw [hy, hsum, repWord16, land_mul_65536_add' _ _ _ _ hlow_lt (by norm_num), hlow_and,
      swar4_eq_sum m c' hc', Finset.sum_range_succ', Finset.sum_mul]
    simp only [mul_zero, zero_add, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c']
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
      pow_succ, mul_assoc]

private lemma repWord16_one_eq_sum : ∀ n : Nat,
    repWord16 1 n = ∑ j ∈ Finset.range n, 65536 ^ j
  | 0 => rfl
  | n + 1 => by
    rw [repWord16, repWord16_one_eq_sum n, Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, pow_succ]

private lemma geom_sum_65536_lt : ∀ m : Nat, 65535 * (∑ j ∈ Finset.range m, 65536 ^ j) < 65536 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have ih := geom_sum_65536_lt m; omega

private lemma mul_repWord16_one (m : Nat) (hm : 16 * (m + 1) < 65536) (d : Nat → Nat)
    (hd : ∀ j < m + 1, d j ≤ 16) :
    (((∑ j ∈ Finset.range (m + 1), d j * 65536 ^ j) * repWord16 1 (m + 1)) / 65536 ^ m) % 65536 =
      ∑ j ∈ Finset.range (m + 1), d j := by
  rw [repWord16_one_eq_sum (m + 1)]
  let P := (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))
  have hexp : (∑ j ∈ Finset.range (m + 1), d j * 65536 ^ j) *
      (∑ r ∈ Finset.range (m + 1), 65536 ^ r) = ∑ p ∈ P, d p.1 * 65536 ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => by rw [pow_add, mul_assoc]
  rw [hexp]
  let P_lo := P.filter fun p => p.1 + p.2 < m
  let P_mid := P.filter fun p => p.1 + p.2 = m
  let P_hi := P.filter fun p => m + 1 ≤ p.1 + p.2
  have hpart : ∑ p ∈ P, d p.1 * 65536 ^ (p.1 + p.2) =
      (∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2)) +
      (∑ p ∈ P_mid, d p.1 * 65536 ^ (p.1 + p.2)) +
      (∑ p ∈ P_hi, d p.1 * 65536 ^ (p.1 + p.2)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun p => p.1 + p.2 < m)
      (fun p => d p.1 * 65536 ^ (p.1 + p.2))
    have h2 := Finset.sum_filter_add_sum_filter_not (P.filter fun p => ¬ p.1 + p.2 < m)
      (fun p => p.1 + p.2 = m) (fun p => d p.1 * 65536 ^ (p.1 + p.2))
    have hmid_eq :
        (P.filter fun p => ¬ p.1 + p.2 < m).filter (fun p => p.1 + p.2 = m) = P_mid := by
      ext p; simp only [P_mid, Finset.mem_filter]
      constructor <;> intro hp <;> refine ⟨?_, by omega⟩
      · exact hp.1.1
      · exact ⟨hp.1, by omega⟩
    have hhi_eq :
        (P.filter fun p => ¬ p.1 + p.2 < m).filter (fun p => ¬ p.1 + p.2 = m) = P_hi := by
      ext p; simp only [P_hi, Finset.mem_filter]
      constructor <;> intro hp <;> refine ⟨?_, by omega⟩
      · exact hp.1.1
      · exact ⟨hp.1, by omega⟩
    rw [hmid_eq, hhi_eq] at h2; dsimp only [P_lo] at *; omega
  rw [hpart]
  have hmid_val : ∑ p ∈ P_mid, d p.1 * 65536 ^ (p.1 + p.2) =
      (∑ j ∈ Finset.range (m + 1), d j) * 65536 ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext heq (by omega)
    · intro j hj
      have hjl : j < m + 1 := Finset.mem_range.mp hj
      exact ⟨(j, m - j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  have hlo_lt : ∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2) < 65536 ^ m := by
    calc ∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2)
        ≤ ∑ p ∈ P_lo, 16 * 65536 ^ (p.1 + p.2) := by
          refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (hd p.1 ?_)
          exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      _ = ∑ s ∈ Finset.range m, ∑ p ∈ P_lo.filter (fun p => p.1 + p.2 = s), 16 * 65536 ^ s := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ s ∈ Finset.range m, 65535 * 65536 ^ s := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          have hsub : P_lo.filter (fun p => p.1 + p.2 = s) ⊆
              (Finset.range (m + 1)).image (fun k => (k, s - k)) := by
            intro p hp
            have hp1 : p.1 ∈ Finset.range (m + 1) :=
              (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            have hpm : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
            exact Finset.mem_image.mpr ⟨p.1, hp1, Prod.ext rfl (by omega)⟩
          have hcard : (P_lo.filter (fun p => p.1 + p.2 = s)).card ≤ m + 1 :=
            le_trans (Finset.card_le_card hsub)
              (le_trans Finset.card_image_le (by simp))
          omega
      _ = 65535 * (∑ s ∈ Finset.range m, 65536 ^ s) := by rw [Finset.mul_sum]
      _ < 65536 ^ m := geom_sum_65536_lt m
  have hhi_dvd : 65536 ^ (m + 1) ∣ ∑ p ∈ P_hi, d p.1 * 65536 ^ (p.1 + p.2) := by
    refine Finset.dvd_sum fun p hp => dvd_mul_of_dvd_right ?_ _
    exact Nat.pow_dvd_pow 65536 (Finset.mem_filter.mp hp).2
  obtain ⟨Q, hQ⟩ := hhi_dvd
  have hsum_le : ∑ j ∈ Finset.range (m + 1), d j < 65536 := by
    have hle : ∑ j ∈ Finset.range (m + 1), d j ≤ ∑ _j ∈ Finset.range (m + 1), 16 :=
      Finset.sum_le_sum fun j hj => hd j (Finset.mem_range.mp hj)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    omega
  rw [hmid_val, hQ, pow_succ]
  have hpos : 0 < 65536 ^ m := by positivity
  have hdiv_eq :
      ((∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2)) + (∑ j ∈ Finset.range (m + 1), d j) * 65536 ^ m +
        65536 ^ m * 65536 * Q) / 65536 ^ m =
      (∑ j ∈ Finset.range (m + 1), d j) + Q * 65536 := by
    have hrew : (∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2)) +
        (∑ j ∈ Finset.range (m + 1), d j) * 65536 ^ m + 65536 ^ m * 65536 * Q =
        (∑ p ∈ P_lo, d p.1 * 65536 ^ (p.1 + p.2)) +
          ((∑ j ∈ Finset.range (m + 1), d j) + Q * 65536) * 65536 ^ m := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hdiv_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_le]

private lemma mul_repWord16_one_word80 (d : Nat → Nat) (hd : ∀ j < 81, d j ≤ 16) :
    (((∑ j ∈ Finset.range 81, d j * 65536 ^ j) * repWord16 1 81) / p1280) &&& 0xffff =
      ∑ j ∈ Finset.range 81, d j := by
  have hp1280 : p1280 = 65536 ^ 80 := by
    have h256 : p256 = 65536 ^ 16 := by
      rw [p256, show (65536 : Nat) = 2 ^ 16 by norm_num, ← pow_mul]
    rw [p1280, h256]; ring
  have hffff : (0xffff : Nat) = 2 ^ 16 - 1 := by norm_num
  rw [hp1280, hffff, Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 16 : Nat) = 65536 by norm_num]
  exact mul_repWord16_one 80 (by norm_num) d hd

private lemma bitCount8_bytes : ∀ (n x : Nat),
    bitCount8 (8 * n) x = ∑ k ∈ Finset.range n, bitCount8 8 ((x / 256 ^ k) % 256)
  | 0, _ => by simp [bitCount8]
  | n + 1, x => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, bitCount8, Finset.sum_range_add, add_comm]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    congr 1
    · have hih := bitCount8_bytes n (x / 256)
      have hshift : ∑ j ∈ Finset.range (8 * n), (if x.testBit (8 + j) then 1 else 0) =
          bitCount8 (8 * n) (x / 256) := by
        dsimp only [bitCount8]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htb : (x / 256).testBit j = x.testBit (8 + j) := by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.shiftRight_eq_div_pow,
            Nat.testBit_shiftRight]
        rw [htb]
      rw [hshift, hih]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 256 (256 ^ k)]
    · dsimp only [bitCount8]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j < 8 := Finset.mem_range.mp hj
      have htb : (x % 256).testBit j = x.testBit j := by
        rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow,
          decide_eq_true hjl, Bool.true_and]
      rw [htb]

set_option maxRecDepth 2000 in
private lemma swar_consts_eq :
    m55 = repByte8 0x55 162 ∧ m33 = repByte8 0x33 162 ∧ m0f = repByte8 0x0f 162 ∧
    m00ff = repWord16 0x00ff 81 ∧ m0001 = repWord16 1 81 := by
  decide

private lemma pop1296_eq_bitCount8 (x : Nat) (hx : x < 2 ^ 1296) :
    pop1296 x = bitCount8 1296 x := by
  have hx' : x < 256 ^ 162 := by
    have : (256 : Nat) ^ 162 = 2 ^ 1296 := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
    omega
  obtain ⟨h55, h33, h0f, h00ff, h0001⟩ := swar_consts_eq
  dsimp only [pop1296]
  rw [h55, h33, h0f, h00ff, h0001]
  change (((swar3' 162 (swar2' 162 (swar1' 162 x)) +
      swar3' 162 (swar2' 162 (swar1' 162 x)) / 256) &&& repWord16 0x00ff 81) *
      repWord16 1 81 / p1280) &&& 0xffff = bitCount8 1296 x
  rw [swar3'_eq_sum 162 x hx']
  let c : Nat → Nat := fun k => popByte8 ((x / 256 ^ k) % 256)
  have hc : ∀ k < 162, c k ≤ 8 := fun k _ =>
    popByte8_le ⟨(x / 256 ^ k) % 256, Nat.mod_lt _ (by norm_num)⟩
  have h4 := swar4_eq_sum 81 c hc
  dsimp only at h4
  rw [show (162 : Nat) = 2 * 81 by norm_num, h4]
  have hd : ∀ j < 81, c (2 * j) + c (2 * j + 1) ≤ 16 := fun j hj => by
    have h1 := hc (2 * j) (by omega)
    have h2 := hc (2 * j + 1) (by omega)
    omega
  rw [mul_repWord16_one_word80 (fun j => c (2 * j) + c (2 * j + 1)) hd]
  have hpair_sum : ∑ j ∈ Finset.range 81, (c (2 * j) + c (2 * j + 1)) =
      ∑ k ∈ Finset.range 162, c k := by
    have hgen : ∀ m : Nat, ∑ j ∈ Finset.range m, (c (2 * j) + c (2 * j + 1)) =
        ∑ k ∈ Finset.range (2 * m), c k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact hgen 81
  rw [hpair_sum, show (1296 : Nat) = 8 * 162 by norm_num, bitCount8_bytes 162 x]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact popByte8_eq ⟨(x / 256 ^ k) % 256, Nat.mod_lt _ (by norm_num)⟩


/-! ### Generic `n = 8` cycle enumeration, half-plane, bad-triple, CR4, and certificate engine -/

private def pairs21 : List (Nat × Nat) :=
  [1, 2, 3, 4, 5, 6, 7].flatMap fun a =>
    ([1, 2, 3, 4, 5, 6, 7].filter fun b => a < b).map fun b => (a, b)

private def perms3 : List Nat → List (List Nat)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

private def perms4 : List Nat → List (List Nat)
  | [a, b, c, d] =>
    (perms3 [b, c, d]).map (a :: ·) ++ (perms3 [a, c, d]).map (b :: ·) ++
    (perms3 [a, b, d]).map (c :: ·) ++ (perms3 [a, b, c]).map (d :: ·)
  | _ => []

private def perms5 : List Nat → List (List Nat)
  | [a, b, c, d, e] =>
    (perms4 [b, c, d, e]).map (a :: ·) ++ (perms4 [a, c, d, e]).map (b :: ·) ++
    (perms4 [a, b, d, e]).map (c :: ·) ++ (perms4 [a, b, c, e]).map (d :: ·) ++
    (perms4 [a, b, c, d]).map (e :: ·)
  | _ => []

private def blockCycles8 (ab : Nat × Nat) : List (List Nat) :=
  let rem := [1, 2, 3, 4, 5, 6, 7].filter fun x => x != ab.1 && x != ab.2
  (perms5 rem).map fun mid => 0 :: ab.1 :: mid ++ [ab.2]

private def pack8 : List Nat → Nat
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    x0 + 8 * (x1 + 8 * (x2 + 8 * (x3 + 8 * (x4 + 8 * (x5 + 8 * (x6 + 8 * x7))))))
  | _ => 0

private def cycleOfPerm8 (π : Equiv.Perm (Fin 8)) : List Nat :=
  [(π 0).val, (π 1).val, (π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val, (π 7).val]

private lemma pack8_cycleOfPerm8_inj (π₁ π₂ : Equiv.Perm (Fin 8))
    (h : pack8 (cycleOfPerm8 π₁) = pack8 (cycleOfPerm8 π₂)) : π₁ = π₂ := by
  dsimp only [pack8, cycleOfPerm8] at h
  have h0 : (π₁ 0).val < 8 := (π₁ 0).isLt; have h1 : (π₁ 1).val < 8 := (π₁ 1).isLt
  have h2 : (π₁ 2).val < 8 := (π₁ 2).isLt; have h3 : (π₁ 3).val < 8 := (π₁ 3).isLt
  have h4 : (π₁ 4).val < 8 := (π₁ 4).isLt; have h5 : (π₁ 5).val < 8 := (π₁ 5).isLt
  have h6 : (π₁ 6).val < 8 := (π₁ 6).isLt; have h7 : (π₁ 7).val < 8 := (π₁ 7).isLt
  have g0 : (π₂ 0).val < 8 := (π₂ 0).isLt; have g1 : (π₂ 1).val < 8 := (π₂ 1).isLt
  have g2 : (π₂ 2).val < 8 := (π₂ 2).isLt; have g3 : (π₂ 3).val < 8 := (π₂ 3).isLt
  have g4 : (π₂ 4).val < 8 := (π₂ 4).isLt; have g5 : (π₂ 5).val < 8 := (π₂ 5).isLt
  have g6 : (π₂ 6).val < 8 := (π₂ 6).isLt; have g7 : (π₂ 7).val < 8 := (π₂ 7).isLt
  ext k
  fin_cases k <;> dsimp <;> omega

private lemma mem_perms3_of_nodup {a b c x y z : Nat}
    (hx : x ∈ [a, b, c]) (hy : y ∈ [a, b, c]) (hz : z ∈ [a, b, c])
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : [x, y, z] ∈ perms3 [a, b, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | simp [perms3]

private lemma mem_erase_of_ne {u : Nat} {l : List Nat} {x : Nat}
    (hx : x ∈ u :: l) (hne : x ≠ u) : x ∈ l :=
  (List.mem_cons.mp hx).resolve_left hne

private lemma mem_drop_mid {u v : Nat} {l : List Nat} {x : Nat}
    (hx : x ∈ u :: v :: l) (hne : x ≠ v) : x ∈ u :: l := by
  rcases List.mem_cons.mp hx with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (mem_erase_of_ne h hne)

private lemma mem_perms4_of_nodup {a b c d x0 x1 x2 x3 : Nat}
    (h0 : x0 ∈ [a, b, c, d]) (h1 : x1 ∈ [a, b, c, d])
    (h2 : x2 ∈ [a, b, c, d]) (h3 : x3 ∈ [a, b, c, d])
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    [x0, x1, x2, x3] ∈ perms4 [a, b, c, d] := by
  dsimp only [perms4]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rcases h0 with rfl | rfl | rfl | rfl
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_map.mpr ⟨[x1, x2, x3], mem_perms3_of_nodup
      (mem_erase_of_ne h1 h01.symm) (mem_erase_of_ne h2 h02.symm)
      (mem_erase_of_ne h3 h03.symm) h12 h13 h23, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_map.mpr ⟨[x1, x2, x3], mem_perms3_of_nodup
      (mem_drop_mid h1 h01.symm) (mem_drop_mid h2 h02.symm)
      (mem_drop_mid h3 h03.symm) h12 h13 h23, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    have d3 : ∀ y ∈ [a, b, x0, d], y ≠ x0 → y ∈ [a, b, d] := fun y hy hne => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_drop_mid hy hne)
    exact List.mem_map.mpr ⟨[x1, x2, x3], mem_perms3_of_nodup
      (d3 _ h1 h01.symm) (d3 _ h2 h02.symm) (d3 _ h3 h03.symm) h12 h13 h23, rfl⟩
  · refine List.mem_append_right _ ?_
    have d4 : ∀ y ∈ [a, b, c, x0], y ≠ x0 → y ∈ [a, b, c] := fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    exact List.mem_map.mpr ⟨[x1, x2, x3], mem_perms3_of_nodup
      (d4 _ h1 h01.symm) (d4 _ h2 h02.symm) (d4 _ h3 h03.symm) h12 h13 h23, rfl⟩

private lemma mem_perms5_of_nodup {a b c d e x0 x1 x2 x3 x4 : Nat}
    (h0 : x0 ∈ [a, b, c, d, e]) (h1 : x1 ∈ [a, b, c, d, e]) (h2 : x2 ∈ [a, b, c, d, e])
    (h3 : x3 ∈ [a, b, c, d, e]) (h4 : x4 ∈ [a, b, c, d, e])
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    [x0, x1, x2, x3, x4] ∈ perms5 [a, b, c, d, e] := by
  dsimp only [perms5]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rcases h0 with rfl | rfl | rfl | rfl | rfl
  · refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ ?_)))
    exact List.mem_map.mpr ⟨[x1, x2, x3, x4], mem_perms4_of_nodup
      (mem_erase_of_ne h1 h01.symm) (mem_erase_of_ne h2 h02.symm)
      (mem_erase_of_ne h3 h03.symm) (mem_erase_of_ne h4 h04.symm)
      h12 h13 h14 h23 h24 h34, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_)))
    exact List.mem_map.mpr ⟨[x1, x2, x3, x4], mem_perms4_of_nodup
      (mem_drop_mid h1 h01.symm) (mem_drop_mid h2 h02.symm)
      (mem_drop_mid h3 h03.symm) (mem_drop_mid h4 h04.symm)
      h12 h13 h14 h23 h24 h34, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    have d3 : ∀ y ∈ [a, b, x0, d, e], y ≠ x0 → y ∈ [a, b, d, e] := fun y hy hne => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_drop_mid hy hne)
    exact List.mem_map.mpr ⟨[x1, x2, x3, x4], mem_perms4_of_nodup
      (d3 _ h1 h01.symm) (d3 _ h2 h02.symm) (d3 _ h3 h03.symm) (d3 _ h4 h04.symm)
      h12 h13 h14 h23 h24 h34, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    have d4 : ∀ y ∈ [a, b, c, x0, e], y ≠ x0 → y ∈ [a, b, c, e] := fun y hy hne => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_drop_mid hy hne))
    exact List.mem_map.mpr ⟨[x1, x2, x3, x4], mem_perms4_of_nodup
      (d4 _ h1 h01.symm) (d4 _ h2 h02.symm) (d4 _ h3 h03.symm) (d4 _ h4 h04.symm)
      h12 h13 h14 h23 h24 h34, rfl⟩
  · refine List.mem_append_right _ ?_
    have d5 : ∀ y ∈ [a, b, c, d, x0], y ≠ x0 → y ∈ [a, b, c, d] := fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hne
    exact List.mem_map.mpr ⟨[x1, x2, x3, x4], mem_perms4_of_nodup
      (d5 _ h1 h01.symm) (d5 _ h2 h02.symm) (d5 _ h3 h03.symm) (d5 _ h4 h04.symm)
      h12 h13 h14 h23 h24 h34, rfl⟩

private lemma cycleOfPerm8_mem_allBlocks (π : Equiv.Perm (Fin 8)) (h0 : π 0 = 0)
    (h17 : (π 1).val < (π 7).val) :
    ∃ ab ∈ pairs21, cycleOfPerm8 π ∈ blockCycles8 ab := by
  have h1ne0 : (π 1).val ≠ 0 := fun hz =>
    absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
  have h7ne0 : (π 7).val ≠ 0 := fun hz =>
    absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
  have h1lt : (π 1).val < 8 := (π 1).isLt
  have h7lt : (π 7).val < 8 := (π 7).isLt
  have hmem_p : ((π 1).val, (π 7).val) ∈ pairs21 := by
    dsimp only [pairs21]
    rw [List.mem_flatMap]
    refine ⟨(π 1).val, by simp; omega, ?_⟩
    rw [List.mem_map]
    refine ⟨(π 7).val, List.mem_filter.mpr ⟨by simp; omega, by simpa using h17⟩, rfl⟩
  refine ⟨((π 1).val, (π 7).val), hmem_p, ?_⟩
  dsimp only [blockCycles8]
  rw [List.mem_map]
  refine ⟨[(π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val], ?_, ?_⟩
  · let rem := [1, 2, 3, 4, 5, 6, 7].filter fun x => x != (π 1).val && x != (π 7).val
    have hrem_len : rem.length = 5 := by
      have hdec : ∀ a b : Fin 8, a.val ≠ 0 → b.val ≠ 0 → a.val < b.val →
          ([1, 2, 3, 4, 5, 6, 7].filter fun x => x != a.val && x != b.val).length = 5 := by decide
      exact hdec (π 1) (π 7) h1ne0 h7ne0 h17
    change [(π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val] ∈ perms5 rem
    match hrem_eq : rem with
    | [a, b, c, d, e] =>
      have hmem_rem : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 7 → (π k).val ∈ [a, b, c, d, e] := by
        intro k hk0 hk1 hk7
        rw [← hrem_eq]; dsimp only [rem]; rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · have hne0 : (π k).val ≠ 0 := fun hz => hk0 (π.injective ((Fin.ext hz).trans h0.symm))
          have hlt : (π k).val < 8 := (π k).isLt
          simp; omega
        · have hne1 : (π k).val ≠ (π 1).val := fun h => hk1 (π.injective (Fin.ext h))
          have hne7 : (π k).val ≠ (π 7).val := fun h => hk7 (π.injective (Fin.ext h))
          simp [hne1, hne7]
      have hne : ∀ i j : Fin 8, i ≠ j → (π i).val ≠ (π j).val := fun i j hij h =>
        hij (π.injective (Fin.ext h))
      exact mem_perms5_of_nodup
        (hmem_rem 2 (by decide) (by decide) (by decide))
        (hmem_rem 3 (by decide) (by decide) (by decide))
        (hmem_rem 4 (by decide) (by decide) (by decide))
        (hmem_rem 5 (by decide) (by decide) (by decide))
        (hmem_rem 6 (by decide) (by decide) (by decide))
        (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 2 5 (by decide)) (hne 2 6 (by decide))
        (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 3 6 (by decide))
        (hne 4 5 (by decide)) (hne 4 6 (by decide)) (hne 5 6 (by decide))
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hrem_len
  · change [0, (π 1).val, (π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val, (π 7).val] =
      cycleOfPerm8 π
    simp [cycleOfPerm8, h0]

/-! ### Half-plane filter soundness (bimodal + 4-extremum) -/

private def dotLinear8 (w : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := w.1 * v.1 + w.2 * v.2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private def detPosNatA (a b : Nat) : Bool :=
  let d := (b + 8 - a) % 8
  if a < 4 then d == 1 || d == 2 || d == 3 || d == 4 else d == 1 || d == 2 || d == 3

private def detPosNatB (a b : Nat) : Bool :=
  let d := (b + 8 - a) % 8
  if a == 0 || a == 1 || a == 3 || a == 6 then d == 1 || d == 2 || d == 3 || d == 4
  else d == 1 || d == 2 || d == 3

private def stepHP (detPos : Nat → Nat → Bool) (st : Nat × Nat) (bi bj xi xj : Nat) : Nat × Nat :=
  if bi != bj then (st.1 + 1, if detPos xi xj then st.2 + 1 else st.2) else st

private def isElimHP (detPos : Nat → Nat → Bool) (hps : List (Nat × Bool × Nat))
    (c : List Nat) : Bool :=
  match c with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    hps.any fun (_, _, m) =>
      let b0 := (m / (2 ^ x0)) % 2; let b1 := (m / (2 ^ x1)) % 2
      let b2 := (m / (2 ^ x2)) % 2; let b3 := (m / (2 ^ x3)) % 2
      let b4 := (m / (2 ^ x4)) % 2; let b5 := (m / (2 ^ x5)) % 2
      let b6 := (m / (2 ^ x6)) % 2; let b7 := (m / (2 ^ x7)) % 2
      let s1 := stepHP detPos (0, 0) b0 b1 x0 x1
      let s2 := stepHP detPos s1 b1 b2 x1 x2
      let s3 := stepHP detPos s2 b2 b3 x2 x3
      let s4 := stepHP detPos s3 b3 b4 x3 x4
      let s5 := stepHP detPos s4 b4 b5 x4 x5
      let s6 := stepHP detPos s5 b5 b6 x5 x6
      let s7 := stepHP detPos s6 b6 b7 x6 x7
      let s8 := stepHP detPos s7 b7 b0 x7 x0
      (s8.1 == 2 && s8.2 == 1) || (s8.1 == 4 && (s8.2 == 0 || s8.2 == 2 || s8.2 == 4))
  | _ => false

/-- Pure finite classification of `2`-transition and `4`-transition Boolean cycles on `Fin 8`. -/
private def transCountMask (m : Nat) : Nat :=
  (if m.testBit 0 != m.testBit 1 then 1 else 0) +
  (if m.testBit 1 != m.testBit 2 then 1 else 0) +
  (if m.testBit 2 != m.testBit 3 then 1 else 0) +
  (if m.testBit 3 != m.testBit 4 then 1 else 0) +
  (if m.testBit 4 != m.testBit 5 then 1 else 0) +
  (if m.testBit 5 != m.testBit 6 then 1 else 0) +
  (if m.testBit 6 != m.testBit 7 then 1 else 0) +
  (if m.testBit 7 != m.testBit 0 then 1 else 0)

set_option maxRecDepth 2000 in
private lemma exists_bimodal_shift_mask : ∀ m : Fin 256, transCountMask m.val = 2 →
    ∃ (start p : Fin 8), 1 ≤ p.val ∧
      ∀ i : Fin 8, m.val.testBit (i + start).val = decide (i.val < p.val) := by
  decide

private def findStart8 (m : Nat) : Fin 8 :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).find? (fun s =>
    m.testBit s.val && !m.testBit ((s + 7).val)) |>.getD 0

private def findFourExt (m : Nat) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  let s := findStart8 m
  let bit (i : Fin 8) : Bool := m.testBit (i + s).val
  let ts := ([1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun i => bit i != bit (i + 7)
  match ts with
  | [p1, p2, p3] => (s, p1, p2, p3)
  | _ => (0, 1, 2, 3)

set_option maxRecDepth 2000 in
private lemma findFourExt_spec : ∀ m : Fin 256, transCountMask m.val = 4 →
    let res := findFourExt m.val
    1 ≤ res.2.1.val ∧ res.2.1.val < res.2.2.1.val ∧ res.2.2.1.val < res.2.2.2.val ∧
      ∀ i : Fin 8, m.val.testBit (i + res.1).val =
        decide (i.val < res.2.1.val ∨ (res.2.2.1.val ≤ i.val ∧ i.val < res.2.2.2.val)) := by
  decide

private lemma exists_fourExt_shift_mask (m : Fin 256) (h : transCountMask m.val = 4) :
    ∃ (start p1 p2 p3 : Fin 8), 1 ≤ p1.val ∧ p1.val < p2.val ∧ p2.val < p3.val ∧
      ∀ i : Fin 8, m.val.testBit (i + start).val =
        decide (i.val < p1.val ∨ (p2.val ≤ i.val ∧ i.val < p3.val)) := by
  have hs := findFourExt_spec m h
  exact ⟨(findFourExt m.val).1, (findFourExt m.val).2.1, (findFourExt m.val).2.2.1,
    (findFourExt m.val).2.2.2, hs⟩

private def mask8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 256 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0) + (if b7 then 128 else 0), by
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
       cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide⟩

private def maskOfFun8 (f : Fin 8 → Bool) : Fin 256 :=
  mask8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

private lemma testBit_mask8 : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8),
    (mask8 b0 b1 b2 b3 b4 b5 b6 b7).val.testBit i.val =
      ![b0, b1, b2, b3, b4, b5, b6, b7] i := by
  decide

private lemma testBit_maskOfFun8 (f : Fin 8 → Bool) (i : Fin 8) :
    (maskOfFun8 f).val.testBit i.val = f i := by
  dsimp only [maskOfFun8]
  rw [testBit_mask8]
  fin_cases i <;> rfl

private lemma transCountMask_maskOfFun8 (f : Fin 8 → Bool) :
    transCountMask (maskOfFun8 f).val =
      ∑ i : Fin 8, if f i != f (i + 1) then 1 else 0 := by
  dsimp only [transCountMask]
  rw [Fin.sum_univ_eight]
  simp only [show (0 : Nat) = (0 : Fin 8).val from rfl, show (1 : Nat) = (1 : Fin 8).val from rfl,
    show (2 : Nat) = (2 : Fin 8).val from rfl, show (3 : Nat) = (3 : Fin 8).val from rfl,
    show (4 : Nat) = (4 : Fin 8).val from rfl, show (5 : Nat) = (5 : Fin 8).val from rfl,
    show (6 : Nat) = (6 : Fin 8).val from rfl, show (7 : Nat) = (7 : Fin 8).val from rfl,
    testBit_maskOfFun8]
  rfl

/-- Perturbed ray linear functional realizing an open half-plane mask `(k, sgn, m)`. -/
private lemma exists_linear_of_hpSpec {s : StepList 8} {detPos : Nat → Nat → Bool}
    (hdet : ∀ i j : Fin 8, i ≠ j → (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)))
    (hirrefl : ∀ i : Fin 8, detPos i.val i.val = false)
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    (k : Fin 8) (sgn : Bool) (m : Nat)
    (hm : ∀ j : Fin 8, ((m / 2 ^ j.val) % 2 == 1) =
      (if sgn then detPos k.val j.val else detPos j.val k.val)) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ∀ j : Fin 8,
      if (m / 2 ^ j.val) % 2 == 1 then 0 < ℓ (s.steps j) else ℓ (s.steps j) < 0 := by
  let w : Plane := s.steps k
  let base : Plane →ₗ[ℝ] ℝ := if sgn then det2Linear w else -det2Linear w
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra hle
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact s.nonzero k (Prod.ext h1 h2)
  have hbase_nz : ∀ j : Fin 8, j ≠ k → base (s.steps j) ≠ 0 := by
    intro j hjk
    dsimp only [base]
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, LinearMap.neg_apply,
      det2Linear_apply, neg_ne_zero] <;> exact hnd k j hjk.symm
  have hbase_pos : ∀ j : Fin 8, j ≠ k →
      (0 < base (s.steps j) ↔ ((m / 2 ^ j.val) % 2 == 1) = true) := by
    intro j hjk
    rw [hm j]
    dsimp only [base]
    cases sgn with
    | true =>
      simp only [↓reduceIte, det2Linear_apply]
      exact (hdet k j hjk.symm).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply, det2Linear_apply]
      rw [hdet j k hjk, det2_swap (s.steps j) (s.steps k)]
      constructor <;> intro h <;> linarith
  let ratio : Fin 8 → ℝ := fun j =>
    if j = k then 1 else |base (s.steps j)| / (1 + |dotLinear8 w (s.steps j)|)
  have hratio_pos : ∀ j : Fin 8, 0 < ratio j := fun j => by
    dsimp only [ratio]; split_ifs with hjk
    · norm_num
    · exact div_pos (abs_pos.mpr (hbase_nz j hjk)) (by positivity)
  obtain ⟨j0, -, hj0_min⟩ := Finset.exists_min_image Finset.univ ratio ⟨0, Finset.mem_univ _⟩
  let ε : ℝ := ratio j0 / 2
  have hε_pos : 0 < ε := div_pos (hratio_pos j0) (by norm_num)
  have hε_lt : ∀ j : Fin 8, j ≠ k → ε * |dotLinear8 w (s.steps j)| < |base (s.steps j)| := by
    intro j hjk
    have hle : ratio j0 ≤ ratio j := hj0_min j (Finset.mem_univ j)
    have hε_le : ε < ratio j := by dsimp only [ε]; linarith [hratio_pos j0]
    dsimp only [ratio] at hε_le; simp only [hjk, ↓reduceIte] at hε_le
    have hden : 0 < 1 + |dotLinear8 w (s.steps j)| := by positivity
    have hmul := (lt_div_iff₀ hden).mp hε_le
    nlinarith [abs_nonneg (dotLinear8 w (s.steps j))]
  refine ⟨base - ε • dotLinear8 w, fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    have hfalse : ((m / 2 ^ j.val) % 2 == 1) = false := by
      rw [hm j]; cases sgn <;> simp [hirrefl j]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have hbase0 : base (s.steps j) = 0 := by
      dsimp only [base]; cases sgn <;> simp [w]
    rw [hbase0, zero_sub]
    change -(ε * (w.1 * w.1 + w.2 * w.2)) < 0
    nlinarith
  · have hlt := hε_lt j hjk
    have hab1 := le_abs_self (dotLinear8 w (s.steps j))
    have hab2 := neg_le_abs (dotLinear8 w (s.steps j))
    split_ifs with hbit
    · have hp : 0 < base (s.steps j) := (hbase_pos j hjk).mpr hbit
      rw [abs_of_pos hp] at hlt
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; nlinarith
    · have hnp : ¬ 0 < base (s.steps j) := fun hp => hbit ((hbase_pos j hjk).mp hp)
      have hn : base (s.steps j) < 0 := lt_of_le_of_ne (not_lt.mp hnp) (hbase_nz j hjk)
      rw [abs_of_neg hn] at hlt
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; nlinarith

private lemma mod2_bne_eq (a b : Nat) :
    (a % 2 != b % 2) = ((a % 2 == 1) != (b % 2 == 1)) := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by norm_num)
  have hb : b % 2 < 2 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide

private lemma stepHP_fst (detPos : Nat → Nat → Bool) (st : Nat × Nat) (bi bj xi xj : Nat) :
    (stepHP detPos st bi bj xi xj).1 = st.1 + if bi != bj then 1 else 0 := by
  dsimp only [stepHP]; cases (bi != bj) <;> simp

private lemma stepHP_snd (detPos : Nat → Nat → Bool) (st : Nat × Nat) (bi bj xi xj : Nat) :
    (stepHP detPos st bi bj xi xj).2 =
      st.2 + if bi != bj then (if detPos xi xj then 1 else 0) else 0 := by
  dsimp only [stepHP]; cases (bi != bj) <;> cases detPos xi xj <;> simp

private lemma sum_bimodal_pos (start p : Fin 8) (hp1 : 1 ≤ p.val)
    (f g : Fin 8 → Bool) (hf : ∀ i : Fin 8, f (i + start) = decide (i.val < p.val)) :
    (∑ i : Fin 8, if f i != f (i + 1) then (if g i then 1 else 0) else 0) =
      (if g (⟨p.val - 1, by omega⟩ + start) then 1 else 0) + (if g (7 + start) then 1 else 0) := by
  rw [← Equiv.sum_comp (Equiv.addRight start)]
  have hrew : ∀ i : Fin 8, f (i + start + 1) = f ((i + 1) + start) := fun i => by
    rw [add_right_comm]
  simp only [Equiv.coe_addRight, hrew, hf]
  rw [Fin.sum_univ_eight]
  rcases p with ⟨pv, hpv⟩
  dsimp only at hp1 ⊢
  interval_cases pv <;> simp <;> rfl

private lemma sum_fourExt_pos (start p1 p2 p3 : Fin 8)
    (hp1 : 1 ≤ p1.val) (hp12 : p1.val < p2.val) (hp23 : p2.val < p3.val)
    (f g : Fin 8 → Bool)
    (hf : ∀ i : Fin 8, f (i + start) =
      decide (i.val < p1.val ∨ (p2.val ≤ i.val ∧ i.val < p3.val))) :
    (∑ i : Fin 8, if f i != f (i + 1) then (if g i then 1 else 0) else 0) =
      (if g (⟨p1.val - 1, by omega⟩ + start) then 1 else 0) +
      (if g (⟨p2.val - 1, by omega⟩ + start) then 1 else 0) +
      (if g (⟨p3.val - 1, by omega⟩ + start) then 1 else 0) +
      (if g (7 + start) then 1 else 0) := by
  rw [← Equiv.sum_comp (Equiv.addRight start)]
  have hrew : ∀ i : Fin 8, f (i + start + 1) = f ((i + 1) + start) := fun i => by
    rw [add_right_comm]
  simp only [Equiv.coe_addRight, hrew, hf]
  rw [Fin.sum_univ_eight]
  rcases p1 with ⟨v1, hv1⟩; rcases p2 with ⟨v2, hv2⟩; rcases p3 with ⟨v3, hv3⟩
  dsimp only at hp1 hp12 hp23 ⊢
  interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> simp <;> rfl

private lemma even_sum_bool4 (b0 b1 b2 b3 : Bool)
    (h : let s := (if b1 then 1 else 0) + (if b2 then 1 else 0) +
           (if b3 then 1 else 0) + (if b0 then 1 else 0)
         s = 0 ∨ s = 2 ∨ s = 4) : (b0 != b1) = (b2 != b3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h ⊢

private lemma isSimpleWalk_addRight8 (s : StepList 8) (π : Equiv.Perm (Fin 8)) (start : Fin 8)
    (h : s.IsSimpleWalk π) : s.IsSimpleWalk ((Equiv.addRight start).trans π) := by
  have hpow : ∀ k : Nat, s.IsSimpleWalk (π * cyclicShift 8 ^ k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (s.isSimpleWalk_comp_cyclicShift (π * cyclicShift 8 ^ k)).mpr ih
  have heq : (Equiv.addRight start).trans π = π * cyclicShift 8 ^ start.val := by
    ext i
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.Perm.coe_mul, Function.comp_apply]
    congr 1
    have hcs : ∀ (s0 i0 : Fin 8), (cyclicShift 8 ^ s0.val) i0 = i0 + s0 := by decide
    exact congrArg π (hcs start i).symm
  rw [heq]; exact hpow start.val

private lemma fin8_sub_one_add_one : ∀ (p : Fin 8), 1 ≤ p.val →
    (⟨p.val - 1, by omega⟩ : Fin 8) + 1 = p := by
  decide

private lemma isElimHP_sound {s : StepList 8} {detPos : Nat → Nat → Bool}
    {hps : List (Nat × Bool × Nat)}
    (hdet : ∀ i j : Fin 8, i ≠ j → (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)))
    (hirrefl : ∀ i : Fin 8, detPos i.val i.val = false)
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    (hhp : ∀ spec ∈ hps, spec.1 < 8 ∧ ∀ j : Fin 8, ((spec.2.2 / 2 ^ j.val) % 2 == 1) =
      (if spec.2.1 then detPos spec.1 j.val else detPos j.val spec.1))
    (π : Equiv.Perm (Fin 8)) (helim : isElimHP detPos hps (cycleOfPerm8 π) = true) :
    ¬ s.IsSimpleWalk π := by
  dsimp only [isElimHP, cycleOfPerm8] at helim
  rw [List.any_eq_true] at helim
  obtain ⟨⟨k_nat, sgn, m⟩, hmem, hcond⟩ := helim
  obtain ⟨hk_lt, hm⟩ := hhp (k_nat, sgn, m) hmem
  obtain ⟨ℓ, hℓ⟩ := exists_linear_of_hpSpec hdet hirrefl hnd ⟨k_nat, hk_lt⟩ sgn m hm
  let f : Fin 8 → Bool := fun i => (m / 2 ^ (π i).val) % 2 == 1
  let g : Fin 8 → Bool := fun i => detPos (π i).val (π (i + 1)).val
  simp only [stepHP_fst, stepHP_snd, zero_add, mod2_bne_eq] at hcond
  have hcnt_eq :
      (if f 0 != f 1 then 1 else 0) + (if f 1 != f 2 then 1 else 0) +
      (if f 2 != f 3 then 1 else 0) + (if f 3 != f 4 then 1 else 0) +
      (if f 4 != f 5 then 1 else 0) + (if f 5 != f 6 then 1 else 0) +
      (if f 6 != f 7 then 1 else 0) + (if f 7 != f 0 then 1 else 0) =
      ∑ i : Fin 8, if f i != f (i + 1) then 1 else 0 := by
    rw [Fin.sum_univ_eight]; rfl
  have hpos_eq :
      (if f 0 != f 1 then if g 0 then 1 else 0 else 0) +
      (if f 1 != f 2 then if g 1 then 1 else 0 else 0) +
      (if f 2 != f 3 then if g 2 then 1 else 0 else 0) +
      (if f 3 != f 4 then if g 3 then 1 else 0 else 0) +
      (if f 4 != f 5 then if g 4 then 1 else 0 else 0) +
      (if f 5 != f 6 then if g 5 then 1 else 0 else 0) +
      (if f 6 != f 7 then if g 6 then 1 else 0 else 0) +
      (if f 7 != f 0 then if g 7 then 1 else 0 else 0) =
      ∑ i : Fin 8, if f i != f (i + 1) then (if g i then 1 else 0) else 0 := by
    rw [Fin.sum_univ_eight]; rfl
  have hg_sgn : ∀ i : Fin 8,
      if g i then 0 < det2 (s.steps (π i)) (s.steps (π (i + 1)))
      else det2 (s.steps (π i)) (s.steps (π (i + 1))) < 0 := by
    intro i
    have hne : π i ≠ π (i + 1) := fun h => by
      have hi := π.injective h
      fin_cases i <;> exact absurd hi (by decide)
    dsimp only [g]
    split_ifs with hg
    · exact (hdet (π i) (π (i + 1)) hne).mp hg
    · have hnp : ¬ 0 < det2 (s.steps (π i)) (s.steps (π (i + 1))) := fun hp =>
        hg ((hdet (π i) (π (i + 1)) hne).mpr hp)
      exact lt_of_le_of_ne (not_lt.mp hnp) (hnd (π i) (π (i + 1)) hne)
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
    beq_iff_eq, beq_iff_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨hc2, hp1⟩ | ⟨hc4, hp4⟩
  · have hc2' : transCountMask (maskOfFun8 f).val = 2 := by
      rw [transCountMask_maskOfFun8, ← hcnt_eq]; exact hc2
    have hp1' : (∑ i : Fin 8, if f i != f (i + 1) then (if g i then 1 else 0) else 0) = 1 := by
      rw [← hpos_eq]; exact hp1
    obtain ⟨start, p, hp_ge1, hf_mask⟩ := exists_bimodal_shift_mask (maskOfFun8 f) hc2'
    have hf : ∀ i : Fin 8, f (i + start) = decide (i.val < p.val) := fun i => by
      rw [← testBit_maskOfFun8 f (i + start)]; exact hf_mask i
    rw [sum_bimodal_pos start p hp_ge1 f g hf] at hp1'
    let π' : Equiv.Perm (Fin 8) := Equiv.addRight start |>.trans π
    intro hsimp
    have hsimp' : s.IsSimpleWalk π' := isSimpleWalk_addRight8 s π start hsimp
    apply s.not_isSimpleWalk_of_monotoneBimodal (by omega) π' p.val hp_ge1 p.isLt ℓ
    · intro i hi
      have hfi : f (i + start) = true := by rw [hf i]; exact decide_eq_true hi
      simpa [f, π', hfi] using hℓ (π (i + start))
    · intro i hi
      have hfi : f (i + start) = false := by rw [hf i]; exact decide_eq_false (by omega)
      simpa [f, π', hfi] using hℓ (π (i + start))
    · have h0 : π' ⟨7, by omega⟩ = π (7 + start) := rfl
      have h1 : π' ⟨0, by omega⟩ = π (7 + start + 1) := by
        change π ((0 : Fin 8) + start) = π (7 + start + 1)
        congr 1; rw [add_right_comm]; rfl
      have h2 : π' ⟨p.val - 1, by omega⟩ = π (⟨p.val - 1, by omega⟩ + start) := rfl
      have h3 : π' ⟨p.val, p.isLt⟩ = π (⟨p.val - 1, by omega⟩ + start + 1) := by
        change π (p + start) = π (⟨p.val - 1, by omega⟩ + start + 1)
        congr 1; rw [add_right_comm, fin8_sub_one_add_one p hp_ge1]
      rw [h0, h1, h2, h3]
      have hg7 := hg_sgn (7 + start)
      have hgp := hg_sgn (⟨p.val - 1, by omega⟩ + start)
      cases h7 : g (7 + start) <;> cases hp' : g (⟨p.val - 1, by omega⟩ + start) <;>
        simp only [h7, hp', ↓reduceIte, Bool.false_eq_true] at hp1' hg7 hgp <;> try omega
      · exact mul_neg_of_neg_of_pos hg7 hgp
      · exact mul_neg_of_pos_of_neg hg7 hgp
    · exact hsimp'
  · have hc4' : transCountMask (maskOfFun8 f).val = 4 := by
      rw [transCountMask_maskOfFun8, ← hcnt_eq]; exact hc4
    have hp4' : let S := ∑ i : Fin 8, if f i != f (i + 1) then (if g i then 1 else 0) else 0
        S = 0 ∨ S = 2 ∨ S = 4 := by
      dsimp only; rw [← hpos_eq]; rcases hp4 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨start, p1, p2, p3, h1, h12, h23, hf_mask⟩ :=
      exists_fourExt_shift_mask (maskOfFun8 f) hc4'
    have hf : ∀ i : Fin 8, f (i + start) =
        decide (i.val < p1.val ∨ (p2.val ≤ i.val ∧ i.val < p3.val)) := fun i => by
      rw [← testBit_maskOfFun8 f (i + start)]; exact hf_mask i
    dsimp only at hp4'
    rw [sum_fourExt_pos start p1 p2 p3 h1 h12 h23 f g hf] at hp4'
    let π' : Equiv.Perm (Fin 8) := Equiv.addRight start |>.trans π
    intro hsimp
    have hsimp' : s.IsSimpleWalk π' := isSimpleWalk_addRight8 s π start hsimp
    have h0 : π' ⟨7, by omega⟩ = π (7 + start) := rfl
    have h0' : π' ⟨0, by omega⟩ = π (7 + start + 1) := by
      change π ((0 : Fin 8) + start) = π (7 + start + 1)
      congr 1; rw [add_right_comm]; rfl
    have h1a : π' ⟨p1.val - 1, by omega⟩ = π (⟨p1.val - 1, by omega⟩ + start) := rfl
    have h1b : π' ⟨p1.val, by omega⟩ = π (⟨p1.val - 1, by omega⟩ + start + 1) := by
      change π (p1 + start) = π (⟨p1.val - 1, by omega⟩ + start + 1)
      congr 1; rw [add_right_comm, fin8_sub_one_add_one p1 h1]
    have h2a : π' ⟨p2.val - 1, by omega⟩ = π (⟨p2.val - 1, by omega⟩ + start) := rfl
    have h2b : π' ⟨p2.val, by omega⟩ = π (⟨p2.val - 1, by omega⟩ + start + 1) := by
      change π (p2 + start) = π (⟨p2.val - 1, by omega⟩ + start + 1)
      congr 1; rw [add_right_comm, fin8_sub_one_add_one p2 (by omega)]
    have h3a : π' ⟨p3.val - 1, by omega⟩ = π (⟨p3.val - 1, by omega⟩ + start) := rfl
    have h3b : π' ⟨p3.val, by omega⟩ = π (⟨p3.val - 1, by omega⟩ + start + 1) := by
      change π (p3 + start) = π (⟨p3.val - 1, by omega⟩ + start + 1)
      congr 1; rw [add_right_comm, fin8_sub_one_add_one p3 (by omega)]
    exact s.not_isSimpleWalk_of_fourExtremum (by omega) π' p1.val p2.val p3.val h1 h12 h23 p3.isLt ℓ
      (fun i hi => by
        have hfi : f (i + start) = true := by rw [hf i]; exact decide_eq_true (Or.inl hi)
        simpa [f, π', hfi] using hℓ (π (i + start)))
      (fun i hi1 hi2 => by
        have hfi : f (i + start) = false := by rw [hf i]; exact decide_eq_false (by omega)
        simpa [f, π', hfi] using hℓ (π (i + start)))
      (fun i hi2 hi3 => by
        have hfi : f (i + start) = true := by rw [hf i]; exact decide_eq_true (Or.inr ⟨hi2, hi3⟩)
        simpa [f, π', hfi] using hℓ (π (i + start)))
      (fun i hi3 => by
        have hfi : f (i + start) = false := by rw [hf i]; exact decide_eq_false (by omega)
        simpa [f, π', hfi] using hℓ (π (i + start)))
      (g (7 + start)) (g (⟨p1.val - 1, by omega⟩ + start))
      (g (⟨p2.val - 1, by omega⟩ + start))
      (g (⟨p3.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p3.isLt⟩ + start))
      (by simpa only [h0, h0'] using hg_sgn (7 + start))
      (by rw [h1a, h1b]; exact hg_sgn (⟨p1.val - 1, by omega⟩ + start))
      (by rw [h2a, h2b]; exact hg_sgn (⟨p2.val - 1, by omega⟩ + start))
      (by rw [h3a, h3b]; exact hg_sgn (⟨p3.val - 1, by omega⟩ + start))
      (even_sum_bool4 _ _ _ _ hp4') hsimp'


/-! ### Packed-cycle bitmask, bad-triple, CR4, Plücker, and witness-tree soundness -/

private def isBadMidP (c x mid y : Nat) : Bool :=
  let x0 := c % 8; let c1 := c / 8
  let x1 := c1 % 8; let c2 := c1 / 8
  let x2 := c2 % 8; let c3 := c2 / 8
  let x3 := c3 % 8; let c4 := c3 / 8
  let x4 := c4 % 8; let c5 := c4 / 8
  let x5 := c5 % 8; let c6 := c5 / 8
  let x6 := c6 % 8; let x7 := c6 / 8
  let chk (a b d : Nat) : Bool := b == mid && ((a == x && d == y) || (a == y && d == x))
  chk x0 x1 x2 || chk x1 x2 x3 || chk x2 x3 x4 || chk x3 x4 x5 ||
  chk x4 x5 x6 || chk x5 x6 x7 || chk x6 x7 x0 || chk x7 x0 x1

private lemma isBadMidP_symm (c x mid y : Nat) :
    isBadMidP c x mid y = isBadMidP c y mid x := by
  have h : ∀ a b d : Nat, (b == mid && ((a == x && d == y) || (a == y && d == x))) =
      (b == mid && ((a == y && d == x) || (a == x && d == y))) :=
    fun a b d => by rw [Bool.or_comm]
  dsimp only [isBadMidP]; simp only [h]

private def isCR4P (c wL u v wR : Nat) : Bool :=
  let x0 := c % 8; let c1 := c / 8
  let x1 := c1 % 8; let c2 := c1 / 8
  let x2 := c2 % 8; let c3 := c2 / 8
  let x3 := c3 % 8; let c4 := c3 / 8
  let x4 := c4 % 8; let c5 := c4 / 8
  let x5 := c5 % 8; let c6 := c5 / 8
  let x6 := c6 % 8; let x7 := c6 / 8
  let chk (a b d e : Nat) : Bool :=
    ((a == wL && e == wR) || (a == wR && e == wL)) &&
    ((b == u && d == v) || (b == v && d == u))
  chk x0 x1 x2 x3 || chk x1 x2 x3 x4 || chk x2 x3 x4 x5 || chk x3 x4 x5 x6 ||
  chk x4 x5 x6 x7 || chk x5 x6 x7 x0 || chk x6 x7 x0 x1 || chk x7 x0 x1 x2

private def blkMaskP (p : Nat → Bool) (blk : List Nat) : Nat :=
  blk.foldl (fun st cyc => 2 * st + if p cyc then 1 else 0) 0

private def maskOfPacked (blks : List (List Nat)) (p : Nat → Bool) : Nat :=
  blks.foldl (fun acc blk => acc * (2 ^ blk.length) + blkMaskP p blk) 0

private lemma foldl_maskP_shift (p : Nat → Bool) :
    ∀ (L : List Nat) (acc : Nat),
      L.foldl (fun st cyc => 2 * st + if p cyc then 1 else 0) acc =
        acc * 2 ^ L.length + blkMaskP p L
  | [], acc => by simp [blkMaskP]
  | c :: L, acc => by
    simp only [blkMaskP, List.foldl_cons, List.length_cons, pow_succ']
    rw [foldl_maskP_shift p L (2 * acc + if p c then 1 else 0),
      foldl_maskP_shift p L (2 * 0 + if p c then 1 else 0)]
    ring

private lemma maskOfPacked_eq_listMask (p : Nat → Bool) :
    ∀ (blks : List (List Nat)) (acc : Nat),
      blks.foldl (fun a blk => a * (2 ^ blk.length) + blkMaskP p blk) acc =
        blks.flatten.foldl (fun st cyc => 2 * st + if p cyc then 1 else 0) acc
  | [], acc => by simp
  | blk :: blks, acc => by
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    rw [← foldl_maskP_shift p blk acc, maskOfPacked_eq_listMask p blks]

private lemma blkMaskP_lt (p : Nat → Bool) : ∀ (L : List Nat), blkMaskP p L < 2 ^ L.length
  | [] => by simp [blkMaskP]
  | c :: L => by
    simp only [blkMaskP, List.foldl_cons, List.length_cons, pow_succ']
    rw [foldl_maskP_shift p L]
    have hlt := blkMaskP_lt p L
    cases p c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma testBit_add_mul_pow (a b m j : Nat) (ha : a < 2 ^ m) :
    (a + b * 2 ^ m).testBit j = if j < m then a.testBit j else b.testBit (j - m) := by
  by_cases hjm : j < m
  · simp only [hjm, ↓reduceIte]
    have h1 : (a + b * 2 ^ m) % 2 ^ m = a := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h2 := Nat.testBit_mod_two_pow (a + b * 2 ^ m) m j
    rw [h1, decide_eq_true hjm, Bool.true_and] at h2
    exact h2.symm
  · simp only [hjm, ↓reduceIte]
    have hge : m ≤ j := by omega
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 2 ^ m * 2 ^ (j - m) := by rw [← pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_blkMaskP (p : Nat → Bool) :
    ∀ (L : List Nat) (j : Nat) (hj : j < L.length),
      (blkMaskP p L).testBit j = p (L[L.length - 1 - j]'(by omega))
  | [], j, hj => by simp at hj
  | c :: L, j, hj => by
    simp only [blkMaskP, List.foldl_cons, List.length_cons] at hj ⊢
    rw [foldl_maskP_shift p L]
    have hlt := blkMaskP_lt p L
    have hmul : (2 * 0 + if p c then 1 else 0) * 2 ^ L.length + blkMaskP p L =
        blkMaskP p L + (if p c then 1 else 0) * 2 ^ L.length := by ring
    rw [hmul, testBit_add_mul_pow _ _ _ _ hlt]
    by_cases hjl : j < L.length
    · simp only [hjl, ↓reduceIte]
      have hidx : L.length + 1 - 1 - j = (L.length - 1 - j) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact testBit_blkMaskP p L j hjl
    · have hjeq : j = L.length := by omega
      subst hjeq
      have hidx : L.length + 1 - 1 - L.length = 0 := by omega
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, hidx, List.getElem_cons_zero]
      cases p c <;> decide

private lemma card_filter_le_pop1296 {N : Nat} (hN : N ≤ 1296) (P : Fin N → Prop)
    [DecidablePred P] (mask : Nat) (hmask : mask < 2 ^ N)
    (hsub : ∀ idx : Fin N, P idx → mask.testBit idx.val = true) :
    (Finset.univ.filter P).card ≤ pop1296 mask := by
  have hlt1296 : mask < 2 ^ 1296 :=
    lt_of_lt_of_le hmask (pow_le_pow_right₀ (by norm_num : (1 : Nat) ≤ 2) hN)
  rw [pop1296_eq_bitCount8 mask hlt1296]
  dsimp only [bitCount8]
  have hbc : ∑ j ∈ Finset.range 1296, (if mask.testBit j then 1 else 0) =
      (Finset.range 1296 |>.filter fun j => mask.testBit j = true).card := by
    rw [Finset.card_filter]
  rw [hbc]
  let f : {idx : Fin N // idx ∈ Finset.univ.filter P} →
      {j : Nat // j ∈ (Finset.range 1296).filter fun j => mask.testBit j = true} :=
    fun idx => ⟨idx.val.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le idx.val.isLt hN),
        hsub idx.val (Finset.mem_filter.mp idx.property).2⟩⟩
  have hfinj : Function.Injective f := fun a b h =>
    Subtype.ext (Fin.ext (congrArg Subtype.val h))
  have hle := Fintype.card_le_of_injective f hfinj
  simpa [Fintype.card_subtype] using hle

/-! ### Pair indexing, Cramer decomposition, bad-triple, CR4, and Plücker soundness -/

private def pairs28List : List (Fin 8 × Fin 8) :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).flatMap fun a =>
    (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun b => a.val < b.val).map fun b => (a, b)

private def pairOfIdx (id : Nat) : Fin 8 × Fin 8 := pairs28List.getD id (0, 1)

private def pairIdx8 (a b : Nat) : Nat :=
  let u := min a b; let v := max a b
  (u * (15 - u)) / 2 + (v - u - 1)

private lemma pairOfIdx_pairIdx8 : ∀ a b : Fin 8, a ≠ b →
    (pairOfIdx (pairIdx8 a.val b.val) = (a, b) ∨ pairOfIdx (pairIdx8 a.val b.val) = (b, a)) ∧
    pairIdx8 a.val b.val < 28 := by
  decide

private lemma pairOfIdx_lt : ∀ id : Fin 28, (pairOfIdx id.val).1 < (pairOfIdx id.val).2 := by
  decide

private lemma pairOfIdx_inj : ∀ i j : Fin 28, pairOfIdx i.val = pairOfIdx j.val → i = j := by
  decide

private def pairDet (s : StepList 8) (id : Nat) : ℝ :=
  |det2 (s.steps (pairOfIdx id).1) (s.steps (pairOfIdx id).2)|

private lemma pairDet_pairIdx8 (s : StepList 8) (a b : Fin 8) (hab : a ≠ b) :
    pairDet s (pairIdx8 a.val b.val) = |det2 (s.steps a) (s.steps b)| := by
  dsimp only [pairDet]
  rcases (pairOfIdx_pairIdx8 a b hab).1 with heq | heq
  · rw [heq]
  · rw [heq, det2_swap, abs_neg]

private lemma cramer_triple_sum (u v w : Plane) :
    det2 v w • u + det2 w u • v + det2 u v • w = 0 := by
  ext <;> simp [det2] <;> ring

private lemma posSpan_triple_decomp {u v w : Plane}
    (hsgn : (0 < det2 u v ∧ 0 < det2 v w ∧ 0 < det2 w u) ∨
      (det2 u v < 0 ∧ det2 v w < 0 ∧ det2 w u < 0)) :
    let α := |det2 v w| / |det2 u v|
    let β := |det2 w u| / |det2 u v|
    0 < α ∧ 0 < β ∧ -w = α • u + β • v := by
  have hsum := cramer_triple_sum u v w
  rcases hsgn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hα : 0 < |det2 v w| / |det2 u v| := div_pos (abs_pos.mpr h2.ne') (abs_pos.mpr h1.ne')
    have hβ : 0 < |det2 w u| / |det2 u v| := div_pos (abs_pos.mpr h3.ne') (abs_pos.mpr h1.ne')
    refine ⟨hα, hβ, ?_⟩
    rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]
    have h1ne : det2 u v ≠ 0 := h1.ne'
    ext
    · have hx := congrArg Prod.fst hsum
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx
      change -w.1 = _; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; linarith
    · have hy := congrArg Prod.snd hsum
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hy
      change -w.2 = _; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; linarith
  · have hα : 0 < |det2 v w| / |det2 u v| := div_pos (abs_pos.mpr h2.ne) (abs_pos.mpr h1.ne)
    have hβ : 0 < |det2 w u| / |det2 u v| := div_pos (abs_pos.mpr h3.ne) (abs_pos.mpr h1.ne)
    refine ⟨hα, hβ, ?_⟩
    rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3]
    have h1ne : det2 u v ≠ 0 := h1.ne
    ext
    · have hx := congrArg Prod.fst hsum
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx
      change -w.1 = _; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; linarith
    · have hy := congrArg Prod.snd hsum
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hy
      change -w.2 = _; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; linarith

private lemma pack8_cycleOfPerm8_digits (π : Equiv.Perm (Fin 8)) :
    let c := pack8 (cycleOfPerm8 π)
    let c1 := c / 8; let c2 := c1 / 8; let c3 := c2 / 8
    let c4 := c3 / 8; let c5 := c4 / 8; let c6 := c5 / 8
    c % 8 = (π 0).val ∧ c1 % 8 = (π 1).val ∧ c2 % 8 = (π 2).val ∧ c3 % 8 = (π 3).val ∧
    c4 % 8 = (π 4).val ∧ c5 % 8 = (π 5).val ∧ c6 % 8 = (π 6).val ∧ c6 / 8 = (π 7).val := by
  dsimp only [pack8, cycleOfPerm8]
  have h0 : (π 0).val < 8 := (π 0).isLt; have h1 : (π 1).val < 8 := (π 1).isLt
  have h2 : (π 2).val < 8 := (π 2).isLt; have h3 : (π 3).val < 8 := (π 3).isLt
  have h4 : (π 4).val < 8 := (π 4).isLt; have h5 : (π 5).val < 8 := (π 5).isLt
  have h6 : (π 6).val < 8 := (π 6).isLt; have h7 : (π 7).val < 8 := (π 7).isLt
  omega

private lemma isBadMidP_spec (π : Equiv.Perm (Fin 8)) (x mid y : Fin 8)
    (h : isBadMidP (pack8 (cycleOfPerm8 π)) x.val mid.val y.val = true) :
    ∃ j : Fin 8, π (j + 1) = mid ∧
      ((π j = x ∧ π (j + 2) = y) ∨ (π j = y ∧ π (j + 2) = x)) := by
  have hd := pack8_cycleOfPerm8_digits π
  dsimp only [isBadMidP] at h
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · refine ⟨0, Fin.ext h0.1, ?_⟩
    rcases h0.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨1, Fin.ext h1.1, ?_⟩
    rcases h1.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨2, Fin.ext h2.1, ?_⟩
    rcases h2.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨3, Fin.ext h3.1, ?_⟩
    rcases h3.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨4, Fin.ext h4.1, ?_⟩
    rcases h4.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨5, Fin.ext h5.1, ?_⟩
    rcases h5.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨6, Fin.ext h6.1, ?_⟩
    rcases h6.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
  · refine ⟨7, Fin.ext h7.1, ?_⟩
    rcases h7.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩

private lemma isCR4P_spec (π : Equiv.Perm (Fin 8)) (wL u v wR : Fin 8)
    (h : isCR4P (pack8 (cycleOfPerm8 π)) wL.val u.val v.val wR.val = true) :
    ∃ j : Fin 8,
      ((π j = wL ∧ π (j + 3) = wR) ∨ (π j = wR ∧ π (j + 3) = wL)) ∧
      ((π (j + 1) = u ∧ π (j + 2) = v) ∨ (π (j + 1) = v ∧ π (j + 2) = u)) := by
  have hd := pack8_cycleOfPerm8_digits π
  dsimp only [isCR4P] at h
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have mk : ∀ (j : Fin 8) {a b d e : Fin 8},
      ((a.val = wL.val ∧ e.val = wR.val) ∨ (a.val = wR.val ∧ e.val = wL.val)) ∧
      ((b.val = u.val ∧ d.val = v.val) ∨ (b.val = v.val ∧ d.val = u.val)) →
      π j = a → π (j + 1) = b → π (j + 2) = d → π (j + 3) = e →
      ∃ j : Fin 8,
        ((π j = wL ∧ π (j + 3) = wR) ∨ (π j = wR ∧ π (j + 3) = wL)) ∧
        ((π (j + 1) = u ∧ π (j + 2) = v) ∨ (π (j + 1) = v ∧ π (j + 2) = u)) := by
    intro j a b d e ⟨h1, h2⟩ ha hb hd' he
    refine ⟨j, ?_, ?_⟩
    · rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨ha.trans (Fin.ext p), he.trans (Fin.ext q)⟩
      · exact Or.inr ⟨ha.trans (Fin.ext p), he.trans (Fin.ext q)⟩
    · rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨hb.trans (Fin.ext p), hd'.trans (Fin.ext q)⟩
      · exact Or.inr ⟨hb.trans (Fin.ext p), hd'.trans (Fin.ext q)⟩
  rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact mk 0 h0 rfl rfl rfl rfl
  · exact mk 1 h1 rfl rfl rfl rfl
  · exact mk 2 h2 rfl rfl rfl rfl
  · exact mk 3 h3 rfl rfl rfl rfl
  · exact mk 4 h4 rfl rfl rfl rfl
  · exact mk 5 h5 rfl rfl rfl rfl
  · exact mk 6 h6 rfl rfl rfl rfl
  · exact mk 7 h7 rfl rfl rfl rfl

private lemma not_isSimpleWalk_of_isBadMidP (s : StepList 8) (π : Equiv.Perm (Fin 8))
    (x mid y : Fin 8)
    (hsgn : (0 < det2 (s.steps x) (s.steps y) ∧ 0 < det2 (s.steps y) (s.steps mid) ∧
        0 < det2 (s.steps mid) (s.steps x)) ∨
      (det2 (s.steps x) (s.steps y) < 0 ∧ det2 (s.steps y) (s.steps mid) < 0 ∧
        det2 (s.steps mid) (s.steps x) < 0))
    (h1 : |det2 (s.steps y) (s.steps mid)| < |det2 (s.steps x) (s.steps y)|)
    (h2 : |det2 (s.steps mid) (s.steps x)| < |det2 (s.steps x) (s.steps y)|)
    (hbad : isBadMidP (pack8 (cycleOfPerm8 π)) x.val mid.val y.val = true) :
    ¬ s.IsSimpleWalk π := by
  obtain ⟨j, hj1, hord⟩ := isBadMidP_spec π x mid y hbad
  intro hsimp
  let π' : Equiv.Perm (Fin 8) := (Equiv.addRight j).trans π
  have hsimp' : s.IsSimpleWalk π' := isSimpleWalk_addRight8 s π j hsimp
  apply s.not_isSimpleWalk_of_isBadTripleOrder (by omega) π' 0 (by omega) _ hsimp'
  change s.IsBadTripleOrder (π (0 + j)) (π (1 + j)) (π (2 + j))
  rw [zero_add, add_comm (1 : Fin 8) j, add_comm (2 : Fin 8) j, hj1]
  rcases hsgn with ⟨hxy, hym, hmx⟩ | ⟨hxy, hym, hmx⟩
  · rw [abs_of_pos hxy] at h1 h2; rw [abs_of_pos hym] at h1; rw [abs_of_pos hmx] at h2
    rcases hord with ⟨hj0, hj2⟩ | ⟨hj0, hj2⟩
    · rw [hj0, hj2]; exact Or.inr (Or.inr (Or.inl ⟨hxy, hym, hmx, h1.le, h2.le⟩))
    · rw [hj0, hj2]; exact Or.inr (Or.inr (Or.inr ⟨hxy, hym, hmx, h1.le, h2.le⟩))
  · rw [abs_of_neg hxy] at h1 h2; rw [abs_of_neg hym] at h1; rw [abs_of_neg hmx] at h2
    have hyx : 0 < det2 (s.steps y) (s.steps x) := by rw [det2_swap]; linarith
    have hxm : 0 < det2 (s.steps x) (s.steps mid) := by rw [det2_swap]; linarith
    have hmy : 0 < det2 (s.steps mid) (s.steps y) := by rw [det2_swap]; linarith
    have h1' : det2 (s.steps mid) (s.steps y) ≤ det2 (s.steps y) (s.steps x) := by
      have := det2_swap (s.steps mid) (s.steps y)
      have := det2_swap (s.steps y) (s.steps x); linarith
    have h2' : det2 (s.steps x) (s.steps mid) ≤ det2 (s.steps y) (s.steps x) := by
      have := det2_swap (s.steps x) (s.steps mid)
      have := det2_swap (s.steps y) (s.steps x); linarith
    rcases hord with ⟨hj0, hj2⟩ | ⟨hj0, hj2⟩
    · rw [hj0, hj2]; exact Or.inr (Or.inr (Or.inr ⟨hyx, hxm, hmy, h2', h1'⟩))
    · rw [hj0, hj2]; exact Or.inr (Or.inr (Or.inl ⟨hyx, hxm, hmy, h2', h1'⟩))

private lemma not_isSimpleWalk_of_isCR4P (s : StepList 8) (π : Equiv.Perm (Fin 8))
    (u v wL wR : Fin 8)
    (hsgnL : (0 < det2 (s.steps u) (s.steps v) ∧ 0 < det2 (s.steps v) (s.steps wL) ∧
        0 < det2 (s.steps wL) (s.steps u)) ∨
      (det2 (s.steps u) (s.steps v) < 0 ∧ det2 (s.steps v) (s.steps wL) < 0 ∧
        det2 (s.steps wL) (s.steps u) < 0))
    (hsgnR : (0 < det2 (s.steps u) (s.steps v) ∧ 0 < det2 (s.steps v) (s.steps wR) ∧
        0 < det2 (s.steps wR) (s.steps u)) ∨
      (det2 (s.steps u) (s.steps v) < 0 ∧ det2 (s.steps v) (s.steps wR) < 0 ∧
        det2 (s.steps wR) (s.steps u) < 0))
    (houtL : |det2 (s.steps u) (s.steps v)| < |det2 (s.steps v) (s.steps wL)| ∨
      |det2 (s.steps u) (s.steps v)| < |det2 (s.steps wL) (s.steps u)|)
    (houtR : |det2 (s.steps u) (s.steps v)| < |det2 (s.steps v) (s.steps wR)| ∨
      |det2 (s.steps u) (s.steps v)| < |det2 (s.steps wR) (s.steps u)|)
    (hcr : isCR4P (pack8 (cycleOfPerm8 π)) wL.val u.val v.val wR.val = true) :
    ¬ s.IsSimpleWalk π := by
  obtain ⟨hαL, hβL, hdecL⟩ := posSpan_triple_decomp hsgnL
  obtain ⟨hαR, hβR, hdecR⟩ := posSpan_triple_decomp hsgnR
  have huv_pos : 0 < |det2 (s.steps u) (s.steps v)| := by
    rcases hsgnL with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact abs_pos.mpr (by linarith)
  have hoL : 1 < |det2 (s.steps v) (s.steps wL)| / |det2 (s.steps u) (s.steps v)| ∨
      1 < |det2 (s.steps wL) (s.steps u)| / |det2 (s.steps u) (s.steps v)| := by
    rcases houtL with h | h
    · exact Or.inl ((one_lt_div huv_pos).mpr h)
    · exact Or.inr ((one_lt_div huv_pos).mpr h)
  have hoR : 1 < |det2 (s.steps v) (s.steps wR)| / |det2 (s.steps u) (s.steps v)| ∨
      1 < |det2 (s.steps wR) (s.steps u)| / |det2 (s.steps u) (s.steps v)| := by
    rcases houtR with h | h
    · exact Or.inl ((one_lt_div huv_pos).mpr h)
    · exact Or.inr ((one_lt_div huv_pos).mpr h)
  obtain ⟨j, hLR, hUV⟩ := isCR4P_spec π wL u v wR hcr
  intro hsimp
  let π' : Equiv.Perm (Fin 8) := (Equiv.addRight j).trans π
  have hsimp' : s.IsSimpleWalk π' := isSimpleWalk_addRight8 s π j hsimp
  have h0 : π' ⟨0, by omega⟩ = π j := by change π (0 + j) = π j; rw [zero_add]
  have h1 : π' ⟨1, by omega⟩ = π (j + 1) := by change π (1 + j) = π (j + 1); rw [add_comm]
  have h2 : π' ⟨2, by omega⟩ = π (j + 2) := by change π (2 + j) = π (j + 2); rw [add_comm]
  have h3 : π' ⟨3, by omega⟩ = π (j + 3) := by change π (3 + j) = π (j + 3); rw [add_comm]
  rcases hLR with ⟨hw0, hw3⟩ | ⟨hw0, hw3⟩ <;> rcases hUV with ⟨hu1, hv2⟩ | ⟨hu1, hv2⟩
  · exact s.not_isSimpleWalk_of_cornerRectangle4 (by omega) π' hαL hβL hαR hβR hoL hoR
      (by rw [h0, h1, h2, hw0, hu1, hv2]; exact hdecL)
      (by rw [h3, h1, h2, hw3, hu1, hv2]; exact hdecR) hsimp'
  · exact s.not_isSimpleWalk_of_cornerRectangle4 (by omega) π' hβL hαL hβR hαR hoL.symm hoR.symm
      (by rw [h0, h1, h2, hw0, hu1, hv2, add_comm]; exact hdecL)
      (by rw [h3, h1, h2, hw3, hu1, hv2, add_comm]; exact hdecR) hsimp'
  · exact s.not_isSimpleWalk_of_cornerRectangle4 (by omega) π' hαR hβR hαL hβL hoR hoL
      (by rw [h0, h1, h2, hw0, hu1, hv2]; exact hdecR)
      (by rw [h3, h1, h2, hw3, hu1, hv2]; exact hdecL) hsimp'
  · exact s.not_isSimpleWalk_of_cornerRectangle4 (by omega) π' hβR hαR hβL hαL hoR.symm hoL.symm
      (by rw [h0, h1, h2, hw0, hu1, hv2, add_comm]; exact hdecR)
      (by rw [h3, h1, h2, hw3, hu1, hv2, add_comm]; exact hdecL) hsimp'

private lemma plucker_abs_lt {u1 u2 u3 u4 : Plane}
    (hnd : det2 u1 u2 ≠ 0 ∧ det2 u3 u4 ≠ 0 ∧ det2 u1 u3 ≠ 0 ∧ det2 u2 u4 ≠ 0 ∧
      det2 u1 u4 ≠ 0 ∧ det2 u2 u3 ≠ 0)
    (b1 b2 b3 : Bool)
    (hb1 : b1 = true ↔ 0 < det2 u1 u2 * det2 u3 u4)
    (hb2 : b2 = true ↔ 0 < -(det2 u1 u3 * det2 u2 u4))
    (hb3 : b3 = true ↔ 0 < det2 u1 u4 * det2 u2 u3) :
    (b1 != b2 ∧ b1 != b3 →
      |det2 u1 u3| * |det2 u2 u4| < |det2 u1 u2| * |det2 u3 u4| ∧
      |det2 u1 u4| * |det2 u2 u3| < |det2 u1 u2| * |det2 u3 u4|) ∧
    (b2 != b1 ∧ b2 != b3 →
      |det2 u1 u2| * |det2 u3 u4| < |det2 u1 u3| * |det2 u2 u4| ∧
      |det2 u1 u4| * |det2 u2 u3| < |det2 u1 u3| * |det2 u2 u4|) ∧
    (b3 != b1 ∧ b3 != b2 →
      |det2 u1 u2| * |det2 u3 u4| < |det2 u1 u4| * |det2 u2 u3| ∧
      |det2 u1 u3| * |det2 u2 u4| < |det2 u1 u4| * |det2 u2 u3|) := by
  have hpl : det2 u1 u2 * det2 u3 u4 + -(det2 u1 u3 * det2 u2 u4) +
      det2 u1 u4 * det2 u2 u3 = 0 := by
    simp only [det2]; ring
  set x := det2 u1 u2 * det2 u3 u4
  set y := -(det2 u1 u3 * det2 u2 u4)
  set z := det2 u1 u4 * det2 u2 u3
  have hx0 : x ≠ 0 := mul_ne_zero hnd.1 hnd.2.1
  have hy0 : y ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hnd.2.2.1 hnd.2.2.2.1)
  have hz0 : z ≠ 0 := mul_ne_zero hnd.2.2.2.2.1 hnd.2.2.2.2.2
  have hax : |det2 u1 u2| * |det2 u3 u4| = |x| := (abs_mul _ _).symm
  have hay : |det2 u1 u3| * |det2 u2 u4| = |y| := by
    rw [← abs_mul, ← abs_neg]
  have haz : |det2 u1 u4| * |det2 u2 u3| = |z| := (abs_mul _ _).symm
  rw [hax, hay, haz]
  have hcore : ∀ (p q r : ℝ) (bp bq br : Bool), p + q + r = 0 → p ≠ 0 → q ≠ 0 → r ≠ 0 →
      (bp = true ↔ 0 < p) → (bq = true ↔ 0 < q) → (br = true ↔ 0 < r) →
      bp != bq → bp != br → |q| < |p| ∧ |r| < |p| := by
    intro p q r bp bq br hsum hp0 hq0 hr0 hp hq hr h1 h2
    cases bp <;> cases bq <;> cases br <;> simp at h1 h2
    · have hpn : p < 0 := lt_of_le_of_ne (not_lt.mp (by simpa using hp)) hp0
      have hqp : 0 < q := hq.mp rfl
      have hrp : 0 < r := hr.mp rfl
      rw [abs_of_neg hpn, abs_of_pos hqp, abs_of_pos hrp]; constructor <;> linarith
    · have hpp : 0 < p := hp.mp rfl
      have hqn : q < 0 := lt_of_le_of_ne (not_lt.mp (by simpa using hq)) hq0
      have hrn : r < 0 := lt_of_le_of_ne (not_lt.mp (by simpa using hr)) hr0
      rw [abs_of_pos hpp, abs_of_neg hqn, abs_of_neg hrn]; constructor <;> linarith
  refine ⟨fun ⟨h1, h2⟩ => hcore x y z b1 b2 b3 hpl hx0 hy0 hz0 hb1 hb2 hb3 h1 h2,
    fun ⟨h1, h2⟩ => hcore y x z b2 b1 b3 (by linarith) hy0 hx0 hz0 hb2 hb1 hb3 h1 h2,
    fun ⟨h1, h2⟩ => hcore z x y b3 b1 b2 (by linarith) hz0 hx0 hy0 hb3 hb1 hb2 h1 h2⟩

/-! ### Witness stream and static certificate verifier -/

private structure WStream where
  cur : Nat
  rem : Nat
  curChunk : List Nat
  restChunks : List (List Nat)

private def nextCode (s : WStream) : Option (Nat × WStream) :=
  match s.rem with
  | r + 1 => some (s.cur &&& 0x3fff, ⟨s.cur / 16384, r, s.curChunk, s.restChunks⟩)
  | 0 =>
    match s.curChunk with
    | w :: ws => some (w &&& 0x3fff, ⟨w / 16384, 21, ws, s.restChunks⟩)
    | [] =>
      match s.restChunks with
      | [] => none
      | ch :: chs =>
        match ch with
        | w :: ws => some (w &&& 0x3fff, ⟨w / 16384, 21, ws, chs⟩)
        | [] => none

private def getNthPair (xs : List (Nat × Nat)) (i : Nat) : Nat × Nat :=
  match xs, i with
  | [], _ => (0, 1)
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getNthPair xs i

private lemma getNthPair_mem : ∀ (xs : List (Nat × Nat)) (i : Nat), i < xs.length →
    getNthPair xs i ∈ xs
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi =>
    List.mem_cons_of_mem _ (getNthPair_mem xs i (Nat.lt_of_succ_lt_succ hi))

private def checkContra (triEdge : Nat → Nat × Nat)
    (pluckInfo : Nat → Nat × Nat × Nat × Nat)
    (assigned : Nat) : Nat → List (Nat × Nat) → WStream → Option WStream
  | 0, acc, st =>
    match acc with
    | (u, v) :: _ => if u == v then some st else none
    | [] => none
  | k + 1, acc, st =>
    match nextCode st with
    | none => none
    | some (code, st) =>
      let n := acc.length
      if code < 120 then
        let tm := code / 2
        if ((assigned >>> tm) &&& 1) == 1 then
          checkContra triEdge pluckInfo assigned k (triEdge code :: acc) st
        else none
      else if code < 376 then
        let d := code - 120
        let i1 := d / 16
        let i2 := d % 16
        if i1 < n && i2 < n then
          let (u1, v1) := getNthPair acc (n - 1 - i1)
          let (u2, v2) := getNthPair acc (n - 1 - i2)
          if v1 == u2 then
            checkContra triEdge pluckInfo assigned k ((u1, v2) :: acc) st
          else none
        else none
      else
        let d := code - 376
        let i1 := d % 16
        let ps := d / 16
        let p := ps / 4
        let sub := ps % 4
        if i1 < n ∧ p < 140 then
          let (u, v) := getNthPair acc (n - 1 - i1)
          let (a, b, c, d') := pluckInfo p
          match sub with
          | 0 => if u == c && v == a then
              checkContra triEdge pluckInfo assigned k ((b, d') :: acc) st else none
          | 1 => if u == d' && v == b then
              checkContra triEdge pluckInfo assigned k ((a, c) :: acc) st else none
          | 2 => if u == c && v == b then
              checkContra triEdge pluckInfo assigned k ((a, d') :: acc) st else none
          | _ => if u == d' && v == a then
              checkContra triEdge pluckInfo assigned k ((b, c) :: acc) st else none
        else none

private def hasOtherChoice (assigned t m : Nat) : Bool :=
  let b := (assigned >>> (3 * t)) &&& 7
  b != 0 && ((b >>> m) &&& 1) == 0

private def checkTree
    (triMask : Nat → Nat → Nat) (crMask : Nat → Nat) (forbMask : Nat → Nat → Nat)
    (crInfo : Nat → Nat × Nat × Nat × Nat) (triEdge : Nat → Nat × Nat)
    (pluckInfo : Nat → Nat × Nat × Nat × Nat) :
    Nat → Nat → Nat → Nat → WStream → Option WStream
  | 0, _, _, _, _ => none
  | fuel + 1, mask, forb, assigned, st =>
    match nextCode st with
    | none => none
    | some (tag, st) =>
      if tag == 0 then
        if pop1296 mask ≤ 720 then some st else none
      else if tag ≤ 20 then
        let t := tag - 1
        let st1 := if ((forb >>> (3 * t)) &&& 1) == 1 then some st
          else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
            (mask &&& triMask t 0) (forb ||| forbMask t 0) (assigned ||| (1 <<< (3 * t))) st
        match st1 with
        | none => none
        | some s1 =>
          let st2 := if ((forb >>> (3 * t + 1)) &&& 1) == 1 then some s1
            else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
              (mask &&& triMask t 1) (forb ||| forbMask t 1) (assigned ||| (1 <<< (3 * t + 1))) s1
          match st2 with
          | none => none
          | some s2 =>
            if ((forb >>> (3 * t + 2)) &&& 1) == 1 then some s2
            else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
              (mask &&& triMask t 2) (forb ||| forbMask t 2) (assigned ||| (1 <<< (3 * t + 2))) s2
      else if tag ≤ 70 then
        let r := tag - 21
        let (t1, m1, t2, m2) := crInfo r
        if hasOtherChoice assigned t1 m1 && hasOtherChoice assigned t2 m2 then
          checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
            (mask &&& crMask r) forb assigned st
        else none
      else
        checkContra triEdge pluckInfo assigned (tag - 71) [] st

private lemma checkContra_sound (val : Nat → ℝ)
    (triEdge : Nat → Nat × Nat) (pluckInfo : Nat → Nat × Nat × Nat × Nat)
    (assigned : Nat)
    (hEdge : ∀ code < 120, ((assigned >>> (code / 2)) &&& 1) = 1 →
      val (triEdge code).2 < val (triEdge code).1)
    (hPluck : ∀ p < 140, let (a, b, c, d) := pluckInfo p
      0 < val a ∧ 0 < val b ∧ 0 < val c ∧ 0 < val d ∧ val c * val d < val a * val b) :
    ∀ (k : Nat) (acc : List (Nat × Nat)) (st : WStream),
      (∀ e ∈ acc, val e.2 < val e.1) →
      checkContra triEdge pluckInfo assigned k acc st = none := by
  intro k
  induction k with
  | zero =>
    intro acc st hacc
    dsimp only [checkContra]
    cases acc with
    | nil => rfl
    | cons e rest =>
      rcases e with ⟨u, v⟩
      by_cases huv : u = v
      · subst huv
        exact absurd (hacc (u, u) List.mem_cons_self) (lt_irrefl _)
      · simp [huv]
  | succ k ih =>
    intro acc st hacc
    dsimp only [checkContra]
    cases nextCode st with
    | none => rfl
    | some p =>
      rcases p with ⟨code, st'⟩
      dsimp only
      by_cases hc1 : code < 120
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : ((assigned >>> (code / 2)) &&& 1) = 1
        · simp only [hc2, beq_self_eq_true, ↓reduceIte]
          apply ih
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hEdge code hc1 hc2
          · exact hacc e he'
        · simp only [hc2, beq_iff_eq, ↓reduceIte]
      · simp only [hc1, ↓reduceIte]
        by_cases hc3 : code < 376
        · simp only [hc3, ↓reduceIte]
          by_cases hc4 : (code - 120) / 16 < acc.length ∧ (code - 120) % 16 < acc.length
          · have hd1 : decide ((code - 120) / 16 < acc.length) = true := decide_eq_true hc4.1
            have hd2 : decide ((code - 120) % 16 < acc.length) = true := decide_eq_true hc4.2
            simp only [hd1, hd2, Bool.and_self, ↓reduceIte]
            have hlt1 := hacc _ (getNthPair_mem acc (acc.length - 1 - (code - 120) / 16)
              (by omega))
            have hlt2 := hacc _ (getNthPair_mem acc (acc.length - 1 - (code - 120) % 16)
              (by omega))
            rcases he1 : getNthPair acc (acc.length - 1 - (code - 120) / 16) with ⟨u1, v1⟩
            rcases he2 : getNthPair acc (acc.length - 1 - (code - 120) % 16) with ⟨u2, v2⟩
            rw [he1] at hlt1; rw [he2] at hlt2; dsimp only at hlt1 hlt2
            by_cases hc5 : v1 = u2
            · subst hc5; simp only [beq_self_eq_true, ↓reduceIte]
              apply ih; intro e he
              rcases List.mem_cons.mp he with rfl | he'
              · exact lt_trans hlt2 hlt1
              · exact hacc e he'
            · simp only [hc5, beq_iff_eq, ↓reduceIte]
          · have hbf : (decide ((code - 120) / 16 < acc.length) &&
                decide ((code - 120) % 16 < acc.length)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
              by_cases h1 : (code - 120) / 16 < acc.length
              · exact Or.inr fun h2 => hc4 ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        · simp only [hc3, ↓reduceIte]
          by_cases hc6 : (code - 376) % 16 < acc.length ∧ (code - 376) / 16 / 4 < 140
          · simp only [hc6.1, hc6.2, and_self, ↓reduceIte]
            have hlt1 := hacc _ (getNthPair_mem acc (acc.length - 1 - (code - 376) % 16)
              (by omega))
            have hp := hPluck ((code - 376) / 16 / 4) (by omega)
            rcases hp_eq : pluckInfo ((code - 376) / 16 / 4) with ⟨a, b, c, d'⟩
            rw [hp_eq] at hp
            obtain ⟨ha, hb, hc, hd', hmul⟩ := hp
            rcases he_eq : getNthPair acc (acc.length - 1 - (code - 376) % 16) with ⟨u, v⟩
            rw [he_eq] at hlt1; dsimp only at hlt1
            cases (code - 376) / 16 % 4 with
            | zero =>
              dsimp only
              by_cases hcond : (u == c && v == a) = true
              · simp only [hcond, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl, rfl⟩
                apply ih; intro e he
                rcases List.mem_cons.mp he with rfl | he'
                · nlinarith
                · exact hacc e he'
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            | succ n1 =>
              cases n1 with
              | zero =>
                dsimp only
                by_cases hcond : (u == d' && v == b) = true
                · simp only [hcond, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨rfl, rfl⟩
                  apply ih; intro e he
                  rcases List.mem_cons.mp he with rfl | he'
                  · nlinarith
                  · exact hacc e he'
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              | succ n2 =>
                cases n2 with
                | zero =>
                  dsimp only
                  by_cases hcond : (u == c && v == b) = true
                  · simp only [hcond, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨rfl, rfl⟩
                    apply ih; intro e he
                    rcases List.mem_cons.mp he with rfl | he'
                    · nlinarith
                    · exact hacc e he'
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                | succ _ =>
                  dsimp only
                  by_cases hcond : (u == d' && v == a) = true
                  · simp only [hcond, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨rfl, rfl⟩
                    apply ih; intro e he
                    rcases List.mem_cons.mp he with rfl | he'
                    · nlinarith
                    · exact hacc e he'
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          · simp only [hc6, ↓reduceIte]

private lemma bit_test_eq_one (x k : Nat) :
    (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases ((x >>> k) % 2) <;> decide

private lemma bit_eq_one_iff (x k : Nat) :
    ((x >>> k) &&& 1 = 1) ↔ x.testBit k = true := by
  rw [← bit_test_eq_one, beq_iff_eq]

private lemma hasOtherChoice_sound (choice : Nat → Nat) (assigned t m : Nat)
    (hAss : ∀ t' < 20, ∀ m' < 3, assigned.testBit (3 * t' + m') = true → choice t' = m')
    (ht : t < 20) (hm : m < 3) (h : hasOtherChoice assigned t m = true) :
    choice t ≠ m := by
  dsimp only [hasOtherChoice] at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨hbnz, hbm0⟩ := h
  set b := (assigned >>> (3 * t)) &&& 7
  have hb_lt : b < 8 := by
    dsimp only [b]; rw [show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  have hbit : ∀ j < 3, b.testBit j = assigned.testBit (3 * t + j) := fun j hj => by
    dsimp only [b]
    rw [show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
  have hbm_false : b.testBit m = false := by
    rw [← bit_test_eq_one]; simp [hbm0]
  have hex : ∃ j < 3, b.testBit j = true := by
    interval_cases b
    · contradiction
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨0, by omega, by decide⟩
  obtain ⟨j, hj, hbj⟩ := hex
  have hcj : choice t = j := hAss t ht j hj (by rw [← hbit j hj]; exact hbj)
  intro hcm
  rw [hcj] at hcm; subst hcm
  rw [hbm_false] at hbj; contradiction

private lemma checkTree_sound {N : Nat} (hN : N ≤ 1296) (P : Fin N → Prop) [DecidablePred P]
    (triMask : Nat → Nat → Nat) (crMask : Nat → Nat) (forbMask : Nat → Nat → Nat)
    (crInfo : Nat → Nat × Nat × Nat × Nat) (triEdge : Nat → Nat × Nat)
    (pluckInfo : Nat → Nat × Nat × Nat × Nat)
    (choice : Nat → Nat) (hChoiceLt : ∀ t < 20, choice t < 3)
    (hP_tri : ∀ t < 20, ∀ idx : Fin N, P idx → (triMask t (choice t)).testBit idx.val = true)
    (hP_cr : ∀ r < 50, let (t1, m1, t2, m2) := crInfo r
      t1 < 20 ∧ m1 < 3 ∧ t2 < 20 ∧ m2 < 3 ∧
      (choice t1 ≠ m1 → choice t2 ≠ m2 → ∀ idx : Fin N, P idx → (crMask r).testBit idx.val = true))
    (hForb : ∀ t < 20, ∀ m < 3, ∀ t2 < 20, ∀ m2 < 3,
      (forbMask t m).testBit (3 * t2 + m2) = true → choice t = m → choice t2 ≠ m2)
    (hContra : ∀ assigned,
      (∀ t < 20, ∀ m < 3, assigned.testBit (3 * t + m) = true → choice t = m) →
      ∀ k st, checkContra triEdge pluckInfo assigned k [] st = none) :
    ∀ (fuel mask forb assigned : Nat) (st : WStream),
      mask < 2 ^ N →
      (∀ idx : Fin N, P idx → mask.testBit idx.val = true) →
      (∀ t < 20, forb.testBit (3 * t + choice t) = false) →
      (∀ t < 20, ∀ m < 3, assigned.testBit (3 * t + m) = true → choice t = m) →
      (checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel mask forb assigned st).isSome
        = true →
      (Finset.univ.filter P).card ≤ 720 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [checkTree] at h
  | succ fuel ih =>
    intro mask forb assigned st hmask hsub hforb hAss hok
    dsimp only [checkTree] at hok
    cases hnc : nextCode st with
    | none => rw [hnc] at hok; simp at hok
    | some p =>
      rcases p with ⟨tag, st'⟩
      rw [hnc] at hok; dsimp only at hok
      by_cases ht0 : tag = 0
      · simp only [ht0, beq_self_eq_true, ↓reduceIte] at hok
        by_cases hpop : pop1296 mask ≤ 720
        · exact le_trans (card_filter_le_pop1296 hN P mask hmask hsub) hpop
        · simp [hpop] at hok
      · simp only [ht0, beq_iff_eq, ↓reduceIte] at hok
        by_cases ht20 : tag ≤ 20
        · simp only [ht20, ↓reduceIte] at hok
          let t := tag - 1
          have htlt : t < 20 := by omega
          have hclt : choice t < 3 := hChoiceLt t htlt
          have hnotforb : forb.testBit (3 * t + choice t) = false := hforb t htlt
          have hand_lt : ∀ m, (mask &&& triMask t m) < 2 ^ N := fun m =>
            lt_of_le_of_lt Nat.and_le_left hmask
          have hsub' : ∀ idx : Fin N, P idx →
              (mask &&& triMask t (choice t)).testBit idx.val = true := fun idx hP => by
            rw [Nat.testBit_and, hsub idx hP, hP_tri t htlt idx hP]; rfl
          have hforb' : ∀ t2 < 20,
              (forb ||| forbMask t (choice t)).testBit (3 * t2 + choice t2) = false :=
            fun t2 ht2 => by
              rw [Nat.testBit_or, hforb t2 ht2, Bool.false_or]
              exact Bool.eq_false_iff.mpr fun hf =>
                hForb t htlt (choice t) hclt t2 ht2 (choice t2) (hChoiceLt t2 ht2) hf rfl rfl
          have hAss' : ∀ t2 < 20, ∀ m2 < 3,
              (assigned ||| (1 <<< (3 * t + choice t))).testBit (3 * t2 + m2) = true →
              choice t2 = m2 := fun t2 ht2 m2 hm2 hbit => by
            rw [Nat.testBit_or, Bool.or_eq_true] at hbit
            rcases hbit with h1 | h2
            · exact hAss t2 ht2 m2 hm2 h1
            · rw [Nat.testBit_shiftLeft] at h2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              have h0 : 3 * t2 + m2 - (3 * t + choice t) = 0 := by
                have htb := h2.2
                by_contra hne
                have hgt : 0 < 3 * t2 + m2 - (3 * t + choice t) := Nat.pos_of_ne_zero hne
                rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
                omega
              have heq : 3 * t2 + m2 = 3 * t + choice t := by omega
              have ht_eq : t2 = t := by omega
              subst ht_eq; omega
          have hnot0 : ∀ m, forb.testBit (3 * t + m) = false →
              ¬ ((forb >>> (3 * t + m)) &&& 1 = 1) := fun m hf h1 => by
            rw [bit_eq_one_iff] at h1; rw [hf] at h1; contradiction
          interval_cases hct : choice t
          · have hnf0 : ¬ ((forb >>> (3 * (tag - 1))) &&& 1 = 1) := by
              have := hnot0 0 (hct ▸ hnotforb); simpa [t] using this
            simp only [hnf0, ↓reduceIte] at hok
            cases hst1 : checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
                (mask &&& triMask (tag - 1) 0) (forb ||| forbMask (tag - 1) 0)
                (assigned ||| 1 <<< (3 * (tag - 1))) st' with
            | none => rw [hst1] at hok; simp at hok
            | some s1 =>
              exact ih (mask &&& triMask (tag - 1) 0) (forb ||| forbMask (tag - 1) 0)
                (assigned ||| 1 <<< (3 * (tag - 1))) st' (hand_lt 0)
                (hct ▸ hsub') (hct ▸ hforb')
                (by simpa only [hct, add_zero] using hAss') (by rw [hst1]; rfl)
          · cases hst1 : (if ((forb >>> (3 * (tag - 1))) &&& 1) = 1 then some st'
                else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
                  (mask &&& triMask (tag - 1) 0) (forb ||| forbMask (tag - 1) 0)
                  (assigned ||| 1 <<< (3 * (tag - 1))) st') with
            | none => rw [hst1] at hok; simp at hok
            | some s1 =>
              rw [hst1] at hok; dsimp only at hok
              have hnf1 : ¬ ((forb >>> (3 * (tag - 1) + 1)) &&& 1 = 1) :=
                hnot0 1 (hct ▸ hnotforb)
              simp only [hnf1, ↓reduceIte] at hok
              cases hst2 : checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
                  (mask &&& triMask (tag - 1) 1) (forb ||| forbMask (tag - 1) 1)
                  (assigned ||| 1 <<< (3 * (tag - 1) + 1)) s1 with
              | none => rw [hst2] at hok; simp at hok
              | some s2 =>
                exact ih (mask &&& triMask (tag - 1) 1) (forb ||| forbMask (tag - 1) 1)
                  (assigned ||| 1 <<< (3 * (tag - 1) + 1)) s1 (hand_lt 1)
                  hsub' hforb' hAss' (by rw [hst2]; rfl)
          · cases hst1 : (if ((forb >>> (3 * (tag - 1))) &&& 1) = 1 then some st'
                else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
                  (mask &&& triMask (tag - 1) 0) (forb ||| forbMask (tag - 1) 0)
                  (assigned ||| 1 <<< (3 * (tag - 1))) st') with
            | none => rw [hst1] at hok; simp at hok
            | some s1 =>
              rw [hst1] at hok; dsimp only at hok
              cases hst2 : (if ((forb >>> (3 * (tag - 1) + 1)) &&& 1) = 1 then some s1
                  else checkTree triMask crMask forbMask crInfo triEdge pluckInfo fuel
                    (mask &&& triMask (tag - 1) 1) (forb ||| forbMask (tag - 1) 1)
                    (assigned ||| 1 <<< (3 * (tag - 1) + 1)) s1) with
              | none => rw [hst2] at hok; simp at hok
              | some s2 =>
                rw [hst2] at hok; dsimp only at hok
                have hnf2 : ¬ ((forb >>> (3 * (tag - 1) + 2)) &&& 1 = 1) :=
                  hnot0 2 (hct ▸ hnotforb)
                simp only [hnf2, ↓reduceIte] at hok
                exact ih _ _ _ _ (hand_lt 2) (hct ▸ hsub') (hct ▸ hforb') (hct ▸ hAss') hok
        · simp only [ht20, ↓reduceIte] at hok
          by_cases ht70 : tag ≤ 70
          · simp only [ht70, ↓reduceIte] at hok
            let r := tag - 21
            have hrlt : r < 50 := by omega
            have hcr := hP_cr r hrlt
            rcases hci : crInfo r with ⟨t1, m1, t2, m2⟩
            rw [hci] at hcr hok
            dsimp only at hcr hok
            obtain ⟨ht1, hm1, ht2, hm2, hcr_sub⟩ := hcr
            split_ifs at hok with hoth
            · simp only [Bool.and_eq_true] at hoth
              have hne1 := hasOtherChoice_sound choice assigned t1 m1 hAss ht1 hm1 hoth.1
              have hne2 := hasOtherChoice_sound choice assigned t2 m2 hAss ht2 hm2 hoth.2
              exact ih _ _ _ _ (lt_of_le_of_lt Nat.and_le_left hmask)
                (fun idx hP => by
                  rw [Nat.testBit_and, hsub idx hP, hcr_sub hne1 hne2 idx hP]; rfl)
                hforb hAss hok
            · simp at hok
          · simp only [ht70, ↓reduceIte] at hok
            rw [hContra assigned hAss (tag - 71) st'] at hok
            simp at hok

/-! ### Pairwise `forbMask` verifier and soundness -/

private def pairContraCheck (triEdge : Nat → Nat × Nat)
    (pluckInfo : Nat → Nat × Nat × Nat × Nat) (t1 m1 t2 m2 : Nat) : Bool :=
  let e0 := triEdge (6 * t1 + 2 * m1)
  let e1 := triEdge (6 * t1 + 2 * m1 + 1)
  let e2 := triEdge (6 * t2 + 2 * m2)
  let e3 := triEdge (6 * t2 + 2 * m2 + 1)
  let r1 (u v : Nat) : Bool :=
    (u == e0.1 && v == e0.2) || (u == e1.1 && v == e1.2) ||
    (u == e2.1 && v == e2.2) || (u == e3.1 && v == e3.2)
  let r2 (u v : Nat) : Bool :=
    r1 u v || (r1 u e0.1 && r1 e0.1 v) || (r1 u e2.1 && r1 e2.1 v)
  r2 e0.1 e0.1 || r2 e2.1 e2.1 ||
    (List.range 140).any fun p =>
      let (a, b, c, d) := pluckInfo p
      (r2 c a && r2 d b) || (r2 c b && r2 d a)

private lemma pairContraCheck_sound (val : Nat → ℝ)
    (triEdge : Nat → Nat × Nat) (pluckInfo : Nat → Nat × Nat × Nat × Nat)
    (t1 m1 t2 m2 : Nat)
    (he0 : val (triEdge (6 * t1 + 2 * m1)).2 < val (triEdge (6 * t1 + 2 * m1)).1)
    (he1 : val (triEdge (6 * t1 + 2 * m1 + 1)).2 < val (triEdge (6 * t1 + 2 * m1 + 1)).1)
    (he2 : val (triEdge (6 * t2 + 2 * m2)).2 < val (triEdge (6 * t2 + 2 * m2)).1)
    (he3 : val (triEdge (6 * t2 + 2 * m2 + 1)).2 < val (triEdge (6 * t2 + 2 * m2 + 1)).1)
    (hPluck : ∀ p < 140, let (a, b, c, d) := pluckInfo p
      0 < val a ∧ 0 < val b ∧ 0 < val c ∧ 0 < val d ∧ val c * val d < val a * val b)
    (hchk : pairContraCheck triEdge pluckInfo t1 m1 t2 m2 = true) : False := by
  dsimp only [pairContraCheck] at hchk
  set e0 := triEdge (6 * t1 + 2 * m1)
  set e1 := triEdge (6 * t1 + 2 * m1 + 1)
  set e2 := triEdge (6 * t2 + 2 * m2)
  set e3 := triEdge (6 * t2 + 2 * m2 + 1)
  let r1 (u v : Nat) : Bool :=
    (u == e0.1 && v == e0.2) || (u == e1.1 && v == e1.2) ||
    (u == e2.1 && v == e2.2) || (u == e3.1 && v == e3.2)
  let r2 (u v : Nat) : Bool :=
    r1 u v || (r1 u e0.1 && r1 e0.1 v) || (r1 u e2.1 && r1 e2.1 v)
  have hr1 : ∀ u v, r1 u v = true → val v < val u := fun u v h => by
    dsimp only [r1] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact he0
    · exact he1
    · exact he2
    · exact he3
  have hr2 : ∀ u v, r2 u v = true → val v < val u := fun u v h => by
    dsimp only [r2] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hr1 u v h
    · exact lt_trans (hr1 _ _ h2) (hr1 _ _ h1)
    · exact lt_trans (hr1 _ _ h2) (hr1 _ _ h1)
  change (r2 e0.1 e0.1 || r2 e2.1 e2.1 || (List.range 140).any fun p =>
    let (a, b, c, d) := pluckInfo p
    (r2 c a && r2 d b) || (r2 c b && r2 d a)) = true at hchk
  rw [Bool.or_eq_true, Bool.or_eq_true] at hchk
  rcases hchk with (hc0 | hc2) | hpl
  · exact lt_irrefl _ (hr2 _ _ hc0)
  · exact lt_irrefl _ (hr2 _ _ hc2)
  · rw [List.any_eq_true] at hpl
    obtain ⟨p, hp_mem, hp_cond⟩ := hpl
    have hp_lt : p < 140 := List.mem_range.mp hp_mem
    have hp := hPluck p hp_lt
    rcases hpi : pluckInfo p with ⟨a, b, c, d⟩
    rw [hpi] at hp hp_cond
    dsimp only at hp hp_cond
    obtain ⟨ha, hb, hc, hd, hmul⟩ := hp
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hp_cond
    rcases hp_cond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hr2 c a h1; have := hr2 d b h2; nlinarith
    · have := hr2 c b h1; have := hr2 d a h2; nlinarith

/-! ### Generic certificate metadata checkers and master `2 / 7` theorem -/

private def triMidCheck (detPos : Nat → Nat → Bool)
    (triList : List (Nat × Nat × Nat)) (triEdge : Nat → Nat × Nat) : Bool :=
  triList.length == 20 &&
  (List.range 20).all fun t =>
    let (a, b, c) := triList.getD t (0, 0, 0)
    let pab := pairIdx8 a b
    let pbc := pairIdx8 b c
    let pca := pairIdx8 c a
    let e00 := triEdge (6 * t)
    let e01 := triEdge (6 * t + 1)
    let e10 := triEdge (6 * t + 2)
    let e11 := triEdge (6 * t + 3)
    let e20 := triEdge (6 * t + 4)
    let e21 := triEdge (6 * t + 5)
    a < 8 && b < 8 && c < 8 && a != b && b != c && c != a &&
    ((detPos a b && detPos b c && detPos c a) || (detPos b a && detPos c b && detPos a c)) &&
    ((e00 == (pbc, pab) && e01 == (pbc, pca)) || (e00 == (pbc, pca) && e01 == (pbc, pab))) &&
    ((e10 == (pca, pab) && e11 == (pca, pbc)) || (e10 == (pca, pbc) && e11 == (pca, pab))) &&
    ((e20 == (pab, pca) && e21 == (pab, pbc)) || (e20 == (pab, pbc) && e21 == (pab, pca)))

private def crMetaCheck (detPos : Nat → Nat → Bool) (triList : List (Nat × Nat × Nat))
    (crList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (crInfo : Nat → Nat × Nat × Nat × Nat) : Bool :=
  crList.length == 50 &&
  (List.range 50).all fun r =>
    let (t1, m1, t2, m2, u, v, wL, wR) := crList.getD r (0, 0, 0, 0, 0, 0, 0, 0)
    let (a1, b1, c1) := triList.getD t1 (0, 0, 0)
    let (a2, b2, c2) := triList.getD t2 (0, 0, 0)
    let ok1 :=
      if m1 == 0 then a1 == wL && ((b1 == u && c1 == v) || (b1 == v && c1 == u))
      else if m1 == 1 then b1 == wL && ((a1 == u && c1 == v) || (a1 == v && c1 == u))
      else c1 == wL && ((a1 == u && b1 == v) || (a1 == v && b1 == u))
    let ok2 :=
      if m2 == 0 then a2 == wR && ((b2 == u && c2 == v) || (b2 == v && c2 == u))
      else if m2 == 1 then b2 == wR && ((a2 == u && c2 == v) || (a2 == v && c2 == u))
      else c2 == wR && ((a2 == u && b2 == v) || (a2 == v && b2 == u))
    crInfo r == (t1, m1, t2, m2) &&
    t1 < 20 && m1 < 3 && t2 < 20 && m2 < 3 &&
    u < 8 && v < 8 && wL < 8 && wR < 8 &&
    u != v && u != wL && v != wL && u != wR && v != wR &&
    ((detPos u v && detPos v wL && detPos wL u) || (detPos v u && detPos wL v && detPos u wL)) &&
    ((detPos u v && detPos v wR && detPos wR u) || (detPos v u && detPos wR v && detPos u wR)) &&
    ok1 && ok2

private def pluckMetaCheck (detPos : Nat → Nat → Bool)
    (pluckQuad : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (pluckInfo : Nat → Nat × Nat × Nat × Nat) : Bool :=
  pluckQuad.length == 140 &&
  (List.range 140).all fun p =>
    let (a, b, c, d, r0, r1, r2, r3) := pluckQuad.getD p (0, 0, 0, 0, 0, 0, 0, 0)
    let p12 := pairIdx8 r0 r1; let p34 := pairIdx8 r2 r3
    let p13 := pairIdx8 r0 r2; let p24 := pairIdx8 r1 r3
    let p14 := pairIdx8 r0 r3; let p23 := pairIdx8 r1 r2
    let b1 := detPos r0 r1 == detPos r2 r3
    let b2 := detPos r0 r2 != detPos r1 r3
    let b3 := detPos r0 r3 == detPos r1 r2
    let eqP (x y u v : Nat) : Bool := (x == u && y == v) || (x == v && y == u)
    pluckInfo p == (a, b, c, d) &&
    r0 < 8 && r1 < 8 && r2 < 8 && r3 < 8 &&
    r0 != r1 && r0 != r2 && r0 != r3 && r1 != r2 && r1 != r3 && r2 != r3 &&
    ((b1 != b2 && b1 != b3 && eqP a b p12 p34 && (eqP c d p13 p24 || eqP c d p14 p23)) ||
     (b2 != b1 && b2 != b3 && eqP a b p13 p24 && (eqP c d p12 p34 || eqP c d p14 p23)) ||
     (b3 != b1 && b3 != b2 && eqP a b p14 p23 && (eqP c d p12 p34 || eqP c d p13 p24)))

private def hpMetaCheck (detPos : Nat → Nat → Bool)
    (hpSpec : List (Nat × Bool × Nat)) : Bool :=
  hpSpec.all fun spec =>
    decide (spec.1 < 8) &&
    (List.range 8).all fun j =>
      (((spec.2.2 / 2 ^ j) % 2 == 1) ==
        (if spec.2.1 then detPos spec.1 j else detPos j spec.1))

private def forbMetaCheck (forbMask : Nat → Nat → Nat)
    (triEdge : Nat → Nat × Nat) (pluckInfo : Nat → Nat × Nat × Nat × Nat) : Bool :=
  (List.range 20).all fun t1 =>
    (List.range 3).all fun m1 =>
      (List.range 20).all fun t2 =>
        (List.range 3).all fun m2 =>
          !((forbMask t1 m1).testBit (3 * t2 + m2)) ||
            pairContraCheck triEdge pluckInfo t1 m1 t2 m2

private lemma detPos_triple_sgn {s : StepList 8} {detPos : Nat → Nat → Bool}
    (hdet : ∀ i j : Fin 8, i ≠ j → (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)))
    (a b c : Fin 8) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h : ((detPos a.val b.val && detPos b.val c.val && detPos c.val a.val) ||
      (detPos b.val a.val && detPos c.val b.val && detPos a.val c.val)) = true) :
    (0 < det2 (s.steps a) (s.steps b) ∧ 0 < det2 (s.steps b) (s.steps c) ∧
      0 < det2 (s.steps c) (s.steps a)) ∨
    (det2 (s.steps a) (s.steps b) < 0 ∧ det2 (s.steps b) (s.steps c) < 0 ∧
      det2 (s.steps c) (s.steps a) < 0) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨(hdet a b hab).mp h1, (hdet b c hbc).mp h2, (hdet c a hca).mp h3⟩
  · right
    have hb1 := (hdet b a hab.symm).mp h1
    have hb2 := (hdet c b hbc.symm).mp h2
    have hb3 := (hdet a c hca.symm).mp h3
    have hs1 := det2_swap (s.steps b) (s.steps a)
    have hs2 := det2_swap (s.steps c) (s.steps b)
    have hs3 := det2_swap (s.steps a) (s.steps c)
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma det2_mul_pos_iff {s : StepList 8} {detPos : Nat → Nat → Bool}
    (hdet : ∀ i j : Fin 8, i ≠ j → (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)))
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    (i j k l : Fin 8) (hij : i ≠ j) (hkl : k ≠ l) :
    ((detPos i.val j.val == detPos k.val l.val) = true ↔
      0 < det2 (s.steps i) (s.steps j) * det2 (s.steps k) (s.steps l)) ∧
    ((detPos i.val j.val != detPos k.val l.val) = true ↔
      0 < -(det2 (s.steps i) (s.steps j) * det2 (s.steps k) (s.steps l))) := by
  have h1 := hdet i j hij; have h2 := hdet k l hkl
  have hn1 := hnd i j hij; have hn2 := hnd k l hkl
  cases hb1 : detPos i.val j.val <;> cases hb2 : detPos k.val l.val
  · have d1 : det2 (s.steps i) (s.steps j) < 0 :=
      lt_of_le_of_ne (not_lt.mp (by simpa [hb1] using h1)) hn1
    have d2 : det2 (s.steps k) (s.steps l) < 0 :=
      lt_of_le_of_ne (not_lt.mp (by simpa [hb2] using h2)) hn2
    simp only [BEq.rfl, true_iff, bne_self_eq_false, Bool.false_eq_true, Left.neg_pos_iff,
      false_iff, not_lt]
    exact ⟨mul_pos_of_neg_of_neg d1 d2, by nlinarith⟩
  · have d1 : det2 (s.steps i) (s.steps j) < 0 :=
      lt_of_le_of_ne (not_lt.mp (by simpa [hb1] using h1)) hn1
    have d2 : 0 < det2 (s.steps k) (s.steps l) := h2.mp hb2
    simp only [beq_true, Bool.false_eq_true, false_iff, not_lt, Bool.bne_true, Bool.not_false,
      Left.neg_pos_iff, true_iff]
    exact ⟨by nlinarith, by nlinarith⟩
  · have d1 : 0 < det2 (s.steps i) (s.steps j) := h1.mp hb1
    have d2 : det2 (s.steps k) (s.steps l) < 0 :=
      lt_of_le_of_ne (not_lt.mp (by simpa [hb2] using h2)) hn2
    simp only [beq_false, Bool.not_true, Bool.false_eq_true, false_iff, not_lt, Bool.bne_false,
      Left.neg_pos_iff, true_iff]
    exact ⟨by nlinarith, by nlinarith⟩
  · have d1 : 0 < det2 (s.steps i) (s.steps j) := h1.mp hb1
    have d2 : 0 < det2 (s.steps k) (s.steps l) := h2.mp hb2
    simp only [BEq.rfl, true_iff, bne_self_eq_false, Bool.false_eq_true, Left.neg_pos_iff,
      false_iff, not_lt]
    exact ⟨mul_pos d1 d2, by nlinarith⟩

private lemma pairDet_pos_of_ne {s : StepList 8}
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    (a b : Fin 8) (hab : a ≠ b) : 0 < pairDet s (pairIdx8 a.val b.val) := by
  rw [pairDet_pairIdx8 s a b hab]
  exact abs_pos.mpr (hnd a b hab)

private lemma pluckMetaCheck_sound {s : StepList 8} {detPos : Nat → Nat → Bool}
    (hdet : ∀ i j : Fin 8, i ≠ j → (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)))
    (hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    (pluckQuad : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (pluckInfo : Nat → Nat × Nat × Nat × Nat)
    (hchk : pluckMetaCheck detPos pluckQuad pluckInfo = true) :
    ∀ p < 140, let (a, b, c, d) := pluckInfo p
      0 < pairDet s a ∧ 0 < pairDet s b ∧ 0 < pairDet s c ∧ 0 < pairDet s d ∧
      pairDet s c * pairDet s d < pairDet s a * pairDet s b := by
  intro p hp
  dsimp only [pluckMetaCheck] at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  have h := hchk.2 p hp
  rcases hq : pluckQuad.getD p (0, 0, 0, 0, 0, 0, 0, 0) with ⟨a, b, c, d, r0, r1, r2, r3⟩
  rw [hq] at h
  dsimp only at h
  simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpi, hr0⟩, hr1⟩, hr2⟩, hr3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hcase⟩
  rw [hpi]; dsimp only
  let f0 : Fin 8 := ⟨r0, hr0⟩; let f1 : Fin 8 := ⟨r1, hr1⟩
  let f2 : Fin 8 := ⟨r2, hr2⟩; let f3 : Fin 8 := ⟨r3, hr3⟩
  have hf01 : f0 ≠ f1 := Fin.ne_of_val_ne h01
  have hf02 : f0 ≠ f2 := Fin.ne_of_val_ne h02
  have hf03 : f0 ≠ f3 := Fin.ne_of_val_ne h03
  have hf12 : f1 ≠ f2 := Fin.ne_of_val_ne h12
  have hf13 : f1 ≠ f3 := Fin.ne_of_val_ne h13
  have hf23 : f2 ≠ f3 := Fin.ne_of_val_ne h23
  have hpl := plucker_abs_lt
    ⟨hnd f0 f1 hf01, hnd f2 f3 hf23, hnd f0 f2 hf02, hnd f1 f3 hf13,
      hnd f0 f3 hf03, hnd f1 f2 hf12⟩
    (detPos r0 r1 == detPos r2 r3) (detPos r0 r2 != detPos r1 r3)
    (detPos r0 r3 == detPos r1 r2)
    (det2_mul_pos_iff hdet hnd f0 f1 f2 f3 hf01 hf23).1
    (det2_mul_pos_iff hdet hnd f0 f2 f1 f3 hf02 hf13).2
    (det2_mul_pos_iff hdet hnd f0 f3 f1 f2 hf03 hf12).1
  have hp12 : pairDet s (pairIdx8 r0 r1) = |det2 (s.steps f0) (s.steps f1)| :=
    pairDet_pairIdx8 s f0 f1 hf01
  have hp34 : pairDet s (pairIdx8 r2 r3) = |det2 (s.steps f2) (s.steps f3)| :=
    pairDet_pairIdx8 s f2 f3 hf23
  have hp13 : pairDet s (pairIdx8 r0 r2) = |det2 (s.steps f0) (s.steps f2)| :=
    pairDet_pairIdx8 s f0 f2 hf02
  have hp24 : pairDet s (pairIdx8 r1 r3) = |det2 (s.steps f1) (s.steps f3)| :=
    pairDet_pairIdx8 s f1 f3 hf13
  have hp14 : pairDet s (pairIdx8 r0 r3) = |det2 (s.steps f0) (s.steps f3)| :=
    pairDet_pairIdx8 s f0 f3 hf03
  have hp23 : pairDet s (pairIdx8 r1 r2) = |det2 (s.steps f1) (s.steps f2)| :=
    pairDet_pairIdx8 s f1 f2 hf12
  have hd12 : 0 < pairDet s (pairIdx8 r0 r1) := pairDet_pos_of_ne hnd f0 f1 hf01
  have hd34 : 0 < pairDet s (pairIdx8 r2 r3) := pairDet_pos_of_ne hnd f2 f3 hf23
  have hd13 : 0 < pairDet s (pairIdx8 r0 r2) := pairDet_pos_of_ne hnd f0 f2 hf02
  have hd24 : 0 < pairDet s (pairIdx8 r1 r3) := pairDet_pos_of_ne hnd f1 f3 hf13
  have hd14 : 0 < pairDet s (pairIdx8 r0 r3) := pairDet_pos_of_ne hnd f0 f3 hf03
  have hd23 : 0 < pairDet s (pairIdx8 r1 r2) := pairDet_pos_of_ne hnd f1 f2 hf12
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcase
  rcases hcase with (⟨⟨⟨hb12, hb13⟩, hab⟩, hcd⟩ | ⟨⟨⟨hb21, hb23⟩, hab⟩, hcd⟩) |
      ⟨⟨⟨hb31, hb32⟩, hab⟩, hcd⟩
  · have ⟨hl1, hl2⟩ := hpl.1 ⟨hb12, hb13⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨by assumption, by assumption, by assumption, by assumption, ?_⟩ <;>
      simp only [hp12, hp34, hp13, hp24, hp14, hp23] <;> linarith
  · have ⟨hl1, hl2⟩ := hpl.2.1 ⟨hb21, hb23⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨by assumption, by assumption, by assumption, by assumption, ?_⟩ <;>
      simp only [hp12, hp34, hp13, hp24, hp14, hp23] <;> linarith
  · have ⟨hl1, hl2⟩ := hpl.2.2 ⟨hb31, hb32⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨by assumption, by assumption, by assumption, by assumption, ?_⟩ <;>
      simp only [hp12, hp34, hp13, hp24, hp14, hp23] <;> linarith

private lemma exists_canon_perm8 (q : StepList.CyclicOrdering 8) :
    ∃ π : Equiv.Perm (Fin 8), QuotientGroup.mk π = q ∧ π 0 = 0 ∧ (π 1).val < (π 7).val := by
  obtain ⟨π₀, rfl⟩ := QuotientGroup.mk_surjective q
  let g1 : Equiv.Perm (Fin 8) := dihedralHom 7 (.r (π₀⁻¹ 0))
  have hg1 : g1 ∈ dihedralSubgroup 8 := by rw [← range_dihedralHom 7]; exact ⟨.r (π₀⁻¹ 0), rfl⟩
  let π₁ : Equiv.Perm (Fin 8) := π₀ * g1
  have hπ₁_mk : (QuotientGroup.mk π₁ : StepList.CyclicOrdering 8) = QuotientGroup.mk π₀ :=
    QuotientGroup.eq.mpr (by simpa [π₁] using (dihedralSubgroup 8).inv_mem hg1)
  have hπ₁_0 : π₁ 0 = 0 := by change π₀ ((0 : Fin 8) + π₀⁻¹ 0) = 0; simp
  have hne17 : (π₁ 1).val ≠ (π₁ 7).val := fun heq =>
    absurd (π₁.injective (Fin.ext heq)) (by decide)
  rcases lt_or_gt_of_ne hne17 with hlt | hgt
  · exact ⟨π₁, hπ₁_mk, hπ₁_0, hlt⟩
  · let g2 : Equiv.Perm (Fin 8) := dihedralHom 7 (.sr 7)
    have hg2 : g2 ∈ dihedralSubgroup 8 := by rw [← range_dihedralHom 7]; exact ⟨.sr 7, rfl⟩
    let π₂ : Equiv.Perm (Fin 8) := π₁ * g2
    have hπ₂_mk : (QuotientGroup.mk π₂ : StepList.CyclicOrdering 8) = QuotientGroup.mk π₀ :=
      (QuotientGroup.eq.mpr (by simpa [π₂] using (dihedralSubgroup 8).inv_mem hg2)).trans hπ₁_mk
    have hπ₂_0 : π₂ 0 = 0 := by
      change π₁ (-(0 : Fin 8)) = 0; simp [hπ₁_0]
    have hπ₂_1 : π₂ 1 = π₁ 7 := by change π₁ (-(1 : Fin 8)) = π₁ 7; rfl
    have hπ₂_7 : π₂ 7 = π₁ 1 := by change π₁ (-(7 : Fin 8)) = π₁ 1; rfl
    exact ⟨π₂, hπ₂_mk, hπ₂_0, by rw [hπ₂_1, hπ₂_7]; exact hgt⟩

private lemma pairIdx8_lt_28 : ∀ x y : Fin 8, x ≠ y → pairIdx8 x.val y.val < 28 := by
  decide

private lemma pairDet_ne_of_dist {s : StepList 8}
    (hdist : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i) (s.steps j)| ≠ |det2 (s.steps k) (s.steps l)|)
    (a b c d : Fin 8) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : pairIdx8 a.val b.val ≠ pairIdx8 c.val d.val) :
    pairDet s (pairIdx8 a.val b.val) ≠ pairDet s (pairIdx8 c.val d.val) := by
  have hlt_ab : pairIdx8 a.val b.val < 28 := pairIdx8_lt_28 a b hab
  have hlt_cd : pairIdx8 c.val d.val < 28 := pairIdx8_lt_28 c d hcd
  let p1 := pairOfIdx (pairIdx8 a.val b.val)
  let p2 := pairOfIdx (pairIdx8 c.val d.val)
  have hp1_lt : p1.1 < p1.2 := pairOfIdx_lt ⟨pairIdx8 a.val b.val, hlt_ab⟩
  have hp2_lt : p2.1 < p2.2 := pairOfIdx_lt ⟨pairIdx8 c.val d.val, hlt_cd⟩
  have hpne : p1 ≠ p2 := fun heq =>
    hne (congrArg Fin.val (pairOfIdx_inj ⟨_, hlt_ab⟩ ⟨_, hlt_cd⟩ heq))
  exact hdist p1.1 p1.2 p2.1 p2.2 hp1_lt hp2_lt hpne

private lemma pairIdx8_ne_of_triple : ∀ a b c : Fin 8, a ≠ b → b ≠ c → c ≠ a →
    pairIdx8 a.val b.val ≠ pairIdx8 b.val c.val ∧
    pairIdx8 b.val c.val ≠ pairIdx8 c.val a.val ∧
    pairIdx8 c.val a.val ≠ pairIdx8 a.val b.val := by
  decide

set_option maxHeartbeats 800000 in
-- Master certificate assembly over 20 triples, 50 CR4 rules, and 140 Plücker inequalities
private lemma treatProb_le_two_sevenths_of_cert
    {s : StepList 8} {detPos : Nat → Nat → Bool} {N : Nat} (hN : N ≤ 1296)
    (hpSpec : List (Nat × Bool × Nat))
    (triList : List (Nat × Nat × Nat))
    (crList : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (pluckQuad : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (survPackedVal : List (List Nat)) (allMask : Nat)
    (triMask : Nat → Nat → Nat) (crMask : Nat → Nat) (forbMask : Nat → Nat → Nat)
    (crInfo : Nat → Nat × Nat × Nat × Nat) (triEdge : Nat → Nat × Nat)
    (pluckInfo : Nat → Nat × Nat × Nat × Nat) (rootT2 : Nat)
    (cert0 cert1 cert20 cert21 cert22 : List (List Nat))
    (hdet_pos : ∀ i j : Fin 8, detPos i.val j.val = true → 0 < det2 (s.steps i) (s.steps j))
    (hdet_irrefl : ∀ i : Fin 8, detPos i.val i.val = false)
    (hdet_tot : ∀ i j : Fin 8, i ≠ j → detPos i.val j.val = true ∨ detPos j.val i.val = true)
    (hdist : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i) (s.steps j)| ≠ |det2 (s.steps k) (s.steps l)|)
    (hhp_chk : hpMetaCheck detPos hpSpec = true)
    (hsurv_eq : survPackedVal = pairs21.map fun ab =>
      ((blockCycles8 ab).filter fun c => !isElimHP detPos hpSpec c).map pack8)
    (hN_eq : survPackedVal.flatten.length = N)
    (hall_eq : allMask = (1 <<< N) - 1)
    (htri_meta : triMidCheck detPos triList triEdge = true)
    (hcr_meta : crMetaCheck detPos triList crList crInfo = true)
    (hpluck_meta : pluckMetaCheck detPos pluckQuad pluckInfo = true)
    (hforb_meta : forbMetaCheck forbMask triEdge pluckInfo = true)
    (htri_masks : ∀ t < 20, ∀ m < 3,
      triMask t m = maskOfPacked survPackedVal fun c =>
        let (a, b, d) := triList.getD t (0, 0, 0)
        if m == 0 then !isBadMidP c b a d
        else if m == 1 then !isBadMidP c a b d
        else !isBadMidP c a d b)
    (hcr_masks : ∀ r < 50,
      crMask r = maskOfPacked survPackedVal fun c =>
        let (_, _, _, _, u, v, wL, wR) := crList.getD r (0, 0, 0, 0, 0, 0, 0, 0)
        !isCR4P c wL u v wR)
    (hrootT2 : rootT2 < 20)
    (hcert0 : (checkTree triMask crMask forbMask crInfo triEdge pluckInfo 200
      (allMask &&& triMask 0 0) (forbMask 0 0) 1 ⟨0, 0, [], cert0⟩).isSome = true)
    (hcert1 : (checkTree triMask crMask forbMask crInfo triEdge pluckInfo 200
      (allMask &&& triMask 0 1) (forbMask 0 1) 2 ⟨0, 0, [], cert1⟩).isSome = true)
    (hcert20 : (checkTree triMask crMask forbMask crInfo triEdge pluckInfo 200
      (allMask &&& triMask 0 2 &&& triMask rootT2 0) (forbMask 0 2 ||| forbMask rootT2 0)
      (4 ||| 1 <<< (3 * rootT2)) ⟨0, 0, [], cert20⟩).isSome = true)
    (hcert21 : (checkTree triMask crMask forbMask crInfo triEdge pluckInfo 200
      (allMask &&& triMask 0 2 &&& triMask rootT2 1) (forbMask 0 2 ||| forbMask rootT2 1)
      (4 ||| 1 <<< (3 * rootT2 + 1)) ⟨0, 0, [], cert21⟩).isSome = true)
    (hcert22 : (checkTree triMask crMask forbMask crInfo triEdge pluckInfo 200
      (allMask &&& triMask 0 2 &&& triMask rootT2 2) (forbMask 0 2 ||| forbMask rootT2 2)
      (4 ||| 1 <<< (3 * rootT2 + 2)) ⟨0, 0, [], cert22⟩).isSome = true) :
    s.treatProb ≤ 2 / 7 := by
  classical
  have hnd : ∀ i j : Fin 8, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0 := fun i j hij => by
    rcases hdet_tot i j hij with h | h
    · exact ne_of_gt (hdet_pos i j h)
    · have := hdet_pos j i h; rw [det2_swap] at this; linarith
  have hdet_iff : ∀ i j : Fin 8, i ≠ j →
      (detPos i.val j.val = true ↔ 0 < det2 (s.steps i) (s.steps j)) := fun i j hij =>
    ⟨hdet_pos i j, fun hpos => by
      cases hb : detPos i.val j.val
      · exfalso
        have hji : detPos j.val i.val = true := (hdet_tot i j hij).resolve_left (by simp [hb])
        have := hdet_pos j i hji; rw [det2_swap] at this; linarith
      · rfl⟩
  have hhp : ∀ spec ∈ hpSpec, spec.1 < 8 ∧ ∀ j : Fin 8,
      ((spec.2.2 / 2 ^ j.val) % 2 == 1) =
        (if spec.2.1 then detPos spec.1 j.val else detPos j.val spec.1) := by
    intro spec hmem
    dsimp only [hpMetaCheck] at hhp_chk
    rw [List.all_eq_true] at hhp_chk
    have h := hhp_chk spec hmem
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1, fun j => beq_iff_eq.mp (h.2 j.val (List.mem_range.mpr j.isLt))⟩
  let L : List Nat := survPackedVal.flatten
  have hL_len : L.length = N := hN_eq
  let P : Fin N → Prop := fun idx =>
    ∃ π : Equiv.Perm (Fin 8), s.IsSimpleWalk π ∧
      pack8 (cycleOfPerm8 π) = L[N - 1 - idx.val]'(by omega)
  have htri_all : ∀ t < 20,
      let (a, b, c) := triList.getD t (0, 0, 0)
      ∃ (ha : a < 8) (hb : b < 8) (hc : c < 8) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
      let fa : Fin 8 := ⟨a, ha⟩; let fb : Fin 8 := ⟨b, hb⟩; let fc : Fin 8 := ⟨c, hc⟩
      ((0 < det2 (s.steps fa) (s.steps fb) ∧ 0 < det2 (s.steps fb) (s.steps fc) ∧
          0 < det2 (s.steps fc) (s.steps fa)) ∨
        (det2 (s.steps fa) (s.steps fb) < 0 ∧ det2 (s.steps fb) (s.steps fc) < 0 ∧
          det2 (s.steps fc) (s.steps fa) < 0)) ∧
      ((triEdge (6 * t) = (pairIdx8 b c, pairIdx8 a b) ∧
          triEdge (6 * t + 1) = (pairIdx8 b c, pairIdx8 c a)) ∨
        (triEdge (6 * t) = (pairIdx8 b c, pairIdx8 c a) ∧
          triEdge (6 * t + 1) = (pairIdx8 b c, pairIdx8 a b))) ∧
      ((triEdge (6 * t + 2) = (pairIdx8 c a, pairIdx8 a b) ∧
          triEdge (6 * t + 3) = (pairIdx8 c a, pairIdx8 b c)) ∨
        (triEdge (6 * t + 2) = (pairIdx8 c a, pairIdx8 b c) ∧
          triEdge (6 * t + 3) = (pairIdx8 c a, pairIdx8 a b))) ∧
      ((triEdge (6 * t + 4) = (pairIdx8 a b, pairIdx8 c a) ∧
          triEdge (6 * t + 5) = (pairIdx8 a b, pairIdx8 b c)) ∨
        (triEdge (6 * t + 4) = (pairIdx8 a b, pairIdx8 b c) ∧
          triEdge (6 * t + 5) = (pairIdx8 a b, pairIdx8 c a))) := by
    intro t ht
    dsimp only [triMidCheck] at htri_meta
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at htri_meta
    have h := htri_meta.2 t ht
    rcases htl : triList.getD t (0, 0, 0) with ⟨a, b, c⟩
    rw [htl] at h; dsimp only at h ⊢
    simp only [decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩, hsgn⟩, he0⟩, he1⟩, he2⟩
    refine ⟨ha, hb, hc, hab, hbc, hca, ?_, ?_, ?_, ?_⟩
    · exact detPos_triple_sgn hdet_iff ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        (Fin.ne_of_val_ne hab) (Fin.ne_of_val_ne hbc) (Fin.ne_of_val_ne hca) hsgn
    · simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using he0
    · simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using he1
    · simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using he2
  let choice : Nat → Nat := fun t =>
    let (a, b, c) := triList.getD t (0, 0, 0)
    let dab := pairDet s (pairIdx8 a b)
    let dbc := pairDet s (pairIdx8 b c)
    let dca := pairDet s (pairIdx8 c a)
    if dab < dbc ∧ dca < dbc then 0
    else if dab < dca ∧ dbc < dca then 1
    else 2
  have hChoiceLt : ∀ t < 20, choice t < 3 := fun t _ => by
    dsimp only [choice]; split_ifs <;> omega
  have hChoice_spec : ∀ t < 20,
      let (a, b, c) := triList.getD t (0, 0, 0)
      let dab := pairDet s (pairIdx8 a b)
      let dbc := pairDet s (pairIdx8 b c)
      let dca := pairDet s (pairIdx8 c a)
      (choice t = 0 → dab < dbc ∧ dca < dbc) ∧
      (choice t = 1 → dab < dca ∧ dbc < dca) ∧
      (choice t = 2 → dbc < dab ∧ dca < dab) := by
    intro t ht
    have hta := htri_all t ht
    rcases htl : triList.getD t (0, 0, 0) with ⟨a, b, c⟩
    rw [htl] at hta; dsimp only at hta
    obtain ⟨ha, hb, hc, hab, hbc, hca, _, _, _, _⟩ := hta
    dsimp only [choice]; rw [htl]; dsimp only
    let fa : Fin 8 := ⟨a, ha⟩; let fb : Fin 8 := ⟨b, hb⟩; let fc : Fin 8 := ⟨c, hc⟩
    have hfab : fa ≠ fb := Fin.ne_of_val_ne hab
    have hfbc : fb ≠ fc := Fin.ne_of_val_ne hbc
    have hfca : fc ≠ fa := Fin.ne_of_val_ne hca
    obtain ⟨hne1, hne2, hne3⟩ := pairIdx8_ne_of_triple fa fb fc hfab hfbc hfca
    have hd1 : pairDet s (pairIdx8 a b) ≠ pairDet s (pairIdx8 b c) :=
      pairDet_ne_of_dist hdist fa fb fb fc hfab hfbc hne1
    have hd2 : pairDet s (pairIdx8 b c) ≠ pairDet s (pairIdx8 c a) :=
      pairDet_ne_of_dist hdist fb fc fc fa hfbc hfca hne2
    have hd3 : pairDet s (pairIdx8 c a) ≠ pairDet s (pairIdx8 a b) :=
      pairDet_ne_of_dist hdist fc fa fa fb hfca hfab hne3
    by_cases h0 : pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 b c) ∧
        pairDet s (pairIdx8 c a) < pairDet s (pairIdx8 b c)
    · have hval : (if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 b c) ∧
          pairDet s (pairIdx8 c a) < pairDet s (pairIdx8 b c) then 0
          else if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 c a) ∧
            pairDet s (pairIdx8 b c) < pairDet s (pairIdx8 c a) then 1 else 2) = 0 := by
        split_ifs; rfl
      rw [hval]
      exact ⟨fun _ => h0, fun h => by omega, fun h => by omega⟩
    · by_cases h1 : pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 c a) ∧
          pairDet s (pairIdx8 b c) < pairDet s (pairIdx8 c a)
      · have hval : (if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 b c) ∧
            pairDet s (pairIdx8 c a) < pairDet s (pairIdx8 b c) then 0
            else if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 c a) ∧
              pairDet s (pairIdx8 b c) < pairDet s (pairIdx8 c a) then 1 else 2) = 1 := by
          split_ifs; rfl
        rw [hval]
        exact ⟨fun h => by omega, fun _ => h1, fun h => by omega⟩
      · have hval : (if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 b c) ∧
            pairDet s (pairIdx8 c a) < pairDet s (pairIdx8 b c) then 0
            else if pairDet s (pairIdx8 a b) < pairDet s (pairIdx8 c a) ∧
              pairDet s (pairIdx8 b c) < pairDet s (pairIdx8 c a) then 1 else 2) = 2 := by
          split_ifs; rfl
        rw [hval]
        refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
        rcases lt_or_gt_of_ne hd1 with h_ab_bc | h_bc_ab <;>
          rcases lt_or_gt_of_ne hd2 with h_bc_ca | h_ca_bc <;>
          rcases lt_or_gt_of_ne hd3 with h_ca_ab | h_ab_ca
        · linarith
        · exact absurd ⟨h_ab_ca, h_bc_ca⟩ h1
        · exact absurd ⟨h_ab_bc, h_ca_bc⟩ h0
        · exact absurd ⟨h_ab_bc, h_ca_bc⟩ h0
        · exact ⟨h_bc_ab, h_ca_ab⟩
        · exact absurd ⟨h_ab_ca, h_bc_ca⟩ h1
        · exact ⟨h_bc_ab, h_ca_ab⟩
        · linarith
  have hTriEdge_sound : ∀ t < 20,
      pairDet s (triEdge (6 * t + 2 * choice t)).2 <
        pairDet s (triEdge (6 * t + 2 * choice t)).1 ∧
      pairDet s (triEdge (6 * t + 2 * choice t + 1)).2 <
        pairDet s (triEdge (6 * t + 2 * choice t + 1)).1 := by
    intro t ht
    have hta := htri_all t ht
    have hcs := hChoice_spec t ht
    have hlt3 := hChoiceLt t ht
    rcases htl : triList.getD t (0, 0, 0) with ⟨a, b, c⟩
    rw [htl] at hta hcs; dsimp only at hta hcs
    obtain ⟨_, _, _, _, _, _, _, he0, he1, he2⟩ := hta
    interval_cases hct : choice t
    · obtain ⟨h1, h2⟩ := hcs.1 rfl
      rcases he0 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1, h1, h2]
    · obtain ⟨h1, h2⟩ := hcs.2.1 rfl
      rcases he1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1, h1, h2]
    · obtain ⟨h1, h2⟩ := hcs.2.2 rfl
      rcases he2 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1, h1, h2]
  have hPluck : ∀ p < 140, let (a, b, c, d) := pluckInfo p
      0 < pairDet s a ∧ 0 < pairDet s b ∧ 0 < pairDet s c ∧ 0 < pairDet s d ∧
      pairDet s c * pairDet s d < pairDet s a * pairDet s b :=
    pluckMetaCheck_sound hdet_iff hnd pluckQuad pluckInfo hpluck_meta
  have hP_tri : ∀ t < 20, ∀ idx : Fin N, P idx →
      (triMask t (choice t)).testBit idx.val = true := by
    intro t ht idx ⟨π, hsimp, hpack⟩
    rw [htri_masks t ht (choice t) (hChoiceLt t ht)]
    dsimp only [maskOfPacked]
    rw [maskOfPacked_eq_listMask]
    change (blkMaskP _ L).testBit idx.val = true
    rw [testBit_blkMaskP _ L idx.val (by omega)]
    have hget : L[L.length - 1 - idx.val]'(by omega) = pack8 (cycleOfPerm8 π) := by
      convert hpack.symm using 2; omega
    rw [hget]
    have hta := htri_all t ht
    have hcs := hChoice_spec t ht
    have hlt3 := hChoiceLt t ht
    rcases htl : triList.getD t (0, 0, 0) with ⟨a, b, c⟩
    rw [htl] at hta hcs; dsimp only at hta hcs ⊢
    obtain ⟨ha, hb, hc, hab, hbc, hca, hsgn, _, _, _⟩ := hta
    let fa : Fin 8 := ⟨a, ha⟩; let fb : Fin 8 := ⟨b, hb⟩; let fc : Fin 8 := ⟨c, hc⟩
    have hfab : fa ≠ fb := Fin.ne_of_val_ne hab
    have hfbc : fb ≠ fc := Fin.ne_of_val_ne hbc
    have hfca : fc ≠ fa := Fin.ne_of_val_ne hca
    have hab_eq : pairDet s (pairIdx8 a b) = |det2 (s.steps fa) (s.steps fb)| :=
      pairDet_pairIdx8 s fa fb hfab
    have hbc_eq : pairDet s (pairIdx8 b c) = |det2 (s.steps fb) (s.steps fc)| :=
      pairDet_pairIdx8 s fb fc hfbc
    have hca_eq : pairDet s (pairIdx8 c a) = |det2 (s.steps fc) (s.steps fa)| :=
      pairDet_pairIdx8 s fc fa hfca
    interval_cases hct : choice t <;>
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true']
    · obtain ⟨h1, h2⟩ := hcs.1 rfl
      simp only [hab_eq, hbc_eq, hca_eq] at h1 h2
      rw [Bool.eq_false_iff]; intro hbad
      have hsgn' : (0 < det2 (s.steps fb) (s.steps fc) ∧ 0 < det2 (s.steps fc) (s.steps fa) ∧
          0 < det2 (s.steps fa) (s.steps fb)) ∨
        (det2 (s.steps fb) (s.steps fc) < 0 ∧ det2 (s.steps fc) (s.steps fa) < 0 ∧
          det2 (s.steps fa) (s.steps fb) < 0) := by
        rcases hsgn with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
        · exact Or.inl ⟨x2, x3, x1⟩
        · exact Or.inr ⟨x2, x3, x1⟩
      exact not_isSimpleWalk_of_isBadMidP s π fb fa fc hsgn' h2 h1 hbad hsimp
    · obtain ⟨h1, h2⟩ := hcs.2.1 rfl
      simp only [hab_eq, hbc_eq, hca_eq] at h1 h2
      rw [Bool.eq_false_iff]; intro hbad
      have hsgn' : (0 < det2 (s.steps fc) (s.steps fa) ∧ 0 < det2 (s.steps fa) (s.steps fb) ∧
          0 < det2 (s.steps fb) (s.steps fc)) ∨
        (det2 (s.steps fc) (s.steps fa) < 0 ∧ det2 (s.steps fa) (s.steps fb) < 0 ∧
          det2 (s.steps fb) (s.steps fc) < 0) := by
        rcases hsgn with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
        · exact Or.inl ⟨x3, x1, x2⟩
        · exact Or.inr ⟨x3, x1, x2⟩
      have hbad' : isBadMidP (pack8 (cycleOfPerm8 π)) c b a = true := by
        rwa [isBadMidP_symm]
      exact not_isSimpleWalk_of_isBadMidP s π fc fb fa hsgn' h1 h2 hbad' hsimp
    · obtain ⟨h1, h2⟩ := hcs.2.2 rfl
      simp only [hab_eq, hbc_eq, hca_eq] at h1 h2
      rw [Bool.eq_false_iff]; intro hbad
      exact not_isSimpleWalk_of_isBadMidP s π fa fc fb hsgn h1 h2 hbad hsimp
  have hP_cr : ∀ r < 50, let (t1, m1, t2, m2) := crInfo r
      t1 < 20 ∧ m1 < 3 ∧ t2 < 20 ∧ m2 < 3 ∧
      (choice t1 ≠ m1 → choice t2 ≠ m2 →
        ∀ idx : Fin N, P idx → (crMask r).testBit idx.val = true) := by
    intro r hr
    dsimp only [crMetaCheck] at hcr_meta
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcr_meta
    have h := hcr_meta.2 r hr
    rcases hcl : crList.getD r (0, 0, 0, 0, 0, 0, 0, 0) with ⟨t1, m1, t2, m2, u, v, wL, wR⟩
    rw [hcl] at h; dsimp only at h
    simp only [beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hci, ht1⟩, hm1⟩, ht2⟩, hm2⟩, hu⟩, hv⟩, hwL⟩, hwR⟩,
      huv⟩, huL⟩, hvL⟩, huR⟩, hvR⟩, hsgnL_b⟩, hsgnR_b⟩, hok1⟩, hok2⟩
    rw [hci]; dsimp only
    refine ⟨ht1, hm1, ht2, hm2, fun hne1 hne2 idx ⟨π, hsimp, hpack⟩ => ?_⟩
    rw [hcr_masks r hr]
    dsimp only [maskOfPacked]
    rw [maskOfPacked_eq_listMask]
    change (blkMaskP _ L).testBit idx.val = true
    rw [testBit_blkMaskP _ L idx.val (by omega)]
    have hget : L[L.length - 1 - idx.val]'(by omega) = pack8 (cycleOfPerm8 π) := by
      convert hpack.symm using 2; omega
    rw [hget, hcl]
    dsimp only; rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hcr_true
    let fu : Fin 8 := ⟨u, hu⟩; let fv : Fin 8 := ⟨v, hv⟩
    let fwL : Fin 8 := ⟨wL, hwL⟩; let fwR : Fin 8 := ⟨wR, hwR⟩
    have hfuv : fu ≠ fv := Fin.ne_of_val_ne huv
    have hfvL : fv ≠ fwL := Fin.ne_of_val_ne hvL
    have hfLu : fwL ≠ fu := (Fin.ne_of_val_ne huL).symm
    have hfvR : fv ≠ fwR := Fin.ne_of_val_ne hvR
    have hfRu : fwR ≠ fu := (Fin.ne_of_val_ne huR).symm
    have hsgnL := detPos_triple_sgn hdet_iff fu fv fwL hfuv hfvL hfLu hsgnL_b
    have hsgnR := detPos_triple_sgn hdet_iff fu fv fwR hfuv hfvR hfRu hsgnR_b
    have hout_of : ∀ (t m : Nat) (fw : Fin 8), t < 20 → m < 3 → choice t ≠ m →
        fu ≠ fw → fv ≠ fw →
        (let (a, b, c) := triList.getD t (0, 0, 0)
         (if m = 0 then a == fw.val && ((b == u && c == v) || (b == v && c == u))
          else if m = 1 then b == fw.val && ((a == u && c == v) || (a == v && c == u))
          else c == fw.val && ((a == u && b == v) || (a == v && b == u))) = true) →
        |det2 (s.steps fu) (s.steps fv)| < |det2 (s.steps fv) (s.steps fw)| ∨
        |det2 (s.steps fu) (s.steps fv)| < |det2 (s.steps fw) (s.steps fu)| := by
      intro t m fw ht hm hne hfuw hfvw hok
      have hcs := hChoice_spec t ht
      have hlt3 := hChoiceLt t ht
      rcases htl : triList.getD t (0, 0, 0) with ⟨a, b, c⟩
      rw [htl] at hcs hok; dsimp only at hcs hok
      have h_uv : pairDet s (pairIdx8 u v) = |det2 (s.steps fu) (s.steps fv)| :=
        pairDet_pairIdx8 s fu fv hfuv
      have h_vu : pairDet s (pairIdx8 v u) = |det2 (s.steps fu) (s.steps fv)| := by
        rw [pairDet_pairIdx8 s fv fu hfuv.symm, det2_swap, abs_neg]
      have h_vw : pairDet s (pairIdx8 v fw.val) = |det2 (s.steps fv) (s.steps fw)| :=
        pairDet_pairIdx8 s fv fw hfvw
      have h_wv : pairDet s (pairIdx8 fw.val v) = |det2 (s.steps fv) (s.steps fw)| := by
        rw [pairDet_pairIdx8 s fw fv hfvw.symm, det2_swap, abs_neg]
      have h_wu : pairDet s (pairIdx8 fw.val u) = |det2 (s.steps fw) (s.steps fu)| :=
        pairDet_pairIdx8 s fw fu hfuw.symm
      have h_uw : pairDet s (pairIdx8 u fw.val) = |det2 (s.steps fw) (s.steps fu)| := by
        rw [pairDet_pairIdx8 s fu fw hfuw, det2_swap, abs_neg]
      have hsplit3 : ∀ x < 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => by
        match x with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr rfl)
        | _ + 3 => exact absurd hx (Nat.not_lt.mpr (Nat.le_add_left 3 _))
      rcases hsplit3 m hm with rfl | rfl | rfl <;>
        simp only [Nat.reduceEqDiff, ↓reduceIte,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      · have hcne : choice t = 1 ∨ choice t = 2 := by
          rcases hsplit3 (choice t) hlt3 with h0 | h1 | h2
          · exact absurd h0 hne
          · exact Or.inl h1
          · exact Or.inr h2
        rcases hok with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases hcne with h1 | h2
          · exact Or.inl (by have := (hcs.2.1 h1).2; rwa [h_uv, h_vw] at this)
          · exact Or.inr (by have := (hcs.2.2 h2).1; rwa [h_uv, h_wu] at this)
        · rcases hcne with h1 | h2
          · exact Or.inr (by have := (hcs.2.1 h1).2; rwa [h_vu, h_uw] at this)
          · exact Or.inl (by have := (hcs.2.2 h2).1; rwa [h_vu, h_wv] at this)
      · have hcne : choice t = 0 ∨ choice t = 2 := by
          rcases hsplit3 (choice t) hlt3 with h0 | h1 | h2
          · exact Or.inl h0
          · exact absurd h1 hne
          · exact Or.inr h2
        rcases hok with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases hcne with h0 | h2
          · exact Or.inl (by have := (hcs.1 h0).2; rwa [h_vu, h_wv] at this)
          · exact Or.inr (by have := (hcs.2.2 h2).2; rwa [h_vu, h_uw] at this)
        · rcases hcne with h0 | h2
          · exact Or.inr (by have := (hcs.1 h0).2; rwa [h_uv, h_wu] at this)
          · exact Or.inl (by have := (hcs.2.2 h2).2; rwa [h_uv, h_vw] at this)
      · have hcne : choice t = 0 ∨ choice t = 1 := by
          rcases hsplit3 (choice t) hlt3 with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr h1
          · exact absurd h2 hne
        rcases hok with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases hcne with h0 | h1
          · exact Or.inl (by have := (hcs.1 h0).1; rwa [h_uv, h_vw] at this)
          · exact Or.inr (by have := (hcs.2.1 h1).1; rwa [h_uv, h_wu] at this)
        · rcases hcne with h0 | h1
          · exact Or.inr (by have := (hcs.1 h0).1; rwa [h_vu, h_uw] at this)
          · exact Or.inl (by have := (hcs.2.1 h1).1; rwa [h_vu, h_wv] at this)
    have houtL := hout_of t1 m1 fwL ht1 hm1 hne1 hfLu.symm hfvL hok1
    have houtR := hout_of t2 m2 fwR ht2 hm2 hne2 hfRu.symm hfvR hok2
    exact not_isSimpleWalk_of_isCR4P s π fu fv fwL fwR hsgnL hsgnR houtL houtR hcr_true hsimp
  have hForb : ∀ t < 20, ∀ m < 3, ∀ t2 < 20, ∀ m2 < 3,
      (forbMask t m).testBit (3 * t2 + m2) = true → choice t = m → choice t2 ≠ m2 := by
    intro t ht m hm t2 ht2 m2 hm2 htb hct hct2
    dsimp only [forbMetaCheck] at hforb_meta
    simp only [List.all_eq_true, List.mem_range] at hforb_meta
    have h := hforb_meta t ht m hm t2 ht2 m2 hm2
    simp only [htb, Bool.not_true, Bool.false_or] at h
    have ⟨he0, he1⟩ := hTriEdge_sound t ht
    have ⟨he2, he3⟩ := hTriEdge_sound t2 ht2
    rw [hct] at he0 he1; rw [hct2] at he2 he3
    exact pairContraCheck_sound (pairDet s) triEdge pluckInfo t m t2 m2 he0 he1 he2 he3 hPluck h
  have hContra : ∀ assigned,
      (∀ t < 20, ∀ m < 3, assigned.testBit (3 * t + m) = true → choice t = m) →
      ∀ k st, checkContra triEdge pluckInfo assigned k [] st = none := by
    intro assigned hAss k st
    exact checkContra_sound (pairDet s) triEdge pluckInfo assigned
      (fun code hcode hbit => by
        have htb := (bit_eq_one_iff assigned (code / 2)).mp hbit
        have ht : code / 6 < 20 := by omega
        have hm : (code / 2) % 3 < 3 := by omega
        have h3 : 3 * (code / 6) + (code / 2) % 3 = code / 2 := by omega
        have hct := hAss (code / 6) ht ((code / 2) % 3) hm (h3.symm ▸ htb)
        have ⟨he0, he1⟩ := hTriEdge_sound (code / 6) ht
        rw [hct] at he0 he1
        have hmod : code % 2 = 0 ∨ code % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · rwa [show code = 6 * (code / 6) + 2 * ((code / 2) % 3) by omega]
        · rwa [show code = 6 * (code / 6) + 2 * ((code / 2) % 3) + 1 by omega])
      hPluck k [] st (fun _ h => by simp at h)
  have hall_pow : allMask = 2 ^ N - 1 := by rw [hall_eq, Nat.shiftLeft_eq, one_mul]
  have hall_lt : allMask < 2 ^ N := by
    rw [hall_pow]; exact Nat.sub_lt (Nat.two_pow_pos N) (by norm_num)
  have hall_tb : ∀ idx : Fin N, allMask.testBit idx.val = true := by
    intro idx; rw [hall_pow, Nat.testBit_two_pow_sub_one]; exact decide_eq_true idx.isLt
  have hbit_shift_one : ∀ (k i : Nat), (1 <<< k).testBit i = true → i = k := by
    intro k i h
    simp only [Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hne
    have hgt : 1 ≤ i - k := by omega
    have hpow : 2 ≤ 2 ^ (i - k) := by
      calc (2 : Nat) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by norm_num) hgt
    have hfalse : (1 : Nat).testBit (i - k) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    rw [hfalse] at h
    exact Bool.false_ne_true h.2
  have hP_card_le : (Finset.univ.filter P).card ≤ 720 := by
    have hc0_lt := hChoiceLt 0 (by omega)
    interval_cases hc0 : choice 0
    · refine checkTree_sound hN P triMask crMask forbMask crInfo triEdge pluckInfo
        choice hChoiceLt hP_tri hP_cr hForb hContra 200
        (allMask &&& triMask 0 0) (forbMask 0 0) 1 ⟨0, 0, [], cert0⟩
        (lt_of_le_of_lt Nat.and_le_left hall_lt)
        (fun idx hP => by
          have h0 := hP_tri 0 (by omega) idx hP; rw [hc0] at h0
          rw [Nat.testBit_and, hall_tb idx, h0]; rfl)
        (fun t ht => Bool.eq_false_iff.mpr fun htb =>
          hForb 0 (by omega) 0 (by omega) t ht (choice t) (hChoiceLt t ht) htb hc0 rfl)
        (fun t ht m hm htb => by
          have h0 : 3 * t + m = 0 := hbit_shift_one 0 (3 * t + m) (by simpa using htb)
          have : t = 0 := by omega
          have : m = 0 := by omega
          subst_vars; exact hc0)
        hcert0
    · refine checkTree_sound hN P triMask crMask forbMask crInfo triEdge pluckInfo
        choice hChoiceLt hP_tri hP_cr hForb hContra 200
        (allMask &&& triMask 0 1) (forbMask 0 1) 2 ⟨0, 0, [], cert1⟩
        (lt_of_le_of_lt Nat.and_le_left hall_lt)
        (fun idx hP => by
          have h0 := hP_tri 0 (by omega) idx hP; rw [hc0] at h0
          rw [Nat.testBit_and, hall_tb idx, h0]; rfl)
        (fun t ht => Bool.eq_false_iff.mpr fun htb =>
          hForb 0 (by omega) 1 (by omega) t ht (choice t) (hChoiceLt t ht) htb hc0 rfl)
        (fun t ht m hm htb => by
          have h1 : 3 * t + m = 1 := hbit_shift_one 1 (3 * t + m) (by simpa using htb)
          have : t = 0 := by omega
          have : m = 1 := by omega
          subst_vars; exact hc0)
        hcert1
    · have hcr_lt := hChoiceLt rootT2 hrootT2
      have hAss2 : ∀ m2 < 3, choice rootT2 = m2 →
          ∀ t < 20, ∀ m < 3,
            ((4 ||| 1 <<< (3 * rootT2 + m2)) : Nat).testBit (3 * t + m) = true →
            choice t = m := by
        intro m2 hm2 hcr2 t ht m hm htb
        rw [Nat.testBit_or] at htb
        rcases Bool.or_eq_true _ _ |>.mp htb with h1 | h2
        · have heq : 3 * t + m = 2 := hbit_shift_one 2 (3 * t + m) (by simpa using h1)
          have : t = 0 := by omega
          have : m = 2 := by omega
          subst_vars; exact hc0
        · have heq : 3 * t + m = 3 * rootT2 + m2 := hbit_shift_one _ _ h2
          have ht_eq : t = rootT2 := by omega
          have hm_eq : m = m2 := by omega
          rw [ht_eq, hm_eq]; exact hcr2
      have hForb2 : ∀ m2 < 3, choice rootT2 = m2 →
          ∀ t < 20, (forbMask 0 2 ||| forbMask rootT2 m2).testBit (3 * t + choice t) = false := by
        intro m2 hm2 hcr2 t ht
        rw [Nat.testBit_or, Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr fun htb =>
            hForb 0 (by omega) 2 (by omega) t ht (choice t) (hChoiceLt t ht) htb hc0 rfl,
          Bool.eq_false_iff.mpr fun htb =>
            hForb rootT2 hrootT2 m2 hm2 t ht (choice t) (hChoiceLt t ht) htb hcr2 rfl⟩
      interval_cases hcr2 : choice rootT2
      · refine checkTree_sound hN P triMask crMask forbMask crInfo triEdge pluckInfo
          choice hChoiceLt hP_tri hP_cr hForb hContra 200
          (allMask &&& triMask 0 2 &&& triMask rootT2 0) (forbMask 0 2 ||| forbMask rootT2 0)
          (4 ||| 1 <<< (3 * rootT2)) ⟨0, 0, [], cert20⟩
          (lt_of_le_of_lt (le_trans Nat.and_le_left Nat.and_le_left) hall_lt)
          (fun idx hP => by
            have h0 := hP_tri 0 (by omega) idx hP; rw [hc0] at h0
            have hr := hP_tri rootT2 hrootT2 idx hP; rw [hcr2] at hr
            rw [Nat.testBit_and, Nat.testBit_and, hall_tb idx, h0, hr]; rfl)
          (hForb2 0 (by omega) rfl) (hAss2 0 (by omega) rfl) hcert20
      · refine checkTree_sound hN P triMask crMask forbMask crInfo triEdge pluckInfo
          choice hChoiceLt hP_tri hP_cr hForb hContra 200
          (allMask &&& triMask 0 2 &&& triMask rootT2 1) (forbMask 0 2 ||| forbMask rootT2 1)
          (4 ||| 1 <<< (3 * rootT2 + 1)) ⟨0, 0, [], cert21⟩
          (lt_of_le_of_lt (le_trans Nat.and_le_left Nat.and_le_left) hall_lt)
          (fun idx hP => by
            have h0 := hP_tri 0 (by omega) idx hP; rw [hc0] at h0
            have hr := hP_tri rootT2 hrootT2 idx hP; rw [hcr2] at hr
            rw [Nat.testBit_and, Nat.testBit_and, hall_tb idx, h0, hr]; rfl)
          (hForb2 1 (by omega) rfl) (hAss2 1 (by omega) rfl) hcert21
      · refine checkTree_sound hN P triMask crMask forbMask crInfo triEdge pluckInfo
          choice hChoiceLt hP_tri hP_cr hForb hContra 200
          (allMask &&& triMask 0 2 &&& triMask rootT2 2) (forbMask 0 2 ||| forbMask rootT2 2)
          (4 ||| 1 <<< (3 * rootT2 + 2)) ⟨0, 0, [], cert22⟩
          (lt_of_le_of_lt (le_trans Nat.and_le_left Nat.and_le_left) hall_lt)
          (fun idx hP => by
            have h0 := hP_tri 0 (by omega) idx hP; rw [hc0] at h0
            have hr := hP_tri rootT2 hrootT2 idx hP; rw [hcr2] at hr
            rw [Nat.testBit_and, Nat.testBit_and, hall_tb idx, h0, hr]; rfl)
          (hForb2 2 (by omega) rfl) (hAss2 2 (by omega) rfl) hcert22
  have hmap_ex : ∀ q : StepList.CyclicOrdering 8, s.IsSimpleCyclicOrdering q →
      ∃ idx : Fin N, P idx ∧ ∃ π : Equiv.Perm (Fin 8),
        QuotientGroup.mk π = q ∧ pack8 (cycleOfPerm8 π) = L[N - 1 - idx.val]'(by omega) := by
    intro q hq
    obtain ⟨π, hmk, h0, h17⟩ := exists_canon_perm8 q
    have hsimp : s.IsSimpleWalk π := by rwa [← s.isSimpleCyclicOrdering_mk, hmk]
    have hnot_hp : isElimHP detPos hpSpec (cycleOfPerm8 π) = false :=
      Bool.eq_false_iff.mpr fun ht => isElimHP_sound hdet_iff hdet_irrefl hnd hhp π ht hsimp
    have hmem_all := cycleOfPerm8_mem_allBlocks π h0 h17
    have hmem_L : pack8 (cycleOfPerm8 π) ∈ L := by
      dsimp only [L]
      rw [hsurv_eq, List.mem_flatten]
      obtain ⟨ab, hab, hcyc⟩ := hmem_all
      refine ⟨((blockCycles8 ab).filter fun c => !isElimHP detPos hpSpec c).map pack8,
        List.mem_map.mpr ⟨ab, hab, rfl⟩,
        List.mem_map.mpr ⟨cycleOfPerm8 π, List.mem_filter.mpr ⟨hcyc, by simp [hnot_hp]⟩, rfl⟩⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_L
    let idx : Fin N := ⟨N - 1 - k, by omega⟩
    have hsub : N - 1 - idx.val = k := by dsimp only [idx]; omega
    refine ⟨idx, ⟨π, hsimp, by simp [hsub, hk_eq]⟩, π, hmk, by simp [hsub, hk_eq]⟩
  let _ : Fintype (StepList.CyclicOrdering 8) := Fintype.ofFinite _
  let S_simp : Finset (StepList.CyclicOrdering 8) := Finset.univ.filter s.IsSimpleCyclicOrdering
  have hcard_le : S_simp.card ≤ (Finset.univ.filter P).card := by
    choose f hfP hfwit using fun q : {q // q ∈ S_simp} =>
      hmap_ex q.val (Finset.mem_filter.mp q.property).2
    have hfinj : Function.Injective f := by
      intro q1 q2 heq
      obtain ⟨π1, hmk1, hpack1⟩ := hfwit q1
      obtain ⟨π2, hmk2, hpack2⟩ := hfwit q2
      have hpeq : pack8 (cycleOfPerm8 π1) = pack8 (cycleOfPerm8 π2) := by
        rw [hpack1, heq, ← hpack2]
      have hπeq := pack8_cycleOfPerm8_inj π1 π2 hpeq
      exact Subtype.ext (hmk1.symm.trans (hπeq ▸ hmk2))
    let g : {q // q ∈ S_simp} → {idx : Fin N // idx ∈ Finset.univ.filter P} :=
      fun q => ⟨f q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfP q⟩⟩
    have hginj : Function.Injective g := fun a b h => hfinj (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective g hginj
    simpa [Fintype.card_subtype] using hle
  have hnat_le : Nat.card {q : StepList.CyclicOrdering 8 // s.IsSimpleCyclicOrdering q} ≤ 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact le_trans hcard_le hP_card_le
  have hcard_all : Nat.card (StepList.CyclicOrdering 8) = 2520 := by
    have hc := StepList.card_cyclicOrdering (n := 8) (by omega)
    have hfac : Nat.factorial (8 - 1) = 5040 := by decide
    omega
  rw [s.treatProb_eq_cyclicOrdering_ratio, hcard_all]
  have hreal_le :
      (Nat.card {q : StepList.CyclicOrdering 8 // s.IsSimpleCyclicOrdering q} : ℝ) ≤ 720 := by
    exact_mod_cast hnat_le
  push_cast
  linarith

private def hpSpecA : List (Nat × Bool × Nat) := [
  (0, true, 0x1e), (0, false, 0xe0), (1, true, 0x3c), (1, false, 0xc1),
  (2, true, 0x78), (2, false, 0x83), (3, true, 0xf0), (3, false, 0x7)
]

private def triListA : List (Nat × Nat × Nat) := [
  (0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 3, 5), (0, 3, 6),
  (0, 3, 7), (0, 4, 5), (0, 4, 6), (0, 4, 7), (1, 2, 6),
  (1, 3, 6), (1, 3, 7), (1, 4, 6), (1, 4, 7), (1, 5, 6),
  (1, 5, 7), (2, 3, 7), (2, 4, 7), (2, 5, 7), (2, 6, 7)
]

private def crListA : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 1, 1, 1, 0, 5, 1, 2),
  (0, 1, 3, 1, 0, 5, 1, 3),
  (0, 1, 6, 1, 0, 5, 1, 4),
  (0, 0, 14, 2, 1, 5, 0, 6),
  (0, 0, 15, 2, 1, 5, 0, 7),
  (1, 2, 2, 2, 0, 2, 5, 6),
  (1, 1, 3, 1, 0, 5, 2, 3),
  (1, 1, 6, 1, 0, 5, 2, 4),
  (1, 0, 18, 2, 2, 5, 0, 7),
  (2, 1, 4, 1, 0, 6, 2, 3),
  (2, 1, 7, 1, 0, 6, 2, 4),
  (2, 0, 9, 0, 2, 6, 0, 1),
  (2, 0, 19, 2, 2, 6, 0, 7),
  (3, 2, 4, 2, 0, 3, 5, 6),
  (3, 2, 5, 2, 0, 3, 5, 7),
  (3, 1, 6, 1, 0, 5, 3, 4),
  (4, 2, 5, 2, 0, 3, 6, 7),
  (4, 1, 7, 1, 0, 6, 3, 4),
  (4, 0, 10, 0, 3, 6, 0, 1),
  (5, 1, 8, 1, 0, 7, 3, 4),
  (5, 0, 11, 0, 3, 7, 0, 1),
  (5, 0, 16, 0, 3, 7, 0, 2),
  (6, 2, 7, 2, 0, 4, 5, 6),
  (6, 2, 8, 2, 0, 4, 5, 7),
  (7, 2, 8, 2, 0, 4, 6, 7),
  (7, 0, 12, 0, 4, 6, 0, 1),
  (8, 0, 13, 0, 4, 7, 0, 1),
  (8, 0, 17, 0, 4, 7, 0, 2),
  (9, 1, 10, 1, 1, 6, 2, 3),
  (9, 1, 12, 1, 1, 6, 2, 4),
  (9, 1, 14, 1, 1, 6, 2, 5),
  (9, 0, 19, 2, 2, 6, 1, 7),
  (10, 2, 11, 2, 1, 3, 6, 7),
  (10, 1, 12, 1, 1, 6, 3, 4),
  (10, 1, 14, 1, 1, 6, 3, 5),
  (11, 1, 13, 1, 1, 7, 3, 4),
  (11, 1, 15, 1, 1, 7, 3, 5),
  (11, 0, 16, 0, 3, 7, 1, 2),
  (12, 2, 13, 2, 1, 4, 6, 7),
  (12, 1, 14, 1, 1, 6, 4, 5),
  (13, 1, 15, 1, 1, 7, 4, 5),
  (13, 0, 17, 0, 4, 7, 1, 2),
  (14, 2, 15, 2, 1, 5, 6, 7),
  (15, 0, 18, 0, 5, 7, 1, 2),
  (16, 1, 17, 1, 2, 7, 3, 4),
  (16, 1, 18, 1, 2, 7, 3, 5),
  (16, 1, 19, 1, 2, 7, 3, 6),
  (17, 1, 18, 1, 2, 7, 4, 5),
  (17, 1, 19, 1, 2, 7, 4, 6),
  (18, 1, 19, 1, 2, 7, 5, 6)
]

private def pluckQuadA : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 8, 0, 13, 0, 1, 2, 3),
  (1, 8, 2, 7, 0, 1, 2, 3),
  (1, 9, 0, 14, 0, 1, 2, 4),
  (1, 9, 3, 7, 0, 1, 2, 4),
  (0, 15, 1, 10, 0, 1, 2, 5),
  (0, 15, 4, 7, 0, 1, 2, 5),
  (5, 7, 0, 16, 0, 1, 2, 6),
  (5, 7, 1, 11, 0, 1, 2, 6),
  (1, 12, 0, 17, 0, 1, 2, 7),
  (1, 12, 6, 7, 0, 1, 2, 7),
  (2, 9, 0, 18, 0, 1, 3, 4),
  (2, 9, 3, 8, 0, 1, 3, 4),
  (0, 19, 2, 10, 0, 1, 3, 5),
  (0, 19, 4, 8, 0, 1, 3, 5),
  (5, 8, 0, 20, 0, 1, 3, 6),
  (5, 8, 2, 11, 0, 1, 3, 6),
  (6, 8, 0, 21, 0, 1, 3, 7),
  (6, 8, 2, 12, 0, 1, 3, 7),
  (0, 22, 3, 10, 0, 1, 4, 5),
  (0, 22, 4, 9, 0, 1, 4, 5),
  (5, 9, 0, 23, 0, 1, 4, 6),
  (5, 9, 3, 11, 0, 1, 4, 6),
  (6, 9, 0, 24, 0, 1, 4, 7),
  (6, 9, 3, 12, 0, 1, 4, 7),
  (0, 25, 4, 11, 0, 1, 5, 6),
  (0, 25, 5, 10, 0, 1, 5, 6),
  (0, 26, 4, 12, 0, 1, 5, 7),
  (0, 26, 6, 10, 0, 1, 5, 7),
  (5, 12, 0, 27, 0, 1, 6, 7),
  (5, 12, 6, 11, 0, 1, 6, 7),
  (2, 14, 1, 18, 0, 2, 3, 4),
  (2, 14, 3, 13, 0, 2, 3, 4),
  (1, 19, 2, 15, 0, 2, 3, 5),
  (1, 19, 4, 13, 0, 2, 3, 5),
  (1, 20, 2, 16, 0, 2, 3, 6),
  (1, 20, 5, 13, 0, 2, 3, 6),
  (6, 13, 1, 21, 0, 2, 3, 7),
  (6, 13, 2, 17, 0, 2, 3, 7),
  (1, 22, 3, 15, 0, 2, 4, 5),
  (1, 22, 4, 14, 0, 2, 4, 5),
  (1, 23, 3, 16, 0, 2, 4, 6),
  (1, 23, 5, 14, 0, 2, 4, 6),
  (6, 14, 1, 24, 0, 2, 4, 7),
  (6, 14, 3, 17, 0, 2, 4, 7),
  (5, 15, 1, 25, 0, 2, 5, 6),
  (5, 15, 4, 16, 0, 2, 5, 6),
  (1, 26, 4, 17, 0, 2, 5, 7),
  (1, 26, 6, 15, 0, 2, 5, 7),
  (1, 27, 5, 17, 0, 2, 6, 7),
  (1, 27, 6, 16, 0, 2, 6, 7),
  (2, 22, 3, 19, 0, 3, 4, 5),
  (2, 22, 4, 18, 0, 3, 4, 5),
  (2, 23, 3, 20, 0, 3, 4, 6),
  (2, 23, 5, 18, 0, 3, 4, 6),
  (2, 24, 3, 21, 0, 3, 4, 7),
  (2, 24, 6, 18, 0, 3, 4, 7),
  (5, 19, 2, 25, 0, 3, 5, 6),
  (5, 19, 4, 20, 0, 3, 5, 6),
  (6, 19, 2, 26, 0, 3, 5, 7),
  (6, 19, 4, 21, 0, 3, 5, 7),
  (6, 20, 2, 27, 0, 3, 6, 7),
  (6, 20, 5, 21, 0, 3, 6, 7),
  (5, 22, 3, 25, 0, 4, 5, 6),
  (5, 22, 4, 23, 0, 4, 5, 6),
  (6, 22, 3, 26, 0, 4, 5, 7),
  (6, 22, 4, 24, 0, 4, 5, 7),
  (6, 23, 3, 27, 0, 4, 6, 7),
  (6, 23, 5, 24, 0, 4, 6, 7),
  (5, 26, 4, 27, 0, 5, 6, 7),
  (5, 26, 6, 25, 0, 5, 6, 7),
  (8, 14, 7, 18, 1, 2, 3, 4),
  (8, 14, 9, 13, 1, 2, 3, 4),
  (8, 15, 7, 19, 1, 2, 3, 5),
  (8, 15, 10, 13, 1, 2, 3, 5),
  (7, 20, 8, 16, 1, 2, 3, 6),
  (7, 20, 11, 13, 1, 2, 3, 6),
  (12, 13, 7, 21, 1, 2, 3, 7),
  (12, 13, 8, 17, 1, 2, 3, 7),
  (9, 15, 7, 22, 1, 2, 4, 5),
  (9, 15, 10, 14, 1, 2, 4, 5),
  (7, 23, 9, 16, 1, 2, 4, 6),
  (7, 23, 11, 14, 1, 2, 4, 6),
  (12, 14, 7, 24, 1, 2, 4, 7),
  (12, 14, 9, 17, 1, 2, 4, 7),
  (7, 25, 10, 16, 1, 2, 5, 6),
  (7, 25, 11, 15, 1, 2, 5, 6),
  (12, 15, 7, 26, 1, 2, 5, 7),
  (12, 15, 10, 17, 1, 2, 5, 7),
  (7, 27, 11, 17, 1, 2, 6, 7),
  (7, 27, 12, 16, 1, 2, 6, 7),
  (9, 19, 8, 22, 1, 3, 4, 5),
  (9, 19, 10, 18, 1, 3, 4, 5),
  (8, 23, 9, 20, 1, 3, 4, 6),
  (8, 23, 11, 18, 1, 3, 4, 6),
  (8, 24, 9, 21, 1, 3, 4, 7),
  (8, 24, 12, 18, 1, 3, 4, 7),
  (8, 25, 10, 20, 1, 3, 5, 6),
  (8, 25, 11, 19, 1, 3, 5, 6),
  (8, 26, 10, 21, 1, 3, 5, 7),
  (8, 26, 12, 19, 1, 3, 5, 7),
  (12, 20, 8, 27, 1, 3, 6, 7),
  (12, 20, 11, 21, 1, 3, 6, 7),
  (9, 25, 10, 23, 1, 4, 5, 6),
  (9, 25, 11, 22, 1, 4, 5, 6),
  (9, 26, 10, 24, 1, 4, 5, 7),
  (9, 26, 12, 22, 1, 4, 5, 7),
  (12, 23, 9, 27, 1, 4, 6, 7),
  (12, 23, 11, 24, 1, 4, 6, 7),
  (12, 25, 10, 27, 1, 5, 6, 7),
  (12, 25, 11, 26, 1, 5, 6, 7),
  (14, 19, 13, 22, 2, 3, 4, 5),
  (14, 19, 15, 18, 2, 3, 4, 5),
  (14, 20, 13, 23, 2, 3, 4, 6),
  (14, 20, 16, 18, 2, 3, 4, 6),
  (13, 24, 14, 21, 2, 3, 4, 7),
  (13, 24, 17, 18, 2, 3, 4, 7),
  (15, 20, 13, 25, 2, 3, 5, 6),
  (15, 20, 16, 19, 2, 3, 5, 6),
  (13, 26, 15, 21, 2, 3, 5, 7),
  (13, 26, 17, 19, 2, 3, 5, 7),
  (13, 27, 16, 21, 2, 3, 6, 7),
  (13, 27, 17, 20, 2, 3, 6, 7),
  (15, 23, 14, 25, 2, 4, 5, 6),
  (15, 23, 16, 22, 2, 4, 5, 6),
  (14, 26, 15, 24, 2, 4, 5, 7),
  (14, 26, 17, 22, 2, 4, 5, 7),
  (14, 27, 16, 24, 2, 4, 6, 7),
  (14, 27, 17, 23, 2, 4, 6, 7),
  (15, 27, 16, 26, 2, 5, 6, 7),
  (15, 27, 17, 25, 2, 5, 6, 7),
  (19, 23, 18, 25, 3, 4, 5, 6),
  (19, 23, 20, 22, 3, 4, 5, 6),
  (19, 24, 18, 26, 3, 4, 5, 7),
  (19, 24, 21, 22, 3, 4, 5, 7),
  (20, 24, 18, 27, 3, 4, 6, 7),
  (20, 24, 21, 23, 3, 4, 6, 7),
  (20, 26, 19, 27, 3, 5, 6, 7),
  (20, 26, 21, 25, 3, 5, 6, 7),
  (23, 26, 22, 27, 4, 5, 6, 7),
  (23, 26, 24, 25, 4, 5, 6, 7)
]

private def survPackedValA : List (List Nat) := [
  [0x5f58c8, 0x5ee8c8, 0x5f4ac8, 0x5e6ac8, 0x5eccc8, 0x5e5cc8, 0x5f5708, 0x5ee708, 0x5f3b08,
   0x5deb08, 0x5ebd08, 0x5ddd08, 0x5f4748, 0x5e6748, 0x5f3948, 0x5de948, 0x5e3d48, 0x5dcd48,
   0x57c788, 0x53d788, 0x567788, 0x52f788, 0x57b988, 0x4fd988, 0x55f988, 0x4ef988, 0x53bb88,
   0x4fcb88, 0x51fb88, 0x4e7b88, 0x563f88, 0x52bf88, 0x55cf88, 0x4ecf88, 0x51df88, 0x4e5f88,
   0x5ac7c8, 0x5747c8, 0x5a57c8, 0x5357c8, 0x5667c8, 0x52e7c8, 0x5ab9c8, 0x5739c8, 0x59d9c8,
   0x4f59c8, 0x55e9c8, 0x4ee9c8, 0x5a3bc8, 0x533bc8, 0x59cbc8, 0x4f4bc8, 0x51ebc8, 0x4e6bc8,
   0x563dc8, 0x52bdc8, 0x55cdc8, 0x4ecdc8, 0x51ddc8, 0x4e5dc8],
  [0x7ace88, 0x774e88, 0x7a5e88, 0x735e88, 0x766e88, 0x72ee88, 0x7af508, 0x777508, 0x7bab08,
   0x7d6b08, 0x6beb08, 0x797b08, 0x77ad08, 0x7d5d08, 0x6bdd08, 0x757d08, 0x7aaf08, 0x772f08,
   0x7a7548, 0x737548, 0x7ba948, 0x7d6948, 0x6be948, 0x797948, 0x73ad48, 0x7d4d48, 0x6bcd48,
   0x717d48, 0x7a2f48, 0x732f48, 0x7ec588, 0x77c588, 0x7e5588, 0x73d588, 0x7ea988, 0x6af988,
   0x7e2b88, 0x6a7b88, 0x754f88, 0x6acf88, 0x715f88, 0x6a5f88, 0x7aa9c8, 0x7729c8, 0x7959c8,
   0x6b59c8, 0x7569c8, 0x6ae9c8, 0x7a2bc8, 0x732bc8, 0x794bc8, 0x6b4bc8, 0x716bc8, 0x6a6bc8,
   0x762dc8, 0x72adc8, 0x754dc8, 0x6acdc8, 0x715dc8, 0x6a5dc8],
  [0x9abe88, 0x973e88, 0x99de88, 0x8f5e88, 0x95ee88, 0x8eee88, 0x9af4c8, 0x9774c8, 0x9baac8,
   0x9d6ac8, 0x8beac8, 0x997ac8, 0x97acc8, 0x9d5cc8, 0x8bdcc8, 0x957cc8, 0x9aaec8, 0x972ec8,
   0x99f548, 0x8f7548, 0x9ba748, 0x9d6748, 0x8be748, 0x997748, 0x8fad48, 0x9d3d48, 0x8bbd48,
   0x8d7d48, 0x99af48, 0x8f2f48, 0x9eb588, 0x97b588, 0x9dd588, 0x8fd588, 0x9ea788, 0x8af788,
   0x9dab88, 0x89fb88, 0x953f88, 0x8abf88, 0x8d5f88, 0x89df88, 0x9aa7c8, 0x9727c8, 0x9957c8,
   0x8b57c8, 0x9567c8, 0x8ae7c8, 0x99abc8, 0x8f2bc8, 0x993bc8, 0x8b3bc8, 0x8d6bc8, 0x89ebc8,
   0x95adc8, 0x8eadc8, 0x953dc8, 0x8abdc8, 0x8d5dc8, 0x89ddc8],
  [0xbf4688, 0xbbc688, 0xbe6688, 0xb3e688, 0xba7688, 0xb37688, 0xbf3888, 0xbbb888, 0xbde888,
   0xafe888, 0xb9f888, 0xaf7888, 0xbe3c88, 0xb3bc88, 0xbdcc88, 0xafcc88, 0xb1fc88, 0xae7c88,
   0xbf44c8, 0xbbc4c8, 0xbe64c8, 0xb3e4c8, 0xbf28c8, 0xab78c8, 0xbe2cc8, 0xaa7cc8, 0xb94ec8,
   0xab4ec8, 0xb16ec8, 0xaa6ec8, 0xbf3508, 0xbbb508, 0xbde508, 0xafe508, 0xbf2708, 0xab7708,
   0xbdad08, 0xa9fd08, 0xb93f08, 0xab3f08, 0xad6f08, 0xa9ef08, 0xb1f588, 0xae7588, 0xb3a788,
   0xbd4788, 0xabc788, 0xb17788, 0xafa988, 0xbd3988, 0xabb988, 0xad7988, 0xb1af88, 0xae2f88,
   0xba35c8, 0xb335c8, 0xb9c5c8, 0xaf45c8, 0xb1e5c8, 0xae65c8],
  [0xdec688, 0xd7c688, 0xde5688, 0xd3d688, 0xd67688, 0xd2f688, 0xdeb888, 0xd7b888, 0xddd888,
   0xcfd888, 0xd5f888, 0xcef888, 0xde3a88, 0xd3ba88, 0xddca88, 0xcfca88, 0xd1fa88, 0xce7a88,
   0xdec4c8, 0xd7c4c8, 0xde54c8, 0xd3d4c8, 0xdea8c8, 0xcaf8c8, 0xde2ac8, 0xca7ac8, 0xd54ec8,
   0xcacec8, 0xd15ec8, 0xca5ec8, 0xdeb508, 0xd7b508, 0xddd508, 0xcfd508, 0xdea708, 0xcaf708,
   0xddab08, 0xc9fb08, 0xd53f08, 0xcabf08, 0xcd5f08, 0xc9df08, 0xde3548, 0xd3b548, 0xddc548,
   0xcfc548, 0xde2748, 0xca7748, 0xdda948, 0xc9f948, 0xd13f48, 0xca3f48, 0xcd4f48, 0xc9cf48,
   0xd635c8, 0xd2b5c8, 0xd5c5c8, 0xcec5c8, 0xd1d5c8, 0xce55c8],
  [0xfac688, 0xf74688, 0xfa5688, 0xf35688, 0xf66688, 0xf2e688, 0xfab888, 0xf73888, 0xf9d888,
   0xef5888, 0xf5e888, 0xeee888, 0xfa3a88, 0xf33a88, 0xf9ca88, 0xef4a88, 0xf1ea88, 0xee6a88,
   0xf63c88, 0xf2bc88, 0xf5cc88, 0xeecc88, 0xf1dc88, 0xee5c88, 0xfac4c8, 0xf744c8, 0xfa54c8,
   0xf354c8, 0xf664c8, 0xf2e4c8, 0xfaa8c8, 0xf728c8, 0xf958c8, 0xf568c8, 0xfa2ac8, 0xf32ac8,
   0xf94ac8, 0xf16ac8, 0xf62cc8, 0xf2acc8, 0xf54cc8, 0xf15cc8, 0xfab508, 0xf73508, 0xf9d508,
   0xef5508, 0xf5e508, 0xeee508, 0xfaa708, 0xf72708, 0xf95708, 0xf56708, 0xf9ab08, 0xef2b08,
   0xf93b08, 0xed6b08, 0xf5ad08, 0xeead08, 0xf53d08, 0xed5d08, 0xfa3548, 0xf33548, 0xf9c548,
   0xef4548, 0xf1e548, 0xee6548, 0xfa2748, 0xf32748, 0xf94748, 0xf16748, 0xf9a948, 0xef2948,
   0xf93948, 0xed6948, 0xf1ad48, 0xee2d48, 0xf13d48, 0xed4d48, 0xeac788, 0xea5788, 0xeab988,
   0xe9d988, 0xea3b88, 0xe9cb88],
  [0x7ecc50, 0x77cc50, 0x7e5c50, 0x73dc50, 0x767c50, 0x72fc50, 0x7ace50, 0x774e50, 0x7a5e50,
   0x735e50, 0x766e50, 0x72ee50, 0x7ee310, 0x77e310, 0x7af310, 0x777310, 0x7f1b10, 0x7b9b10,
   0x67eb10, 0x677b10, 0x7e9d10, 0x7cdd10, 0x67dd10, 0x74fd10, 0x7a9f10, 0x78df10, 0x675f10,
   0x74ef10, 0x7e6350, 0x73e350, 0x7a7350, 0x737350, 0x7f1950, 0x7b9950, 0x67e950, 0x677950,
   0x7e1d50, 0x7ccd50, 0x67cd50, 0x70fd50, 0x7a1f50, 0x78cf50, 0x674f50, 0x70ef50, 0x7ec390,
   0x77c390, 0x7e5390, 0x73d390, 0x779990, 0x7cd990, 0x67d990, 0x74f990, 0x739b90, 0x7ccb90,
   0x67cb90, 0x70fb90, 0x761f90, 0x729f90, 0x7663d0, 0x72e3d0, 0x7a99d0, 0x66e9d0, 0x7a1bd0,
   0x666bd0, 0x74cdd0, 0x66cdd0, 0x70ddd0, 0x665dd0],
  [0x9ebc50, 0x97bc50, 0x9ddc50, 0x8fdc50, 0x95fc50, 0x8efc50, 0x9abe50, 0x973e50, 0x99de50,
   0x8f5e50, 0x95ee50, 0x8eee50, 0x9ee2d0, 0x97e2d0, 0x9af2d0, 0x9772d0, 0x9f1ad0, 0x9b9ad0,
   0x87ead0, 0x877ad0, 0x9e9cd0, 0x9cdcd0, 0x87dcd0, 0x94fcd0, 0x9a9ed0, 0x98ded0, 0x875ed0,
   0x94eed0, 0x9de350, 0x8fe350, 0x99f350, 0x8f7350, 0x9f1750, 0x9b9750, 0x87e750, 0x877750,
   0x9d9d50, 0x9cbd50, 0x87bd50, 0x8cfd50, 0x999f50, 0x98bf50, 0x873f50, 0x8cef50, 0x9eb390,
   0x97b390, 0x9dd390, 0x8fd390, 0x979790, 0x9cd790, 0x87d790, 0x94f790, 0x8f9b90, 0x9cbb90,
   0x87bb90, 0x8cfb90, 0x959f90, 0x8e9f90, 0x95e3d0, 0x8ee3d0, 0x9a97d0, 0x86e7d0, 0x999bd0,
   0x85ebd0, 0x94bdd0, 0x86bdd0, 0x8cddd0, 0x85ddd0],
  [0xbf4650, 0xbbc650, 0xbe6650, 0xb3e650, 0xba7650, 0xb37650, 0xbf3850, 0xbbb850, 0xbde850,
   0xafe850, 0xb9f850, 0xaf7850, 0xbf42d0, 0xbbc2d0, 0xbce8d0, 0xb8f8d0, 0xb39cd0, 0xa67cd0,
   0xb31ed0, 0xa66ed0, 0xbf3310, 0xbbb310, 0xbce710, 0xb8f710, 0xaf9d10, 0xa5fd10, 0xaf1f10,
   0xa5ef10, 0xb1f390, 0xae7390, 0xbe1790, 0xa67790, 0xbd9990, 0xa5f990, 0xb0bf90, 0xa63f90,
   0xaccf90, 0xa5cf90, 0xba33d0, 0xb333d0, 0xb9c3d0, 0xaf43d0, 0xb317d0, 0xb8c7d0, 0xa747d0,
   0xb0e7d0, 0xaf19d0, 0xb8b9d0, 0xa739d0, 0xace9d0, 0xb19dd0, 0xae1dd0],
  [0xdec650, 0xd7c650, 0xde5650, 0xd3d650, 0xd67650, 0xd2f650, 0xdeb850, 0xd7b850, 0xddd850,
   0xcfd850, 0xd5f850, 0xcef850, 0xde3a50, 0xd3ba50, 0xddca50, 0xcfca50, 0xd1fa50, 0xce7a50,
   0xdec2d0, 0xd7c2d0, 0xde52d0, 0xd3d2d0, 0xde98d0, 0xc7d8d0, 0xde1ad0, 0xc7cad0, 0xd4ced0,
   0xd0ded0, 0xdeb310, 0xd7b310, 0xddd310, 0xcfd310, 0xde9710, 0xc7d710, 0xdd9b10, 0xc7bb10,
   0xd4bf10, 0xccdf10, 0xde3350, 0xd3b350, 0xddc350, 0xcfc350, 0xde1750, 0xc7c750, 0xdd9950,
   0xc7b950, 0xd0bf50, 0xcccf50, 0xd633d0, 0xd2b3d0, 0xd5c3d0, 0xcec3d0, 0xd1d3d0, 0xce53d0,
   0xc6c7d0, 0xc657d0, 0xc6b9d0, 0xc5d9d0, 0xc63bd0, 0xc5cbd0],
  [0xfac650, 0xf74650, 0xfa5650, 0xf35650, 0xf66650, 0xf2e650, 0xfab850, 0xf73850, 0xf9d850,
   0xef5850, 0xf5e850, 0xeee850, 0xfa3a50, 0xf33a50, 0xf9ca50, 0xef4a50, 0xf1ea50, 0xee6a50,
   0xfac2d0, 0xf742d0, 0xfa52d0, 0xf352d0, 0xfa98d0, 0xe758d0, 0xfa1ad0, 0xe74ad0, 0xf4ccd0,
   0xf0dcd0, 0xfab310, 0xf73310, 0xf9d310, 0xef5310, 0xfa9710, 0xe75710, 0xf99b10, 0xe73b10,
   0xf4bd10, 0xecdd10, 0xfa3350, 0xf33350, 0xf9c350, 0xef4350, 0xfa1750, 0xe74750, 0xf99950,
   0xe73950, 0xf0bd50, 0xeccd50, 0xf61790, 0xf29790, 0xf4c790, 0xf0d790, 0xf59990, 0xee9990,
   0xf4b990, 0xecd990, 0xf19b90, 0xee1b90, 0xf0bb90, 0xeccb90],
  [0x9af458, 0x977458, 0x9baa58, 0x9d6a58, 0x8bea58, 0x997a58, 0x9eac58, 0x8afc58, 0x995e58,
   0x8b5e58, 0x956e58, 0x8aee58, 0x9ee298, 0x97e298, 0x9af298, 0x977298, 0x9f1a98, 0x9b9a98,
   0x87ea98, 0x877a98, 0x9e9c98, 0x9cdc98, 0x87dc98, 0x94fc98, 0x971e98, 0x86ee98, 0x9ba358,
   0x9d6358, 0x8b7358, 0x9f1558, 0x9b9558, 0x87e558, 0x98f558, 0x8b9d58, 0x9cad58, 0x88fd58,
   0x857d58, 0x991f58, 0x88ef58, 0x9ea398, 0x9d5398, 0x957398, 0x979598, 0x9cd598, 0x87d598,
   0x86f598, 0x9d1b98, 0x9cab98, 0x88fb98, 0x857b98, 0x951f98, 0x8a9f98, 0x94af98, 0x86af98,
   0x9aa3d8, 0x9723d8, 0x9953d8, 0x8b53d8, 0x9a95d8, 0x98d5d8, 0x94e5d8, 0x86e5d8, 0x8b1bd8,
   0x98abd8, 0x872bd8, 0x88ebd8, 0x951dd8, 0x8a9dd8],
  [0xbf4458, 0xbbc458, 0xbe6458, 0xb3e458, 0xbf2858, 0xab7858, 0xb3ac58, 0xbd4c58, 0xabcc58,
   0xb17c58, 0xba2e58, 0xb32e58, 0xbf4298, 0xbbc298, 0xbce898, 0xb8f898, 0xb39c98, 0xa67c98,
   0xba1e98, 0xb8ce98, 0xa74e98, 0xb0ee98, 0xbf2318, 0xbd6318, 0xabe318, 0xb97318, 0xbce518,
   0xa77518, 0xbd1d18, 0xa7ad18, 0xab1f18, 0xb8af18, 0xa72f18, 0xa56f18, 0xb3a398, 0xbd4398,
   0xabc398, 0xaa7398, 0xbe1598, 0xb0f598, 0xa67598, 0xab9998, 0xa7a998, 0xa8cf98, 0xa54f98,
   0xb163d8, 0xaa63d8, 0xb315d8, 0xb8c5d8, 0xa745d8, 0xb0e5d8, 0xa665d8, 0xb919d8, 0xab19d8,
   0xa729d8, 0xa569d8, 0xb0add8, 0xa62dd8, 0xa8cdd8, 0xa54dd8],
  [0xdec458, 0xd7c458, 0xde5458, 0xd3d458, 0xdea858, 0xcaf858, 0xde2a58, 0xca7a58, 0xd62e58,
   0xd2ae58, 0xdec298, 0xd7c298, 0xde5298, 0xd3d298, 0xde9898, 0xc7d898, 0xde1a98, 0xc7ca98,
   0xd61e98, 0xd29e98, 0xc6ce98, 0xc65e98, 0xdea318, 0xd57318, 0xde9518, 0xc7d518, 0xd4f518,
   0xc6f518, 0xcb9b18, 0xc57b18, 0xc6af18, 0xc8df18, 0xde2358, 0xd17358, 0xde1558, 0xc7c558,
   0xd0f558, 0xc67558, 0xcb9958, 0xc57958, 0xc62f58, 0xc8cf58, 0xc6c5d8, 0xc655d8, 0xd519d8,
   0xca99d8, 0xd4a9d8, 0xc8d9d8, 0xd11bd8, 0xca1bd8, 0xd0abd8, 0xc8cbd8],
  [0xfac458, 0xf74458, 0xfa5458, 0xf35458, 0xf66458, 0xf2e458, 0xfaa858, 0xf72858, 0xf95858,
   0xf56858, 0xfa2a58, 0xf32a58, 0xf94a58, 0xf16a58, 0xeacc58, 0xea5c58, 0xfac298, 0xf74298,
   0xfa5298, 0xf35298, 0xfa9898, 0xe75898, 0xfa1a98, 0xe74a98, 0xf4cc98, 0xf0dc98, 0xfaa318,
   0xf72318, 0xf95318, 0xeae318, 0xfa9518, 0xe75518, 0xf91b18, 0xeb1b18, 0xe72b18, 0xe8eb18,
   0xea9d18, 0xf4ad18, 0xfa2358, 0xf32358, 0xf94358, 0xea6358, 0xfa1558, 0xe74558, 0xf91958,
   0xeb1958, 0xe72958, 0xe8e958, 0xea1d58, 0xf0ad58, 0xeac398, 0xea5398, 0xf61598, 0xf29598,
   0xf4c598, 0xf0d598, 0xf51998, 0xf4a998, 0xf11b98, 0xf0ab98],
  [0xbf3460, 0xbbb460, 0xbde460, 0xafe460, 0xbf2660, 0xab7660, 0xafac60, 0xbd3c60, 0xabbc60,
   0xad7c60, 0xb9ae60, 0xaf2e60, 0xbf32a0, 0xbbb2a0, 0xbce6a0, 0xb8f6a0, 0xaf9ca0, 0xa5fca0,
   0xb99ea0, 0xb8bea0, 0xa73ea0, 0xaceea0, 0xbf22e0, 0xbd62e0, 0xabe2e0, 0xb972e0, 0xbce4e0,
   0xa774e0, 0xbd1ce0, 0xa7ace0, 0xab1ee0, 0xb8aee0, 0xa72ee0, 0xa56ee0, 0xafa3a0, 0xbd33a0,
   0xabb3a0, 0xa9f3a0, 0xbd95a0, 0xacf5a0, 0xa5f5a0, 0xab97a0, 0xa7a7a0, 0xa8bfa0, 0xa53fa0,
   0xad63e0, 0xa9e3e0, 0xaf15e0, 0xb8b5e0, 0xa735e0, 0xace5e0, 0xa5e5e0, 0xb917e0, 0xab17e0,
   0xa727e0, 0xa567e0, 0xacade0, 0xa5ade0, 0xa8bde0, 0xa53de0],
  [0xdeb460, 0xd7b460, 0xddd460, 0xcfd460, 0xdea660, 0xcaf660, 0xddaa60, 0xc9fa60, 0xd5ae60,
   0xceae60, 0xdeb2a0, 0xd7b2a0, 0xddd2a0, 0xcfd2a0, 0xde96a0, 0xc7d6a0, 0xdd9aa0, 0xc7baa0,
   0xd59ea0, 0xce9ea0, 0xc6bea0, 0xc5dea0, 0xdea2e0, 0xd572e0, 0xde94e0, 0xc7d4e0, 0xd4f4e0,
   0xc6f4e0, 0xcb9ae0, 0xc57ae0, 0xc6aee0, 0xc8dee0, 0xdda360, 0xcd7360, 0xdd9560, 0xc7b560,
   0xccf560, 0xc5f560, 0xcb9760, 0xc57760, 0xc5af60, 0xc8bf60, 0xc6b5e0, 0xc5d5e0, 0xd517e0,
   0xca97e0, 0xd4a7e0, 0xc8d7e0, 0xcd1be0, 0xc99be0, 0xccabe0, 0xc8bbe0],
  [0xfab460, 0xf73460, 0xf9d460, 0xef5460, 0xf5e460, 0xeee460, 0xfaa660, 0xf72660, 0xf95660,
   0xf56660, 0xf9aa60, 0xef2a60, 0xf93a60, 0xed6a60, 0xeabc60, 0xe9dc60, 0xfab2a0, 0xf732a0,
   0xf9d2a0, 0xef52a0, 0xfa96a0, 0xe756a0, 0xf99aa0, 0xe73aa0, 0xf4bca0, 0xecdca0, 0xfaa2e0,
   0xf722e0, 0xf952e0, 0xeae2e0, 0xfa94e0, 0xe754e0, 0xf91ae0, 0xeb1ae0, 0xe72ae0, 0xe8eae0,
   0xea9ce0, 0xf4ace0, 0xf9a360, 0xef2360, 0xf93360, 0xe9e360, 0xf99560, 0xe73560, 0xf91760,
   0xeb1760, 0xe72760, 0xe8e760, 0xe99d60, 0xecad60, 0xeab3a0, 0xe9d3a0, 0xf595a0, 0xee95a0,
   0xf4b5a0, 0xecd5a0, 0xf517a0, 0xf4a7a0, 0xed1ba0, 0xecaba0],
  [0xd1f468, 0xce7468, 0xd3a668, 0xdd4668, 0xcbc668, 0xd17668, 0xcfa868, 0xdd3868, 0xcbb868,
   0xcd7868, 0xd13e68, 0xca3e68, 0xcd4e68, 0xc9ce68, 0xd1f2a8, 0xce72a8, 0xd396a8, 0xdcc6a8,
   0xd0f6a8, 0xc676a8, 0xcf98a8, 0xdcb8a8, 0xccf8a8, 0xc5f8a8, 0xd0bea8, 0xcccea8, 0xd3a2e8,
   0xdd42e8, 0xcbc2e8, 0xca72e8, 0xd394e8, 0xdcc4e8, 0xdd18e8, 0xdca8e8, 0xc7a8e8, 0xc8f8e8,
   0xd11ee8, 0xca1ee8, 0xd0aee8, 0xc54ee8, 0xcfa328, 0xdd3328, 0xcbb328, 0xc9f328, 0xcf9528,
   0xdcb528, 0xdd1728, 0xdca728, 0xc7a728, 0xc8f728, 0xcd1f28, 0xc99f28, 0xccaf28, 0xc53f28,
   0xd1a3e8, 0xce23e8, 0xd133e8, 0xca33e8, 0xcd43e8, 0xc9c3e8, 0xd195e8, 0xce15e8, 0xd0b5e8,
   0xccc5e8, 0xc627e8, 0xc547e8, 0xc5a9e8, 0xc539e8],
  [0xeb4668, 0xea6668, 0xeb3868, 0xe9e868, 0xf1ac68, 0xee2c68, 0xf13c68, 0xed4c68, 0xf1e2a8,
   0xee62a8, 0xf316a8, 0xf8c6a8, 0xf0e6a8, 0xe666a8, 0xef18a8, 0xf8b8a8, 0xece8a8, 0xe5e8a8,
   0xf19ca8, 0xee1ca8, 0xe63ca8, 0xe5cca8, 0xeb42e8, 0xf162e8, 0xf314e8, 0xf8c4e8, 0xf0e4e8,
   0xe664e8, 0xf8a8e8, 0xe568e8, 0xf11ce8, 0xe62ce8, 0xe8cce8, 0xe54ce8, 0xeb3328, 0xed6328,
   0xef1528, 0xf8b528, 0xece528, 0xe5e528, 0xf8a728, 0xe56728, 0xed1d28, 0xe5ad28, 0xe8bd28,
   0xe53d28, 0xf1a3a8, 0xee23a8, 0xf133a8, 0xed43a8, 0xe635a8, 0xe5c5a8, 0xea17a8, 0xe627a8,
   0xe8c7a8, 0xe547a8, 0xe999a8, 0xe5a9a8, 0xe8b9a8, 0xe539a8],
  [0xf63470, 0xf2b470, 0xf5c470, 0xeec470, 0xf1d470, 0xee5470, 0xf62670, 0xf2a670, 0xf54670,
   0xf15670, 0xf5a870, 0xeea870, 0xf53870, 0xed5870, 0xf1aa70, 0xee2a70, 0xf13a70, 0xed4a70,
   0xe6c6b0, 0xe656b0, 0xe6b8b0, 0xe5d8b0, 0xe63ab0, 0xe5cab0, 0xeac2f0, 0xea52f0, 0xe6c4f0,
   0xe654f0, 0xea98f0, 0xe6a8f0, 0xe8d8f0, 0xe558f0, 0xea1af0, 0xe62af0, 0xe8caf0, 0xe54af0,
   0xeab330, 0xe9d330, 0xe6b530, 0xe5d530, 0xea9730, 0xe6a730, 0xe8d730, 0xe55730, 0xe99b30,
   0xe5ab30, 0xe8bb30, 0xe53b30, 0xea3370, 0xe9c370, 0xe63570, 0xe5c570, 0xea1770, 0xe62770,
   0xe8c770, 0xe54770, 0xe99970, 0xe5a970, 0xe8b970, 0xe53970]
]

private def allMaskA : Nat :=
  mk6
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def triMaskA (t m : Nat) : Nat :=
  let k := 3 * t + m
  if k ≤ 29 then
    if k ≤ 14 then
      if k ≤ 7 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffff00000000
                0xfffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfff03ffffffffffffffc003fffffffffffc003fffffffffffffff
                0xfffffffffffffffffc003ffffffffffffffff00003ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 2 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffafaeabf77ffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffb7eb3f57acaffffffffff
                0xffffffffffffffffffffffb7eb3f57acafffffffffffffffffffff
                0xfffffff0003fffffffffffff00ffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffff0000000000000ffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 5 then
            if k ≤ 4 then
              mk6
                0xffffd57d7b6dfd7ffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffff0000
                0xfffffffffffff0000ffffffffffffffffffffffffffffc00ffffff
                0xffffffc00fffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffffffeab
                0xeabddfffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffb7fff7df3adfbdffffffffff
                0xfffffffffffffffffffb7fff7df3adfbdfffffffffffffffffffff
                0xffffffffffc003ffffffffffff0003ffffffffffffffffffffffff
          else
            if k ≤ 6 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffff000000000000000fff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffff5d75ffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0x3fffffffffffff0003fffffffff003fffffffffffffffffffff
                0xfffffffff000ffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 11 then
          if k ≤ 9 then
            if k ≤ 8 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffeabeabeabfffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffafffff6fd
                0xbaafffffffffffffffffffffffffffffffafffff6fdbaaffffffff
                0xffffffff76bfff3ebcfafafffffffffffffffffffffc0fffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffff000000000000000ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 10 then
              mk6
                0xfffffffffffffffb6f6bffefdedfd7fffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffb6dafeeffff
                0xb6f5f7ffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffc001ffffffffffffffffffffffffffffff00
                0x3fffffffffffc003ffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffaebfff
                0xbf6f6bafffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffafff5bf7bdaffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffedaf7bffdefadf7fffffffffffffffffffff
                0xfffffffffffffc000ffffffffffffc003fffffffffffffffffffff
        else
          if k ≤ 13 then
            if k ≤ 12 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffff0000000000
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffff5d6f56f7ffd75fffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffd7dbf3dbf3
                0xffff5fffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffe0003fffffffffffc007fffffffffffff
                0xfffffffffffffffc00ffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffaebfffbf7bf7affffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffaebffefbbeebffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffefbbefffb7ff5ffffffff
              0xfffffffbdb6f5bfff77d6daffffffffffffffffffffff000ffffff
    else
      if k ≤ 22 then
        if k ≤ 18 then
          if k ≤ 16 then
            if k ≤ 15 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfff000000000000000ffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffbbfbbd57ffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffff5ff773f773f
                0x5bbfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffc000fffffffffff8000ffffffffff
                0xc00fffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 17 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffaebafffffafaaebeabffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffa
                0xebffefbbefaaffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffebebefbf
                0xfeffbacffffffffffffffffffabd6fffe5debffebeabffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffff000000000000000fffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 20 then
            if k ≤ 19 then
              mk6
                0xffffffffffffffffffffffffffffffb6f6bffefdedfd7ffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffb6dafeeffffb6f5f7fffffffffffffffffffffffffffffff
                0xffffffffffffbfdafe7fff9fd6f7dfffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffff003ffffffffff
                0xfc003fffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffebfb7bf7
                0xffd6f6dfffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffebff5ff7dedbdffffffffffffffffff
                0xfffffffffffffffffffffffffffffedaf7bffdefadf7ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffff0003fffffffffffc003ffffffffffffffffff
          else
            if k ≤ 21 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffff0000000000000ffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffff5d6f56f7ffd75ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffd7dbf3dbf3ffff5ffffffffffffffffffffffffffffffff
                0xffffffffffff5b7dbfdd7bfffd4effffffffffffffffffffffffff
                0xffffffffffffffffffffffffffc007ffffffffffffffffffffffff
                0xffffc00fffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 26 then
          if k ≤ 24 then
            if k ≤ 23 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffebfb7bf7ffefdedffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffebfb7beffefdb7ffff
                0xffffffffffffffffffffffffffffffffffffffffffffefbbefffb7
                0xff5fffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffff5bdd5f5df5fffd75fffffffffffffffffffffffff000fff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffff00000000
                0xfffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 25 then
              mk6
                0xffffffffffffffffffffffffffffffffbbfbbd57fffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffff5ff773f773f5bbffffffffffffffffffffffffffffffffff
                0xffffffffffffedf773ebde6cffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffff8000ffffffffffc00ffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffebfb6debeabffffb6bd7ffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffebf
                0xb7beffefdaf5ffffffffffffffffffffffffffffffffffffffffff
                0xfffebebefbffeffbacffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffff557de5dfffd7ffb6bd7ffffffffff
        else
          if k ≤ 28 then
            if k ≤ 27 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffff03fffffffff
                0xffffff03ffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffff3fffbfcfffffe9fffffff6dffeffffffffffbfe
                0xfffffffffffeffeffffffffff6dffeffffffffffbfefffffffffff
                0xeffeffffffffffffefffbffaff3fff75f75cfff03fffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffff03fff
                0xffffffffffffffffffffffffffc0ffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffdbdffefffcffffdffbdfff67fffffffeff
                0xbeef3ffffef7af7b3fcffffdffbdfff67fffffffeffbeef3ffffef
                0x7af7b3fffffffffefffbfffffffffffbffbfffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffffc3fffffffffffffc3ffffffffffffff
              0xffcfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffff0ffffffffffff3fffffffffffffffffffffff
              0xfffffffffffffdfff7effffffff57fdff7edd7ffbd9fffffffffff
              0xfffffffffff9ff9ffffdff7edd7ffbd9ffffffffffffffffffffff
              0x9ff9fffffffffffffffffffff3ffcedfedffffffffffffffffffff
  else
    if k ≤ 44 then
      if k ≤ 37 then
        if k ≤ 33 then
          if k ≤ 31 then
            if k ≤ 30 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffefdfefd
                0xfffffffff3ffff77a3fffffffffffffffde9ffffffffffffffafff
                0xfffffffffffffcffffffffffffffffc3ffffffffffffffffffffff
                0xffffffcfffffffffffffffea7fe7ff5bffffffbfffb6fffffffffb
                0xfffb5fffffffeffffffffffdffde5efff9ff7fffc3ffffffffffff
            else
              mk6
                0xf3fffffffffffffffffffffffffffffff0fffffffffffffffff3f
                0xfffffffffffffffffffffffffffffffc3fffffffffffffffffffff
                0xfffffffffffffffb7f7ffc7cffff7edfeffffffffffffbfeffff3f
                0xffffbd6f53ffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffff7dfffffbfefdfffffffff7ffdffbfbd7f
                0xffdfff7fffffdbffffff7fefbfffbfffdef7f7fffffff3ffffffff
          else
            if k ≤ 32 then
              mk6
                0xffffc3ffffffffffffffffffffffffffffffffcffffffffffffff
                0xfff0fffffffffffffffffffffffffffffffffffffcfffffffbfffb
                0xffffff3ffff7f7ffdfffdffffff7ddffff97ffffffffffffffffff
                0xfffffeffbffffffffffffe3ffffffffffffffc3fffffffffffffff
                0xfffffffffffffffcfffe7df7f7fffcbffffffffffffffffffdfeff
                0xf7aefffffffffffffffffffffd75fffdf7ffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffddffddf
                0xfddffffffcffffba7f7a7fffffffffffcfffffffffffffff3fffff
                0xffffffffffffff0ffffffffffffffffcffffffffffffff3fffffff
                0xffffffffffffffffffffffdfbffebffffffffdefff5fffffffffff
                0xfffffffffff79fbfffbef3ffffffbbfffeefefbfffffafffefbefb
        else
          if k ≤ 35 then
            if k ≤ 34 then
              mk6
                0xffffffffffffffffffffffffffffffffff3ffffffffffffffffc3
                0xfffffffffffffc3fffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffff7bbfff7ff3fffbbf1fdfff3fffffbd6f5ffffff
                0xffffffbfefeeffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffbfbaffff56ff3ffbef7fffdbb3fffffffbf
                0xffffbeefbfffe7fffdffffffffff7ffffdffffffffffffffffffff
            else
              mk6
                0xfffffffff03fffffffffffffffffffffffffffffc0fffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffbfffbf
                0xfbbffffcffff7dfdffe5fffffffde77fffffffffffffeffbffffff
                0xfffffffffffffffffffffffffc3fffffffffffff9fffffffffffff
                0xfffffffffffffffffffffe7ffdfbfffffffffbfffeffffffffffff
                0xfffffffffcdd7fff3e7bffffffffffffffffffffffffffffffffff
          else
            if k ≤ 36 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffff3ffff77a
                0x3fffffffffefdfefdffffffffffffffffe9efffffffffffffedfff
                0xffffffffffffffffefffffffffff7ffffea7fe7ff5bffffffbfffb
                0x6fffffffffbfffb5fffc3ffffffffffffffffffffffffffffcffff
                0xfffffffffffefffffffffff7ffe5ef9fefffbffffc3fffffffffff
            else
              mk6
                0xffcfffffffffffffff0ffffffffffffffffffffffffffffffffff
                0xf3ffffffffffffffffffffffffffffffffff0fffffffffffffffb7
                0xf7ffc7fffffffffffffffffff37efff7fbffffffffeffffdfffffc
                0xfef5fff9ef3fffffffffffffffffffff7dfffffbfefdfffffffff7
                0xffdffbfbd7fffdfff7ffffffffffffffffffffffffffffffffffff
                0xfffffffffffdf7ffdfffffdfeffbfdef7fffff7fffffffff3fffff
      else
        if k ≤ 41 then
          if k ≤ 39 then
            if k ≤ 38 then
              mk6
                0xfffffc3ffffffffffffffffcfffffffffffffffffffffffffffff
                0xffff0fffffffffffffffffffffffffffffffffffff33ffff7f7ffd
                0xfffdffffffffbfffbfffffffffddf7fffd7bffffffffffffffffff
                0xfffbfffeffffffffffff7fffffeeffe7df7f7fffcbffffffffffff
                0xffffffdfefff7aefffffffffffc3ffffffffffffffffffffffffff
                0xffffcffffffffffffffffffffe9f7f7fffdfffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffcffffba7
                0xf7a7ffffffddffddffddfffffffffffff3ffffffffffffffcfffff
                0xffffffffffffffffddfefff7fffffffffdfbffebffffffffdefff5
                0xffffffffffffffffffffcffffffffffffff3ffffffffffffffffff
                0xfffffffffff97fefbefffcfffffbf7eeffffdbfffffedefbfffdbf
          else
            if k ≤ 40 then
              mk6
                0xfffffffffffffffffff3fffffffffffffffffffffffffffffffff
                0xfc3fffffffffffffc3ffffffffffffffffffffffffffffffffff7b
                0xbfff7ffffffffffffffffffffcbbffcf7fdfffcfef5fff9effffff
                0xfffeffffdefdffffffffffffffffffbfbaffff56ff3ffbef7fffdb
                0xb3fffffffbfffffbeeffffffffffffffffffffffffffffffffffff
                0xfffffffffbfefb7ffffffffffff7ffdfffffffffffffffffffffff
            else
              mk6
                0xffffffffffc0fffffffffffffc0ffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffcffff7dfdf
                0xfe5ffffffffbfffbffbbffffffe7fdbfffffffffffbfffefffffff
                0xfffffffffffffffffbffdfeeffffffffe7ffdfbfffffffffbfffef
                0xfffffffffffffffffffffffffffff9ffffffffffffffffffffffff
                0xffffffffff27df9efffcffffffffffffffffffffffffffffffffff
        else
          if k ≤ 43 then
            if k ≤ 42 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffff77a3fff
                0xcfffffffff77a3fffcffffffffffffffff77fffffffffffffd7fff
                0xffffffffffffffff77efff7fffe5efffff7ef7fffbdffffff7edff
                0xdffffffffffb7bfefffffff7ef7fffbdffffff7edffdffffffffff
                0xb7bfeffffffffffffffffffff0ffffffffffffffffc3ffffffffff
            else
              mk6
                0xffff3ffffffffffffffff0ffffffffffffff0ffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffc3ffffffb7ffff
                0xff7f3dfffffb7ffffff7f3dfffffffffffffffffffdff7ffffffff
                0xf39ee7bffff3e7fffbbffffdff9bffffffffffffffffffffffdfff
                0xfdffffbe7bdffffffdfffffffffffffffffffffdffffdffffbe7bd
                0xffffffdffffffffffffffffffffffffffffffffffffffffffff3ff
          else
            mk6
              0xffffffc3ffffffffffffffff3ffffffffffffff3fffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffccff7ffdff7f
              0xfffeffcff7ffdff7ffffefffffefeffffeefffffffffffffffffff
              0xffeffbfffffffff7ff7fbfffffffbfffeeffeffff7ffffffffffff
              0xffffffefbfaefff7fffffeeffeffff7ffffffffffffffffffefbfa
              0xefff7ffffffffffffffffffffffffffffffc3fffffffffffffffff
    else
      if k ≤ 52 then
        if k ≤ 48 then
          if k ≤ 46 then
            if k ≤ 45 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffba7cfff
                0xfa7bffffffba7cffffa7bffffffffffffffffffffffffffff3ffff
                0xffffffffffffffffbaf7ffefef3fffffffffbffdffffffffefd7bf
                0xfffffffffffffffffffffffffbffdffffffffefd7bffffffffffff
                0xfffffffffc3ffffffffffffffffffffffffffffffffd7dbfdbffff
            else
              mk6
                0xffffffffffffffffffffff3ffffffffffffff3fffffffffffffff
                0xfffffffffffffffffffc3fffffffffffffffffffffffffff7bffff
                0xefffdffffff7bffffefffdffffffffffffffffff39ee7bffffffff
                0xfffdff7ffddffbfff7fffffbfffdfffffffffffffffffef9ff6eff
                0xff3ffffff7ffbfffdbffffffffffffffffef9ff6effff3ffffff7f
                0xfbfffdbfffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 47 then
              mk6
                0xffffffffffff03fffffffffffff03fffffffffffff03fffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffff3dfdffff7
                0xf5efffff3dfdffff7f5effffffdfdffffffffffffeffbfffffffff
                0xffffffffffffff3dfdfffbd77fffffffdffdfffffffffffeffbfff
                0xfffffffffffffffffffffdffdfffffffffffeffbffffffffffffff
                0xffffffffffffffffffffc0ffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffddfddfffffffffcfff7a7fffffffffffffff
                0xfff7a4ffffffffffffffcfffffffffffffffffffffafffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffff3ffffffffffffffc3fffffffffffffc3ffff
                0xfffffffffffffffffffe9fffefefdf3ffff7fffcfbf5fffffeffff
                0xffbf6ffdebfffffffbf7ffdfefffffffffffff7fffffffffbf7bf7
        else
          if k ≤ 50 then
            if k ≤ 49 then
              mk6
                0xfffffeeffffffffffffffffffffffffffffffef1cfffff3fffffe
                0xf1ffffff3fffffef1ef1fffffffffffffffeefffbbffffffffffff
                0xffffffffffff0ffffffffffffffcffffffffffffffcfffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffbffefffffbf7fdfbcffffff6ffdffffbffff
                0xffffffdffdfcfffffeffbff7feffffffefdfbfffffbbffffffffff
            else
              mk6
                0xffaebffffffffffffbbfbbffffffff3fff1e5ffffffffffffffff
                0xffde5fffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffff3fffffffffffc3ffffffffffffffcffff
                0xffffffffffffffffffffffffffc3ffffffffffffe0ffffffffffff
                0xcffffffffffffffffffd7fe7fe577fffffffff7fdfafffffffffff
                0xfffffff797fff7ffd5ffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 51 then
              mk6
                0xffffffffffffffffcfff7a7fffffffffddfddffffffffffffffff
                0xfffa7b3ffffffffffffff3fffffffffffffffffffedfffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffff7ffffffbfffffffffe9fffefefdf3ffff7fffcfbf
                0x5fffffeffffffbf6ffffffc3fffffffffffffc3fffffffffffffff
                0xfffffffe9ffffefdffffffefbffffffffffff7fffffffbf7fff77f
            else
              mk6
                0xffffefdfffffffffffffffef1cfffffffffffffffffffffcfef1f
                0xfffffffffcfef1ffff8f7ffffffffffbbffffffbf7fffffff0ffff
                0xfffffffffffffffffffffffffffffcfffffffffffffff3ffffffff
                0xfffffffffffffffffffffffffffffbffefffffbf7fdfbcffffff6f
                0xfdffffbffffffffffdffffffffffffffffffffffffffffffffffff
                0xffffffffff7fcfbfeffffffdfdfffefdffff7ffffbf7ffffffffff
      else
        if k ≤ 56 then
          if k ≤ 54 then
            if k ≤ 53 then
              mk6
                0xebfb7ffffffffff3fff1e5ffffffffffbbfbbffffffffffffffff
                0xffe5efffffffffffffffffffffffffffffffffffffffffffffffff
                0xffff3fffffffffffffffffffffffffffffc3ffffffffffffff3fff
                0xffffffffffffefffffefff7dffffffd7fe7fe577fffffffff7fdfa
                0xfffffffffffffffffffffffffffffe0ffffffffffffcffffffffff
                0xfffffff97bfff97fffff7fffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffff7a4ffffffffffff7a4ffffffffffffffffff
                0xfffddffffffffffffffffcfffffffffffffffffffd7fffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffdfffffff7f3ffbeffff7fff7ff7bffffffbffefdf3
                0xefffffdfffbf7ffdffff7fff7ff7bffffffbffefdf3efffffdfffb
                0xf7ffdffffffff3fffffffffffffffffffffffffffffff77f77ffff
          else
            if k ≤ 55 then
              mk6
                0xffffddfffffffffffffffff8f7f3ffffffffff8f7f3ffffffffff
                0xfffffffffff38f78f7ffffffffffffbf7fefdffffffffffffffff0
                0xffffffffffffffff0ffffffffffffffffffffffffffffffcffffff
                0xfffffffffffffc7feffffef7fffe7fffffffffffffffe3fffdbfff
                0xffdffbfffffffffff7fffffffffffffffe3fffdbfffffdffbfffff
                0xffffff7ffffffffffffffffffffffffffffffffff77fffffffffff
            else
              mk6
                0xb6dffffffffffffcde5fff3fffffffcde5fff3fffffffffffffff
                0xfffbbfffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffcffffffffffffffffcffffffffffffffffffffffffffffcfff
                0xffffffffffff7bfffffffffbbfffffefffef7efffffffffffbebff
                0x7ffffffffffffffffffefffef7efffffffffffbebff7ffffffffff
                0xffffffffffffffffffffff0fffffffffffffffffffffffffffffff
        else
          if k ≤ 58 then
            if k ≤ 57 then
              mk6
                0xfffffffffffffffffa7ba7bfffffffffa7ba7bfffffffffffffff
                0xffcfffcfffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffebffffeffffbfff3ffdeffebb7e7fcfffffffff7fd
                0xfffffffffffbffbffffdeffebb7e7fcfffffffff7fdfffffffffff
                0xbffbffff77ffff7ffdffffff5ffffdffdfffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffcffffffffffffffcfffff38f7
                0x8f7fffffffffffffffffffffffffff77ffddfff77fffffffffffff
                0xfff3ffffffffffffffff3ffffffffffc3fffffffffffffffffffff
                0xffffffffffffffdffef6fffffffffe3ffbdffbfffff3ffffffffff
                0xfffff77fff77f77fffe3ffbdffbfffff3fffffffffffffff77fff7
                0x7f77ffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0x5d75ffffffffffff25ee5efffffffff25ee5effffffffffffffff
              0xfffff3ffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffff0ffffffffffffffff0ffffffffffffcffffffffffffffffff
              0xffffffffffff97ffff9ff7fff3fffffbffb6ffffffffffffffffff
              0xffffffffffffffffffffbffb6fffffffffffffffffffffffffffff
              0xfffffffeeffffef7fbdfffffffffffffffffffffffffffffffffff

private def crMaskA (k : Nat) : Nat :=
  if k ≤ 24 then
    if k ≤ 12 then
      if k ≤ 6 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffffffeab
                0xeabddfffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffafaeabf77ffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffaebfff
                0xbf6f6bafffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffb7eb3f57acaffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 2 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffebfb7bf7
                0xffd6f6dfffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffb7eb3f57acafffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffff3ffffffffffffffff0ffffffffffffff0ffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffc3ffffffffffff
                0xffffffffffffffffffffffffffffffffff77ffffffffffffffffff
                0xffffffffffffffffffffffffffffffffff7ef7fffbdfffffffffff
                0xfffffffffffffffffffffff7ef7fffbdffffffffffffffffffffff
                0xfffffffffffffffffffffffff0ffffffffffffffffffffffffffff
        else
          if k ≤ 5 then
            if k ≤ 4 then
              mk6
                0xffffffffffffffffffffff3ffffffffffffff3fffffffffffffff
                0xfffffffffffffffffffc3fffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffbffdffffffffffffff
                0xfffffffffffffffffffffffffbffdfffffffffffffffffffffffff
                0xfffffffffc3fffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffff003ffffffffffffc00ffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffafff5bf7bdaffffffffffffffffff
              0xffffffffffffffffffffffffffffffb7fff7df3adfbdffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 9 then
          if k ≤ 8 then
            if k ≤ 7 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffebff5ff7dedbdffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffb7fff7df3adfbdfffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffddfffffffffffffffffffffffffffffffffffffffffffffff
                0xfffddffffffffffffffffffffffffffffffffffffffffffffffff0
                0xffffffffffffffff0ffffffffffffffffffffffffffffffcffffff
                0xfffffffffffffffffffffffffffffff7fff7ff7bffffffffffffff
                0xffffffffffffffffffff7fff7ff7bfffffffffffffffffffffffff
                0xfffffffffffff3ffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffaebffefbbeebffff
              0xfffffffffffffffffffffffffffffffffffffffffffffafffff6fd
              0xbaafffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 11 then
            if k ≤ 10 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffebfb7beffefdb7ffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffafffff6fdbaaffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffff0ffffffffffff3fffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffeff
                0xbeefffffffffffffffffffffffffffffffffffffeffbeeffffffff
                0xfffffffffffffffefffbffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfff3ffffffffffffffff3ffffffffffc3fffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff7fd
              0xffffffffffffffffffffffffffffffffffffffff7fdfffffffffff
              0xffffffff77ffff7ffdffffffffffffffffffffffffffffffffffff
    else
      if k ≤ 18 then
        if k ≤ 15 then
          if k ≤ 14 then
            if k ≤ 13 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffc007fffffffffff00
                0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffff8000ffffffffff
                0xffffffffffffc003ffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffedaf7bffdefadf7ffffffffff
              0xffffffffffffffffffedaf7bffdefadf7fffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 17 then
            if k ≤ 16 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xc00ffffffffffffc00ffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffefbbefffb7
                0xff5ffffffffffffffffffffffffffffffefbbefffb7ff5ffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffffffffffffffffbfffb
              0xfffffffffffffffffffffffffffffffffffffffffffffbfeffffff
              0xfffffffffffffffffffffe3ffffffffffffffc3fffffffffffffff
              0xfffffffffffffffcffffffffffffffffffffffffff7ffdffffffff
              0xffffffffffffdbffffff7feffffffffffffffffffffff3ffffffff
      else
        if k ≤ 21 then
          if k ≤ 20 then
            if k ≤ 19 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffebebefbffeffbacffffffffffffffffffffffffffffebebefbf
                0xfeffbacfffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffbfffbf
                0xfbbfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffbfefeefffffffffffffc3fffffffffffff9fffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffbf
                0xffffbeefffffffffffffffffffff7ffffdffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffbbfbbfffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffeefffbbffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffc3ffffffffffffe0ffffffffffff
              0xcffffffffffffffffffffffffffffffffffffffffffffffffbffff
              0xffffffdffffffffffffffffffeffffffefdfbfffffbbffffffffff
        else
          if k ≤ 23 then
            if k ≤ 22 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffc007fffffffffff003ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffff8000fffffffffffffffffffff
                0xfc003fffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffffffffffc00ffffffff
              0xffffc00fffffffffffffffffffffffffffffffffffffffffffffff
  else
    if k ≤ 37 then
      if k ≤ 31 then
        if k ≤ 28 then
          if k ≤ 26 then
            if k ≤ 25 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffbfffbfffffffffffffffffffffffffeffffdffffff
                0xffffffffffffffffffff7fffffeefffffffffffffffffffffffff7
                0xffdfffffffffffffffffffffffc3ffffffffffffffffffffffffff
                0xffffcffffffdf7ffdfffffdfffffffffffffffffffffffff3fffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffbfffbffbbffffffffffffffffffffffffffffffffff
                0xfffeffffdefdfffffbffdfeeffffffffffffffffffffffffffffff
                0xfffffffffbfffffbeefffffffffff9ffffffffffffffffffffffff
                0xfffffffffffffffffffffffffff7ffdfffffffffffffffffffffff
          else
            if k ≤ 27 then
              mk6
                0xffffffffffffffffffffffffffffffffbbfbbffffffffffffffff
                0xfffffffffffffffffffffffffffffffbbffffffbf7ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffefffffefff7dffffffffffffffffffffffffffffff
                0xffffffbffffffffffdfffffffffffe0ffffffffffffcffffffffff
                0xfffffffffffffffffffffffffdfffefdffff7ffffbf7ffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffff3ffffffffff3ffffffffffffffffffffffffffffffffffff
                0xfffffffffffffdfffffffeffffffffdffffffdffffffffffffffff
                0xfffffffffffffffffffffffef7fffedbffffffffffffffffffffff
                0xfffaffffffffffffffffffffff7fdefdf5ffffffffffffffffffff
        else
          if k ≤ 30 then
            if k ≤ 29 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffff3ffffffffff
                0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffe7fffffef7fffedbfffffffffff
                0xffffffffffffffaffffdffffffdfffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffbfef5fefdfffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffcffffffffff
                0xcfffffcffffffffffcffffffffffffffffffffffffffffffffffff
                0xfffffffffffffff7f7effffffff5bfffffffe7ffffdfffffffffff
                0xfffffffffffafffffffffffffe7ffffdffffffffffffffffffffff
                0xaffffffffffffffffffffffff3fffffffffcffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffff3fff
              0xffcfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffeffffffff7fedfffcff3fffdf7ffffffffff
              0xfffffffffff3ff3fffedfffcff3fffdf7fffffffffffffffffffff
              0x3ff3ffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 34 then
          if k ≤ 33 then
            if k ≤ 32 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffff33b7fffffffffffffedffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffcffff7bffbffffffffff3fffffffffff
                0xffffffffffffcfffffffffffffff3ffffcffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff9
                0xffffffffffffffff9ffffffffffffffffd9bffffffffffffffffff
                0xffffffffffffffffffffffffffffffe7fffffe7fffffffffffffff
                0xffffffdffffffffdfffe7fffffe7fffffffffffffffffffffdffff
                0xffffdfffffffffffffffffffffd57fffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffffffffffffffff9ffff
              0xfffffffff7f7f7f7ffffffffffffffffffe7ffffffffffffffffff
              0xffffffffffffffffffffff7fffffffffffffffffffffffffffffff
              0xffffffeffffffffeffffffe7ffffff3ffffffffffffffffffffffb
              0xf7bf7ffffffffffffffffffffdffffffffff7fffffffffffffffff
        else
          if k ≤ 36 then
            if k ≤ 35 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff9f
                0xff9ffffffffffff9fff9ffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffff55fbfbefeffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffff9fffff
                0xf9fffffffdff7dff7f66ffffffffffffffffffffffffffffffffff
                0xffffffffffffff3fffffffffff3fffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffcfffffffffff3ffffffffffffffffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffffffffffffffff3fffffcffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffff7ffffffff7fffffdfffffdffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffeeffff37ffffffffffffebfffffffffff
              0xffffffffbdfdf7fffcffffffffffffffffffffffffffffffffffff
    else
      if k ≤ 43 then
        if k ≤ 40 then
          if k ≤ 39 then
            if k ≤ 38 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff33
                0xb7fffffffffffffffffffffffffffffffbdfffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffcffff7bffbffffffffff3
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffcfffffffffffffff3ffcfffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffff7f7f7f7f
                0xffffffffffff9ffffffffffffffffffffe7fffffffffffffffffff
                0xffffffffffffffffffffffffffeffffffe7ffffff3ffffffffffff
                0xffffffffffbf7bf7fffffffffffffffffffffffffffffffffeffff
                0xffffeffffffffffffffffffffeffffffffffbfffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffdff7dff7
              0xf66ffffffff9ffffff9fffffffffffffffffffffffffffffffffff
              0xfffffffffffffffff9ffffe7ffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffff3ffffffffffcffffffffffffffffffffffffffffffff
        else
          if k ≤ 42 then
            if k ≤ 41 then
              mk6
                0xfffffffffffffffffff3fffffcfffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffff7ffff
                0xffff7ffffffffffffffffffffffffdffffdfffffffffffffffffff
                0xffffffffffffffffffffffffffffffffeeffff37ffffffffffffeb
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffb7fdb3fffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffff33ffff
                0xef7ffffffff33ffffef7ffffffffffffffffffffffffffffffffff
                0xfffffffffffffffff3ffffffffbdffffffffffffffffffffffcfff
                0xfffffffffffffffffffffffffffffffffffffffcffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffff3ffff3fffffffff3ffff3ffffffffff
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff7
              0xffffdfffffffffff7ffffdffffffffffffffffffffffffffffffff
              0xfffffffffffffb7ffffffff3ffffffffffffffffffffffffffafff
              0xfffffffffffffffffffffffffffffffffffffffaffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 46 then
          if k ≤ 45 then
            if k ≤ 44 then
              mk6
                0xfffffffffffffffffffff9ffffffffffffff9ffffffffffffffff
                0xfff66fffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffe7ffffff3fffffff7ffff
                0xdfffffffffffffffffffffe7ffffff3fffffff7ffffdffffffffff
                0xfffffffd9bffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffff9ffffffffffffdff5ff7fffffffffffffff
                0xffff9fffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffeffffffffffffffffffffffbffff
                0xeffffffffffffffffffe7fffffe7fffffffffffedfb7ffffffffff
                0xfffffffffffff7ffffffffdfffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffff9ff9ffffffffffeffb66ffffffffffffffff
              0xffdff7ffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffbffffffff3ffffffbffffffcffffffffffff
              0xfffffffffffffffffffdbfffef7f7fffffffffffffffffffffffff
              0xffffffffe7fffffff9ffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 48 then
            if k ≤ 47 then
              mk6
                0xffffffffffffffffdff5ff7ffffffffff9fffffffffffffffffff
                0xfff9ffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffff7fffffffe7fffffe7fffffffffffedfb
                0x7fffffffffffffffffffffffffffffffffffffbffffeffffffffff
                0xfffffffffffffbffffffffefffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffeffb66ffffffffff9ff9fffffffffffffffff
                0xffeffbffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffe7ffffefffffffffffdbfffef7f7ffffffffffffff
                0xfffffffffffffffffffffffbffffffcfffffffffffffffffffffff
                0xfffffffe7ffffe7fffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffff66effbfffffffff66effbfffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffdbfffffffffbfbffffffffe7ffffffffffffffffff
              0xfffffffffffffffffffffffe7fffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def forbMaskA (t m : Nat) : Nat :=
  let k := 3 * t + m
  if k ≤ 29 then
    if k ≤ 14 then
      if k ≤ 7 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              0x100820
            else
              0x480000000000
          else
            if k ≤ 2 then
              0x0
            else
              0x100800
        else
          if k ≤ 5 then
            if k ≤ 4 then
              0x80000000000040
            else
              0x1
          else
            if k ≤ 6 then
              0x804010
            else
              0x400000000000000
      else
        if k ≤ 11 then
          if k ≤ 9 then
            if k ≤ 8 then
              0x10000000
            else
              0x100000
          else
            if k ≤ 10 then
              0x9000
            else
              0x9
        else
          if k ≤ 13 then
            if k ≤ 12 then
              0x800400
            else
              0x8000
          else
            0x80000040
    else
      if k ≤ 22 then
        if k ≤ 18 then
          if k ≤ 16 then
            if k ≤ 15 then
              0x4002400
            else
              0x0
          else
            if k ≤ 17 then
              0x2000400000000
            else
              0x0
        else
          if k ≤ 20 then
            if k ≤ 19 then
              0x1200000
            else
              0x209
          else
            if k ≤ 21 then
              0x80000
            else
              0x1000000
      else
        if k ≤ 26 then
          if k ≤ 24 then
            if k ≤ 23 then
              0x2000001040
            else
              0x480000
          else
            if k ≤ 25 then
              0x0
            else
              0x10010000008000
        else
          if k ≤ 28 then
            if k ≤ 27 then
              0x104100000000
            else
              0x400000000000100
          else
            0x0
  else
    if k ≤ 44 then
      if k ≤ 37 then
        if k ≤ 33 then
          if k ≤ 31 then
            if k ≤ 30 then
              0x104000000000
            else
              0x200004000
          else
            if k ≤ 32 then
              0x8000000
            else
              0x820080000000
        else
          if k ≤ 35 then
            if k ≤ 34 then
              0x20000
            else
              0x2000000000000
          else
            if k ≤ 36 then
              0x100000000000
            else
              0x8000800000
      else
        if k ≤ 41 then
          if k ≤ 39 then
            if k ≤ 38 then
              0x48000000
            else
              0x802000000000
          else
            if k ≤ 40 then
              0x4000000
            else
              0x10000200000000
        else
          if k ≤ 43 then
            if k ≤ 42 then
              0x0
            else
              0x200000000002
          else
            0x1048000000
    else
      if k ≤ 52 then
        if k ≤ 48 then
          if k ≤ 46 then
            if k ≤ 45 then
              0x80000000000
            else
              0x2
          else
            if k ≤ 47 then
              0x80008200000000
            else
              0x920000000000000
        else
          if k ≤ 50 then
            if k ≤ 49 then
              0x800020000
            else
              0x0
          else
            if k ≤ 51 then
              0x900000000000000
            else
              0x20004000000
      else
        if k ≤ 56 then
          if k ≤ 54 then
            if k ≤ 53 then
              0x1000000000000
            else
              0x800000000000000
          else
            if k ≤ 55 then
              0x800000000010
            else
              0x9000000000000
        else
          if k ≤ 58 then
            if k ≤ 57 then
              0x0
            else
              0x10000080
          else
            0x49000000000000

private def crInfoA (k : Nat) : Nat × Nat × Nat × Nat :=
  if k ≤ 24 then
    if k ≤ 12 then
      if k ≤ 6 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              (0, 1, 1, 1)
            else
              (0, 1, 3, 1)
          else
            if k ≤ 2 then
              (0, 1, 6, 1)
            else
              (0, 0, 14, 2)
        else
          if k ≤ 5 then
            if k ≤ 4 then
              (0, 0, 15, 2)
            else
              (1, 2, 2, 2)
          else
            (1, 1, 3, 1)
      else
        if k ≤ 9 then
          if k ≤ 8 then
            if k ≤ 7 then
              (1, 1, 6, 1)
            else
              (1, 0, 18, 2)
          else
            (2, 1, 4, 1)
        else
          if k ≤ 11 then
            if k ≤ 10 then
              (2, 1, 7, 1)
            else
              (2, 0, 9, 0)
          else
            (2, 0, 19, 2)
    else
      if k ≤ 18 then
        if k ≤ 15 then
          if k ≤ 14 then
            if k ≤ 13 then
              (3, 2, 4, 2)
            else
              (3, 2, 5, 2)
          else
            (3, 1, 6, 1)
        else
          if k ≤ 17 then
            if k ≤ 16 then
              (4, 2, 5, 2)
            else
              (4, 1, 7, 1)
          else
            (4, 0, 10, 0)
      else
        if k ≤ 21 then
          if k ≤ 20 then
            if k ≤ 19 then
              (5, 1, 8, 1)
            else
              (5, 0, 11, 0)
          else
            (5, 0, 16, 0)
        else
          if k ≤ 23 then
            if k ≤ 22 then
              (6, 2, 7, 2)
            else
              (6, 2, 8, 2)
          else
            (7, 2, 8, 2)
  else
    if k ≤ 37 then
      if k ≤ 31 then
        if k ≤ 28 then
          if k ≤ 26 then
            if k ≤ 25 then
              (7, 0, 12, 0)
            else
              (8, 0, 13, 0)
          else
            if k ≤ 27 then
              (8, 0, 17, 0)
            else
              (9, 1, 10, 1)
        else
          if k ≤ 30 then
            if k ≤ 29 then
              (9, 1, 12, 1)
            else
              (9, 1, 14, 1)
          else
            (9, 0, 19, 2)
      else
        if k ≤ 34 then
          if k ≤ 33 then
            if k ≤ 32 then
              (10, 2, 11, 2)
            else
              (10, 1, 12, 1)
          else
            (10, 1, 14, 1)
        else
          if k ≤ 36 then
            if k ≤ 35 then
              (11, 1, 13, 1)
            else
              (11, 1, 15, 1)
          else
            (11, 0, 16, 0)
    else
      if k ≤ 43 then
        if k ≤ 40 then
          if k ≤ 39 then
            if k ≤ 38 then
              (12, 2, 13, 2)
            else
              (12, 1, 14, 1)
          else
            (13, 1, 15, 1)
        else
          if k ≤ 42 then
            if k ≤ 41 then
              (13, 0, 17, 0)
            else
              (14, 2, 15, 2)
          else
            (15, 0, 18, 0)
      else
        if k ≤ 46 then
          if k ≤ 45 then
            if k ≤ 44 then
              (16, 1, 17, 1)
            else
              (16, 1, 18, 1)
          else
            (16, 1, 19, 1)
        else
          if k ≤ 48 then
            if k ≤ 47 then
              (17, 1, 18, 1)
            else
              (17, 1, 19, 1)
          else
            (18, 1, 19, 1)

private def triEdgeA (k : Nat) : Nat × Nat :=
  if k ≤ 59 then
    if k ≤ 29 then
      if k ≤ 14 then
        if k ≤ 7 then
          if k ≤ 3 then
            if k ≤ 1 then
              if k ≤ 0 then
                (10, 0)
              else
                (10, 4)
            else
              if k ≤ 2 then
                (4, 10)
              else
                (4, 0)
          else
            if k ≤ 5 then
              if k ≤ 4 then
                (0, 4)
              else
                (0, 10)
            else
              if k ≤ 6 then
                (15, 1)
              else
                (15, 4)
        else
          if k ≤ 11 then
            if k ≤ 9 then
              if k ≤ 8 then
                (4, 15)
              else
                (4, 1)
            else
              if k ≤ 10 then
                (1, 4)
              else
                (1, 15)
          else
            if k ≤ 13 then
              if k ≤ 12 then
                (16, 1)
              else
                (16, 5)
            else
              (5, 16)
      else
        if k ≤ 22 then
          if k ≤ 18 then
            if k ≤ 16 then
              if k ≤ 15 then
                (5, 1)
              else
                (1, 5)
            else
              if k ≤ 17 then
                (1, 16)
              else
                (19, 2)
          else
            if k ≤ 20 then
              if k ≤ 19 then
                (19, 4)
              else
                (4, 19)
            else
              if k ≤ 21 then
                (4, 2)
              else
                (2, 4)
        else
          if k ≤ 26 then
            if k ≤ 24 then
              if k ≤ 23 then
                (2, 19)
              else
                (20, 2)
            else
              if k ≤ 25 then
                (20, 5)
              else
                (5, 20)
          else
            if k ≤ 28 then
              if k ≤ 27 then
                (5, 2)
              else
                (2, 5)
            else
              (2, 20)
    else
      if k ≤ 44 then
        if k ≤ 37 then
          if k ≤ 33 then
            if k ≤ 31 then
              if k ≤ 30 then
                (21, 2)
              else
                (21, 6)
            else
              if k ≤ 32 then
                (6, 21)
              else
                (6, 2)
          else
            if k ≤ 35 then
              if k ≤ 34 then
                (2, 6)
              else
                (2, 21)
            else
              if k ≤ 36 then
                (22, 3)
              else
                (22, 4)
        else
          if k ≤ 41 then
            if k ≤ 39 then
              if k ≤ 38 then
                (4, 22)
              else
                (4, 3)
            else
              if k ≤ 40 then
                (3, 4)
              else
                (3, 22)
          else
            if k ≤ 43 then
              if k ≤ 42 then
                (23, 3)
              else
                (23, 5)
            else
              (5, 23)
      else
        if k ≤ 52 then
          if k ≤ 48 then
            if k ≤ 46 then
              if k ≤ 45 then
                (5, 3)
              else
                (3, 5)
            else
              if k ≤ 47 then
                (3, 23)
              else
                (24, 3)
          else
            if k ≤ 50 then
              if k ≤ 49 then
                (24, 6)
              else
                (6, 24)
            else
              if k ≤ 51 then
                (6, 3)
              else
                (3, 6)
        else
          if k ≤ 56 then
            if k ≤ 54 then
              if k ≤ 53 then
                (3, 24)
              else
                (16, 7)
            else
              if k ≤ 55 then
                (16, 11)
              else
                (11, 16)
          else
            if k ≤ 58 then
              if k ≤ 57 then
                (11, 7)
              else
                (7, 11)
            else
              (7, 16)
  else
    if k ≤ 89 then
      if k ≤ 74 then
        if k ≤ 67 then
          if k ≤ 63 then
            if k ≤ 61 then
              if k ≤ 60 then
                (20, 8)
              else
                (20, 11)
            else
              if k ≤ 62 then
                (11, 20)
              else
                (11, 8)
          else
            if k ≤ 65 then
              if k ≤ 64 then
                (8, 11)
              else
                (8, 20)
            else
              if k ≤ 66 then
                (21, 8)
              else
                (21, 12)
        else
          if k ≤ 71 then
            if k ≤ 69 then
              if k ≤ 68 then
                (12, 21)
              else
                (12, 8)
            else
              if k ≤ 70 then
                (8, 12)
              else
                (8, 21)
          else
            if k ≤ 73 then
              if k ≤ 72 then
                (23, 9)
              else
                (23, 11)
            else
              (11, 23)
      else
        if k ≤ 82 then
          if k ≤ 78 then
            if k ≤ 76 then
              if k ≤ 75 then
                (11, 9)
              else
                (9, 11)
            else
              if k ≤ 77 then
                (9, 23)
              else
                (24, 9)
          else
            if k ≤ 80 then
              if k ≤ 79 then
                (24, 12)
              else
                (12, 24)
            else
              if k ≤ 81 then
                (12, 9)
              else
                (9, 12)
        else
          if k ≤ 86 then
            if k ≤ 84 then
              if k ≤ 83 then
                (9, 24)
              else
                (25, 10)
            else
              if k ≤ 85 then
                (25, 11)
              else
                (11, 25)
          else
            if k ≤ 88 then
              if k ≤ 87 then
                (11, 10)
              else
                (10, 11)
            else
              (10, 25)
    else
      if k ≤ 104 then
        if k ≤ 97 then
          if k ≤ 93 then
            if k ≤ 91 then
              if k ≤ 90 then
                (26, 10)
              else
                (26, 12)
            else
              if k ≤ 92 then
                (12, 26)
              else
                (12, 10)
          else
            if k ≤ 95 then
              if k ≤ 94 then
                (10, 12)
              else
                (10, 26)
            else
              if k ≤ 96 then
                (21, 13)
              else
                (21, 17)
        else
          if k ≤ 101 then
            if k ≤ 99 then
              if k ≤ 98 then
                (17, 21)
              else
                (17, 13)
            else
              if k ≤ 100 then
                (13, 17)
              else
                (13, 21)
          else
            if k ≤ 103 then
              if k ≤ 102 then
                (24, 14)
              else
                (24, 17)
            else
              (17, 24)
      else
        if k ≤ 112 then
          if k ≤ 108 then
            if k ≤ 106 then
              if k ≤ 105 then
                (17, 14)
              else
                (14, 17)
            else
              if k ≤ 107 then
                (14, 24)
              else
                (26, 15)
          else
            if k ≤ 110 then
              if k ≤ 109 then
                (26, 17)
              else
                (17, 26)
            else
              if k ≤ 111 then
                (17, 15)
              else
                (15, 17)
        else
          if k ≤ 116 then
            if k ≤ 114 then
              if k ≤ 113 then
                (15, 26)
              else
                (27, 16)
            else
              if k ≤ 115 then
                (27, 17)
              else
                (17, 27)
          else
            if k ≤ 118 then
              if k ≤ 117 then
                (17, 16)
              else
                (16, 17)
            else
              (16, 27)

private def pluckInfoA (k : Nat) : Nat × Nat × Nat × Nat :=
  if k ≤ 69 then
    if k ≤ 34 then
      if k ≤ 17 then
        if k ≤ 8 then
          if k ≤ 4 then
            if k ≤ 2 then
              if k ≤ 1 then
                if k ≤ 0 then
                  (1, 8, 0, 13)
                else
                  (1, 8, 2, 7)
              else
                (1, 9, 0, 14)
            else
              if k ≤ 3 then
                (1, 9, 3, 7)
              else
                (0, 15, 1, 10)
          else
            if k ≤ 6 then
              if k ≤ 5 then
                (0, 15, 4, 7)
              else
                (5, 7, 0, 16)
            else
              if k ≤ 7 then
                (5, 7, 1, 11)
              else
                (1, 12, 0, 17)
        else
          if k ≤ 13 then
            if k ≤ 11 then
              if k ≤ 10 then
                if k ≤ 9 then
                  (1, 12, 6, 7)
                else
                  (2, 9, 0, 18)
              else
                (2, 9, 3, 8)
            else
              if k ≤ 12 then
                (0, 19, 2, 10)
              else
                (0, 19, 4, 8)
          else
            if k ≤ 15 then
              if k ≤ 14 then
                (5, 8, 0, 20)
              else
                (5, 8, 2, 11)
            else
              if k ≤ 16 then
                (6, 8, 0, 21)
              else
                (6, 8, 2, 12)
      else
        if k ≤ 26 then
          if k ≤ 22 then
            if k ≤ 20 then
              if k ≤ 19 then
                if k ≤ 18 then
                  (0, 22, 3, 10)
                else
                  (0, 22, 4, 9)
              else
                (5, 9, 0, 23)
            else
              if k ≤ 21 then
                (5, 9, 3, 11)
              else
                (6, 9, 0, 24)
          else
            if k ≤ 24 then
              if k ≤ 23 then
                (6, 9, 3, 12)
              else
                (0, 25, 4, 11)
            else
              if k ≤ 25 then
                (0, 25, 5, 10)
              else
                (0, 26, 4, 12)
        else
          if k ≤ 30 then
            if k ≤ 28 then
              if k ≤ 27 then
                (0, 26, 6, 10)
              else
                (5, 12, 0, 27)
            else
              if k ≤ 29 then
                (5, 12, 6, 11)
              else
                (2, 14, 1, 18)
          else
            if k ≤ 32 then
              if k ≤ 31 then
                (2, 14, 3, 13)
              else
                (1, 19, 2, 15)
            else
              if k ≤ 33 then
                (1, 19, 4, 13)
              else
                (1, 20, 2, 16)
    else
      if k ≤ 52 then
        if k ≤ 43 then
          if k ≤ 39 then
            if k ≤ 37 then
              if k ≤ 36 then
                if k ≤ 35 then
                  (1, 20, 5, 13)
                else
                  (6, 13, 1, 21)
              else
                (6, 13, 2, 17)
            else
              if k ≤ 38 then
                (1, 22, 3, 15)
              else
                (1, 22, 4, 14)
          else
            if k ≤ 41 then
              if k ≤ 40 then
                (1, 23, 3, 16)
              else
                (1, 23, 5, 14)
            else
              if k ≤ 42 then
                (6, 14, 1, 24)
              else
                (6, 14, 3, 17)
        else
          if k ≤ 48 then
            if k ≤ 46 then
              if k ≤ 45 then
                if k ≤ 44 then
                  (5, 15, 1, 25)
                else
                  (5, 15, 4, 16)
              else
                (1, 26, 4, 17)
            else
              if k ≤ 47 then
                (1, 26, 6, 15)
              else
                (1, 27, 5, 17)
          else
            if k ≤ 50 then
              if k ≤ 49 then
                (1, 27, 6, 16)
              else
                (2, 22, 3, 19)
            else
              if k ≤ 51 then
                (2, 22, 4, 18)
              else
                (2, 23, 3, 20)
      else
        if k ≤ 61 then
          if k ≤ 57 then
            if k ≤ 55 then
              if k ≤ 54 then
                if k ≤ 53 then
                  (2, 23, 5, 18)
                else
                  (2, 24, 3, 21)
              else
                (2, 24, 6, 18)
            else
              if k ≤ 56 then
                (5, 19, 2, 25)
              else
                (5, 19, 4, 20)
          else
            if k ≤ 59 then
              if k ≤ 58 then
                (6, 19, 2, 26)
              else
                (6, 19, 4, 21)
            else
              if k ≤ 60 then
                (6, 20, 2, 27)
              else
                (6, 20, 5, 21)
        else
          if k ≤ 65 then
            if k ≤ 63 then
              if k ≤ 62 then
                (5, 22, 3, 25)
              else
                (5, 22, 4, 23)
            else
              if k ≤ 64 then
                (6, 22, 3, 26)
              else
                (6, 22, 4, 24)
          else
            if k ≤ 67 then
              if k ≤ 66 then
                (6, 23, 3, 27)
              else
                (6, 23, 5, 24)
            else
              if k ≤ 68 then
                (5, 26, 4, 27)
              else
                (5, 26, 6, 25)
  else
    if k ≤ 104 then
      if k ≤ 87 then
        if k ≤ 78 then
          if k ≤ 74 then
            if k ≤ 72 then
              if k ≤ 71 then
                if k ≤ 70 then
                  (8, 14, 7, 18)
                else
                  (8, 14, 9, 13)
              else
                (8, 15, 7, 19)
            else
              if k ≤ 73 then
                (8, 15, 10, 13)
              else
                (7, 20, 8, 16)
          else
            if k ≤ 76 then
              if k ≤ 75 then
                (7, 20, 11, 13)
              else
                (12, 13, 7, 21)
            else
              if k ≤ 77 then
                (12, 13, 8, 17)
              else
                (9, 15, 7, 22)
        else
          if k ≤ 83 then
            if k ≤ 81 then
              if k ≤ 80 then
                if k ≤ 79 then
                  (9, 15, 10, 14)
                else
                  (7, 23, 9, 16)
              else
                (7, 23, 11, 14)
            else
              if k ≤ 82 then
                (12, 14, 7, 24)
              else
                (12, 14, 9, 17)
          else
            if k ≤ 85 then
              if k ≤ 84 then
                (7, 25, 10, 16)
              else
                (7, 25, 11, 15)
            else
              if k ≤ 86 then
                (12, 15, 7, 26)
              else
                (12, 15, 10, 17)
      else
        if k ≤ 96 then
          if k ≤ 92 then
            if k ≤ 90 then
              if k ≤ 89 then
                if k ≤ 88 then
                  (7, 27, 11, 17)
                else
                  (7, 27, 12, 16)
              else
                (9, 19, 8, 22)
            else
              if k ≤ 91 then
                (9, 19, 10, 18)
              else
                (8, 23, 9, 20)
          else
            if k ≤ 94 then
              if k ≤ 93 then
                (8, 23, 11, 18)
              else
                (8, 24, 9, 21)
            else
              if k ≤ 95 then
                (8, 24, 12, 18)
              else
                (8, 25, 10, 20)
        else
          if k ≤ 100 then
            if k ≤ 98 then
              if k ≤ 97 then
                (8, 25, 11, 19)
              else
                (8, 26, 10, 21)
            else
              if k ≤ 99 then
                (8, 26, 12, 19)
              else
                (12, 20, 8, 27)
          else
            if k ≤ 102 then
              if k ≤ 101 then
                (12, 20, 11, 21)
              else
                (9, 25, 10, 23)
            else
              if k ≤ 103 then
                (9, 25, 11, 22)
              else
                (9, 26, 10, 24)
    else
      if k ≤ 122 then
        if k ≤ 113 then
          if k ≤ 109 then
            if k ≤ 107 then
              if k ≤ 106 then
                if k ≤ 105 then
                  (9, 26, 12, 22)
                else
                  (12, 23, 9, 27)
              else
                (12, 23, 11, 24)
            else
              if k ≤ 108 then
                (12, 25, 10, 27)
              else
                (12, 25, 11, 26)
          else
            if k ≤ 111 then
              if k ≤ 110 then
                (14, 19, 13, 22)
              else
                (14, 19, 15, 18)
            else
              if k ≤ 112 then
                (14, 20, 13, 23)
              else
                (14, 20, 16, 18)
        else
          if k ≤ 118 then
            if k ≤ 116 then
              if k ≤ 115 then
                if k ≤ 114 then
                  (13, 24, 14, 21)
                else
                  (13, 24, 17, 18)
              else
                (15, 20, 13, 25)
            else
              if k ≤ 117 then
                (15, 20, 16, 19)
              else
                (13, 26, 15, 21)
          else
            if k ≤ 120 then
              if k ≤ 119 then
                (13, 26, 17, 19)
              else
                (13, 27, 16, 21)
            else
              if k ≤ 121 then
                (13, 27, 17, 20)
              else
                (15, 23, 14, 25)
      else
        if k ≤ 131 then
          if k ≤ 127 then
            if k ≤ 125 then
              if k ≤ 124 then
                if k ≤ 123 then
                  (15, 23, 16, 22)
                else
                  (14, 26, 15, 24)
              else
                (14, 26, 17, 22)
            else
              if k ≤ 126 then
                (14, 27, 16, 24)
              else
                (14, 27, 17, 23)
          else
            if k ≤ 129 then
              if k ≤ 128 then
                (15, 27, 16, 26)
              else
                (15, 27, 17, 25)
            else
              if k ≤ 130 then
                (19, 23, 18, 25)
              else
                (19, 23, 20, 22)
        else
          if k ≤ 135 then
            if k ≤ 133 then
              if k ≤ 132 then
                (19, 24, 18, 26)
              else
                (19, 24, 21, 22)
            else
              if k ≤ 134 then
                (20, 24, 18, 27)
              else
                (20, 24, 21, 23)
          else
            if k ≤ 137 then
              if k ≤ 136 then
                (20, 26, 19, 27)
              else
                (20, 26, 21, 25)
            else
              if k ≤ 138 then
                (23, 26, 22, 27)
              else
                (23, 26, 24, 25)

private def certA_0_0 : List Nat := [
  0xc02d00ac0260020025008800500b00280024023001801c006c0150008024005c0070058004,
  0x3c021005001a0000037000000b0000000000000a0000037000000000dc00b003c01f007801a,
  0x2c00a007c01e00000200000020000000a0000000000003400cc0200000034008000000cc00a,
  0x20000000000000c40000000031002c01300800dd0d6c0b900f807a00d8019004404f0000031,
  0x3f0dbf2a380ad28e0077026401e007400f0144000009c000002c021005001a000c02d00ac026,
  0xd0020000000a00840140068003009800000cc0000000033003c0200000031002c00a007c01e,
  0x8000000c400b002801f00780fc36fca8e02b4a3801dc099007801d003c05100000340080000,
  0x2c010007c01e006800300b402b00980080094022001402c0000031009c00000c400b,
  0x34008000000280450048021005001a0000000000000a0000000000000000280000030000,
  0x7800000800000080000002800000d002000000340080000002804500c000000c000000d0020,
  0xdc031002c033003c020037435b02e404a01e803600ac011013c00000c800d002801f,
  0x37000000000dc00b003c01e006800300b402b000003700c4000002c033000000000dc031,
  0x8000000280000114030000003000000450048021005001a0000033000000a0000000000000a,
  0xf807900b0019013800000d8031002c0320034020000002e0000032003400a00780000080000,
  0x3fd33c0338bd92aa00aa013003f00b001f014400b00c802e000002e000003600c40cc01240aa,
  0x26000002d00ac00000b402b0098008011804300840140108013004401a000c00000d8031,
  0x13c0ec2b7808d28e00aa018801f007400f01400fd2b7c09e28e40ac21a006e007400f0000051,
  0x9801f000002d00ac00000b402b009801f002000c002801e0374a3802ec065026401e007400f,
  0x2c020036d41d02e804700d8088007801d013c0ea50780c817b00a90110036007c01d0140000,
  0x2e404401e803c007c01d013c000009801f000002d00ac00000b402b009801f00200350030031,
  0xac0000000000003002d00ac026007c00800c40270330047026c03c022001e007404e03745db,
  0xc0260094022001402d00ac00800b0009008c00000000000030026007c0000000000003002d,
  0x28029036085d02b005c02280430080000013c00c0000000000000b004001f007801a,
  0x2a0000034008000000d0020000000a010c011008401400680000000000002800000a4000,
  0x31002c00a007c01e00000200000020000000a0000034008000000d0020000000a010c02a,
  0xcc000000003700c4000000003700c400b00cc00f00800dd0d6c0b900f807a00d8019004404f,
  0x2800000dc02700000270000037002c00f007c01a000c025008800000dc031000000b,
  0x200000020000000a000004300a800000a8000010c0110084014006800000cc0000028000,
  0xc402700000270000029000003500a400000d400c00c400b0080000009c00000c400b002801f,
  0x14400000d00200000034008000000280460084014004c01a000c02600000290000029000000c,
  0x2801f00780dd34f007102a8021022001c003c04f03f4adf0278a3902b086801b801d003c000,
  0x1400000dc031009c00b00cc000000003700c4027000003700c400b00cc00f008000000c400b,
  0x13c0ec317808d2ee00aa01a003100bc00f0140000009c000009c000002c01200680030094022,
  0xa400000d400c00c400b0080000009c00000c400b002801f0374bb802ec06b026403000bc00f,
  0x280430044021005001a000c02600000290000029000000c00c4027000002700000290000035,
  0x780dd36f007702a8021022001c003c04f000004300a800000a800000d002000000340080000,
  0xdc031009c00b00cc000000003700c4027000003700c400b00cc00f008000000c400b002801f,
  0x2a0000000000000a0108011004c01f007801a000c02d00ac0260020025008800500b0000,
  0xb010c01100840140068000010802a000002a004400000000000028000010802a,
  0x2c00000d002000000340080000002804300a800000d002000000340080000002802a,
  0xd6c0b900f807a00d8019004404f0000029000003500a400000d400c00c400b002801f0078000,
  0x7801a000c02d00ac00000dc031000000b00cc000000002a000002a000001100cc00f00800dd,
  0x84014006800000b800000b800000340300000000000000a00c000000b800000b80000034012,
  0x2804500c000000d00200000034008000000280300000034008000000d0020000000a0114012,
  0xa400000d402900000350030031002c00a00780000000000002c00000d002000000340080000,
  0xf003200b800000b800000f00320034033003c020037435b02e403e01e80360064011013c000,
  0x4401f006800300b402b0020025008800000dc031000000b00cc00000c40000000031002c000,
  0x44021005001a00000270000027000000b00a80000000000002802a00000270000027000000b,
  0xa010c02a0000034008000000d0020000000a00a800000d0020000003400800000028043,
  0x3500a400000d400c00c400b002801f00000270000027000000b0000034008000000d0020
]
private def certA_0_1 : List Nat := [
  0xf401a000004f002c00000dc031009c000009c00000dc031002c033003c02000000270000029,
  0x6800300b402b000003700c40270000027002c0330000031009c000009c0d81f740ac015808a,
  0xa01180130084014006800000cc000002800000000000028000000003f000003f004000f,
  0x270000027000000b0000034008000000d0020000000a01180000000034008000000d0020,
  0x27000003700c400b00cc00f0080000009c00000a400000d402900000350030031002c00a,
  0x9c00b00cc00000c4027000002703607dd02b0056022803d0068000013c00b000003700c4027,
  0x3c000014400000d00200000034008000000280460084014004c01a000c00000dc031009c000,
  0x30031002c00a007c0dd34f007102a8033022002e003c04f03f4c5f0278bb902b086801b802f,
  0x3600c40270000027000003600c400b00c800d0080000009c00000a400000d40290000035,
  0xac00000b402b0098008002c0460084014004c01a000c00000d8031009c000009c00b00c802e,
  0x2b086801b801d003c0000144000009800000b402b000002d00ac02600200270000026000002d,
  0x9801f002003f0040037003c00b00780dd34f007102a8021022001c003c04f03f4adf0278a39,
  0x8401c01400e821780cc176c05c022803c00740000140000009801f000002d00ac00000b402b,
  0xc4020002802703e07df037035d076c056022803c007400001440ec20f809d142c05f00f0088,
  0xb800000b800000d8032003402d00ac00000d8032000000000d8032003402d00ac026007c008,
  0xc03f003c044004c01200f4010003800000d803200b800000d80320034026007c00000d8032,
  0x51000000000680fc1efc30e01f425b016408a01380350030051000c000000001a000001a,
  0xa4000000001a000001a000c03900e000c00a801100c00fe2b7c95b02f486801b808a0198035,
  0xc04401080000000000006800000680030110042004c04100a8000000001a000001a000c03a,
  0x1100130048029003002f03e085f03705dd116c05c022804e00d40000144000000001a000001a,
  0x377c0dc2b7495b01d008a01980350030051000c0000084000008401a000001a000c0460114014,
  0xc044004c03a00a801100f803003f8adf256c0bd21a006e022806600d4000014400000840f8,
  0x68000006800300f4010010403a00a8000000001a000001a000c0440000000000001a000001a,
  0x1040120108013004403800a4000000001a000001a000c03d0000000006800000680030000000,
  0x108013010401200e802a036085d02b006e02280610080000013c000000001a000001a000c044,
  0xc013225740f103e486802b806e0270066019003500840000150000000001a000001a000c044,
  0x4000c00000000068000006800301100420000000000001a000001a000c0440108013010403e,
  0x13800500dc000000001a000001a000c03c00ec036003403700d400b00fc00f00f40380038039,
  0x1e000001a000c02703750ba02ec0420104079008801b013c0cc01080aa0104079008c018,
  0x240ec1ef809d162c0590108079008801b01400ed1ef850c016409b0108079008c0180140005,
  0xb00dd176c0b9014007a0108031008c04f002400000a00000078000006800300b000000b0028,
  0x3c02a03b8adb02f486801b808a018002300000500000000006800000680030108013004402f,
  0x10800f01400fc1efc30e01f41db016408a01080230030051000c000000001a000001a000c03f,
  0x108013004402903a085e03305db017008a0108023000005000000ea1ef807d06300a90194059,
  0x1a000c02c000002100000210068000006800300b00280024046011404300500440104012,
  0x2b6c0740228060008c00c0140003000002100000210068000006800300a00000084000008401a,
  0x29f0060026c02201e401b004004f0371fdd01d009b0180079008c018013c00500840e837780cc,
  0x1a007a018004f011c04f003803000b00dd2b6c0b901a007a0180031008c04f002400000780dd,
  0xa80ee2b6c0bd21a006e0228060008c0000140000000001a000001a000c03e00bc0dd536c0b9,
  0xc022000001f00780000068000007c01e00680030098022001402d00ac00800b0028002403a,
  0x2ec03000bc079008801b013c005000001f007800000680030098000007c0000068000007c01a,
  0x68000007c01e006800300b402b0098008008800500b0000007c01e000001a000c026037523a,
  0x80000002801a000001e006800300b402b0000020000000a007c01e00000200000020000000a,
  0x800000080000002801a000001f006800300b402b00200220000020000000a00780000080000,
  0x20000000a00000200000020000000a0068000006800300b402b0000020000000a007c000,
  0x9800000b402b000002d00ac026002004300840140068003033003302a802e01e4022006c04e,
  0x2000a00780dd36f007702a8033022002e003c04f000002d00ac00000b402b0098008010c000,
  0x7c00000b402b000002d00ac026007c0080080000009801f000002d00ac00000b402b009801f,
  0xd40000144000000001a000001a000c0420000000010801300f4039004003800380280000026,
  0x144000000001a000001a000c0440108013010401200e002f03e085f03705dd116c05c022804e
]
private def certA_0_2 : List Nat := [
  0x6800000680030110042004c04100f803003f8adf256c0bd21a006e022806600d4000,
  0x1402c00a0009008c0060118021005001d004c01a000c000000001a000001a000c0440108000,
  0xb402b00980080094022001402c0000026000002d00ac026002000000b402b00980080094022,
  0xb402b00980080000034008000000d0020000000a00b402b0000034008000000d0020000000a,
  0x94022001402d00ac00800b0009008c000009800000d002000000340080000002802d00ac000,
  0x14000009800000d0020000003400800000028025008800000d0020000003400800000028026,
  0x8800501140440104012010c042004402c00000260000034008000000d0020000000a0094022,
  0x10c0790020001014000c00a80000000025008800000940220014030000000000940220000025,
  0x20001014000c010c04200a8000000002500880000094022001403a00a40ed0df828a02ec062,
  0x94022001403a00a4000000002500880000094022001403a00a40ea09f818d02ec0650108079,
  0x25008800500bc000000002500880000094022001400e0114044004800000000250088000,
  0x8800500f802f03a827e08340bb01ac04e01e400800040500038045011003000000000094022,
  0x88000008800500b000000b00280024045011004100480430108011000000000940220000025,
  0x88000008800500c002c0374adb02e406801e806000c4023013c00900000280000000,
  0x22001402c00a000900e802903a827e06340bb019404201e400800040500030043010802a,
  0x1e4008000404e004000000000220000022001402800000000088000008800500b00000000022,
  0x270071018c088004c008014001101000db207408c01c40980174008000004f033007102a805a,
  0x220013002004f003004401040ed6ef964b027007101a40880094008014001201080ed68f94cb,
  0x8c00600f803d00e00dd6eec09c01c40510220025002004f003803a00e40dd68ec09c01c4045,
  0x4000800000500374c7b02e805400400790020001013c00f000002a00a400000a8029008c000,
  0x3403700c40da4df40ac00fc03a0220013002004f002c033008000a03b833a02f42d902a0057,
  0x8801e001401001180340084014007401300f003600c80da53f40ac012c03a0220025002004f,
  0x7800500d00210000000009c01e00000270088000008801e0014000009c01e00000270088000,
  0x8c000008c006009c01e00000000094023001802700880000000025008c00000940230018022,
  0x14040036c81d0230071026005d0020000013c0cc01c40aa0168079002000101380100000000,
  0x940220014023001801b005400200b402b002002c0024000009c01e00000270088000008801e,
  0x2e000000d0084014006800000cc00000280000000033000000000cc00a003c01e0068003,
  0x37435b02e403e01e80360064011013c00000c400b002801e00000200000020000000a000002e,
  0x2a8062007c01d003c0500000027000000b004401a000c00000c802e000002e00000320034020,
  0x3200340200000031002c00a00780dd28e00bb0194099007801d003c04f03b0ade0234a38,
  0xa00c000000000000028012007801a000c0250088005008c00000c802e000002e,
  0x8000000280300000034008000000d0020000000a01140120084014006800000000000028030,
  0x7800000b800000b8000003400000d002000000340080000002804500c000000d00200000034,
  0xc400b00cc00f008000000b80cc01240aa00f807900b0019013800000d8031002c032003400a,
  0x9c00000dc00b003c01a000c025008800000dc031000000b00cc000000003700c40000000037,
  0x34008000000280450048021005001a0000033000000a0000000000000a0000037009c000,
  0x34008000000d0020000000a01140300000034008000000d0020000000a00c000000d0020,
  0xd6c056022803600440000140000009c00000dc031002c033003c00a000004300a800000a8011,
  0x22803d0068000013c00b000003700c40270000027000003700c400b00cc00f00800e81f780cc,
  0x84014004c01a000c00000dc031009c000009c00b00cc00000c4027000002703607dd02b0056,
  0x3c04f03f4adf0278a3902b086801b801d003c000014400000d0020000003400800000028046,
  0xc400b00cc00f008000000b800000d8031002c032003400a00780dd34f007102a8021022001c,
  0x22001403d00e000e00e4010003000000dc031009c00b00cc000000003700c40270000037,
  0xc3807d076c0590228042008c00c014400300000000068000006800300fc00f00bc0000000022,
  0x1100410048042004c01100a40e821780cc176c05c0228042008c0000140000000001a03f07bf,
  0x2b6c0bd21a006e0228060008c0000140000000001a000001a000c030000000000680000068003,
  0x880000080000002801e00000200000020000000a0068000007801a000c022001403a00a80ee,
  0x200000020000000a00680030000020000000a00000200000020000000a00680000068003,
  0x940220014023000002300180450110012011801d004c021005001a000c0000080000002801e,
  0x9402200000250088005008c000008c00600c000000000220000022001400000000250088000
]
private def certA_0_3 : List Nat := [
  0x13801001180000000000009402200000250088005008c000008c006011404400c00000000000,
  0x22001300200500044040036c81d0230071026005d0020000013c0cc01c40aa01680790020001,
  0x1dc0aa016807900200010140010000000000880000088005010c04203b5a3e532c09c01c4063,
  0x532d38a01dc0630220013002005100440ec5ef80ad0b64077026005d002000001400ed5ef970c,
  0x374c7b02e805400400790020001013c00f000002a000002a008c000008c006010c0fc5efc0dd,
  0x4df40ac00fc03a0220013002004f002c033008000a03b833a02f42d902a005700400080000050,
  0x8801e001403c00d803200b8000009c01e00000270088000008801e001402e003403700c40da,
  0x98001014000d00980db37f40b900b807a009801b004c04f0014000009c01e00000270088000,
  0x130026000004f03750fb02e805400b80790098001013c00f00b80ec19f80cb182804800b8079,
  0x680db2bf40b900b807a009800f001c04f000800300dc036009c00b00f00dd196409c02a0057,
  0x84013013c0060000000006c015000803300c8031008000a007c01e0000000008c000008c006,
  0x174034009800001400dd45ec0ba016803401e4026000404f0040028036cdfd02e403401e8026,
  0x19803401e4026001c0500008044004c01200e403800a400c00f402f00380ee1ce80bd19640a8,
  0x9402200140230018000000001b0054002010403a00a801100f8030000001d03b0bfe032cb0a,
  0x280000000033000000000cc00a003c01f006800300b402b002002c002401c0054002005c007,
  0xc400b002801f00000200000020000000a00000270000027000000b0084014006800000cc000,
  0x140000009c000009c000002c01200680030000031009c000009c00000c400b0080000009c000,
  0xc400b002801f0374bb802ec06b026403000bc00f013c0ec317808d2ee00aa01a003100bc00f,
  0xa004401f006800300b402b002002c0000031009c000009c00000c400b0080000009c000,
  0x34008000000280430044021005001a0000000000000a00a80000000000002802a0000000,
  0x34008000000d0020000000a010c02a0000034008000000d0020000000a00a800000d0020,
  0x3c02000000270000029000003500a400000d400c00c400b002801f00000270000027000000b,
  0xb402b000003700c40270000027002c033000000000dc031009c000009c00000dc031002c033,
  0x84014006800000cc00000280000000000002800000dc02700000270000037002c00f0068003,
  0x2804300a800000d002000000340080000002802a0000034008000000d0020000000a010c011,
  0x27000003700c400b00cc00f0028000010c02a000002a004400000d002000000340080000,
  0xdc031009c000009c00000dc031002c033003c02003a07de033035b015808a00d80110000050,
  0x3744d902700a8015c0400050000013c000009c0d81f740ac015808a00f401a000004f002c000,
  0x34008000000d0020000000a011802100500130068003000003700c40270000027002c033,
  0x2801f0374d3c01c40aa00cc08800b800f013c0fd317c09e2ee40ac21a006e00bc00f0000051,
  0x9c000009c00000dc031002c033003c02000000270000029000003500a400000d400c00c400b,
  0x2001a000001a000c03f003c03d004000e000003700c40270000027002c033000000000dc031,
  0x1a30059026c04e01e403500a80500020000007c00000ac00000ac01f0020000000002b000002b,
  0x22804e00d40000144000007c000006800303b07be027470b016404e01e403400b405003b47be,
  0x198035000005100000000068000006800301100130048029003002f03e085f03705dd116c05c,
  0xc04100e802a00000000068000006800300e802a004403e00c00fe2b7c95b02f486801b808a,
  0x2a2c07e22740ba136406001180140034052000c01100f4039004003800a4000000001a000001a,
  0x3744d902700a801740460050000013c000000001a000001a000c03a00a8000000001a043cdc0,
  0x20045011004100480430108011011801d004c021005001a000c00000e802a000001100f4039,
  0xac00800b000000b000900a80ed63f980a02b0068018408800940140140000000002b000002b,
  0xb402b000002d00ac00800b000000b0009010c04200a8000000000000b402b000002d,
  0x48040036c81d0230071026005d0020000013c0cc01c40aa0168079002000101380100118000,
  0x200010140010000000000ac00000ac008011404403b5bbe592c09c01c406902200250020050,
  0x220025002005100480ec5ef80ad0b64077026005d002000001400ed5ef970c01dc0aa0168079,
  0x400790020001013c00f0000030000003000b000000b000901140fc5efc0dd592d50a01dc069,
  0x220025002004f0034033008000a03b833a02f42d902a0057004000800000500374c7b02e8054,
  0xd8031009c00000b801f000002e00ac00000ac01f0020027002c03c00c80da53f40ac012c03a,
  0x2800f006800300b402b002002c0024015000800000b801f000002e00ac00000ac01f0020037,
  0xd0020000000a010c0110084014006800000cc00000280000000000002800000cc0000000033,
  0xd002000000340080000002804300a800000d002000000340080000002802a00000340080000
]
private def certA_0_4 : List Nat := [
  0x140000009c00000dc031002c033003c00a00000200000020000000a010c02a000002a0044000,
  0x3700c40270000027000003700c400b00cc00f00800e81f780cc0d6c05602280360044000,
  0xcc0dd136409c02a00570100014000004f000002703607dd02b0056022803d0068000013c00b,
  0x98001013c00f007c0db2bf40b900b807a009800f001c04f000c00000dc031009c000009c00b,
  0x28037009c000009c00b03b86ba02f465902a005700b8026000005003750fb02e805400b8079,
  0x2f465902a005d00d00260000050037517b02e805a00d00790098001013c010000003300c4020,
  0x10804100a800000a801101100300048040037517b02e806c00d00790098007013c01303b873a,
  0xd0020000000a011801d004c021005001a000c02d00ac00800b0009000000000680000068003,
  0x404f003c000010c02a000002a004400000d002000000340080000002804600000340080000,
  0xdc0270000027002c0ee0ce80bd0b640a8015c010002000001400dd31ec0ba015001001e4008,
  0x19640a8015c02e009800001400dd43ec0ba015002e01e4026000404f003c00000cc031008000a,
  0x4000000cc032008000a007c00000cc0320080000008000a006800300f002e00340ee1ae80bd,
  0xf402f00380ee1ce80bd19640a80174034009800001400dd45ec0ba016803401e4026000404f,
  0x1400dd43ec0ba015002e01e4026000404f003c000000001a000c02a000002a000001100ac008,
  0x9c0ec13f80cb122803c00700790050001014000b00000ee1ae80bd19640a8015c02e0098000,
  0x5c00700dc0dd136409c02a00570100014000004f0374f7b02e805400700790050001013c00f,
  0x25f40b9007007a005000f001c04f000800300f003603697fd02b004b01000880094014013c00d,
  0x36f007702a8021022001c003c04f000002e009800000b802b000002b0098008008401400680db,
  0x2e009801f000002e00ac00000ac026007c0080070015000803300c8031008000a00780dd,
  0x1c04f000c015000802d00b000900ac008000002e009801f000002e00ac00000ac026007c008,
  0x3300c40200000020002801a000c00000cc031008000a00780db25f40b9007007a005000f,
  0xc02c002403c00d802e00340260330034026c02d0220021007004e000003300c4020002801e,
  0x98001013c01000000000054002007c01e000001a036c97d02e401c01e8014003c007013c002,
  0x1e4014000404f004000003b873a02f465902a005d00d00260000050037517b02e805a00d0079,
  0x1c050000801100e402900300ee16e80bd13640a80174022005000001400dd3fec0ba0168022,
  0x2100680030118045010c01401100410048042007401303b0a7e032c98a018002201e4014,
  0xa8000000001a000c03003b459e136009c02a406801840310050050002400000840030000021,
  0xa00090070017001c04201000dd3fec0ba01b002201e4014001c04f004c0150008022001403a,
  0x5ff40ac01440460220025005004f0038017001c00000a000000b00090000028000002c000002c,
  0x3d00e002f000002f003802c002400000bc028000002f00b000000b0028002403d00e00da,
  0x1e4014000404f003c02703b04fe032c48a00f001c01e40140004050002c000000001a000c028,
  0x7007900500070140002002803703744d902700a8015c0400050000013c0dd3dec0ba015001c,
  0x430000034000004300d001400cc03100000ea25f80ad0d30039
]
private def certA_0 : List (List Nat) := [
  certA_0_0, certA_0_1, certA_0_2, certA_0_3, certA_0_4
]

private def certA_1_0 : List Nat := [
  0x5003d00ec038003803900d400c00f003600c800d00dc031002c033002803f0064010006000f,
  0x7400000740000008046004c000000000000080090000000000000000080250014006,
  0x1004300a800000000000008043004400000000250000025001400000000000008046,
  0x11800000000000010013000001e00000000000000000801e001402100000000068002000c000,
  0xc4020013800000000000008028001800900ec00000000000008043010800000000000008011,
  0x84000007c00300b4008005002f03745db02e405001e804200c4023013c0cc014009b010c088,
  0x20084000000c0000000000000800000840000084000000c02d0000021007c000,
  0xec00000f403b003802300880040094005001803500000000000002011800000740000008013,
  0x177808d12e00aa011001f005c0030140000006c000000001b000803d000001b0000000006c002,
  0x21000001e000c025001401400f403b003802903745db02e404401e803c007c01d013c0ec,
  0x4c000000000000080210000003000000000000020000021000002100000030094000008401e,
  0x1e804800c402f01400000000000000802d002000900ec00000000000008046000001d0000002,
  0x804300e802a000003a00a800000000000008043004401400bc0ed177845b02e4050,
  0x14c0360144000000002500000250014045005001200f40000000000000800000000000008000,
  0x114043005004100e802a0000000000000300e802a004403e03e17df03714dd4d6c0740228066,
  0xec0380038045011004100480460108013010c01400440390000045010c00000000000000002,
  0x11c04f000003e00ec0dd536c0b901a007a018004f011c04f003800000f4038000003b000003d,
  0xf403b00e000e00e80e85f780cc536c0740228060011c03601400dd536c0b901b807a018005b,
  0xc0000000000001402a00a400000000250000025001402a00a400000000000008006010c014,
  0xb4008002403b000000000000020118042000001d0000002004c043000000000000020084000,
  0x802a00a40000018043005002f03b45de116c0b9014007a012003100bc05000000000000002,
  0x1140430050041004803d00e00000000000000c04300000000000002000002a00a40000000000,
  0x4d6c0740228066014c03601440ed537935b02e406e01e8066016c053014000001180440108013,
  0x802a00a40000000000000802a00a40000018045010c014010403e03e17df03714dd,
  0xc00800ec00e000002a00a40000000000000802a00a40000018045010c00000000000008000,
  0x3b035e02342b802a804a00ac00b000c050000001c006800200d400000e4035003002b001c01f,
  0x4404f033004a026c037022002b003804e03b06de023463802a804a00ac029000c0500000039,
  0x20050000001c000802c00ac00700e4035003002f00b400900b80dd0d6c0b9012807a00d802b,
  0x800600d40000000000000000200b002b000001c03b557e54280ac01280370220025,
  0x11403d013c00c00f4000000000000080000000000000000200500390000000000000200a4000,
  0x14804a00d80500375bfb02e807201480790128037013c01400e4038036d87d02e405201e804a,
  0x11804403b95d902f42b8026c06f01a804a000c050004c04500f801203b963a02f55d902a0075,
  0x6c01a000803b000003d00ec00e008800400780030014035003003c00c800d00000000000002,
  0x157808d12e00aa00f8019005c003014000000f40ec0d7808d0ae00aa00f8019002c0030140000,
  0xa40250018027037435b02e403e01e80360064011013c0cc00f809b00dc088006400e01380ec,
  0x88000006c0ed4ff938a02b003e00dc088004c0080140000006c002008c022001003d00ec00e,
  0x801400f40000000000000802f00000000000002002403b000000000000000008023,
  0x1d404600f803601400dd69ec0ba01c804601e403e00dc04f0050039000000000000020000000,
  0x4804601080ee51640bd0ae009b01bc06400f80030140013010c03a00440ee52e80bd51640a8,
  0xf4038000003e00ec00000f403b00e000e011404401040da75f40ac01a4064022004900f804f,
  0x2a80a5f036c35d02302b800f801f002c00301480000068002000c00600ec00e00d400c000003e,
  0x3e4a9f29780cc0d6c03e01e8036007c01101440e92a78a5d02b003e01e8037007c00e014010a,
  0x33035b012807a00d8031004405103a4c1e2f740ac012807a00dc031003805000000030024029,
  0x6400b000c05003b431e0b6009c02a403e00dc01900200500000002009400500bc0f9307cbde,
  0x6fec0ba01c805201e404a00dc04f005003d00000000000002009c02503b035e02342b802a803e,
  0xe4000000000000080290000006011403e00480ee58e80bd57640a801d4052012803601400dd,
  0xe801103b94ba02f545902a0075011803e00d80500375a7b02e8072011807900f8037013c014,
  0xf40380000000000000200ec00e011804203b945902f42b8026c06f019003e000c050004c043,
  0x18034005002b009801f00200220078005009001c001c01b001001a000800300000000000002,
  0xe007900b000d013800d00ac0000000025008c000009402300180000000025008c0000094023
]
private def certA_1_1 : List Nat := [
  0x880da55f40bb013003901e402c003404f000000000940230000025008c00600b80cc01240aa,
  0xac01f002000000ac00000ac01f0020025008c006009c0cc00f40aa00e0079006800d013800b,
  0x1a7865902ec0490260038009800d014000d03693fd02ec04000e4079006800d013c00000ac000,
  0x2f432802a804c00e4026003405000000000088000008801e001402d00b000900b802b00200ed,
  0xf000d00d400c009c02200140ed14784d902ec03d0260038005000d014000b03b8659,
  0xc05003b84d902f432802a804000e401400340500000029000002900940230018039000003c,
  0x18046004c0240070007006c004006800200d0021005002003b035e02342b802a8038003400b,
  0x940220000025008800500b0009008c000000002b000002b009800800940220014023,
  0x22001403900300000000025008800000940220014000000002500880000094022001402c,
  0x7400f0018051000002200000220014037002c00000000220000022001403900a40000000022,
  0x537808d28e00aa01b805b010400f0140000009c022000002200140f8357c0db2b7409c28e406e,
  0x1c40aa0084088007000f013c00000940220000025008800500a80230000023001801101180ec,
  0xac00800000000088000008800501140440104000000002200000220014012010c0420374d3c,
  0x1800000000220000022001400000000250088000009402200140230000023001802d00b0009,
  0x88005036cafd02e402e01e8026003c007013c00000a00db37f40b900d007a0098021004c04f,
  0x2b000002b0020000000002d00ac00000b402b002002c000002c0024025008c0060070007,
  0x3c007013c00000dc02700000270000037002c02b002000000dc02700000270000037002c000,
  0x10c0420044046007401300680db25f40b9007007a005000f001c04f036cafd02e402e01e8026,
  0x1003d003800000000000010039000000000000040000000000000500e400c01140440104012,
  0x188043010400f01400000000000001003700d400b00e400c0000000000000400f80000000000,
  0xa802903b05de02344b802a8044007c017000c0500000023001000600e80ec537808d28e00aa,
  0x1003a0000000000000500e400c01140440104012010c0420000000008c000008c004,
  0x3004501100410000000000000400f80000000000001003d00380000000000001403a00e4000,
  0x2a00a400000a8029000000600e80390000000000000400e800000a800000a80000018039,
  0x3c050000002a0094023001802200140ed68f94cb0270071018c088004c00801400040044046,
  0x1c012010c04203b0d3e0328acb01c40630220016002405003b0d3e0328acb01c4063022001c,
  0x328c4b01c4069022002800240500000000000000403b5bbe592c09c01c406902200250020050,
  0x375a3b02700710114088004c008013c00400e8000000000000140390030045011004103b0d3e,
  0x4c00000a8029000002a00a4000001803a00e40ec34f80ca172c071011408800580090140000,
  0xa400000a400000e400c000001b0000023006c0040018045011004100480430108011011801d,
  0x50050000001b0010009000001b0374a7c018009b0088079005400a013c000006c0040000039,
  0x2c007000700c00dd40600bb01b409901a0031005c04f03b459e136009c02a40680184031,
  0x28e00aa0188043010400f0140000006c000000001b001003700d400b00e400c000001c000002c,
  0x1002a00a40ec177808d12e00aa011001f005c0030140000008c01b001000600e80ec537808d,
  0x1002a000001b0000023006c0040018045011004100480430108000006c000008c000008c01b,
  0x1b0374bfc019809b0088079005400a013c000006c00400a8000006c000008c000008c01b,
  0x8c01b001000601140440104000006c000000001b001003e000001b0000000006c00400f400e,
  0x3003c00d800d00dc00b00740000000000001402a00000300000030000000900a8000006c000,
  0x1b0000000006c00400e4000006c000000001b0010035000001b0000000006c00400e4035,
  0x1bc06a01280030140000006c000000001b00100ed58795d802700a901b8067016c04a0140012,
  0x1b001003a00d400c03b549e516009c02a406e018405b00f805000440ee57640bd0ae009b,
  0x537808d28e00aa01b805b010400f01400ee51640bd0ae009b01bc06400f80030140000006c000,
  0x230000023006c00400e400c00a80d92a7407c02a8070018c01f002c04f001801101180ec,
  0x2a807001a4031002c04f0024012010c042000001b00000230000023006c00400e8029000001b,
  0xe800000a800000a8000001803900300450110041000003e00bc00000f400e00c00d9307407c,
  0x1bc038000c050004c00000f803d00e000000f800000f4038003803a00e400000a80290000006,
  0x13c00b00e80ee5e7009d52a407b01dc063010c038014000c004404603b979c02742b8022c077,
  0xa802903b8d9c0274aa901ec077018c01f003805000180350375fbb0270077018c08800f4038,
  0x13c038014000e004804301080dd5ef007702a8045022004000e404f000000000680000068002,
  0x1a000803b037613b027007701a40880124038013c00d00f80ee5e7009d58a407b01dc069
]
private def certA_1_2 : List Nat := [
  0x23001801b001001a0008045011004103757bc01dc0aa01440880130039013c000000001a,
  0x22001402a0374d3c01c40aa0084088007000f013c00000940220000025008800500a8023,
  0x20050001003a0000000000000400e400c006800000e8039000003a000003900300000000022,
  0x1003a00e40ec34f80ca172c07101140880058009014000003b17be02b538a01dc0450220013,
  0x600e8039000001b0000000006c00400e8000006c000000001b001003900300000000000,
  0x5003d00ec038003803900d400c00f003600c800d00dc031002c033000002a00a400000a8029,
  0x1a000001a0008005008402003742b802ec03b026400c002c003013c0000068002000c034,
  0x801e0000000000000200000000000002007800500840200000000000001a000001a0008000,
  0x801e001402100800dd0ae00bb00ec099003000b000c04f000001a000800300d00000000000,
  0x18c04300ec04f004404603742b802300aa01d806f00ec003013c013000001e00000000000000,
  0x13800000800000080000000c028001800900ec0000000000000804301080d9527407c02a8076,
  0x802d0020034005002f03745db02e405001e804200c4023013c0cc014009b010c08800c4020,
  0x4c000000000000080210080000000c034000000000000020000000000000200b40000000000,
  0x200230088004009400500180350000000000000201180dd0ae008c02a807601bc03b000c04f,
  0x177808d12e00aa011001f005c0030140000006c000000001b0008000006c000000001b0008026,
  0x2009400500d001400f403b003802903745db02e404401e803c007c01d013c0ec,
  0xec003013c013000000000000020084020000000300d00000000000000800000000000008025,
  0xc402f01400000000000000802d002000900ec0000000000000804603742b802300aa01d806f,
  0x210080000000c03400000000094000009400500d001400bc0ed177845b02e405001e8048,
  0x14c03c0140000008402000000210080000000c04500d0014004803d000002000000200000003,
  0xd0014010403a00a800000000230000023001003a00a801100f80ee7f7007d4d6c0740228066,
  0x11004100480460108013010c034005001100e400000000000008045010c00000d00000114043,
  0x1e8060016c047013c000008402000000210080000000c000008402000000210080000000c045,
  0xc04300d001400f403b00e000e00e80dc7f74074026c06001e404700f004f03754db02e406e,
  0x84020000000000680000068002008402003742b802ec03b026400c002c003013c0000068002,
  0x2300aa01d806f00ec003013c013010c000000000000080210080000000c03400000000000002,
  0x12003100bc0500000000000000200b4008002403b000002000000200000003011804203742b8,
  0x80000000c0340000021008000000840200000003010c034005002f03b45de116c0b9014007a,
  0x8402000000210080000000c045010c0340050041004803d00e0000000000000140430000021,
  0x80210080000000c045010c034005004100f80ee7f7007d4d6c0740228066014c03c0140000,
  0x1d806f00ec003013c013011404300000210080000000c03400000210080000000001a000001a,
  0x680030070002009800500ac007002003b003800000000000008046011004203742b802300aa,
  0x42c50003b82d802740b9012803c00e802b00200520000020007c01e00000200068000007c01e,
  0xf002b0074050033004a026c03d022002b006804e03b035e02342b802a804a00ac00b000c050,
  0xd400c00bc02d002402e03b06de023463802a804a00ac029000c05003b435e076c0b9012807a,
  0x8c00400a40000000000000800600d40000000000000800000d0000000000000080340050039,
  0x11403d013c00c00f40000000000001403a00000200000020000000300440390000000008c000,
  0x14804a000c05103756fc01b009b0148079012c03a013c01300e4038036d87d02e405201e804a,
  0x340000046011404300d0014010804100e8011011003e00480ff58e80ce57640ac0ae006f,
  0x70007008001a000001e00680030094023001801b0008022001000500d400c00000460114043,
  0x8001a000001e0068003009001c001c02900940230000000009001c001c02000780000000024,
  0x3302d8026c03f00e8019002005000000200078000008001a000001e006800300000200078000,
  0x3b055e02344b802a803e0064017000c05003b035e02342b802a803e006400b000c05003a451e,
  0x680030000020000002000680000068003009001c001c01b0008023008800400a40250018027,
  0x26400c002c003013c003006c0da4df40ac00fc03a0220013002004f000002000000200068000,
  0x8042004c011008c0220000000009001c001c0200000000009001c001c02003742b802ec03b,
  0xd000000000000008034005003a00a80cc01b809b0184088016c044013800000740000074000,
  0xae009b01bc06400f80030140000007400000740000008042004c03a00a800000000000008000,
  0xc04f000c01b03741ba02b003f00e80880058009013c0020000000000000201080ee51640bd,
  0x9001c001c020000002400700000000024007000700800dd0ae00bb00ec099003000b
]
private def certA_1_3 : List Nat := [
  0x11807900fc03a013c01300e80ed29f83cc018009b011807900fc03a014001100e4000009001c,
  0x8c006006c0020088004001404203b945902f42b8026c06f019003e000c05003756fc01b009b,
  0x64008014000000a802900000200078000008001a000001e006800300a802900940230000025,
  0xf8019005c00301400ec0d7808d0ae00aa00f8019002c00301400e914780cc0b6009b00fc03a,
  0x104000011804300000340000046010c034005001200a80290094006009c0ec157808d12e00aa,
  0x4802a00a40000000000000804601140430000034000000000000020118045010c0340050044,
  0xdc0310000046011404300000340000046011404300d00140110041000002000000200000003,
  0x74000007400000080450110012011801300d001400e4038003003d00ec00e00f003600c800d,
  0x2b4a3801ac0990108041003c050000000301140440375a9802ec0730264068013c041013c000,
  0x264042010400f0144000000c0460375a9802ec073026406e016c041013c000008402003b9e1c,
  0x26400c002c003013c0000068002000c03400000000000002008402003f0d3f2a380ad28e0071,
  0x3742b802300aa01d806f00ec003013c013000001f0000000007c008008402003742b802ec03b,
  0xa000900180000000000000802003f0d3f2a380ad28e00710264042010400f0144000000c046,
  0x940000094005011801300d001400a40cc013c0aa011007900c801f0138000009c0000094005,
  0x2100800000084020000000301180dd6a600bb01cc09901b805b010404f00000270000027,
  0x9c02500000250078005008402003742b802ec03b026400c002c003013c0000068002000c034,
  0x4403900e00000000000000804603742b802300aa01d806f00ec003013c01300000270078000,
  0x3754db02e406e01e8060016c047013c00000d00000118045010c034005004401080130104012,
  0x80000008402000000030118042004c04300d001400e80dd536c0b901a007a018004f011c04f,
  0x84020000000300d00000000000000804601080dd6a600bb01cc09901b805b010404f0000021,
  0xec0000000000000804601080dd0ae008c02a807601bc03b000c04f004c04300000000000002,
  0x1c0000000007000200e40000070000000001c000800000e400c00b002b001c02d0020009,
  0x3002f03b45de116c0b9014007a012003100bc05003b075e023463802a805000c4029000c050,
  0x80460375a9802ec073026406e016c041013c000009c000009c0000014046004c0340050039,
  0x3742b802300aa01d806f00ec003013c013000000000000020084020000000300d00000000000,
  0x2344b802a8044007c017000c050000002000000200000003008c004001800000000000008046,
  0x9c02500000250014034000002700000270094000000000000080250014034005002903b05de,
  0x11c04f00000340000046010c0340050042004c01100e400000800000080000000c000009c000,
  0x300d0000008402000000210080000000c04300d001400e80dd536c0b901b807a018005b,
  0x13c0000000000000802500140280024006003003d000002000000200000003010c0000084020,
  0x114034005001200a40da63f40bb014804501e4032007c04f037633a02b00530120088007801d,
  0xe802a004403e03b9fdd76b0074026c06601e405301200500000027000002700940000094005,
  0x200d000000000000008045010c034005004100e802a00000450000034000004500d0014,
  0x140000000000000080450104012010c034005001100e40380000000000000201140430000000,
  0x8000000840200000003011404300d0014010401200e80ee857009d78ac0740180079014c048,
  0x80270000005011404300d0014010403e03b9fdd76b0074026c06601e405301200500000021,
  0xae008c02a807601bc03b000c04f004c045010c0000084020000000300d0000009c0000000000,
  0x1f0068003009001b001001c000802b001c00800ec00e00000000000002011804401080dd,
  0x26c04b00e802b002005003a469e03304d8026c04b010002b00500500000020007c000008001a,
  0x23463802a804a00ac029000c05003b035e02342b802a804a00ac00b000c05003a469e03302d8,
  0x80060000000000000200000340000000000000200d001400e400c00bc02d002402e03b06de,
  0x1403a0000020000002000000030044039000002700000270094000009400500a40000000000,
  0x1e404b00e804f004c03900e00cc014809b012c0880114040013800c00f4000009c000009c000,
  0x10403a004404400f801203fd63a03395d902b02b801bc052012800301440dd5bf006c026c052,
  0x5003d00e000e00e400c00f003600c80000118045010c00000d00000118045010c0340050042,
  0x740000074000000802100800000074000007401a000001a00080210080000000c046004c034,
  0x2a380ad28e00710264042010400f0144000000c0460375a9802ec073026406e016c041013c000,
  0x3742b802ec03b026400c002c003013c0000068002000c03400000000000002008402003f0d3f,
  0x1404603742b802300aa01d806f00ec003013c01300000270078000009c00000780050084020,
  0x13c0cc014009b010c08800c4020013800000b800000b400800a00060024000009c000009c000
]
private def certA_1_4 : List Nat := [
  0x13c00000b800000b802d000002d0020046004c034005002f03745db02e405001e804200c4023,
  0x3000b000c04f000001a000800300d0000000000000080460375a9802ec073026406e016c041,
  0x2a807601bc03b000c04f004c000009c01e0000027000001e001402100800dd0ae00bb00ec099,
  0x1b0000000006c00200980080094022001402300100060000000000000201180dd0ae008c,
  0x6c002008001e000001b000001a000001b00680020080003009c000006c000000001b000802e,
  0x14046004c034005003d003802903b05de02344b802a8044007c017000c050000001b0000000,
  0xd0000000000000080460375a9802ec073026406e016c041013c000009c000009c0250000025,
  0x270094000009401e001402100800dd0ae00bb00ec099003000b000c04f000001a0008003,
  0x1402c001c0090000000000000201180dd0ae008c02a807601bc03b000c04f004c000009c01e,
  0x9400500d001400bc0ec1d7808d18e00aa014003100a40030140000009c000009c0250000025,
  0x14000009c000009c02500000250014034000002700000000000002009c02500000000000002,
  0xd000000740000074000000804601140340050044004c01200f4000009c000009c0250000025,
  0x11400000d00000114034005003a00a801100f80ed537935b02e406e01e8066016c0530140000,
  0x8045010c0000000000000803400000000000002011404300d0014010403a00a8000,
  0xc00000f4038000000000f4038003804501100410048046010c0340050042004c01100e4000,
  0x800dd0ae00bb00ec099003000b000c04f000001a000800300d0000008402000000210080000,
  0xd001400f4038003803a03754db02e406e01e8060016c047013c000007400000740000008021,
  0x1080dd6a600bb01cc09901b805b010404f00000210080000008402000000030118042004c043,
  0x2a807601bc03b000c04f004c043000000000000020084020000000300d000000000000008046,
  0xc4029000c05000000270000027000000500b000700240000000000000804601080dd0ae008c,
  0x500d0000009c000009c00000000000008005010c034005002f03b075e023463802a8050,
  0x11404300d00140110042004c041004803d00e0000009c000009c000001404300000270000027,
  0x5004100f80ed537935b02e406e01e8066016c053014000000d0000007400000740000008046,
  0x375a9802ec073026406e016c041013c0000074000007400000080460110042004c045010c034,
  0xae008c02a807601bc03b000c04f004c045010c000009c000009c000001403400000460110042,
  0xa402300180dd68ec09c017c0450220013000804f001000c00000000000002011804401080dd,
  0x200b402b002002f00b00090375bbb027005f01440880094002013c00700380250088005,
  0xf40ec20f80ca1d2c05f014408800a000301400dd4ae80ac017c054022003300b804f0000000,
  0x14000000d0033000003400000330028046005001d033006c026c05f0220007000804e0008013,
  0x11003e0048040037427a02b006c017c0880028003013c0ed35f8c8c01d009b01b0079017c054,
  0x8401c013c00000c002f000003000bc0000024042010403a00a80000000000000803a00a8011,
  0x94002013c007003803903b083e03285cb017c0450220016000c05003752ba02b005f0150088,
  0x33006c026c05f0220007000804e000801300b402b002002f00b00090375bbb027005f0144088,
  0x13c0ed35f8c8c01d009b01b0079017c054014000000d0033000003400000330028046005001d,
  0x10403e00c00000000000000803e00c0012010803a0044040037427a02b006c017c0880028003,
  0x220028000c05003752ba02b005f015008800cc02e013c00000a8029000002a00a40000018044,
  0xc01d033006c026c05f0220007000804e0008046005001300f403803b083e032874b017c051,
  0x601140440104012010c04200e800000000000010045011004100480430108011008401a,
  0x17c054004004f000002a00a400000a802900000060114044010403e000002a00a400000a8029,
  0x3230074026c06c01e405f0150050037427a02b006c017c0880028003013c0dd31e00ac01b008a,
  0x1b0000000006c002008c02200100250014006011004100f8012010803a004404003b4d7e,
  0x1002a00a40ed4af90ca02b005f0150088007801d01400dd12e00bb011c0990078017000c04f,
  0x88005008c000006c000000001b000800000c002f000003000bc02c000002c0024024001c023,
  0x220016000c04f03752ba02b005f0150088008401c013c00000c002f000003000bc0000024025,
  0x2b005f015008800c002f01400000000000000802d0020028002402a00a40dd20f005f02a8021,
  0x220028000c04f0000000000000200b00000070000000001c000802c001c03000bc0ed4af924a,
  0x20118045010c000000000000000020118045010c01400c002f00a00dd20f005f02a8033,
  0x11801d004c0340084014008001a000c0dd5aec09c01640390220007000804f000800a0000000,
  0x18043010800000000430108011009c02200140dd66ec09c016403f0220013000804f001000b,
  0xac0020140008003403703b07be032854b016403f0220016000c050000002a000002a0094023
]
private def certA_1_5 : List Nat := [
  0x1002b0375b3b0270059012c0880094002013c00700b80ee1e7009d1aa407b016404b,
  0x60017000c04f00000220010005006401000f003603747bc01640aa00b408800a0003013c000,
  0x1002703747bc01640aa006c0880058003013c00000880000088004009c0dd12e00bb0104099,
  0x220000022001002703744b802ec0410264018005c003013c000008800400140000000000,
  0x3756b802ec071026405a0164039013c0100118000009c0dd1ef005902a801b0220016000c04f,
  0x1c4063022001c003c050000002200140ec68f94cd018c09b017c088004c00201400040044040,
  0xa800000a80000018012010c04203b0abe027484b018c05f0220016000c05003b0d3e0328acb,
  0x3f17bf5c380ad5ae0077026405a01640390144010000002a000002a000000601140440104000,
  0x220016000c05000000ec5ef80ad4e280770114088004c008014000400e800c00440460100013,
  0x2a00000060114044010400000a800000a80000018012010c04203b083e03285cb017c045,
  0x14a407b016403f00640020140005002c03303b07be032834b0164039022000a000c050000002a,
  0x4002900940230018035003002203759bb027005900fc088004c002013c004009c0ee1e7009d,
  0x80000000c03c00c80dd72e80bb016805901e4052012c04f0000000000000200ec00e0034019,
  0x13c00700340000000000000802003747bc01640aa003c0880028003013c00000680000068002,
  0x4403c00c80ec1ef80ca1b2c059012c08800a000301400000375b3b0270059012c0880094002,
  0x440390375cba02ec05a0164079011803f013c0100000000000000200e802a000003a00a8000,
  0x1000dd5bf006c026c04601e403f00e804f004c03a03b4a7e0f30060026c04601e403f00e8050,
  0x2a801b0220016000c04f0000000000000200a80290000000000000200a802900940230018042,
  0x94002013c00700b80ee1e7009d1aa407b016404b00ac0020140008003403700c40dd1ef0059,
  0x6800000680020080000000c019004002f00b402c002403b003802b0375b3b0270059012c088,
  0xf8030000003e00c000000480000000000000802003747bc01640aa003c0880028003013c000,
  0x26c05201e404b00e8050004803d0375cba02ec05a0164079014804b013c01000000000000002,
  0xc04f0000000000000200e40380330052026c04b0220045010004e003003e03b4bfe0f30066,
  0x1001e001401a0008003011801300d0014006401000f003600c80dd1ef005902a802d0220028,
  0x802100800dd0ae00bb00ec099003000b000c04f00000220000022006c004009c000008801b,
  0x2300000230018027000002700880000000025008c00000940230018022001401b001001a,
  0xc04f00000220010005007401a036c97d02e401c01e8014003c007013c000009c0220014000,
  0x3747bc01640aa006c0880058003013c00000880000088004009c0dd12e00bb01040990060017,
  0x7c00800880040078005008402003747bc01640aa003c0880028003013c00000000000010027,
  0x1802703744b802ec0410264018005c003013c000007401b000001d000001b000802e0000026,
  0xc04f000001d000001d0000002008c022000001d006c0000074000006c002008c0220010025,
  0x1d0000002009801f002002700780000074000007400000080dd1ef005902a801b0220016,
  0x1b805b0164050000001d000001d000000200b8026007c00000740000074000000802e000001d,
  0x801200e80ed21f87c902ec07302600620164043014000c004404603b487e1f200bb01cc099,
  0x21f87c902ec0730260068016404f014000e004804301080000000000000804501100000000000,
  0xe80390000000000000200e800000000000008039003004501100410000000000000200f80ed,
  0x20027000002e0000026007c00800780050068002000c0340000021008000000840200000003,
  0x9801f0020022001001e001402100800dd0ae00bb00ec099003000b000c04f000002e000001f,
  0x3744b802ec0410264018005c003013c000006c000000001b000802e000001b0000000006c002,
  0xc04f00000000000002008c022000002e007c00000b8000007c008008c02200100250018027,
  0xf400e009801f0020027007800000b801f000002e000001f00200dd1ef005902a801b0220016,
  0xe40000000039003002e009801f000003d000000000f400e00b80000000000000803d0000000,
  0x1d8063010c03b013c00c004404603742b802300aa01d806f00ec003013c01300000000000002,
  0x1a404f00ec04f0038012010c0420000000000000200f4000000003d003803a036549d01f00aa,
  0x300e800000000000008039003004501100410000000000000200f80d9587407c02a8076,
  0x220013000804f001000c000003e00f4038000003e000003d00e000e00e803900000200000020,
  0x200000340000000000000200d0014009c025008800500a402300180dd68ec09c017c045,
  0x3b083e03285cb017c0450220016000c050000000000d00000000000000803400500270000000,
  0x802e00b402b002002f00b00090375bbb027005f01440880094002013c0070038039,
  0x804e000801300f403803b083e032874b017c0510220028000c0500000000000000200b8000
]
private def certA_1_6 : List Nat := [
  0x84020000c03400000210080000008402000680030118034005001d033006c026c05f0220007,
  0x11404300d0014011004100f8012010803a0044040037427a02b006c017c0880028003013c000,
  0x46011404300000340000046
]
private def certA_1 : List (List Nat) := [
  certA_1_0, certA_1_1, certA_1_2, certA_1_3, certA_1_4, certA_1_5,
  certA_1_6
]

private def rootT2A : Nat := 3

private def certA_20_0 : List Nat := [
  0x7801a000c01c006c015000802d00ac0260020025008800500b002800240230018024005c007,
  0xe400d001404f00280000000000002c01800000000000033000000000cc00a004c018003c01f,
  0x84014006800000dc031036451d01f00aa016003f0064005013c00b00cc0d90c7407c02a8058,
  0xd00200000034008000000280460000034008000000d0020000000a0000000000000b0118013,
  0x5b74056026c03601e4011001804f0000033006000f002801f007800000000180000018003c000,
  0x2c0330000031000000000c400b006000000dc031000000000dc031002c033006000f00800dc,
  0x8000000cc00a006000f00840140068003000003700c40d9147407c02a805800fc019001404f,
  0x7c01e0000000000000b000003400cc0200000034008000a0000018000003400cc0200000034,
  0x1400dd19f0048026c01001e4009001004f003402003742fc00d809b00400790024004013c00a,
  0xc40e914780cc0b6009b00fc03a0064008014000b00c80e91a780cc0b6009b012c03a00ac008,
  0x374c9802ec0550264038003400b013c00000cc00a006000f007c01e000c01c006c0150000036,
  0xd0020000000a011801d004c0210050000000001d000001d004c0000000000002c0180000033,
  0x34008000000d0020000000a011800000d002000000340080000002801d00000340080000,
  0xdc031002c033006000f0080000006000000cc018003c00a007c01e00000000060000006000f,
  0x2c0330000031000000000c400b006000000dc0310374c9802ec055026403e006400b013c000,
  0x1080130104012004400300b402b0098008000003700c40d9147407c02a805800fc019001404f,
  0x28e006e022801d004800f0140000007401c006c015000001d0068000007001b00680150008044,
  0x2b7808d28e00aa018801f007400f01400ec2b7808d28e00aa01a0031007400f01400ee7d700ad,
  0x13c000007001b005400200cc018003c00a007c01e0374a3802ec065026401e007400f013c0ec,
  0x3b99dc027542b015803601e401d0048050000001c006c01503742fc00d809b00400790024004,
  0x540dd13f003c026c01001e4009001004f000001c006c015000803700cc018003c031002c020,
  0xd8032003401c006c0150008031009c0ee5b753ac015809b00f007900740120140000007001b,
  0x3700cc000006000000dc033006000f007001b00540000000000003000000d80320000000,
  0x140000007001b00540000068000007001b00680150008043010401101140210050012000c026,
  0xc401d003c0500374a3802ec065026401e007400f013c0ec2b7808d28e00aa018801f007400f,
  0x8033006000f002801f00780dd2ee00bb01ac09900c002f003c04f03b0ade0234a3802a8068,
  0xd807900740120140000007001b00540dd0bf0036026c01001e4009001004f000001c006c015,
  0x400790024004013c000007001b005400200f0033006000f00c800d00800ee677009d50ac056,
  0x2c03200b80ff5b713ae01f445b015808a012002f0048051000001c006c015037467c012009b,
  0x6c0150000000007001b005400200f003700cc000006000000f003700cc018003c03600c4027,
  0x64010006000f007c01e0068003007001b005400200b402b00980080094022001402c000001c,
  0x3400000000000034018000000000cc0000000033002803f006400000cc0000000033002803f,
  0xcc032036431d01f00aa01600390034005013c00a00f00d91a7407c02a8058012c02b001404f,
  0x2c0460000034008000000d0020000000a00000000060000006000f011801300840140068000,
  0x2c033006000f002801f007800001180db367408c01dc09801bc00e001804f004c0000000000,
  0x800dc5b74056026c03601e4011001804f037435b02e403e01e80360064011013c00000dc031,
  0x1404f00340330000031000000000c400b006000000dc031000000000dc031002c033006000f,
  0xdc03600c40d9147407c02a805800fc019001404f002c03c00c80d91a7407c02a8058012c02b,
  0x3c00000d00200000034008000000280460000000000000c011801d004c021005001a000c000,
  0x12c02b004000801440dd19f0048026c01001e4009001004f003401f007800000000180000018,
  0x7001b005400000f00330000018000003c00cc018003c032008000a03e869f02f80cb0ce42d8,
  0x374c9802ec0550264038003400b013c00000cc00a000001d000001d004c018003c01f0078003,
  0x60000006000f011801d004c0210050000000001d000001d004c000000000000340180000033,
  0x200000020000000a011800000740130000000000000d01180000000000002c01d0000000,
  0x8000000600dd0d6c0b900f807a00d8019004404f000003700c400b00cc018003c00a007c01e,
  0xc400b006000000dc0310374c9802ec055026403e006400b013c00000dc031002c033006000f,
  0x5400200b402b000003c00c80d91a7407c02a8058012c02b001404f003403300000310000000,
  0xb800d0000000000000a006000000f002e000002e000003c0034018003c01e0068003007001b,
  0x280450048021005001a000003300c80d90c7407c02a805800e400d001404f002803c00b8000,
  0xd0020000000a01140300000034008000000d0020000000a00c000000d002000000340080000
]
private def certA_20_1 : List Nat := [
  0x64011013c00000dc031002c033006000f002801e000002e000002e000000d00000340080000,
  0xdc031002c033006000f00800dc5b74056026c03601e4011001804f037435b02e403e01e8036,
  0x68003000003c00c802e000002e00340330000031000000000c400b006000000dc0310000000,
  0x60000006000f0000034008000000d0020000000a01180000000000003004600740130084014,
  0x53f80cc0ce404b0260025004000801400dd19f0048026c01001e4009001004f003401e0000000,
  0x7001b005400000d803103a451e03302d8026c03f00e80190020050002c032008000a00b80eb,
  0xf002e000002e003400000000000028018000003c00b800000b800000f000d006000f0078003,
  0xc011800000d002000000340080000002801d0000000000000c011801d004c0210050000,
  0xc400b00cc018003c00a0078000000001800000330080000008000000cc00a006000f0000000,
  0x13c00000dc031002c033006000f008000000600dd0d6c0b900f807a00d8019004404f0000037,
  0x1404f002c0330000031000000000c400b006000000dc0310374c9802ec055026403e006400b,
  0x1140440104012011804300840140108011004c003000003700c40d9147407c02a805800fc019,
  0x7401c006c015000001d0068000009800000b402b000002d00ac026002001c006c01a0054002,
  0x2a8062007c01d003c050000001d007001b0054000007401a000001c006c01a005400200c0000,
  0x7d700ad28e006e022801d004800f01400dd28e00bb0194099007801d003c04f03b0ade0234a38,
  0xfc03900640100030033006000f002801e03f0d3f2a380ad28e0071026401e007400f01440ee,
  0x1e401d0048050000001c006c01503742fc00d809b00400790024004013c000007001b0054002,
  0x11c036022001e007404f03a941e03205ec02a404400d801f007405003b9a5c027542b0170036,
  0xd400c00dc033006000f00c400b00800ee677009d50ac05600d8079007401201400db50740ba,
  0x1c006c01503744fc00f009b00400790024004013c000007001b005400200fc0390064010,
  0x22001e007404e03745db02e404401e803c007c01d013c0dc697405c026c03c01e401d004804f,
  0x802d00ac026007c00800c402703b96dd4eb0056026c03c01e401d00480500330047026c03c,
  0x6000000dc033006000f0000000000000c00dc0330000018000003700cc018003c01c006c015,
  0xb402b0000000000000c00dc0330000018000003700cc018003c01c006c015000003700cc000,
  0x1e4009001004f00340000000000003003700cc000006000000dc033006000f007001b0054002,
  0x3c01c006c015000003600c802e03694fd02b004b00e80880094008013c0dd19f0048026c010,
  0xf003700cc018003c03600c800d009801f0000000000000c00dc0330000018000003700cc018,
  0x5400200f003700cc018003c03600c802e03fd6dc4eb807d116c056022804800bc0120144000,
  0x7001b0054000000001c006c015000803c00dc0330000018000001c006c0150000000007001b,
  0x40018003c01f007801a000c0260094022001401c006c015000802d00ac00800b0009008c000,
  0x1300600000000033000000000cc00a00fc0190000033000000000cc00a00fc019,
  0xc40d90c7407c02a805800e400d001404f0028037036451d01f00aa016003f0064005013c00b,
  0x11800000d002000000340080000002800000000180000018003c046004c021005001a0000033,
  0xcc018003c00a007c01e0000046036cd9d0230077026006f0038006013c0130000000000000b,
  0x3716dd015809b00d80790044006013c0dd0d6c0b900f807a00d8019004404f000003700c400b,
  0x2c01300cc00000c40000000031002c018000003700c4000000003700c400b00cc018003c020,
  0x2c018003c01f006800300940220000000000003700c40d9147407c02a805800fc019001404f,
  0xe400d001404f0028037009c000009c00b0000000000000a006000000dc02700000270000037,
  0xa800000d00200000034008000000280430044021005001a000003300c40d90c7407c02a8058,
  0x60000006000f0000034008000000d0020000000a010c02a0000034008000000d0020000000a,
  0x3716dd015809b00d80790044006013c000009c00000dc031002c033006000f002801f0000000,
  0xc402700000270000031002c018000003700c40270000027000003700c400b00cc018003c020,
  0x60000006000f011802100500130068003009800000dc031009c000009c00b00cc000,
  0x7c01e0374d3c01c40aa0084088007000f013c0f8357c0db2b7409c28e406e007400f0018051,
  0x6000f00c400b00800dc5b74056026c03601e4011001804f000003700c400b00cc018003c00a,
  0x18000003700cc018003c031009c0ee5b7007d076c056022803c0074006014000000dc033,
  0x2c0260094022001404600840140074013006800300000290000029000000c00dc033,
  0x30a407b01c406900c400801400120000027000000b0098000009c000009c000002c0250088000,
  0x980250088005010804100a80ed68f94cb0270071018c088004c008014001101100ee347009d,
  0xf009b00400790024004013c00b007c0dd34f007102a8021022001c003c04f00000250088000
]
private def certA_20_2 : List Nat := [
  0x37467c012009b00400790024004013c00d03ad37e033033900fc098004c010002005003744fc,
  0x300260094022007800500c8031008000a00d80fa1a7c0be032c3390b6004b00ac0100020051,
  0x1401c006c01500000290000029000000c009c0260078000009c025008800000a400000a4000,
  0x15409900e000d002c04f0000033002800000740000074013006000f007c01e000c0260094022,
  0x3c046007401300840140000000007400000740130000000000000b006000000cc0dd32600bb,
  0x28046000001d004c00000000180000018003c0460000000000000b007400000000180000018,
  0x2e403e01e80360064011013c00000dc031002c033006000f002801f007800000800000080000,
  0xc40dd32600bb015409900f8019002c04f000003700c400b00cc018003c0200000018037435b,
  0xdc031036451d01f00aa016003f0064005013c00b00cc00000c40000000031002c0180000037,
  0x1400100000000000000a006000000dc02700000270000037002c018003c01f000c0250088000,
  0x9c000009c000002c04600740130084014000000000640ec5c780ca5a6c05b0164088003000b,
  0x330028018003c000009c000009c000002c0460000034008000000d0020000000a0074000,
  0x800000060000009c00000dc031002c033006000f002801f0000000006000000cc0200000020,
  0x31009c000009c00000c400b006000000dc031009c000009c00000dc031002c033006000f,
  0x14000000000180000018003c04600840140074013000c026000003700c40270000027002c033,
  0x3c00a007c01e0374d3c01c40aa0084088007000f013c0ee7d700ad28e006e022801d004800f,
  0xcc018003c031002c02003b99dc027542b015803601e401d0048050000003700c400b00cc018,
  0xcc000006000000dc033006000f00c402703b96dd4eb0056026c03c01e401d00480500000037,
  0x6c01a005400201180450084014011001300480030094022001400000a400000a40000030037,
  0x1400ff7d6c08e0330e9a28e006e00bc012003c051000001d007001b0054000007401a000001c,
  0x6000f002801f0374bb802ec06b026403000bc00f013c0ec317808d2ee00aa01a003100bc00f,
  0xbc051000001c006c01503742fc00d809b00400790024004013c000007001b00540020038033,
  0xd802f0048051036d59d02e805300d808800c002f013c0fa507c0ce3a605ec02a405000d8031,
  0x24004013c000007001b005400200f0033006000f00c800d00800ff676c0ce50a807c3a64056,
  0xb80ff5b713ae01f445b015808a012002f0048051000001c006c015037467c012009b0040079,
  0x9c000007001b00540da4df40ac00fc03a0220013002004f000001c006c0150008027002c032,
  0x7001b0054000000001c006c015000803c00dc0330000018000003c00dc033006000f00d8031,
  0x7001b0054000007401a000001c006c01a005400201180450084014011001300480030098000,
  0x3b0ade0234a3802a806800c401d003c05003b9f5c02b4a3801b808a0074012003c050000001d,
  0x7001b005400200f00360034037006000f002c01f00780dd2ee00bb01ac09900c002f003c04f,
  0x4eb0056026c03c01e401d0048050000001c006c01503744fc00f009b00400790024004013c000,
  0x24004013c000007001b005400200f003700cc018003c03600c800d00c4020002802703b96dd,
  0xb80ff5b713ae01f445b015808a012002f0048051000001c006c015037467c012009b0040079,
  0xf003700cc0000060000007001b0054000000001c006c015000803c00dc033006000f00d8032,
  0xb402b00980080094022001401c006c015000802c000001c006c0150000000007001b0054002,
  0xdc0000000037002c03f006400000cc0000000033002803f0064010006000f007c01e0068003,
  0x34005013c00a00f00d91a7407c02a8058012c02b001404f00340000000000004c0180000000,
  0x3400800000028045011001201180130084014006800000cc032036431d01f00aa0160039,
  0x10c04200a800000a8011011800000000180000018003c000011404400c000000c000000d0020,
  0x3c00a007c01e00000200000020000000a01180db367408c01dc09801bc00e001804f004c000,
  0x15809b00d80790044006013c0dd0d6c0b900f807a00d8019004404f000003700c400b00cc018,
  0xc4000000003700c400b000000000dc031000000000dc031002c01300cc018003c02003716dd,
  0xf0032036469d01f00aa016004b00ac005013c00d00cc00000c40000000031002c0180000037,
  0x40018003c01e006800300b402b000003700d8031036451d01f00aa016003f0064005013c00b,
  0x1300600000000033000000000cc00a00fc0190000033000000000cc00a00fc019,
  0x48021005001a000003300c80d90c7407c02a805800e400d001404f002803c00b800000b800d,
  0xc00d835740ac01b808a019c032001804f0000034008000000d0020000000a0118044004c045,
  0x20000000a011403000000300048000010c04100a800000a801101140300000000000000b,
  0x1804f037435b02e403e01e80360064011013c00000dc031002c033006000f002801e0000020,
  0xb0019013800000dc03600c400b00f00320034033006000f00800dc5b74056026c03601e4011
]
private def certA_20_3 : List Nat := [
  0x2ec04c00fc07900b0019013c00b00f003200b800000b800000dc03600c40cc01240aa00f8079,
  0x13c00b00f003200b800000b800d00cc00000c40000000031002c018000003700d8031036987d,
  0x6000f007c01a000c02d00ac0080094022000003700d8031036451d01f00aa016003f0064005,
  0x4c018000000000cc0000000033002803f006400000cc0000000033002803f0064010,
  0x84014006800000cc031036431d01f00aa01600390034005013c00a00dc0270000027002c000,
  0x77f9d8a02b0068018408800ac01a014000000d00200000034008000000280450104012010c011,
  0x75f40ac01a4064022002b006804f00000450104012010c02a00000270000027000000b00a80ed,
  0x200000020000000a01180db367408c01dc09801bc00e001804f004c000011404100c00da,
  0x3c02003716dd015809b00d80790044006013c000009c00000dc031002c033006000f002801f,
  0x29000000c00dc031009c000009c00000a400000d40290000035003003700c400b00cc018,
  0x29000000c00dc031009c000009c00b00cc00000c402700000270000031002c0180000029,
  0x33004902a803801e402c003404e000003300c800a00f000d006000f006800300b402b0000029,
  0x2c018000003300c80da55f40bb013003901e402c003404f002803c00b800000b800000cc032,
  0xcc032036431d01f00aa01600390034005013c00a00f002e000002e0034000009c000009c000,
  0x9c000009c000002c0300000043010402a000002a00000430104011011401200840140068000,
  0x2800000800000080000002804500c000000c00120000043010402a000002a004404500c0000,
  0xcc018003c02003716dd015809b00d80790044006013c000009c00000dc031002c033006000f,
  0x9c00b00f003200b800000b800000dc03600c40270000027000003700d8031002c03c00c800d,
  0x9c000009c00b00b800d00cc00000c402700000270000031002c018000003700d8031009c000,
  0x108011011802100500130068003000003700d8031009c000009c00b00f003200b800000dc031,
  0x270bb901b802f003c0060144000010c04200a800000a800000d0020000003400800000028043,
  0x2803700d800b00f0018003c00d007c0dd34f007102a8033022002e003c04f03e0d5f036cc5d,
  0x96c056022804800bc006014000000dc036009c000009c00000cc03200c4020000003300c8031,
  0x3748ba02b004600fc08800cc02e013c00000d40290030027002c032008000a00b80ee5b7007d,
  0xac0260020037006000f002c0460084014004c01a000c00000a400000a4000003003600c4027,
  0x20034008000a009c0ee5b7007d076c056022803c00740060140000009800000b402b000002d,
  0x26000002d00ac00000b402b009800800d00310080000009800000b402b000002d00ac026,
  0x2c01e0374d3c01c40aa0084088007000f013c0f8357c0db2b7409c28e406e007400f0018051,
  0x20000009801f000002d00ac00000b402b009801f002003c00d800d00fc0190040037006000f,
  0x3305db017008a00f001d0018050000002e00b402b03b435e076c0b9012807a00f002b0074050,
  0x3b96dc01f41db015808a00f001d001805003b083e027450b017c03c0220021007005003a0d5e,
  0xcc000006000000a400000a4000003003700cc018003c02d00ac026007c00800c40200028027,
  0x14000c006000000a400000a4000003003700cc018003c02d00ac00000a400000a40000030037,
  0x7c00000a400000a4000003003700cc00000a400000a40ee5b7007d0f6c05602280430080006,
  0x6000000f003700cc018003c03600c802e000002f000003b00bc00000ec00e00d80320034026,
  0x1401900400430108041004404501100120118021005001a000c01d004c00000f003700cc000,
  0x25008800500a800000000000094022000002500880050064000000002500880000094022,
  0xac0000098000009402200000260094022001402d00ac008010c042010402a00000000094022,
  0xbc0dd0de80bb01a004f01e4009001004f00380300000000000002500880000094022001402d,
  0x1402a004404501100300000000000002500880000094022001402d00ac00000b402b002003e,
  0x1004f00340000000025008800000940220014043010804100a8000000002500880000094022,
  0x13c00b00c802000280eb53f80cc0ce404b0260025004000801400dd19f0048026c01001e4009,
  0xac026007c008009402200780050118034008401400d8031036937d02b003f00e8088004c008,
  0x7800000b801f000002e00b402b000002d00ac01f00200270094022000002e00b402b000002d,
  0xf003700cc018003c034008400000b8026007c00000b802d00ac00000b402b009801f0020027,
  0x25008801e001403c00dc033000001800000270078000009c025008800000940220078005,
  0x140011011003003b5bbe592c09c01c4069022002500200500048000009c01e00000270094022,
  0x37417a02ec06501080790024004013c00c010804100a80ed68f94cb0270071018c088004c008,
  0x13c0dd07e80bb01ac04e01e4009001004f003803a00a40dd68ec09c01c40450220013002004f,
  0x10003d00e40000100019000003d00e4019004003e00e002f0375bbb027007101440880094008
]
private def certA_20_4 : List Nat := [
  0x13c00000cc00a006000f0074013007c01e000c02d00ac02600200250088005007001b0054000,
  0xc000000c0000000000000280120074000000001800000330374c9802ec0550264038003400b,
  0xd0020000000a01140440048046007401300840140000000000000a011003000000300048000,
  0xa80110118000010c02a000002a0000043004401d00000450110030000003000000340080000,
  0x800000080000002804500c00dd84ec09c01dc069022002b003804f0048000010c04200a8000,
  0x37435b02e403e01e80360064011013c000006000000dc033006000f00c400b002801f0078000,
  0x74000007401300cc00000c40000000031002c01800000000074000007401300cc018003c020,
  0x374c9802ec0550264038003400b013c00000cc00a0074013006000f007800300b402b0000000,
  0xfc019004001800000330374c9802ec0550264038003400b013c00000cc00a000001d0000033,
  0x4c021005000000cc0d90c7407c02a805800e400d001404f0028000007400000740130000000,
  0xc0012011800000000180000018003c01d00000450110030000003000000450110012011801d,
  0x200000020000000a011800000740130000034008000000d0020000000a011404400c0000,
  0x3c020037435b02e403e01e80360064011013c000006000000dc033006000f00c400b002801e,
  0x1d000003700c40dd32600bb015409900f8019002c04f000003700c400b007401300cc018,
  0xc40000000031002c018000003700c40dd32600bb015409900f8019002c04f000003700c400b,
  0x94022000003700c40d9147407c02a805800fc019001404f002c0000074000007401300cc000,
  0xcc0dd32600bb015409900e000d002c04f0000033002801d004c018003c01f000c02d00ac008,
  0x3f0064010006000000cc0dd32600bb015409900e000d002c04f000003300280000074000,
  0x7401300840140000033036431d01f00aa01600390034005013c00a000001d000001d004c000,
  0x18003c01d0000043010802a000002a0000034008000000d0020000000a010c0420044046,
  0x11800000740130000034008000000d0020000000a010c04200a800000a801101180000000018,
  0x1e803600ac011013c000006000000f0033006000f00c800d002801f00000200000020000000a,
  0x1d000003700c40270000027000003700c400b007401300cc018003c020037435b02e404a,
  0x7401300cc00000c402700000270000031002c018000003700c40270000027000003700c400b,
  0xe000d002c04f00000330028018003c00300b402b000003700c40270000027002c0000074000,
  0x9c000009c000002c018000003700c40270000027000003700c400b00cc0dd32600bb0154099,
  0x11001d004c04500480210050000000001903b171e032969b016c059022000c002c0500040000,
  0xa8011011403000000000060000006000f00c0000007400000d0020000003400800000028046,
  0x200000020000000a011800000740130000034008000000d0020000000a010c04100a8000,
  0x6401000cc018003c02000000270000031002c0180000027000003700c400b00cc018003c00a,
  0xdc031009c000009c00000dc031002c03f006400000dc031009c000009c00000dc031002c03f,
  0xdc03600c40270000027002c03c00c802e000002e0034033000000000fc01900400180000000,
  0x10802a000002a0000034008000000d0020000000a010c042004404600840140074013000c000,
  0x374d3c01c40aa00cc08800b800f013c0ff7d6c08e0330e9a28e006e00bc012003c0510000043,
  0x3fd9db033942a01f0e99015803600bc0120144000000001d000001d004c033006000f002801f,
  0xbc012014400000dc03600c40270000027000003700d8031002c03c00cc018003c0320034020,
  0x11803f022003300b804f000003500a400c009c00b00c802e03fd6dc4eb807d116c0560228048,
  0x5001d004c003000003c00dc0330000018000003c00dc033006000f00d8031009c0dd22e80ac,
  0x26c03c01e401d00480500000026000002d00ac00000b402b009800800dc018003c00b0118021,
  0x4403400c40200000026000002d00ac00000b402b009800800d0020002802703b96dd4eb0056,
  0x2d00ac0260020043010802a000002a0000026000002d00ac00000b402b0098008010c042,
  0x1c40aa0084088007000f013c0ee7d700ad28e006e022801d004800f0140000009800000b402b,
  0x2d00ac00000b402b009801f002003c00d800d00fc0190040037006000f002c01e0374d3c,
  0x1e401d004804f000002e00b402b03b435e076c0b9012807a00f002b00740500020000009801f,
  0x15809b00f0079007401201400ec20f809d142c05f00f0088008401c01400dc697405c026c03c,
  0x290000029000000c00dc033006000f00b402b009801f0020031008000a009c0ee5b753ac,
  0x3003700cc018003c02d00ac00000a400000a4000003003700cc00000a400000a40000030018,
  0x9801f00000290000029000000c00dc03300000290000029000000c006000000a400000a4000,
  0xc802e03fd6dc4eb807d116c056022804800bc012014400000f003700cc018003c03600c800d,
  0xf4019004000e00000290000029000000c00f003700cc000006000000f003700cc018003c036
]
private def certA_20_5 : List Nat := [
  0x7001b00540000074000007001b005400201180450050044004c01200f003b003403f006000f,
  0x1d007001b00540ec35f80ca1a2c074012007900240040140000007001b0054002000001d,
  0x6800300a400000e4038003001c006c015000803003b9f5c01f495b01b808a01980350048050,
  0xa8011007001b00540dd07e80bb01ac04e01e4009001004f000003900e002900000000068000,
  0x33004e02a804d01e403500a804e002003c000000000ac00000ac008010402a00000000000003,
  0xd8000007001b0054000000001c006c015000800b00b80dd48e80bb013804d01e403400b404f,
  0xb405003b47be1a30059026c04e01e403500a80500020000009c026000002700940220014037,
  0x94022001403700d8000009c0250088005002c03c00b800d03b07be027470b016404e01e4034,
  0x1f445b017008a01380350048050000001c006c0150000000007001b0054002009c0260000027,
  0x7001b005400200f4019004004301080410044046011401401100130048029003002f03b9a5c,
  0xf4000007401c006c015000001d000001c006c0150008019000001d007001b00540000074000,
  0x19000003d0064010010c042010403a00a800000f4000006400000f4019004003a00a8000,
  0x35f809d302c074019807900d002d01400ee7f75dac01d009b019807900d402a0140008000003d,
  0x1b808a01980350048050000001d007001b00540000074000007001b0054002008401f000c0ec,
  0x2500880000094022001403f006000f00f4019004003a00a801100f803003b9f5c01f495b,
  0x540000074000007001b005400201100130064000007001b0054000000001c006c0150008000,
  0x1c006c01500080440100000007401c006c015000001c006c0150008040000001d007001b,
  0x74000007001b0054002011001300f4000007001b00540dd68ec09c01c40450220013002004f,
  0x375a3b02700710114088004c008013c000007001b00540020110040000001d007001b0054000,
  0x74000007001b00540020110042004c03f006000f00f4019004004100e802a000001c006c015,
  0x68ec09c01c40450220013002004f000001c006c01500080440108000000001d007001b0054000,
  0x1c006c015000804401080130064000011004200000000110042004c000007001b00540dd,
  0x80440108040000001d007001b0054000007001b00540020100000007401c006c015000001d,
  0x8044010801300f4000007001b00540dd68ec09c01c40450220013002004f000001c006c015,
  0x4c008013c000007001b005400201100420100000007401c006c015000001d000001c006c015,
  0x118045010c01401100410048042004c01100e0029000001c006c0150375a3b02700710114088,
  0xe40190040000007401c006c015000001d0000021000002100680000068003007001b0054002,
  0x4c041004803a00a80ee7d6c07d02e8f1901b806000d4012014000000f40390000019000003d,
  0x190035008400c0150003000003d00e4000006400000f403900640100118045010c0140110042,
  0xc00ee7d7007d256c06e022806600d401201400000084128378809103fc95d02b80740270066,
  0x7001b0054002011004200000000110042004c03f006000f00f40390064010010403e,
  0x74000007001b00540020110042004c0190000000009402200000250088005000001c006c015,
  0x5400201100420100000007401c006c015000001c006c0150008040000001d007001b0054000,
  0x6c015000001d000001c006c0150008044010801300f4039000001c006c0150000000007001b,
  0x6000f00e4019004000c000001c006c0150000000007001b005400201100420100000007401c,
  0x803300c8031000000000cc03200c400a004403c00ec036003403700d400b00f4038003803f,
  0x6c015000803300c8031000000000cc03200c400a00a8000007001b0054000000001c006c015,
  0x104079008c018013800500dc000007001b00540dd05e80bb019404201e4009001004f000001c,
  0xac00000ac026002003c00ec036003402703750ba02ec0420104079008801b013c0cc01080aa,
  0x14007a0108031008c04f0024000007001b0054000000001c006c015000803c00d80000098000,
  0x803b000000000b402b000002d00ac00800f003b00d800d00dc035002c02f00b00dd176c0b9,
  0x8801b013c0cc01080aa0104079008c018013800500dc000007001b0054000000001c006c015,
  0x1e402300600500014000009800000b402b000002d00ac026002002703750ba02ec0420104079,
  0x1400080034037009c00b03b07be027458b016404201e4022006c05003b47be1430059026c042,
  0xd8000007001b0054000000001c006c015000802e00ac0ed0d781db02e404a01e804200ac023,
  0x9800000b802b000002b0098008000002e009800000b802b000002b009800800f4038003803c,
  0x118045010c01401100410048042004c01100a40dc697405c026c04201e4023004804f000002e,
  0x1a000c039006401000b00000084000008401a000001a000c02c00a0009007001b0054002,
  0x8401a000001a000c0280000039000002100000210068000006800300640000084000008401a,
  0x24021000002800000000088000008800500b000000b00280024021006800300740000084000
]
private def certA_20_6 : List Nat := [
  0x4002c00000210000021000000300b0028002401d007001b005400000a000000b000000b0028,
  0x30050000c00000840000084000000c0280000039000001900000210000021000000300e4019,
  0x6c010013c0dc7f74074026c06001e4023006004f001402103a0dde0330adb01d008a0180023,
  0x5400200d002003a17de03314db01d008a018004700d8050002801e0374a7c018009b0088079,
  0xc002c0374adb02e406801e806000c4023013c009000001d007001b00540000074000007001b,
  0xe4000006400000e40190040046010c01400f802f03754db02e406801e8060013c047013c00e,
  0x371f5d01b809b0180079008c012013c000007401c006c015000001d000001c006c0150008000,
  0x2801f007801a000c01c006c0150008026008800500b402b002002c00a000900e802a,
  0x7c01e00000200000020000000a00680030000020000000a007c01e0000000000000b0068000,
  0xa007c01e000c01c006c015000002003742fc00d809b00400790024004013c00a,
  0x1e401a0034050000c04100480220000020000000a007c01e0000039000001900000390064010,
  0x1e401b004004f000001c006c015000001a000001c006c01a005400203b0bfe032ca0a0198022,
  0x6c01a0054002007c00301040e930780cc296009b01a406400c401a01400dd2ff0066026c022,
  0x6c015000801f000001c006c015000001a000001c006c01a0054002000001c006c015000001c,
  0x6c015000001a000001c006c01a0054002010c02100500030098000007001b0054000000001c,
  0x1c006c015000001a000001c006c01a0054002010c00000d002000000340080000002801c,
  0x80000007001b00540dd0bf0036026c01001e4009001004f000001c006c015000800a007c01e,
  0xc002f01e4022006c04f001400000c40270000031002c01c006c0150000000007001b0054002,
  0x7400f0140000007001b00540000068000007001b00680150008041004800300980dd48e80bb,
  0x6c015000800a007c01e0374bb802ec06b026403000bc00f013c0ec2b7808d28e00aa01a0031,
  0x7001b00540020080000007001b00540dd0bf0036026c01001e4009001004f000001c,
  0xf003b003403d00e000e00fc018003c039006401000b000000c40270000031002c01c006c015,
  0x140000007001b00540020108000000001d007001b00540000074000007001b00540020108013,
  0x15240aa013804d00fc022014000b00f0000007001b00540ec34f80ca1c2c07101380790024004,
  0x7001b0054002010801300bc000007001b0054000000001c006c015000803700d80ec48f80c8,
  0x7401c006c015000001c006c0150008000007401c006c015000001d000000000680000068003,
  0x27007101440880094008013c000007001b0054002011004100f8030000003e00c00120108000,
  0x540000074000007001b00540020110042004c041004803d00e002f000001c006c0150375bbb,
  0x110042004c04100f803003b54de4d6c0b901b807a019805b014c050000001d007001b,
  0x66e40cc3fe00aa016805900fc022014000b000001c006c0150000000007001b00540020110042,
  0x16805901e4052012c04f000001c006c0150000000007001b005400200ec02f003800d00dc0ee,
  0x22001403300c8031000001c006c0150000000007001b0054002002803c00d80dd72e80bb,
  0x1a000c0450110041004801c006c0150008046010c01401080130064000009c000009c022,
  0xe000e00740000084000008401a000001a000c045011004100c000000c00000084000008401a,
  0x45011004100c000000c000001140440104012007401c006c015000003800bc00000bc000,
  0x22000c002c04f000001c006c01a0054002000c03403617dd02b0074022806d0170036013c00a,
  0x540020100000007401c006c015000001d000001c006c015000802100800dd85e80ac01d006d,
  0xc04100c0000000001a000001a000c0300360d5d02b006e022806700c8006013c012007001b,
  0x1040300000000000000300c00000000000000c041004801d007001b0054000000001a000001a,
  0x5400200f802f036a07d02ec07001a4079017004f013c00e00c0012010804000000000000003,
  0x803800380440104030000001c006c0150375bbb027007101440880094008013c000007001b,
  0x1c006c01503741fa02ec06b01380790024004013c0d835740ac017008a013c032001804f,
  0xe002f000001c006c0150375bbb027007101440880094008013c000007001b005400200f802f,
  0x17805100ac005013c008010801300bc00e00e4000007001b0054000000001c006c015000803e,
  0x7001b00540020000044010403e00c000000f80300000044010401200b402b036469d01f00aa,
  0x220025002004f000001c006c015000803e00c00120108040000001d007001b00540000074000,
  0x220025002004f000001c006c0150008044010403e00c0000007001b00540dd6eec09c01c4051,
  0x1c006c01500080440104012010801300f403800bc000007001b00540dd6eec09c01c4051,
  0x7401c006c015000001d000001c006c0150008044010403e00c0000007401c006c015000001d,
  0x400380038028000001c006c0150000000007001b0054002011004100f803000480420100000
]
private def certA_20_7 : List Nat := [
  0x7001b005400200f000000000220000022001403c00ec00d00fc018003c03d00e4019,
  0x1c2c059013807900d002d01400ed1ef868c016409b013807900d402a0140008000001c006c015,
  0x697007d116c05c022804e00d40120140000007001b0054000000001c006c01500080ec1ef809d,
  0x7001b00540000074000007001b00540020118045010c0140110042004c041004803800bc0ee,
  0x1f495b01b808a01980350048050000001d007001b00540000074000007001b0054002000001d,
  0x88005000004401080000000044010801300fc018003c03d00e4019004004100f803003b9f5c,
  0x8040000001d007001b00540000074000007001b00540020110042004c01900000000088000,
  0x1c006c0150000000007001b005400201100420100000007401c006c015000001c006c015,
  0x5400201100420100000007401c006c015000001d000001c006c0150008044010801300f4039,
  0xc01b005400200940220014023001802d00ac00800b0009000001c006c0150000000007001b,
  0xf002e000002e003400000000000028018000003c00b800000b800000f000d006000f007801a,
  0xd0020000000a01140120084014006800000cc032036431d01f00aa01600390034005013c00a,
  0xd002000000340080000002804500c000000d002000000340080000002803000000340080000,
  0x6000f002801e00000200000020000000a01180db367408c01dc09801bc00e001804f004c000,
  0x5b74056026c03601e4011001804f037435b02e403e01e80360064011013c00000dc031002c033,
  0x2c0330000031000000000c400b006000000dc031000000000dc031002c033006000f00800dc,
  0x800000028046007401300840140068003000003700c40d9147407c02a805800fc019001404f,
  0x2801e000004500c000000c00120000034008000000d0020000000a011800000d00200000034,
  0x2005003744fc00f009b00400790024004013c00b00800dd0bf0036026c01001e4009001004f,
  0xb800000b80dd19f0048026c01001e4009001004f003403103a451e03302d8026c03f00e8019,
  0x1240aa00e007900b000d013800000cc032002803c0034018003c01e000c01b005400000d8032,
  0x3300c80ee19640bd0ca00aa0130039009800d014000a00f002e000002e000003300c80cc,
  0x7400000cc0d90c7407c02a805800e400d001404f002801d004c00000000000028018,
  0x3404500c000000d0020000003400800000028030000002e000002e000000d01140120084014,
  0xd80320034031002c00a0078000008000000800000028046000001d004c00000b800000b8000,
  0x2c04f000003700c400b00cc018003c020037435b02e403e01e80360064011013c00000b8000,
  0x64005013c00b00cc00000c40000000031002c018000003700c40dd32600bb015409900f8019,
  0x1b00680150008046010c0210050042004c011000c00000dc031036451d01f00aa016003f,
  0x18801f007400f01400ee7d700ad28e006e022801d004800f0140000007401b0054000007401a,
  0x540020030033006000f002801e0374a3802ec065026401e007400f013c0ec2b7808d28e00aa,
  0x3205ec02a404400d801f0074050000001b00540dd0bf0036026c01001e4009001004f000001b,
  0x800ee677009d50ac05600d8079007401201400db50740ba011c036022001e007404f03a941e,
  0x5b753ac015809b00f00790074012014000000b800000f003600c800d00dc033006000f00c400b,
  0x54000000001b00540020060000006c0150000000006c015000803700cc018003c031009c0ee,
  0x7801a000c0250088005006c0150008023000003c00d803200b800000b800d00dc033000001b,
  0x2803e00bc00000380300360d5d02b006e022806700c8006013c00000000000028044004c012,
  0x440450048021005001a0000000000000a010402a0000000000000a00a801100c00000000000,
  0xa800000a80110114030000002e000002e000000d00c0000010c04100a800000a8000010c041,
  0x2801e00000200000020000000a01180db367408c01dc09801bc00e001804f004c000010c041,
  0xcc018003c02003716dd015809b00d80790044006013c00000b800000f00320034033006000f,
  0x2e000003700d8031033004902a803e01e402c006404e000003700d8031002c03c00c800d,
  0x31002c018000003700d803103b865902f452802a804c00fc0260064050002c03c00c802e,
  0xd8031036451d01f00aa016003f0064005013c00b00f003200b800000b800d00cc00000c4000,
  0x33004902a803801e402c003404e000003300c800a00f000d006000f006800300940220000037,
  0x19640bd0ca00aa0130039009800d014000a00f002e0000033000000000cc00a00b800000cc032,
  0xc7407c02a805800e400d001404f00280000000000000000a00fc0190040018000003300c80ee,
  0x10402a000002a0000043010401101140120084014006800000dc031009c000009c00b00cc0d9,
  0x3400800000028043010402a000002a004404500c000000b800000b800000340300000043,
  0x3c00a00000270000027000000b01180db367408c01dc09801bc00e001804f004c00000d0020,
  0x5b74056026c03601e4011001804f000002e0000027000003700d8031002c03c00c800d00cc018
]
private def certA_20_8 : List Nat := [
  0xa400000d402900300270000029000003500a400000d400c00dc031002c033006000f00800dc,
  0x9c00b00cc00000c802e000002e0000032003401800000290000029000000c00dc031009c000,
  0x480460084014004c01a000c00000a400000a4000003003700c40270000029000003500a400c,
  0x28e406e007400f00180510000045011003000000300000034008000000d0020000000a0114044,
  0xf00360034037006000f002c01e0374d3c01c40aa0084088007000f013c0f8357c0db2b7409c,
  0x3b96dc01f41db015808a00f001d0018050000002e000003300c8031008000000cc03200c400a,
  0x15808a010c0200018050003001800000290000029000000c00dc033006000f00c40200028027,
  0x840140074013006800300000290000029000000c00dc0330000029000002903b96dc01f43db,
  0x10c042010402a000002a0000000009402200000250088005010c042010401101140440048046,
  0x11404400c0000010c04200a800000a8000010c04200440300000000009402200000250088005,
  0x3004200a80ed68f94cb0270071018c088004c00801400110000043010804100a800000a8011,
  0xc001200e80290375a3b02700710114088004c008013c0dd05e80bb019404201e4009001004f,
  0x13c00b0374d3c01c40aa0084088007000f013c000009402200000250088005011004100c0000,
  0x34031008000a03ad37e033033900fc098004c010002005003744fc00f009b00400790024004,
  0x29000000c009c02500880000094022007800500b80dd19f0048026c01001e4009001004f,
  0x940220000025008801e001401d004c03600c802e00000290000029000000c009c01e0000029,
  0x94022001401b0054000009c01e000002700940220000025008801e0014000009c01e0000027,
  0x3300c40dd32600bb015409900e000d002c04f000003300c400a00dc00b006000f0078003,
  0xcc0310374c9802ec0550264038003400b013c00a00dc0dd32600bb015409900f8019002c04f,
  0x2a805800e400d001404f002803c00b800000b800d00000000000000002803f00640100060000,
  0x34008000000d0020000000a0118044007401301140120084014000003300c80d90c7407c,
  0xa80110114030000004300a800000a800000d00200000034008000000280430044030000001d,
  0x375fbb0270077018c088006400e013c0110000034008000000d0020000000a010c04100a8000,
  0x3500a400000d400c00dc033006000f00c400b002801e000000000640000064010010c02a,
  0xc400b00f00320034033006000f00800dd0d6c0b900f807a00d8019004404f00000180000029,
  0x14000b00f003200b800000b800000dc03600c40cc01240aa00f807900b0019013800000dc036,
  0x34033000000000740000074013006000000dc03600c40ee19640bd14a00aa013003f0098019,
  0xc025008800000dc03600c40d9147407c02a805800fc019001404f002c03c00c802e000002e,
  0xc400b00cc0dd32600bb015409900e000d002c04f0000027000003700c400b00cc00a006000f,
  0xe400d001404f00280000000000000000a00fc0190040018000003700c402700000270000037,
  0x28046011001d004c0450048021005000000dc031009c000009c00b00cc0d90c7407c02a8058,
  0x2a0000034008000000d0020000000a010c01100c0000007400000d002000000340080000,
  0x34008000000d0020000000a00a801101140300000034008000000d0020000000a010c02a,
  0xa8011011800000800000080000002801d004c00000d0020000003400800000028043010402a,
  0x6000000b8000009c00000dc03600c400b00f00320034033006000f0028000010c04200a8000,
  0x300270000029000003500a400000d400c00dc031002c033006000f0080000009c00000c400b,
  0x9c00000c400b00fc019004001800000290000029000000c00dc031009c00000a400000d4029,
  0xa400000a4000003003700c40270000029000003500a400c009c00b00cc0000000031009c000,
  0x3b96dd4eb0056026c03c01e401d00480500000037006000f002c04600840140074013000c000,
  0x7000f013c0ee7d700ad28e006e022801d004800f014000000dc000006000000dc018003c027,
  0x3300c4020000003300c400a00fc0190040037006000f002c01e0374d3c01c40aa0084088,
  0x7401201400ec20f809d142c05f00f0088008401c01400dc697405c026c03c01e401d004804f,
  0x6000000a400000a4000003003700cc018003c031008000a009c0ee5b753ac015809b00f0079,
  0x3403d00e000e00e4019004000c00000290000029000000c00dc03300000290000029000000c,
  0x13409b0108079008c018013c00500b8000006c0150000000006c015000803f00f0018003c03b,
  0xdc035002c03f006000f00bc00000d8027002c0dd48e80bb013804d01e4022006c04f037189d,
  0x1400000f003600b800000ec02e000003c00ec0360034037000003b00b800000f003b00d800d,
  0xb800d03b07be027458b016404201e4022006c05003b47be1430059026c04201e40230060050,
  0x500440104012010801300440290371a5d017009b0108079008c012013c00000f002e000003b,
  0x6c0150008021000001d006c015000001d0068000006c01a00540020084000000c0460114043
]
private def certA_20_9 : List Nat := [
  0xbc00000bc000007401b00540000074000006c01500080380038000007401b00540000074000,
  0x540000074000006c015000803e00bc0dd536c0b901a007a018004f011c04f00380300000038,
  0x7801a000c01b0054002008800500e802a0371f5d01b809b0180079008c012013c000007401b,
  0x28041004801e00000430000034008000000d0020000000a010c021005001a0000000000000a,
  0x8000000d0020000000a010c021005001a000c0000080000002804100c000000c00000080000,
  0xb800000b8000003401e000c01b0054000010403000000300000041004801e00000430000034,
  0x31002c00a0078000008000000800000028043000002e000002e000000d010c0210050000,
  0x108013006c01500080220000031000000000c400b00800dd0d6c0b900f807a00d8019004404f,
  0x80000002800000800000080000002801a03e93ff4e380cc3fec06c0088079006800d0144003,
  0x1a000001a000c0440104030000003000480420374a5902700a801bc0640068006013c000,
  0x4800000800000080000002804100c000000c0000008000000800000028041004801a000c000,
  0xbf0036026c01001e4009001004f002804100c000000c00dd2ff0066026c02201e401b004004f,
  0xd00200000034008000000280430084014000002e000002e000000d000c01b005400000800dd,
  0x8000000280300374bfc019809b0088079006c010013c01200000200000020000000a010c000,
  0x1d0068000006c01a00540020118042004c0430084014000c0000080000002804100c0000,
  0x68000006c01a0054002011804203b9f5c02b4a3801b808a0074012003c050000001d006c015,
  0x1b0068015000804601080da7af40bb01d806f01e401d004804f004c043000001b0054000,
  0x13f003c026c01001e4009001004f000001b005400200dc018003c00b0078000006c015000001a,
  0xbc00000e000e00c4020002802703b96dd4eb0056026c03c01e401d0048050000001b00540dd,
  0x26c02e01e4027001004f0034026036cdfd02e402e01e8026006c013013c005000003800bc000,
  0x18021005001a036cafd02e402e01e8026003c007013c002000c036009c00b00b80dd19f0048,
  0x374dbc01dc0aa00cc08800b800f013c000000003400c8031008000000d002000280230000023,
  0xd0021005003c00dc033006000f00c8031008000a007c01e033002e026c027022000f002804e,
  0x54000000001b005400200d00210050018000000000d0021000001b0054000000001b0054002,
  0xd0021000001b0054000000001b005400200d0021005003c00dc033000000000d0021000001b,
  0x1e80260084013013c006000001b0054000000001b0054002000001b0054000000001b0054002,
  0x4802b002003800a400c00bc0dd1bf004e026c03401e4027001004f0038028036cdfd02e4034,
  0xd007900b4010013c0000068003011001d004c0ec2ff80cb2c2806600d007900980070140002,
  0xe4019004004100e802a004403e00c00dd2ff0066026c03401e4027002804f0374bfc019809b,
  0x2e000000d00f40390000000008800000880050064000011004200000000110042004c03d,
  0x19f0048026c02e01e4027001004f0034026036cdfd02e402e01e8026006c013013c005000002e,
  0xf00370000018000003c00dc018003c036009c00b00b80dd
]
private def certA_20 : List (List Nat) := [
  certA_20_0, certA_20_1, certA_20_2, certA_20_3, certA_20_4, certA_20_5,
  certA_20_6, certA_20_7, certA_20_8, certA_20_9
]

private def certA_21_0 : List Nat := [
  0xf403b00e000e00fc039006401000d400c00f00360034037006000f002c0250088005008c006,
  0x15000803300c803100000150000000005400200000150000000005400200cc03200c400a,
  0x1e4027001004f000002b00200ed63f980a02b0050010c0880094014014000700ec0000054000,
  0x1804f000803b00e000e00fc0190374efa02b0050010c08800a0015013c0dd13f003c026c02e,
  0x5c00700540dd13f003c026c01001e4009001004f000001a000c0d835740ac017008a010c020,
  0x80006013c00203b58fe60280ac014004302200250050050001c03b000001c005c000000001c,
  0x6401000d40290374efa02b0050010c08800a0015013c00000540000360d5d02b005c0228043,
  0x5c00700f40000000000000c03b00000150000000005400200f403b003803300c8031002803f,
  0x68000007001a0054002005c00700800cc00f40aa00e0079006800d013800300000170000000,
  0x300ec00000540000000015000803d00ec00e00cc03200c4000005c000000001c0054000,
  0x540000000015000803b003803300c8031002803f00640000000000002003d00000200000020,
  0xf40aa00e0079006800d013800300000150000000005400200000150000000005400200ec000,
  0xec00000540000000015000803b003803300c80310000015000001a000001a005400200800cc,
  0x1f00aa017805100ac005013c00800ec00e000002000000200000003000001500000000054002,
  0xc8031002801300f40fb20fc0dd1d2807c142405f014403c00b805100000000000003036469d,
  0x5000d0140003010c014004402900000170000000005c007010000000cc03200c40000000033,
  0xc8031008000000d0020000003300c80310028046010801300840ec22780ca13640a801c8046,
  0xcc03200c400a0084000007401503b84d902743ac02a006f01180140018050000800000d0033,
  0x15000803400cc03200c4020000001503742fc00d809b00400790024004013c0000054002,
  0xe802a0371fdd01d009b0180079011c03c013c00000540dd13f003c026c01001e4009001004f,
  0x1440460220025005004f001c03b00000170000000005c00700f403b00e000e00fc0390064010,
  0xc400a00f4038037443a02b0051011808800a0015013c0000054000000001500080da5ff40ac,
  0x5c00700ec038003803f006400000540000000015000803300c8031000000000cc032,
  0xa0015013c0000054000000001500080da5ff40ac01440460220025005004f001c03b0000017,
  0x540000000015000804300000000054000000001500080430050038037443a02b00510118088,
  0x2b0051011808800a0015013c00003697fd02b005101180880094014013c00700ec00e00e4000,
  0x50050001c00000540000000015000803300c8031000000000cc03200c400a00f4038037443a,
  0xd40290000035003003b00bc00e00b402c002402e00ac00803b587e60280ac012803d0220025,
  0x150000000005400200e0029036d87d02e405201e804a011403d013c00c00bc00000a4000,
  0xfc01900400180374e7a02b004a00f408800a0015013c0dd39e80ac012803d0220034008404f,
  0x7001500000d835740ac017008a010c020001804f0008017001c03b00e000e00d400c00d800d,
  0x13c00203b58fe60280ac014004302200250050050001c03b000001c005400000080170000000,
  0xd40290374efa02b0050010c08800a0015013c00000540000360d5d02b005c02280430080006,
  0x140000007001500000000070015000802b000001c0054000000001c005400200ac008005c007,
  0xb8079009c004013c00000540000000015000802b00200ee5b7552c015809b012007900bc024,
  0x3007001503744fc00f009b00400790024004013c0000068003000801703744fc00f009b,
  0x26c06001e404700f004f000003400c80310000034000003200c400a010c01400440290000000,
  0x1440460220025005004f001c03b00000170000000005c00700ec038003803a00a80dc7f74074,
  0x540000000015000802f000000900e00dd10e80ac01440460220028005404f00000da5ff40ac,
  0x5400200b402c002402e00ac00803b587e60280ac012803d02200250050050001c00000bc000,
  0x374e7a02b004a00f408800a0015013c0dd39e80ac012803d0220034008404f00000150000000,
  0x2e405e01e80560144049013c00e00d800d00e4029036d97d02e405e01e8056011403d013c00c,
  0x50050001c000005c0000000017001c03a00a800000540000000015000801100f4038036dafd,
  0x12803d0220034008404f00000150000000005400200b000903b587e60280ac012803d0220025,
  0x1180430050042004c01100d402900300270374e7a02b004a00f408800a0015013c0dd39e80ac,
  0x8400000d0020000003400800000028021000001d00540000068015000800301140440104012,
  0x680000068003005400203b58fe60280ac01a006102200250050050001c00000d0020000000a,
  0x110036013c00a0374efa02b0068018408800a0015013c0000074015000001d00000210000021,
  0x15000802100800d837740ac01d008a0184020003004f000c03403617dd02b00740228061,
  0x804000fc019004001803b5efe7a280ac01b8061022005500f8050003c0000074015000001d
]
private def certA_21_1 : List Nat := [
  0x2b006e0184088016003f013c0000000000000c01d00540d835740ac01b808a0184020001804f,
  0x1f000001a000001f00680030070015000802d00ac00800b0017001c00900e802a03759fa,
  0x800000600000070015000000000700150008018003c000007c000000001f000c01c0054000,
  0x7c000000001f000c02d002001c0054000000002d0020002005c000007001500000000070015,
  0x8000007001500000000070015000803f006000f006401000b0017001c000007c000000c000,
  0x54000000001a000c000000001a000001a000c01c00540020064000007001500000000070015,
  0xb00000000000000c01c0054000000000000680000068003007001500080000000000000c01c,
  0x13c00d000000000000030054000000001a000c000000001a000001a000c015000802d00ac008,
  0x1a000c01d004c002005c00000540000000015000802e037467c012009b00b8079009c004,
  0x20019000000000b400000b4008006401000700150374d3c01c40aa00cc08800a0009013c000,
  0x7001500000000070015000803d0064010005c00700380000000000000c000000002d000002d,
  0x4001703746fc013809b00d0079009c004013c0ee697582c017009b013807900d40240140000,
  0x1d00000150008044004c01200bc0000070015000000200640000070015000000200f4019,
  0x6401000f8030000001d00540f8357c0dc2b7495b01b808a0198035001805100080000074015,
  0xa800000540000000015000803d000001500000000054002006400000540000000015000803d,
  0x1900310050050000001c0054000000001c0054002010401200b002b005c00700b4008002403a,
  0x2404f000001a000c002005c000007001500000000070015000804103a4c1e03309d8026c069,
  0x1a00540020104012000c000007c000000001f000c01c00540dd44e80bb00a802901e4010,
  0xc002f003c04f04c84d906c40e003b406801900bb00c009800b8014003c0540000015000001a,
  0x700150000002005c000007001500000000070015000802c005c007007c0dd2ee00bb01ac099,
  0xf402f000001d00540000074000005400200bc00000f400e01180430050042004c0190040000,
  0xc001201080e95c780cc516009b01bc064016c03e01400000074015000001d00000150008000,
  0x46011404300500440104030000003e00bc0e958780cc516009b01a4064013c03e014000e,
  0x14000201000000074015000001d000001500080460108013010c01400640000118045010c000,
  0xc0000054000000001500080460108040000001d00540ee13641ad02700a801bc0640050006,
  0x100013010c000005c00000b000000b0017001c02103b84d906b409c02a007501900140030050,
  0x54000000001500080460108040000001d00540ee13641ad02700a801bc06400500060140002,
  0x1d005400000740000054002000001d00540000074000005400201180430050042004c000,
  0xf4019004000e00000150000000005400200f402f00000150000000005400200bc00e0108040,
  0x13807900d40240140007006400000540000000015000800000540000000015000803f006000f,
  0x4802f000001c0054000000801703746fc013809b00d0079009c004013c0ee697582c017009b,
  0x13641ad02700a801bc06400500060140002000001d0054000007400000540020110042004c041,
  0x540000000015000801900000150000000005400200f4019004004100f8030000001d00540ee,
  0x500ec51f80cb5028060011807900f8037014000a004402900000150000000005400200f4000,
  0x1a00540020118042004c02100800ec22780ca13640a801c8046005000d0140003010c034,
  0xe8050000001d00540ee136409d0eb00a801bc04600500060140002000001d0054000007401a,
  0x54002000001f000c02c00ac017001c02d002000900e802a03b4a7e0f30060026c04601e403f,
  0x1a000c002005c000007001500000000070015000801f000001c00540000068000007001a,
  0x7c00300700150550c02030cb380f440ff0ce40ce011803f02a803000a40100024056,
  0x5400200e000e00b002b005c00700b400803a923e23340ac011803f022003000bc050000001f,
  0x1c005400200e002f03a469e03304d8026c051011802b0050050000001c0054000000001c,
  0xef41100ce40df011803f02ec03302600280040009015000000680030008017000001c0054000,
  0x1c005400200e000e00b002b005c00700b400000e4000006400000e4019004001c0054132,
  0x7001500000000070015000803800bc0da5ff40ac01440460220025005004f000001c0054000,
  0x5400000800000080000002801a000001a00540020000015000001a0054002000c02c00ac000,
  0x22002800240540028002005c000008000000280150000000005400200000200000020000000a,
  0xfc03a02a8033022002800240530000020006800304bd40204043bc01180ce00f803702a8033,
  0x13c00000e40000000000000c0190000000000000300e4019004001c00541210ef00f001180ce,
  0x150000000005400200f4039006401000ec00d00e000e03748ba02b004600fc08800cc02e,
  0x11803f0140000005400004a0d6202440ff11740ae017009c013804600d402100180540008019
]
private def certA_21_2 : List Nat := [
  0x3b15fe032d40a019804601e403e00dc0500028041004803800bc0ed48f88ca02ec04e0134079,
  0xe4019004004100f803003b4bfe0f30066026c04601e403f00e8050000001500000000054002,
  0x150000000005400200f4039000001500000000054002006400000540000000015000803d,
  0x118042004c0430044034008401400800ee13640bd0ca00aa0100039005000d01400030028027,
  0x54000007401a000001a0054002000001d0054000007401a000001a005400201140440104012,
  0x1c005c000000001c005c00700740150360d5d02b006e02280610080006013c002000001d,
  0x6800000680150008037006000f00e802903b14de0234a3802a8062010c041003c050003002a,
  0xa800000540000068000006801500080370000015000001a000001a005400200600000054000,
  0x7401a000001a00540020118042004c03a00a40dd28e00bb01940990108041003c04f0030043,
  0x540020118042000001d00540ee13641ad02700a801bc06400500060140002000001d0054000,
  0x80000074015000001d006800000680150008046010801300e80290000015000001a000001a,
  0x540000068000006801500080460108000007401503b84d906b409c02a006f01900140018050,
  0x2ec0650264042010400f013c00c010c02a03b17be03294cb01dc063022004000e40500044000,
  0x2700a801bc06400500060140002004c03a00a40dd5ef007702a8045022004000e404f0374a38,
  0x3003700cc018003c0310000015000001a000001a00540020118042000001d00540ee13641ad,
  0x803c00d803200000150000000005400200f003b00d8032003403d00e000e00fc0390064010,
  0x54000000001500080fc63fc0dd1aa44d8026c050010c02b0050051002000000540000000015,
  0x1804f000803c00ec03600c800d00e000e00fc0190374efa02b0050010c08800b801b013c000,
  0x35740ac017008a010c020001804f000803c00d8032000001500000d835740ac017008a010c020,
  0x17008a010c020001804f00080ed63f980a02b0050010c08800940140140007000001500000d8,
  0xd8032003403f006401000a40dd3be80ac01400430220028005404f000001500000d835740ac,
  0x800f400000800000080000000c03b00000150000000005400200f403b003803c,
  0x5003c00d803200000150000000005400200b80e91a780cc136009b012c04000ac0140140008,
  0xfc01900000150000000005400200000150000000005400200d000000b800000b80000020034,
  0x8034005003a00a8000005400000000150008034000001500000000054002010c0340050011,
  0xd001400e802a00000150000000005400200000150000000005400200d000000540000000015,
  0x3800000540000000015000804300000150000000005400200d0000005400000000150008043,
  0x26c05f015005100b8050000001500000000054002036469d01f00aa017805100ac005013c008,
  0x14809b012c0880114040013800000800000080000000c03c00d8032003403d03b12be0320749,
  0x2a007201180140034050000c04300d0014004402900000170000000005c00700f003600c80cc,
  0x150000000005400200840200000015000001a000001a0054002008402003b089e03284d9,
  0xe802a000001500000000054002008402003b84d902743ac02a007501180140030050000c034,
  0x804300000150000000005400200d000000540000000015000804300d001400fc0390064010,
  0x5400000000150008034000001500000000054002010c034005003f006400000540000000015,
  0x804201000000074015000001d00000150008042004c039000001500000000054002010c000,
  0xc0110360d5d02b005c02280430080006013c002003003f0064010006000000540000000015,
  0x5e80bb019404201e4009001004f037437a02ec062010c0790024004013c0000080000008001a,
  0x94014014000700000200000020036c3dd0230043026003b008000c013c00300e000e00540dd,
  0x8042004c01100a40dd3be80ac01400430220028005404f00000ed63f980a02b0050010c088,
  0xa800000740150360d5d02b006e02280610080006013c00201000000074015000001d0000015,
  0x150000000005400200000150000000005400200d0000005400000000150008034005003a,
  0x804300000150000000005400200d0000008402000000210080000000c04300d001400e802a,
  0x50006014000201000000074015000001d00000150008042004c01100a400000540000000015,
  0x7400000540020118042004c04300d001400e802a000001d00540ee136409d0eb00a801bc046,
  0x1000000100013010c000005400000000150008034000004601080400000040000001d0054000,
  0x1b009b0178079015c03a013c01300e4029033005e026c0570220045010004e00300000118042,
  0x16004b00ac005013c008003403700cc00000540000000015000804200e802a004404003756fc,
  0x80000000c02d00b000900ac0da5ff40ac012c0400220025005004f001c02e036469d01f00aa,
  0xc80dd10e80ac012c0400220028005404f037443a02b004b010008800d0021013c0000080000,
  0x1c00680150008020000001c0054000007001a0054002007c00300ac017001c00800f0036
]
private def certA_21_3 : List Nat := [
  0x1c0054000000001c0054002008001f000000000b402c000002d00b00090070015000001a,
  0x20000001f000c01c00540dd44e80bb00a802901e4010002404f000002000680030008017,
  0x68000006801500080340084014008000000540000068015000800300b400900b8000008001f,
  0xd002d014000e000000000d002100000150000000005400200d0021005002000000000054000,
  0xd00210050020000c02e0000017000002b000002b005c00700bc0ec1ef809d1c2c0590138079,
  0x300340084014008001f0000015000001a000001a00540020000015000001a000001a0054002,
  0x1004f002c000005400000000150008000005400000000150008034008400000a400000a4000,
  0x6800303a897e02b434c00e401c01e4014001c050000800a009c0dd13f003c026c01c01e4015,
  0x220025005004f001c0dd19f0048026c01c01e4015001004f0034046007401300d00210050020,
  0x2a0000043010801100d80dd10e80ac012c0400220028005404f00000da5ff40ac012c040,
  0x374dbc01dc0aa0084088007000f013c0dd34f007102a8021022001c003c04f0000043010802a,
  0x140008037467c012009b00700790054004013c00d00c40dd0cf0039026c01c01e4015002804f,
  0x3802b03697fd02b004b01000880094014013c00700b80e91a780cc136009b012c04000ac014,
  0x2b0052012c088008401c013c00000dc0330000018000003700cc018003c02f00b402c002403b,
  0x2e401c01e8014003c007013c002008000300d8032033002d02a802801e401c005404e03748ba,
  0x1800000170000000005c00700f003700cc018003c046007401300d0021005001a036c97d,
  0x22001c003c04f0374d3c01c40aa0084088007000f013c000005c0000000017001c03c00dc033,
  0x6401000f003700cc018003c02000780cc007009b0054088003c00a01380dd36f007702a8021,
  0x5400000000150008026007c00800a400000b8026007c00000b8000009801f0020039003003f,
  0x5003f006400000b8026007c00000b8000009801f002003900a400000b8026007c00000b8000,
  0x5400200000150000000005400200d0021000002e009801f000002e0000026007c00800d0021,
  0x5c007009801f002003f006401000600dd4ae80ac017c0540220021007004f00000150000000,
  0xac017001c02e037513a02ec02a00a40790070015013c000007001500000000070015000802b,
  0x7004f00000170000000005c00700b8026007c0cc00b40aa00a00790070015013800000ac000,
  0xb402c000002d00b000900ac017001c026007c00800f003700cc0dd22e80ac01780570220021,
  0x1c02d002402e037513a02ec02a00a40790070015013c000000001c0054000000001c0054002,
  0x70015013800000540000000015000802c00ac000007001500000000070015000802c00ac017,
  0xa40000030034008401400b8026007c0cc00d009b00b4088008401c01380cc00b40aa00a0079,
  0x1e4015001004f003000000540000000015000800000a400000a40000030034008400000a4000,
  0x7401303b0a7e032c98a018002201e4014001c0500008011008800500a40dd15f0042026c022,
  0x940220050051001c000005c0000000017001c04501100410048021006800301180430050042,
  0x1e401b004004f03b8ab902f493b01a409800a0022005405000000fb5ffd34e0330ab901a4098,
  0x18009b0088079005400a013c0ec35f809d2a2c0740180079008801b01400dd29f0060026c022,
  0x136009b014404600c4014014000903746fc013809b00880790054004013c00e00e802a0374a7c,
  0x140002010401200b402b002002c03697fd02b005101180880094014013c00700bc0e91c780cc,
  0x803e00c00dd2ff0066026c02201e4015002804f00000ec2ff80cb262806600880790050007,
  0x2a802e01e4022006c04e000002e000003b00b800000ec00d010403e00c000000540000000015,
  0x32c98a019802201e4014001c05000080410048038033003302a802801e4022005404e0330033,
  0x2ff0066026c02201e401b004004f000002100680030118045010c0140110042007401303b0bfe,
  0x10403e0374bfc019809b0088079005400a013c0ec35f809d302c0740198079008801b01400dd,
  0xc002901e4022005404f000001c0054000000001c005400200b002b005c00700b400800a0009,
  0x5400200b402b002002c005c00700c002f037523a02ec03000bc079008801b013c0dd46e80bb,
  0x1e4022006c04e000003d00e4000006400000f4039006401000b402b000001c0054000000001c,
  0x1e4022006c04e000003d00e4000006400000f4039006401000b402b002002c033003302a802e,
  0xfc018003c03d00e4019004003000bc028033003302a802801e4022005404e033003302a802e,
  0x50007013c0020110042004c0190000015000000000540020000037009c000009c00000dc00b,
  0x15000000000540020110042010000001000000074015000001d0374ffb02e806c0088079,
  0x108040000001d005400000740dd3fec0ba01b002201e4014001c04f0008044010801300f4039,
  0x1c0500008011009c0dd13f003c026c01c01e4015001004f002c000005400000000150008044,
  0xc40000084020006800300d000a01180430050042007401303b0a7e032c98a018002201e4014
]
private def certA_21_4 : List Nat := [
  0x1e4015002804f0000021008001e000c03400c400a0000021008001e0000021008001a000c034,
  0x8001a000c0ea25f80ad0d30039007007900500070140002002803a00a80dd29f0060026c022,
  0x70079005400a013c000005c0000000017001c04300000170000000005c007010c0340084014,
  0x10c034008401400680db25f40b9007007a005000f001c04f0008020000c031037433c00e409b,
  0x780cc007009b0054088003c00a0138000005c0000000017001c04300000170000000005c007,
  0x3c0da5ff40ac012c0400220025005004f001c0dd19f0048026c01c01e4015001004f0034020,
  0x13c00e00d8032037443a02b004b010008800a0015013c00000dc0330000018000003700cc018,
  0x10c0000054000000001500080340084000010c034008401403746fc013809b00880790054004,
  0x4300000150000000005400200d0021000001500000000054002010c034008401400e0000
]
private def certA_21 : List (List Nat) := [
  certA_21_0, certA_21_1, certA_21_2, certA_21_3, certA_21_4
]

private def certA_22_0 : List Nat := [
  0xfc019004003c00d8032003403700cc018003c031002c00a0118021005001a000c01d004c002,
  0x24005c0000000024005c00700fc019000000000000050000000009400000940050000006,
  0x500b802b00200ed55f950a02b004a00dc0880094008014000700000000000005,
  0x50000000000000500d8032003403f006401000600dd2de80ac01280370220028002404f,
  0x800dd27e80ac00f80370220016002404f03b16fe032d68a01b005e01e405600dc0500000000,
  0x9400500240000000025001400000000250014028002400601140440104012010c0420044034,
  0x1400000a000900000000094000009400500000000094000009400500000000094000,
  0x26e00aa01a0031005c009014000900f80dd0de80bb01a004f01e4009001004f003800000a0000,
  0x14000600e80dd0de80bb018804301e4009001004f00300000000000001403000bc0ec2b7808d,
  0x940050000000009400000940050114044004802a00a40ec2b7808d26e00aa018801f005c009,
  0x2ec065026401e005c009013c006010c042000000000940000094005011404400000000094000,
  0x2500140450110041004803a00a40dd05e80bb019404201e4009001004f003002a03749b8,
  0x10401200e8029000000000940000094005011404401040000000025000002500140000000025,
  0x250000025001404501100410000000009400000940050000000009400000940050114044,
  0x50114044010401200e8029037417a02ec06501080790024004013c00c00a8000,
  0xd8032003403700cc018003c031002c034008000000000000014045011004100000000000005,
  0xac0080148008000000000000050000000000000500fc0190000000000000500fc019004003c,
  0x1403600c800d00fc01900400180000000000000500b810b14000ee0b6009d02e404a00f003a,
  0xfc03a0220016002404f03756fc01b009b0178079015c03a013c000000000000140000000000,
  0x5000002700000270000005010c042004403f006401000dc033006000f00c40dd06e80ac,
  0x2a000002a00940dd26e00bb01940990078017002404f0018005010c04200000270000027,
  0x108000009c000009c0000014000009c000009c0000014043010801100fc01900000270000027,
  0x700500000027036451d01f00aa01780450064005013c0050030000009c000009c0000014043,
  0x10c042004403f00640100060000009c000009c000001403903b12be03205c9026c05f0150045,
  0xe804f000002700000270000005010c042000002700000270000005000002700000270000005,
  0x1402e036469d01f00aa016004b00ac005013c008003403700cc0dd5bf006c026c05e01e4057,
  0x9c00000b800000b80000020027000002e0000026002000500f003600c8000009c000009c000,
  0x2404f001402003742fc00d809b00400790024004013c00a000002e009800000b80000098008,
  0x400790024004013c00b00780cc006c0aa0058079004000901380dd3ee80bb006001701e4010,
  0x140008037467c012009b00400790024004013c00d0118034008401400c402703744fc00f009b,
  0x2b03694fd02b004b00e80880094008013c00700b80e91a780cc0b6009b012c03a00ac008,
  0x7c00000b8000009801f002003c00dc033006000f00d8032033002d02a802801e4010002404e,
  0x7c00000b8000009801f002003c00dc0330000024005c0000000024005c007006000000b8026,
  0x26c04b00e802b002005000200dd19f0048026c01001e4009001004f0034034008400000b8026,
  0xa00790040009013800000ac0da53f40ac012c03a0220025002004f001c02e03a469e03302d8,
  0x180180000024005c0000000024005c00700f003700cc018003c03600c80cc00b40aa,
  0x26e0071026401e005c0090144006000002e009801f000002e0000026007c00800f003700cc000,
  0x1080790024004013c00c010802a00440dd34f007102a80210220016002404f03f0d3f2a380ad,
  0x20050001c03003b0ade02349b802a806800c40170024050002401200e8029037417a02ec065,
  0xc03e00bc0dd0de80bb01a004f01e4009001004f003802c03b5bbe592c09c01c40690220025,
  0x2ec06b01380790024004013c00e01100410374d3c01c40aa00cc08800a0009013c000000001a,
  0x140000000001a000c03000bc02c00240dd6eec09c01c40510220025002004f001c03e03741fa,
  0xbc00000a00090118045010c021005001a000c03e00e00ec34f80ca1d2c071014408800a0009,
  0x2404f001400000c002f00a000000c002f000002800240460114043000003000bc0280000030,
  0x5c0000000024005c00700780cc006c0aa0058079004000901380dd3ee80bb006001701e4010,
  0x2003d003802c0024046005001d004c03f0064010009001c005c007006000f006c0150000024,
  0x16c0990140031005c04f0000021007c00000840030000021007c0000084000007c00300b402b,
  0xb0000008401f0000021000c000008401f0000021000001f000c02d00ac00800f40dd40600bb,
  0x84000000c039037501802ec05b0264044007c017013c00000840000084000000c0390030006,
  0x9400000b402b000002d00ac02600200250014021000002500000250078005000c0000084000
]
private def certA_22_1 : List Nat := [
  0x1403300280210000026000002d00ac00000b402b0098008000000000b402b000002d00ac008,
  0x500e400c000001e00000250000025007800500d0033008000000780000094000009401e,
  0x210000021000000300a400000e4038003003d00380060000000000000500e40290000000,
  0xc0390030028000003900e002900000210000021000000300a400c00f402f000003900e0029,
  0x2f4de8026c07401b40170030050000c00000840000084000000c03900a400000840000084000,
  0x2e403e01e80360064011013c005000001e0000000007800500dc031002c033002802103b9019,
  0x250078005000000600b00000078000000001e001402c002403400cc0200000027037435b,
  0x26001402d00ac00800f400e00b000900740000078000000001e0014000000001e0000025,
  0x13c000007c01e03fdf5c74b80ad2ee006e022802f009000f0144003009800000140000098000,
  0x1803e03b54de4d6c0b901b807a019805b014c050004803d037501802ec05b026405000c4017,
  0x16c099011001f005c04f0000000009400500e400c001802c0000028000000000000030000028,
  0x9400500b402b002000000b402b000002d00ac01f00200030000000009400500e40dd40600bb,
  0x2b4bb801b808a00bc024003c05100000000094000009400500b402b000002600000250000026,
  0x25007800500d00210050033008000000780000094000009401e001403300280ff7d71d2e,
  0x5c7407c02a807601bc05b00ec04f000001e00000250000025007800500d0021000001e0000025,
  0x90050004800000f403800bc00000bc00000f4038003803900a40000000000001403900300d9,
  0x2b002003e00f402f0000000000000300f400e001803003b9f5d74b006e026c06601e4035,
  0x1f00aa01c0063007c00b013c00600440000000000000c03900a400000e400c00a0000000002b,
  0xe802900000000094000009400500000000094000009400500f40380038039003002a0364a9d,
  0x24012010800000c00000000000000c03000b000000b00090110000000002500000250014012,
  0xbc000000002d00ac00000b402b002003d003803000b00d9307407c02a807001a4031002c04f,
  0x3c04f000c00000b402b002003d003802c00240440104000000002d00ac00000b402b002003e,
  0xa000600f803d037501802ec05b026405000c4017013c000007c0dd2ee00bb01ac09900c002f,
  0xc039003002a00000000094005001803000b000000a80280000000000000300a8000,
  0x300f802f000003d003802a0000000000000300e803900a40000000000000c03a00a4000,
  0x300f803d00bc0000000000000c03d003802a0018030000003e00f402f0000000,
  0xf000d00b402b002002c0024046005001d004c03f006400000e803900a400000e400c00a8028,
  0x84000007c00300f00dd32600bb0154099012802b002c04f0000021007c0000084000007c003,
  0x8401f0000021000c03c00b80ee697582c017009b012007900bc024014000d0000021007c000,
  0x78005000c000008401e0000021000c000008401e0000021000001e000c025001400600b0000,
  0xa800000000250000025001402a000000000940000094005010c042004402100000250000025,
  0xd0033008000000780000094000009401e00140330028021000000000940000094005010c042,
  0x210000021000000300a400000840000084000000c00c000001e000002500000250078005,
  0xa400000840000084000000c029003000600bc0ee697582c017009b013807900d4024014000e,
  0x37a009b01d006d005c00c014000300000210000021000000300a000000840000084000000c038,
  0x1e001402c002403400cc02003617dd02b0074022806d0170036013c00a00840ee40640bd,
  0x7800500000260078000001401f000002d00ac00000b402b007c00800b00000078000,
  0x28000001f0000000007c0030000028001803c003402d00ac00800b0009010001d000001e,
  0xc00000a0000007c000000001f000c00000a000600f00dd32600bb0154099012802b002c04f,
  0x697582c017009b012007900bc024014000d007c0ff7d71d2e02b4bb801b808a00bc024003c051,
  0x98008000002d00ac00000b402b00980080094005001802c00000260078000001403c00b80ee,
  0xac00b013c000007c000000001f000c03c003402d00ac0080000026000002d00ac00000b402b,
  0x2500000250014000000c02d00ac000007c000000001f000c03c0374c9802ec055026404a,
  0x7c00303b637e89280bb01cc06e01e402f0090050005000000780000094000009401e0014000,
  0x2f000003800380290000000000000500300da80f40bb01d806f01e402f009004f0000021,
  0xd4024014001200bc0ee697582c017009b013807900d4024014000e0000000000000300e002f,
  0x3001101000000000000000c02800000000000003001803e00c00ee7d75d2c01b809b0198079,
  0xa80290364a9d01f00aa01c0063007c00b013c00600e80da7bf40bb01c006301e405c010c04f,
  0xc400b013c00900480420000030000003000b000000b00090110000000002500000250014012,
  0x300f802f036a07d02ec07001a4079017004f013c00e00c002c0364c1d01f00aa01c0069
]
private def certA_22_2 : List Nat := [
  0x26007800000000260078005007c000000001f000c02d00ac00800b000901100410000000,
  0xc00600c002c00000260078000001401f0374bb802ec06b026403000bc00f013c003,
  0x2500780050374d3c01c40aa0084088007000f013c00000940000094005000000300a8000,
  0xbc0ee697582c017009b013807900d4024014000e00c00000000000000c02a000001e0000025,
  0x5bf80cb0ca406c01e805e003400501400030074013000002a00a00000000000000c02a001803e,
  0x14402b001404f002002f00b00d91c7407c02a805e0144031001404f002400e011802100500ec,
  0x28045011001200f40dd4ae80ac017c054022003300b804f000002d00ac0d91a7407c02a805e,
  0x500c002f00b000000b0009011404400f800000d0033008000000d00200000033,
  0x144031001404f002400e01000dd31e00ac01b008a017c054004004f0000000000000500c002f,
  0xc000001802d00ac0d91a7407c02a805e014402b001404f002002f00b00d91c7407c02a805e,
  0x7c005013c006003004400f801200f40dd4ae80ac017c054022003300b804f00000000000000,
  0x10403a004403900e000000c002f000003000bc02c000002c0024029036459d01f00aa0178045,
  0xb402c002402b00200000000000000c03000bc0000000000000c03000bc02c000002c0024042,
  0xcc03200c400a00940000094006000000000940000094006007800300f00360034037002c005,
  0x25001803300c8031008000000cc03200c400a0078000000003300c803100800000080000,
  0x94000009400600bc00000cc031000000000cc031002803b00bc00e00b80000000025,
  0x800dd32600bb015409900e000d002c04f000c00a00dc0dd32600bb015409900f8019002c04f,
  0x34020000000000940000094006007800300cc031000003c00d802e000002e000003c00d800d,
  0xc802e000002e000003c00d80320034020007800000f003600c802e000002e000003c00d8032,
  0x32600bb015409900e000d002c04f0000027000003700c400b00cc00a000c025001800000f0036,
  0xd00200000033002804600740130084014000003700c40270000027000003700c400b00cc0dd,
  0xd002000000330028046000003400cc0200000034008000000cc00a007400000d00330080000,
  0xf00320034033002800000cc020000002000000330028046000001d004c00000d00330080000,
  0xd8031002c03c00c800d00cc0200000027000003700c400b00b8000009c00000dc03600c400b,
  0xc802e000003700c40270000027000003700c400b00b800000dc03600c402700000270000037,
  0x8801b013c00000b800000f0036003403700d400b003000000dc03600c40270000027002c03c,
  0xec29f80cb28280600088079006800d01400030104012004402903750ba02ec0420104079,
  0x88079006800d0144003010801d004c03a00a800000c00dd29f0060026c02201e401b004004f,
  0xd800d00dc00b0084014000c0000000000000c042000001d000000003e93ff4e380cc3fec06c,
  0xcc031008000000000000018034008000a00dc0270000000000000600b80000000000001803c,
  0x84088007000f013c0fc36fca8e02b4a3801dc099007801d003c051001800000000000018034,
  0xf003600c800d00dc031002c033002801e00000330080000008000000cc00a0374dbc01dc0aa,
  0x3403700c4027000002e0000000000000600f003600c800d00dc031002c033008000000b8000,
  0x380280330034026c0270220021005804e001800000f003600c802e000002e000003c00d8032,
  0xf80300374bfc019809b00d0079009c00a013c01200bc0dd1bf004e026c03401e4027001004f,
  0x26c027022001b005804e001400000f4039000003f006400000fc03d00e4019004003800a400c,
  0x12009b00b8079009c004013c00d007c01e033002e026c027022000f002804e000c026033002e,
  0x64010009001c005c0000000000003003700d8031009c00b00cc032008000a00f002e037467c,
  0x8400000000000014021000000300f003600c800d00dc031002c0330028046005001d004c03f,
  0xc03500300ec5bf80cb562806c01480790128037014000000ec00e000001e00000000078005,
  0x264038003400b013c00300d00ec5bf80cb502806c011807900f8037014000000840000084000,
  0x2a000000000940000094005010c04200440000000025001400600840200374c9802ec055,
  0x16c09800ec0170030050000c03400cc00000000000014000000002500000250014043010802a,
  0x250014000000002500000250014000002400000000250014006008402003b901902f43eb,
  0x94000009401e0014009000001e0000025007800500180210080000000000000140000000025,
  0x9401e0014043010802a000002a000001e000002500000250078005010c04200440000078000,
  0x30050000c0000078000000001e001400000780000094000009401e001400000780000094000,
  0x13c005000001e0000000007800500dc031002c033002802103b901902f4de8026c07401b4017,
  0x14009000001e00000250078005001803400cc0200000027037435b02e403e01e80360064011,
  0x1e00000000078005000000000780000094000009401e001400000780000094000009401e
]
private def certA_22_3 : List Nat := [
  0x300e40dd40600bb016c099011001f005c04f0000000000000300e400c00a0009001801d,
  0x9400500e40dd40600bb016c099011001f005c04f000002f000003d00e000e00e400c0000000,
  0x3003d0038009000001e04c14e20344a3803b806e016c0bb011c099007801d003c054000c000,
  0x2d002003d037501802ec05b026405000c4017013c00000e403800a400000a400000e4038,
  0xe000e00e400c000001f05014e34d880d12ee00ee01b805b02ec053026403000bc00f0154003,
  0x26c061022005b011004e004402900000000094000009400500bc00000000250000025001403d,
  0x16c03e01400000000000000c03700d400b00e802a00000000094000009400500e802a033006e,
  0x10400f014c0ec5c780ca506c05b0104088003000b014000300dc0e95c780cc516009b01bc064,
  0x536c0b901b807a018005b011c04f004403900a40000484a3803800ed01b806402ec05b0264045,
  0xc03000000000000003004803d003800000f403800bc00000bc00000f4038003803a00a80dd,
  0x300f803003b54de4d6c0b901b807a019805b014c050004803d00bc0000000000,
  0x11c04f004403900a400000dc00000dc035002c00000cc0000000033002803d00e000e00e400c,
  0x440000000000000c028000000000000030000028002403a00a80dd536c0b901b807a018005b,
  0x940050000000000000300f40380038039003002a0364a9d01f00aa01c0063007c00b013c006,
  0x3e00f400000f800000f400e011000000000250000025001401200e802900000000094000,
  0xe000000e800000e4038003003d00380300364c1d01f00aa01c006900c400b013c0090048042,
  0x300a00090018044010400000e8039000003a0000039003003e00bc00000e8039,
  0x3800900a80000000000000c03a00e40dd40600bb016c099011001f005c04f00000390030030,
  0x300e400c00c00000000000000c03e00f40dd40600bb016c0990140031005c04f000003d,
  0x300f400e00c00000000000000c03a00e40290000000000000300e80290000000,
  0x28002403a00e4029000003e000003d00e000e00e400c00a80000000000000c03e00f402f,
  0xd8032003403700c400b00cc00a0118014007401300fc019000003000a00000000000000c030,
  0x1e404a00dc050000003b00380000078000000001e0014021000000000000050084000000c03c,
  0x32d40a01b004601e403e00dc05000000210000021000000300d400c03b16fe032d58a01b0052,
  0x5010c042004402100800dd32600bb015409900e000d002c04f000c03403b16fe,
  0x1800000000250000025001801e001400300d003300000000000005010c04200000000000005,
  0x94005000000900000000094005001802100800dd41ec0ba01c802201e401a003404f0000025,
  0x9401e0014009000001e00000250078005001802100800000000000001400000000000094000,
  0x1400000780000094000009401e001400000780000094000009401e001400000780000094000,
  0x1b40170030050000c03400cc0d85f740ac01d008a01b405c00d804f00280000078000000001e,
  0x94000009401e001400000240000078000009401e0014006008402003b901902f4de8026c074,
  0x78000000001e000c02500140280024006010001d000001e0000000007800500000000078000,
  0x20003000002d000001f0078000000001f007800300b4026002002500140000078000000c000,
  0x1402d00200090000026007c00000b400000b4026007c0080078000009800000b400000b4026,
  0x30094005000001f0078000000c0260000025000001f0078000000001f00780030098025,
  0x7c008009400000b400000b4026007c008009401e0014003000001f0078000000c026000001f,
  0x20000000002d000002d0020025000002d000002d009800800940050084014000002d000002d,
  0x280dd36f007702a8021022001c003c04f000002500000250014000009800000b400000b4026,
  0x37435b02e403e01e80360064011013c005000001e00000250000025007800500dc031002c033,
  0x2d000002d007c008009400000b400000b4026007c008009401e00140330080000009c025,
  0xc03800a400000a400000e000c0038000009801f000002d000002d009801f002001e000001f,
  0x14038003800c0000000000000300e00290000000000000300a400c00bc0000000000,
  0xc00000a000900dc00b00a400000bc0dd176c0b9014007a0108031008c04f0024000,
  0x30000028002403703ade7e0330ab801bc099015403e00880500000000000000300a0000,
  0x18c01f002c04f001803a0369efd02ec070018c0790170043013c00c004404000000280000000,
  0x38012010800000000250000025001404400000000000003004802a00a40d92a7407c02a8070,
  0xc002f0364c1d01f00aa01c006900c400b013c00900f80da81f40bb01c006901e405c013c04f,
  0x2402a0000000009400500c00000000000000c02800240060110041000002a000002a0000006,
  0x300e80290000000000000300e8029000000000000030030030000000000b4008,
  0xa000900e802900000000000005003002a0000000000000300e8029000003a00a40000030030
]
private def certA_22_4 : List Nat := [
  0x3b16fe032c32901b007a017800d0014050000c01d004c00000c00280000000000000300c0000,
  0xcc0200000034008000000cc00a036451d01f00aa01780450064005013c00500300460084014,
  0x34008000000cc00a010c042004403903b12be03205c9026c05f015004500700500000034,
  0x1403400cc02000000340080000000000000140330028043010803a000003400cc020,
  0x36459d01f00aa0178045007c005013c00600300400374c7802b006c022805f0150010013c000,
  0x300000000000003000000900940d9147407c02a805e0114019001404f0014029,
  0x1f00aa017805100c4005013c009003804200e801100e40dd4ae80ac017c0540220021007004f,
  0xa40000000000000c02a00a40000018044010403e004803d00e00000000000001402f036471d,
  0x114044004802d00ac00800b000901180140074013009001c005c00700fc0190040018000002a,
  0x1f000c04501100dd40600bb01b409901a0031005c04f0000021007c0000084000007c003,
  0x8401f0000021000c02e03b96dd54b0056026c04801e402f00900500034000008401f0000021,
  0x78005000c000008401e0000021000c000008401e0000021000001e000c025001400600b0000,
  0x1f000002d00ac00000b402b007c008008400000000250000025001402100000250000025,
  0x15809b013807900d4024014000e00000210000021000000300a400000840000084000000c00c,
  0x5c00c014000300000210000021000000300a0000000002b000002b002000600bc0ee5b7552c,
  0xb000900d002003617dd02b0074022806d0170036013c00a00840ee40640bd37a009b01d006d,
  0x2404000740000078000000001e00140000078000000001e001402c000001e00000000078005,
  0xc0280000026000002500000260094005000001f0000000007c00300a000600b402b002002c,
  0x1400000a0006007c0ff7d71d2e02b4bb801b808a00bc024003c051000c000007c000000001f,
  0x200000078000000c0000078000000001e000c025001400600b000000a0000009801e0000025,
  0x78000009400000980250078005007c0000098000009400000980250014000007c00300b402b,
  0xc0ed8dfa24a02ec07301b807900bc024014001400000000094000009400500b402b0000026,
  0x500a40000000000001400c036a03d02ec07601bc07900bc024013c000008401f,
  0x7d75d2c01b809b019807900d4024014001200bc0ee5b7552c015809b013807900d4024014000e,
  0x2a8070018c01f002c04f001801101000000000000000c02800000000000003001803e00c00ee,
  0x940000094005004803a00a40ee5b640bd52a00aa01c00630158043014000c00a80d92a7407c,
  0xb00d9307407c02a807001a4031002c04f002401201080000000025000002500140440000000,
  0xb000901100410000000000000300f802f03b96d902f562802a807001a4056013c0500038030,
  0xb0000007c0dd2ee00bb01ac09900c002f003c04f000c000007c000000001f000c02d00ac008,
  0x380300000000000000300a8000000002d00ac00000b402b002002a000000000000030018030,
  0x2000000a80280000000000000300a800600f802f03b96dd54b0056026c04e01e40350090050,
  0x1100300000030000004501100120084000000001e00140030118014007401300b402c002402b,
  0x2f4de8026c07401b40170030050000c000011404400c000000c0000011404400480210000045,
  0x940000094005000000300000000094005001804000740000078000000001e001402103b9019,
  0x300bc0000000000000c02f000000e000001e0000025000002500780050000000,
  0x1100300000000000000300f802f03b96d902f562802a807001a4056013c05000380300048040,
  0x9c08800840160138006000002a0000000000000300a8000001804201040000000000000c011,
  0x26c03401e4027002804f004802f03746fc013809b00d0079009c004013c00e00a00cc00d009b,
  0x1004f0034026033002e026c027022001b005804e00140000000000000c03e00c00dd2ff0066,
  0xc8020002801f00780cc00b809b009c088003c00a013800300b80dd19f0048026c02e01e4027,
  0x940000094006009801f002001e001400301180140074013009001c005c00000d8031009c00b,
  0x41ec0ba01c802201e401a003404f0000000007c00800940060000000009400000940060000000,
  0xd00200000027033003e026c0370220019003804e001400000000000014031002c00a00840dd,
  0x940050018034008000000000000014043010800000000000014000000000000140430108011,
  0x1e0014031002c00a00840000000000001400000000000094000009400500000090000000,
  0x25007800500180340080000009c0dd0d6c0b900f807a00d8019004404f00140000078000,
  0x9401e001400000780000094000009401e001400000780000094000009401e0014009000001e,
  0x3b901902f4de8026c07401b40170030050000c0000078000000001e001400000780000094000,
  0x78005000001e00000250078005001803400800d85f740ac01d008a01b405c00d804f0028021,
  0x1e000c02500140280024006010001d000001e00000000078005000001e00000250000025
]
private def certA_22_5 : List Nat := [
  0x9800000b400000b4026002000000b400000b4026002002500140000078000000c0000078000,
  0x300980000094005000002600000250000026009400500b40080024000007c01e0000003,
  0x9400000940050000000009400000940050084014000002500000250078005000c000007c01e,
  0x78005008000000780000094000009401e001400a0374dbc01dc0aa0084088007000f013c000,
  0xb4026007c0080078000007c00000b400000b401f0020025000002d000002d009801f0020025,
  0xbc0000000000000c03800a40000000000000c0290000038003000e0000026007c00000b4000,
  0x2400000a000000000280024038003800c0000000000000300e00290000000000000300a400c,
  0xc00000a000900440290000000000000300bc0dd176c0b9014007a0108031008c04f,
  0xc028000000000000030000000000000300a000900e802a0000000000000300a0000,
  0x52a00aa01c00630158043014000c00a80d92a7407c02a8070018c01f002c04f00180110100000,
  0x1a4031002c04f002401201080000000000000c04400000000000003004803a00a40ee5b640bd,
  0xc03e00bc0ee5b640bd58a00aa01c0069015804f014000e00c00d9307407c02a8070,
  0xc00000000000000c00900a80000000000000c0300000000000000300a000900180440104000,
  0xa400000e8029000000c00c00000118045010c0000000021000002100000030118045010c014,
  0xa00000000000000c0300000028002403a00a40000000000000c00c00a80000000000000c03a,
  0x1b007a017800d0014050000c0ec5bf80cb5a2806c01780790158037014000a00740130000030,
  0x14035036d97d02e405e01e8056011403d013c00b003004600d0021005002003b16fe032c329,
  0x10801100e40cc017809b015c08801140400138000009c0d9147407c02a805e0114019001404f,
  0x1000dd5bf006c026c05e01e405700e804f00000000000005010c04200e800000000000014043,
  0x36d97d02e405e01e8056011403d013c00b00a40d9167407c02a805e011401f001404f001800c,
  0xe802a0000000000000300e802a004402700940d9147407c02a805e0114019001404f0014035,
  0xc4005013c009003804200e801100e40cc017809b015c088011404001380000000000000c042,
  0xa8029000000600ec0db6bf40b9017807a0158051012404f003402f036471d01f00aa0178051,
  0x250014006011004100f801200f4038033005e026c0570220051013004e000002a00a4000,
  0xa8029000003000bc00000c002f000000900a802903a90be23340ac0178057022001e0074050,
  0x800d90c7407c02a805800e400d001404f000c00a000003000bc028000003000bc00000a0009,
  0x16004b00ac005013c0080034027036451d01f00aa016003f0064005013c005002c0340084014,
  0x9001c005c007000002e000002e0000008009400600f00000000025001802e036469d01f00aa,
  0x1402d002402e036469d01f00aa016004b00ac005013c0080034037000002400700170000000,
  0x9400000940060098008001403c00d8000009c000009c0000014000009c000009c000,
  0x2e000002e00000080094006009c000009001c005c00000ac00000ac0240070017001c02e,
  0x600b80260000000000000600b8000000000000180260020027000002e000002e0000008,
  0x2ec071026405a0164039013c01001180ec5ef80ca5d2c07701bc088016003901400130000000,
  0x2a7407c02a8070018c01f002c04f001801101000dd5ef007702a805d022005800e404f03756b8,
  0x374d3c01c40aa0084088007000f013c0000094000009400500a80000018043010800000a80d9,
  0xa400c0094006009c0d9147407c02a805800fc019001404f001400b00cc0000000000001402a,
  0x4003c00c800000800000080000000c02e036469d01f00aa016004b00ac005013c0080034035,
  0x8402000000210080000000c03400500190000020007c000008000300b800000b80000020019,
  0x1380dd72e80bb016805901e404600fc04f0040029000002000000200000003000000000d0000,
  0x70017001c04003756fc01b009b011807900fc03a013c01300e40cc01740aa0160079011803f,
  0x16003f008804f03b99b90330ff802a805a016403f00880500040000009001c005c0000000024,
  0x301000ee4dec0cc3fe006c022803f00e8022014001300e402900300dd16e00bb0174099,
  0xbc00e00b400900b80d91a7407c02a8058012c02b001404f002000d00dc03100000200000020,
  0x200000003009c000001402c00ac000009c000009c000001402c00ac0240070017001c03b,
  0x12c04f004002f000000000800000080000000c01900000190040024007001700000270000020,
  0xb002b009001c005c00700f40cc01740aa0160079014804b01380dd72e80bb016805901e4052,
  0x33117802a805a016404b00d0050004000000800000080000000c0240070017000002c00ac000,
  0xa00dd10e80ac012c0400220034008404f00180dd1ce00bb0174099016004b00d004f03b9b39,
  0x9400600ac0240070017001c026007c0080078005000c03c00d8032000002000000200000003,
  0x94000009400600b400900b8000000002500000250018024007001700000000094000
]
private def certA_22_6 : List Nat := [
  0xac0240070017001c025001801f00200270000028036ce7d02e403401e802c0084019013c006,
  0x9001c005c007009400600b8000009001c005c00000ac0240070017001c000009001c005c000,
  0x5002000000240070017000002b000002b009001c005c00700000240070017000002b000002b,
  0xac0240070017001c02e000000000000250000025001801900000190040026002000500d0021,
  0x2b009001c005c0070020025001802700000240070017000002b000000000940000094006,
  0x9001c005c00700b8000009001c005c00000ac00000ac0240070017001c02e00000240070017,
  0x98008009c00000b800000b80000020000009001c005c0cc00b809b009c088003c00a0138000,
  0x240070017000002b000002b009001c005c00700b80000000000000000600640000064010,
  0x2a806e016c059003c050004001d004c0000118000007400000000000018046007401300b8026,
  0x270077018c088006400e013c0050044046000002700000270000005010001903a47be01f438c,
  0x2700000050064010010c04203b0d3e0328acb01c4063022001c003c05000000270375fbb,
  0x2d00b000900ac0240070017001c026007c00800780050080000010000001000190000027,
  0x2402e000000000d002100000340084014009001c005c00000000000094000009400600b402c,
  0x13c006000000000940000094006009001c005c00000b002b000002c00ac0240070017001c02d,
  0x9001c005c00700d0021005001f002002500180270000028036ce7d02e403401e802c0084019,
  0xb002b000002c00ac0240070017001c02d002402e000000000d002100000240070017000002b,
  0x22001b005804e000000000b000000b0009009001c005c00700b801f0000000009001c005c000,
  0x3b07be027458b016404201e4022006c0500030000000000000240240070017033002e026c027,
  0xb402c002402b009001c005c007009801f0020027007800000b801f000002e000001f0020029,
  0xd00210000000000000600d00210050024007001700000000000000001802d00b0000,
  0x9001c005c0000000000001802c00ac0000000000001802c00ac0240070017001c02d002402e,
  0x18034008401400b8026007c00000a00cc00d009b00b4088008401c013800600000000000006,
  0x9001c005c007000000600d00210000000009001c005c00000000240070017001c000,
  0x3000000000240070017
]
private def certA_22 : List (List Nat) := [
  certA_22_0, certA_22_1, certA_22_2, certA_22_3, certA_22_4, certA_22_5,
  certA_22_6
]

private def hpSpecB : List (Nat × Bool × Nat) := [
  (0, true, 0x1e), (0, false, 0xe0), (1, true, 0x3c), (1, false, 0xc1),
  (2, true, 0x38), (3, true, 0xf0), (3, false, 0x7), (6, true, 0x87)
]

private def triListB : List (Nat × Nat × Nat) := [
  (0, 1, 5), (0, 2, 5), (0, 3, 5), (0, 3, 6), (0, 3, 7),
  (0, 4, 5), (0, 4, 6), (0, 4, 7), (1, 3, 6), (1, 3, 7),
  (1, 4, 6), (1, 4, 7), (1, 5, 6), (1, 5, 7), (2, 3, 6),
  (2, 3, 7), (2, 4, 6), (2, 4, 7), (2, 5, 6), (2, 5, 7)
]

private def crListB : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 1, 1, 1, 0, 5, 1, 2),
  (0, 1, 2, 1, 0, 5, 1, 3),
  (0, 1, 5, 1, 0, 5, 1, 4),
  (0, 0, 12, 2, 1, 5, 0, 6),
  (0, 0, 13, 2, 1, 5, 0, 7),
  (1, 1, 2, 1, 0, 5, 2, 3),
  (1, 1, 5, 1, 0, 5, 2, 4),
  (1, 0, 18, 2, 2, 5, 0, 6),
  (1, 0, 19, 2, 2, 5, 0, 7),
  (2, 2, 3, 2, 0, 3, 5, 6),
  (2, 2, 4, 2, 0, 3, 5, 7),
  (2, 1, 5, 1, 0, 5, 3, 4),
  (3, 2, 4, 2, 0, 3, 6, 7),
  (3, 1, 6, 1, 0, 6, 3, 4),
  (3, 0, 8, 0, 3, 6, 0, 1),
  (3, 0, 14, 0, 3, 6, 0, 2),
  (4, 1, 7, 1, 0, 7, 3, 4),
  (4, 0, 9, 0, 3, 7, 0, 1),
  (4, 0, 15, 0, 3, 7, 0, 2),
  (5, 2, 6, 2, 0, 4, 5, 6),
  (5, 2, 7, 2, 0, 4, 5, 7),
  (6, 2, 7, 2, 0, 4, 6, 7),
  (6, 0, 10, 0, 4, 6, 0, 1),
  (6, 0, 16, 0, 4, 6, 0, 2),
  (7, 0, 11, 0, 4, 7, 0, 1),
  (7, 0, 17, 0, 4, 7, 0, 2),
  (8, 2, 9, 2, 1, 3, 6, 7),
  (8, 1, 10, 1, 1, 6, 3, 4),
  (8, 1, 12, 1, 1, 6, 3, 5),
  (8, 0, 14, 0, 3, 6, 1, 2),
  (9, 1, 11, 1, 1, 7, 3, 4),
  (9, 1, 13, 1, 1, 7, 3, 5),
  (9, 0, 15, 0, 3, 7, 1, 2),
  (10, 2, 11, 2, 1, 4, 6, 7),
  (10, 1, 12, 1, 1, 6, 4, 5),
  (10, 0, 16, 0, 4, 6, 1, 2),
  (11, 1, 13, 1, 1, 7, 4, 5),
  (11, 0, 17, 0, 4, 7, 1, 2),
  (12, 2, 13, 2, 1, 5, 6, 7),
  (12, 0, 18, 0, 5, 6, 1, 2),
  (13, 0, 19, 0, 5, 7, 1, 2),
  (14, 2, 15, 2, 2, 3, 6, 7),
  (14, 1, 16, 1, 2, 6, 3, 4),
  (14, 1, 18, 1, 2, 6, 3, 5),
  (15, 1, 17, 1, 2, 7, 3, 4),
  (15, 1, 19, 1, 2, 7, 3, 5),
  (16, 2, 17, 2, 2, 4, 6, 7),
  (16, 1, 18, 1, 2, 6, 4, 5),
  (17, 1, 19, 1, 2, 7, 4, 5),
  (18, 2, 19, 2, 2, 5, 6, 7)
]

private def pluckQuadB : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 8, 0, 13, 0, 1, 2, 3),
  (1, 8, 2, 7, 0, 1, 2, 3),
  (1, 9, 0, 14, 0, 1, 2, 4),
  (1, 9, 3, 7, 0, 1, 2, 4),
  (0, 15, 1, 10, 0, 1, 2, 5),
  (0, 15, 4, 7, 0, 1, 2, 5),
  (1, 11, 0, 16, 0, 1, 2, 6),
  (1, 11, 5, 7, 0, 1, 2, 6),
  (1, 12, 0, 17, 0, 1, 2, 7),
  (1, 12, 6, 7, 0, 1, 2, 7),
  (2, 9, 0, 18, 0, 1, 3, 4),
  (2, 9, 3, 8, 0, 1, 3, 4),
  (0, 19, 2, 10, 0, 1, 3, 5),
  (0, 19, 4, 8, 0, 1, 3, 5),
  (5, 8, 0, 20, 0, 1, 3, 6),
  (5, 8, 2, 11, 0, 1, 3, 6),
  (6, 8, 0, 21, 0, 1, 3, 7),
  (6, 8, 2, 12, 0, 1, 3, 7),
  (0, 22, 3, 10, 0, 1, 4, 5),
  (0, 22, 4, 9, 0, 1, 4, 5),
  (5, 9, 0, 23, 0, 1, 4, 6),
  (5, 9, 3, 11, 0, 1, 4, 6),
  (6, 9, 0, 24, 0, 1, 4, 7),
  (6, 9, 3, 12, 0, 1, 4, 7),
  (0, 25, 4, 11, 0, 1, 5, 6),
  (0, 25, 5, 10, 0, 1, 5, 6),
  (0, 26, 4, 12, 0, 1, 5, 7),
  (0, 26, 6, 10, 0, 1, 5, 7),
  (5, 12, 0, 27, 0, 1, 6, 7),
  (5, 12, 6, 11, 0, 1, 6, 7),
  (2, 14, 1, 18, 0, 2, 3, 4),
  (2, 14, 3, 13, 0, 2, 3, 4),
  (1, 19, 2, 15, 0, 2, 3, 5),
  (1, 19, 4, 13, 0, 2, 3, 5),
  (5, 13, 1, 20, 0, 2, 3, 6),
  (5, 13, 2, 16, 0, 2, 3, 6),
  (6, 13, 1, 21, 0, 2, 3, 7),
  (6, 13, 2, 17, 0, 2, 3, 7),
  (1, 22, 3, 15, 0, 2, 4, 5),
  (1, 22, 4, 14, 0, 2, 4, 5),
  (5, 14, 1, 23, 0, 2, 4, 6),
  (5, 14, 3, 16, 0, 2, 4, 6),
  (6, 14, 1, 24, 0, 2, 4, 7),
  (6, 14, 3, 17, 0, 2, 4, 7),
  (1, 25, 4, 16, 0, 2, 5, 6),
  (1, 25, 5, 15, 0, 2, 5, 6),
  (1, 26, 4, 17, 0, 2, 5, 7),
  (1, 26, 6, 15, 0, 2, 5, 7),
  (5, 17, 1, 27, 0, 2, 6, 7),
  (5, 17, 6, 16, 0, 2, 6, 7),
  (2, 22, 3, 19, 0, 3, 4, 5),
  (2, 22, 4, 18, 0, 3, 4, 5),
  (2, 23, 3, 20, 0, 3, 4, 6),
  (2, 23, 5, 18, 0, 3, 4, 6),
  (2, 24, 3, 21, 0, 3, 4, 7),
  (2, 24, 6, 18, 0, 3, 4, 7),
  (5, 19, 2, 25, 0, 3, 5, 6),
  (5, 19, 4, 20, 0, 3, 5, 6),
  (6, 19, 2, 26, 0, 3, 5, 7),
  (6, 19, 4, 21, 0, 3, 5, 7),
  (6, 20, 2, 27, 0, 3, 6, 7),
  (6, 20, 5, 21, 0, 3, 6, 7),
  (5, 22, 3, 25, 0, 4, 5, 6),
  (5, 22, 4, 23, 0, 4, 5, 6),
  (6, 22, 3, 26, 0, 4, 5, 7),
  (6, 22, 4, 24, 0, 4, 5, 7),
  (6, 23, 3, 27, 0, 4, 6, 7),
  (6, 23, 5, 24, 0, 4, 6, 7),
  (5, 26, 4, 27, 0, 5, 6, 7),
  (5, 26, 6, 25, 0, 5, 6, 7),
  (8, 14, 7, 18, 1, 2, 3, 4),
  (8, 14, 9, 13, 1, 2, 3, 4),
  (8, 15, 7, 19, 1, 2, 3, 5),
  (8, 15, 10, 13, 1, 2, 3, 5),
  (11, 13, 7, 20, 1, 2, 3, 6),
  (11, 13, 8, 16, 1, 2, 3, 6),
  (12, 13, 7, 21, 1, 2, 3, 7),
  (12, 13, 8, 17, 1, 2, 3, 7),
  (9, 15, 7, 22, 1, 2, 4, 5),
  (9, 15, 10, 14, 1, 2, 4, 5),
  (11, 14, 7, 23, 1, 2, 4, 6),
  (11, 14, 9, 16, 1, 2, 4, 6),
  (12, 14, 7, 24, 1, 2, 4, 7),
  (12, 14, 9, 17, 1, 2, 4, 7),
  (11, 15, 7, 25, 1, 2, 5, 6),
  (11, 15, 10, 16, 1, 2, 5, 6),
  (12, 15, 7, 26, 1, 2, 5, 7),
  (12, 15, 10, 17, 1, 2, 5, 7),
  (11, 17, 7, 27, 1, 2, 6, 7),
  (11, 17, 12, 16, 1, 2, 6, 7),
  (9, 19, 8, 22, 1, 3, 4, 5),
  (9, 19, 10, 18, 1, 3, 4, 5),
  (8, 23, 9, 20, 1, 3, 4, 6),
  (8, 23, 11, 18, 1, 3, 4, 6),
  (8, 24, 9, 21, 1, 3, 4, 7),
  (8, 24, 12, 18, 1, 3, 4, 7),
  (8, 25, 10, 20, 1, 3, 5, 6),
  (8, 25, 11, 19, 1, 3, 5, 6),
  (8, 26, 10, 21, 1, 3, 5, 7),
  (8, 26, 12, 19, 1, 3, 5, 7),
  (12, 20, 8, 27, 1, 3, 6, 7),
  (12, 20, 11, 21, 1, 3, 6, 7),
  (9, 25, 10, 23, 1, 4, 5, 6),
  (9, 25, 11, 22, 1, 4, 5, 6),
  (9, 26, 10, 24, 1, 4, 5, 7),
  (9, 26, 12, 22, 1, 4, 5, 7),
  (12, 23, 9, 27, 1, 4, 6, 7),
  (12, 23, 11, 24, 1, 4, 6, 7),
  (12, 25, 10, 27, 1, 5, 6, 7),
  (12, 25, 11, 26, 1, 5, 6, 7),
  (14, 19, 13, 22, 2, 3, 4, 5),
  (14, 19, 15, 18, 2, 3, 4, 5),
  (13, 23, 14, 20, 2, 3, 4, 6),
  (13, 23, 16, 18, 2, 3, 4, 6),
  (13, 24, 14, 21, 2, 3, 4, 7),
  (13, 24, 17, 18, 2, 3, 4, 7),
  (13, 25, 15, 20, 2, 3, 5, 6),
  (13, 25, 16, 19, 2, 3, 5, 6),
  (13, 26, 15, 21, 2, 3, 5, 7),
  (13, 26, 17, 19, 2, 3, 5, 7),
  (17, 20, 13, 27, 2, 3, 6, 7),
  (17, 20, 16, 21, 2, 3, 6, 7),
  (14, 25, 15, 23, 2, 4, 5, 6),
  (14, 25, 16, 22, 2, 4, 5, 6),
  (14, 26, 15, 24, 2, 4, 5, 7),
  (14, 26, 17, 22, 2, 4, 5, 7),
  (17, 23, 14, 27, 2, 4, 6, 7),
  (17, 23, 16, 24, 2, 4, 6, 7),
  (17, 25, 15, 27, 2, 5, 6, 7),
  (17, 25, 16, 26, 2, 5, 6, 7),
  (19, 23, 18, 25, 3, 4, 5, 6),
  (19, 23, 20, 22, 3, 4, 5, 6),
  (19, 24, 18, 26, 3, 4, 5, 7),
  (19, 24, 21, 22, 3, 4, 5, 7),
  (20, 24, 18, 27, 3, 4, 6, 7),
  (20, 24, 21, 23, 3, 4, 6, 7),
  (20, 26, 19, 27, 3, 5, 6, 7),
  (20, 26, 21, 25, 3, 5, 6, 7),
  (23, 26, 22, 27, 4, 5, 6, 7),
  (23, 26, 24, 25, 4, 5, 6, 7)
]

private def survPackedValB : List (List Nat) := [
  [0x5f58c8, 0x5bd8c8, 0x5ee8c8, 0x5af8c8, 0x5f4ac8, 0x5bcac8, 0x5e6ac8, 0x5a7ac8, 0x5eccc8,
   0x5e5cc8, 0x5acec8, 0x5a5ec8, 0x5f5708, 0x5bd708, 0x5ee708, 0x5af708, 0x5f3b08, 0x5bbb08,
   0x5deb08, 0x59fb08, 0x5ebd08, 0x5ddd08, 0x5abf08, 0x59df08, 0x5f4748, 0x5bc748, 0x5e6748,
   0x5a7748, 0x5f3948, 0x5bb948, 0x5de948, 0x59f948, 0x5e3d48, 0x5dcd48, 0x5a3f48, 0x59cf48,
   0x57c788, 0x53d788, 0x567788, 0x52f788, 0x57b988, 0x4fd988, 0x55f988, 0x4ef988, 0x53bb88,
   0x4fcb88, 0x51fb88, 0x4e7b88, 0x563f88, 0x52bf88, 0x55cf88, 0x4ecf88, 0x51df88, 0x4e5f88,
   0x5747c8, 0x5357c8, 0x5667c8, 0x52e7c8, 0x5739c8, 0x4f59c8, 0x55e9c8, 0x4ee9c8, 0x533bc8,
   0x4f4bc8, 0x51ebc8, 0x4e6bc8, 0x563dc8, 0x52bdc8, 0x55cdc8, 0x4ecdc8, 0x51ddc8, 0x4e5dc8],
  [0x7ecc88, 0x77cc88, 0x7e5c88, 0x73dc88, 0x767c88, 0x72fc88, 0x7ace88, 0x774e88, 0x7a5e88,
   0x735e88, 0x766e88, 0x72ee88, 0x7ee508, 0x77e508, 0x7af508, 0x777508, 0x7f2b08, 0x7bab08,
   0x6beb08, 0x6b7b08, 0x7ead08, 0x7d5d08, 0x6bdd08, 0x757d08, 0x7aaf08, 0x795f08, 0x6b5f08,
   0x756f08, 0x7e6548, 0x73e548, 0x7a7548, 0x737548, 0x7f2948, 0x7ba948, 0x6be948, 0x6b7948,
   0x7e2d48, 0x7d4d48, 0x6bcd48, 0x717d48, 0x7a2f48, 0x794f48, 0x6b4f48, 0x716f48, 0x767588,
   0x72f588, 0x7ea988, 0x6af988, 0x7e2b88, 0x6a7b88, 0x754f88, 0x6acf88, 0x715f88, 0x6a5f88,
   0x7665c8, 0x72e5c8, 0x7aa9c8, 0x6ae9c8, 0x7a2bc8, 0x6a6bc8, 0x754dc8, 0x6acdc8, 0x715dc8,
   0x6a5dc8],
  [0x9ebc88, 0x97bc88, 0x9ddc88, 0x8fdc88, 0x95fc88, 0x8efc88, 0x9abe88, 0x973e88, 0x99de88,
   0x8f5e88, 0x95ee88, 0x8eee88, 0x9ee4c8, 0x97e4c8, 0x9af4c8, 0x9774c8, 0x9f2ac8, 0x9baac8,
   0x8beac8, 0x8b7ac8, 0x9eacc8, 0x9d5cc8, 0x8bdcc8, 0x957cc8, 0x9aaec8, 0x995ec8, 0x8b5ec8,
   0x956ec8, 0x9de548, 0x8fe548, 0x99f548, 0x8f7548, 0x9f2748, 0x9ba748, 0x8be748, 0x8b7748,
   0x9dad48, 0x9d3d48, 0x8bbd48, 0x8d7d48, 0x99af48, 0x993f48, 0x8b3f48, 0x8d6f48, 0x95f588,
   0x8ef588, 0x9ea788, 0x8af788, 0x9dab88, 0x89fb88, 0x953f88, 0x8abf88, 0x8d5f88, 0x89df88,
   0x95e5c8, 0x8ee5c8, 0x9aa7c8, 0x8ae7c8, 0x99abc8, 0x89ebc8, 0x953dc8, 0x8abdc8, 0x8d5dc8,
   0x89ddc8],
  [0xbf4688, 0xbbc688, 0xbe6688, 0xb3e688, 0xba7688, 0xb37688, 0xbf3888, 0xbbb888, 0xbde888,
   0xafe888, 0xb9f888, 0xaf7888, 0xbf44c8, 0xbbc4c8, 0xbd68c8, 0xb978c8, 0xb3acc8, 0xaa7cc8,
   0xb32ec8, 0xaa6ec8, 0xbf3508, 0xbbb508, 0xbd6708, 0xb97708, 0xafad08, 0xa9fd08, 0xaf2f08,
   0xa9ef08, 0xbe3588, 0xb3b588, 0xbdc588, 0xafc588, 0xb3a788, 0xbd4788, 0xabc788, 0xb17788,
   0xafa988, 0xbd3988, 0xabb988, 0xad7988, 0xb1af88, 0xae2f88, 0xba35c8, 0xb335c8, 0xb9c5c8,
   0xaf45c8, 0xb327c8, 0xb947c8, 0xab47c8, 0xb167c8, 0xaf29c8, 0xb939c8, 0xab39c8, 0xad69c8,
   0xb1adc8, 0xae2dc8],
  [0xdec688, 0xd7c688, 0xde5688, 0xd3d688, 0xd67688, 0xd2f688, 0xdeb888, 0xd7b888, 0xddd888,
   0xcfd888, 0xd5f888, 0xcef888, 0xde3a88, 0xd3ba88, 0xddca88, 0xcfca88, 0xd1fa88, 0xce7a88,
   0xdec4c8, 0xd7c4c8, 0xde54c8, 0xd3d4c8, 0xdea8c8, 0xcbd8c8, 0xde2ac8, 0xcbcac8, 0xd54ec8,
   0xd15ec8, 0xdeb508, 0xd7b508, 0xddd508, 0xcfd508, 0xdea708, 0xcbd708, 0xddab08, 0xcbbb08,
   0xd53f08, 0xcd5f08, 0xde3548, 0xd3b548, 0xddc548, 0xcfc548, 0xde2748, 0xcbc748, 0xdda948,
   0xcbb948, 0xd13f48, 0xcd4f48, 0xd635c8, 0xd2b5c8, 0xd5c5c8, 0xcec5c8, 0xd1d5c8, 0xce55c8,
   0xcac7c8, 0xca57c8, 0xcab9c8, 0xc9d9c8, 0xca3bc8, 0xc9cbc8],
  [0xfac688, 0xf74688, 0xfa5688, 0xf35688, 0xf66688, 0xf2e688, 0xfab888, 0xf73888, 0xf9d888,
   0xef5888, 0xf5e888, 0xeee888, 0xfa3a88, 0xf33a88, 0xf9ca88, 0xef4a88, 0xf1ea88, 0xee6a88,
   0xfac4c8, 0xf744c8, 0xfa54c8, 0xf354c8, 0xfaa8c8, 0xeb58c8, 0xfa2ac8, 0xeb4ac8, 0xf54cc8,
   0xf15cc8, 0xfab508, 0xf73508, 0xf9d508, 0xef5508, 0xfaa708, 0xeb5708, 0xf9ab08, 0xeb3b08,
   0xf53d08, 0xed5d08, 0xfa3548, 0xf33548, 0xf9c548, 0xef4548, 0xfa2748, 0xeb4748, 0xf9a948,
   0xeb3948, 0xf13d48, 0xed4d48, 0xf63588, 0xf2b588, 0xf5c588, 0xeec588, 0xf1d588, 0xee5588,
   0xeac788, 0xea5788, 0xeab988, 0xe9d988, 0xea3b88, 0xe9cb88],
  [0x7ecc50, 0x77cc50, 0x7e5c50, 0x73dc50, 0x767c50, 0x72fc50, 0x7ace50, 0x774e50, 0x7a5e50,
   0x735e50, 0x766e50, 0x72ee50, 0x7ee310, 0x77e310, 0x7af310, 0x777310, 0x7f1b10, 0x7b9b10,
   0x67eb10, 0x677b10, 0x7e9d10, 0x7cdd10, 0x67dd10, 0x74fd10, 0x7a9f10, 0x78df10, 0x675f10,
   0x74ef10, 0x7e6350, 0x73e350, 0x7a7350, 0x737350, 0x7f1950, 0x7b9950, 0x67e950, 0x677950,
   0x7e1d50, 0x7ccd50, 0x67cd50, 0x70fd50, 0x7a1f50, 0x78cf50, 0x674f50, 0x70ef50, 0x767390,
   0x72f390, 0x7e9990, 0x66f990, 0x7e1b90, 0x667b90, 0x74cf90, 0x66cf90, 0x70df90, 0x665f90,
   0x7663d0, 0x72e3d0, 0x7a99d0, 0x66e9d0, 0x7a1bd0, 0x666bd0, 0x74cdd0, 0x66cdd0, 0x70ddd0,
   0x665dd0],
  [0x9ebc50, 0x97bc50, 0x9ddc50, 0x8fdc50, 0x95fc50, 0x8efc50, 0x9abe50, 0x973e50, 0x99de50,
   0x8f5e50, 0x95ee50, 0x8eee50, 0x9ee2d0, 0x97e2d0, 0x9af2d0, 0x9772d0, 0x9f1ad0, 0x9b9ad0,
   0x87ead0, 0x877ad0, 0x9e9cd0, 0x9cdcd0, 0x87dcd0, 0x94fcd0, 0x9a9ed0, 0x98ded0, 0x875ed0,
   0x94eed0, 0x9de350, 0x8fe350, 0x99f350, 0x8f7350, 0x9f1750, 0x9b9750, 0x87e750, 0x877750,
   0x9d9d50, 0x9cbd50, 0x87bd50, 0x8cfd50, 0x999f50, 0x98bf50, 0x873f50, 0x8cef50, 0x95f390,
   0x8ef390, 0x9e9790, 0x86f790, 0x9d9b90, 0x85fb90, 0x94bf90, 0x86bf90, 0x8cdf90, 0x85df90,
   0x95e3d0, 0x8ee3d0, 0x9a97d0, 0x86e7d0, 0x999bd0, 0x85ebd0, 0x94bdd0, 0x86bdd0, 0x8cddd0,
   0x85ddd0],
  [0xbf4650, 0xbbc650, 0xbe6650, 0xb3e650, 0xba7650, 0xb37650, 0xbf3850, 0xbbb850, 0xbde850,
   0xafe850, 0xb9f850, 0xaf7850, 0xbf42d0, 0xbbc2d0, 0xbce8d0, 0xb8f8d0, 0xb39cd0, 0xa67cd0,
   0xb31ed0, 0xa66ed0, 0xbf3310, 0xbbb310, 0xbce710, 0xb8f710, 0xaf9d10, 0xa5fd10, 0xaf1f10,
   0xa5ef10, 0xbe3390, 0xb3b390, 0xbdc390, 0xafc390, 0xb39790, 0xbcc790, 0xa7c790, 0xb0f790,
   0xaf9990, 0xbcb990, 0xa7b990, 0xacf990, 0xb19f90, 0xae1f90, 0xba33d0, 0xb333d0, 0xb9c3d0,
   0xaf43d0, 0xb317d0, 0xb8c7d0, 0xa747d0, 0xb0e7d0, 0xaf19d0, 0xb8b9d0, 0xa739d0, 0xace9d0,
   0xb19dd0, 0xae1dd0],
  [0xdec650, 0xd7c650, 0xde5650, 0xd3d650, 0xd67650, 0xd2f650, 0xdeb850, 0xd7b850, 0xddd850,
   0xcfd850, 0xd5f850, 0xcef850, 0xde3a50, 0xd3ba50, 0xddca50, 0xcfca50, 0xd1fa50, 0xce7a50,
   0xdec2d0, 0xd7c2d0, 0xde52d0, 0xd3d2d0, 0xde98d0, 0xc7d8d0, 0xde1ad0, 0xc7cad0, 0xd4ced0,
   0xd0ded0, 0xdeb310, 0xd7b310, 0xddd310, 0xcfd310, 0xde9710, 0xc7d710, 0xdd9b10, 0xc7bb10,
   0xd4bf10, 0xccdf10, 0xde3350, 0xd3b350, 0xddc350, 0xcfc350, 0xde1750, 0xc7c750, 0xdd9950,
   0xc7b950, 0xd0bf50, 0xcccf50, 0xd633d0, 0xd2b3d0, 0xd5c3d0, 0xcec3d0, 0xd1d3d0, 0xce53d0,
   0xc6c7d0, 0xc657d0, 0xc6b9d0, 0xc5d9d0, 0xc63bd0, 0xc5cbd0],
  [0xfac650, 0xf74650, 0xfa5650, 0xf35650, 0xf66650, 0xf2e650, 0xfab850, 0xf73850, 0xf9d850,
   0xef5850, 0xf5e850, 0xeee850, 0xfa3a50, 0xf33a50, 0xf9ca50, 0xef4a50, 0xf1ea50, 0xee6a50,
   0xfac2d0, 0xf742d0, 0xfa52d0, 0xf352d0, 0xfa98d0, 0xe758d0, 0xfa1ad0, 0xe74ad0, 0xf4ccd0,
   0xf0dcd0, 0xfab310, 0xf73310, 0xf9d310, 0xef5310, 0xfa9710, 0xe75710, 0xf99b10, 0xe73b10,
   0xf4bd10, 0xecdd10, 0xfa3350, 0xf33350, 0xf9c350, 0xef4350, 0xfa1750, 0xe74750, 0xf99950,
   0xe73950, 0xf0bd50, 0xeccd50, 0xf63390, 0xf2b390, 0xf5c390, 0xeec390, 0xf1d390, 0xee5390,
   0xe6c790, 0xe65790, 0xe6b990, 0xe5d990, 0xe63b90, 0xe5cb90],
  [0x9ee458, 0x97e458, 0x9af458, 0x977458, 0x9f2a58, 0x9baa58, 0x8bea58, 0x8b7a58, 0x97ac58,
   0x8afc58, 0x972e58, 0x8aee58, 0x9ee298, 0x97e298, 0x9af298, 0x977298, 0x9f1a98, 0x9b9a98,
   0x87ea98, 0x877a98, 0x979c98, 0x86fc98, 0x971e98, 0x86ee98, 0x9f2358, 0x9ba358, 0x9d6358,
   0x997358, 0x9f1558, 0x9b9558, 0x9ce558, 0x98f558, 0x8b9d58, 0x87ad58, 0x88fd58, 0x857d58,
   0x8b1f58, 0x872f58, 0x88ef58, 0x856f58, 0x9ea398, 0x9d5398, 0x957398, 0x9e9598, 0x9cd598,
   0x94f598, 0x9d1b98, 0x9cab98, 0x88fb98, 0x857b98, 0x951f98, 0x8a9f98, 0x94af98, 0x86af98,
   0x9aa3d8, 0x9953d8, 0x9563d8, 0x9a95d8, 0x98d5d8, 0x94e5d8, 0x991bd8, 0x98abd8, 0x88ebd8,
   0x856bd8, 0x951dd8, 0x8a9dd8, 0x94add8, 0x86add8],
  [0xbf4458, 0xbbc458, 0xbd6858, 0xb97858, 0xbe2c58, 0xbd4c58, 0xabcc58, 0xb17c58, 0xba2e58,
   0xb94e58, 0xab4e58, 0xb16e58, 0xbf4298, 0xbbc298, 0xbce898, 0xb8f898, 0xbe1c98, 0xbccc98,
   0xa7cc98, 0xb0fc98, 0xba1e98, 0xb8ce98, 0xa74e98, 0xb0ee98, 0xabe318, 0xab7318, 0xa7e518,
   0xa77518, 0xbd1d18, 0xbcad18, 0xb91f18, 0xb8af18, 0xb3a398, 0xbd4398, 0xabc398, 0xaa7398,
   0xb39598, 0xbcc598, 0xa7c598, 0xa67598, 0xab9998, 0xa7a998, 0xa8cf98, 0xa54f98, 0xb323d8,
   0xb943d8, 0xab43d8, 0xaa63d8, 0xb315d8, 0xb8c5d8, 0xa745d8, 0xa665d8, 0xab19d8, 0xa729d8,
   0xa8cdd8, 0xa54dd8],
  [0xdec458, 0xd7c458, 0xde5458, 0xd3d458, 0xdea858, 0xcbd858, 0xde2a58, 0xcbca58, 0xd62e58,
   0xd2ae58, 0xcace58, 0xca5e58, 0xdec298, 0xd7c298, 0xde5298, 0xd3d298, 0xde9898, 0xc7d898,
   0xde1a98, 0xc7ca98, 0xd61e98, 0xd29e98, 0xc6ce98, 0xc65e98, 0xdea318, 0xcbd318, 0xd57318,
   0xcaf318, 0xde9518, 0xc7d518, 0xd4f518, 0xc6f518, 0xc8fb18, 0xc57b18, 0xca9f18, 0xc6af18,
   0xde2358, 0xcbc358, 0xd17358, 0xca7358, 0xde1558, 0xc7c558, 0xd0f558, 0xc67558, 0xc8f958,
   0xc57958, 0xca1f58, 0xc62f58, 0xcac3d8, 0xca53d8, 0xc6c5d8, 0xc655d8, 0xd519d8, 0xd4a9d8,
   0xd11bd8, 0xd0abd8],
  [0xfac458, 0xf74458, 0xfa5458, 0xf35458, 0xfaa858, 0xeb5858, 0xfa2a58, 0xeb4a58, 0xf62c58,
   0xf2ac58, 0xeacc58, 0xea5c58, 0xfac298, 0xf74298, 0xfa5298, 0xf35298, 0xfa9898, 0xe75898,
   0xfa1a98, 0xe74a98, 0xf61c98, 0xf29c98, 0xe6cc98, 0xe65c98, 0xfaa318, 0xeb5318, 0xf56318,
   0xeae318, 0xfa9518, 0xe75518, 0xf4e518, 0xe6e518, 0xe8eb18, 0xe56b18, 0xea9d18, 0xe6ad18,
   0xfa2358, 0xeb4358, 0xf16358, 0xea6358, 0xfa1558, 0xe74558, 0xf0e558, 0xe66558, 0xe8e958,
   0xe56958, 0xea1d58, 0xe62d58, 0xeac398, 0xea5398, 0xe6c598, 0xe65598, 0xf51998, 0xf4a998,
   0xf11b98, 0xf0ab98],
  [0xbf3460, 0xbbb460, 0xbd6660, 0xb97660, 0xbdac60, 0xbd3c60, 0xabbc60, 0xad7c60, 0xb9ae60,
   0xb93e60, 0xab3e60, 0xad6e60, 0xbf32a0, 0xbbb2a0, 0xbce6a0, 0xb8f6a0, 0xbd9ca0, 0xbcbca0,
   0xa7bca0, 0xacfca0, 0xb99ea0, 0xb8bea0, 0xa73ea0, 0xaceea0, 0xabe2e0, 0xab72e0, 0xa7e4e0,
   0xa774e0, 0xbd1ce0, 0xbcace0, 0xb91ee0, 0xb8aee0, 0xafa3a0, 0xbd33a0, 0xabb3a0, 0xa9f3a0,
   0xaf95a0, 0xbcb5a0, 0xa7b5a0, 0xa5f5a0, 0xab97a0, 0xa7a7a0, 0xa8bfa0, 0xa53fa0, 0xaf23e0,
   0xb933e0, 0xab33e0, 0xa9e3e0, 0xaf15e0, 0xb8b5e0, 0xa735e0, 0xa5e5e0, 0xab17e0, 0xa727e0,
   0xa8bde0, 0xa53de0],
  [0xdeb460, 0xd7b460, 0xddd460, 0xcfd460, 0xdea660, 0xcbd660, 0xddaa60, 0xcbba60, 0xd5ae60,
   0xceae60, 0xcabe60, 0xc9de60, 0xdeb2a0, 0xd7b2a0, 0xddd2a0, 0xcfd2a0, 0xde96a0, 0xc7d6a0,
   0xdd9aa0, 0xc7baa0, 0xd59ea0, 0xce9ea0, 0xc6bea0, 0xc5dea0, 0xdea2e0, 0xcbd2e0, 0xd572e0,
   0xcaf2e0, 0xde94e0, 0xc7d4e0, 0xd4f4e0, 0xc6f4e0, 0xc8fae0, 0xc57ae0, 0xca9ee0, 0xc6aee0,
   0xdda360, 0xcbb360, 0xcd7360, 0xc9f360, 0xdd9560, 0xc7b560, 0xccf560, 0xc5f560, 0xc8f760,
   0xc57760, 0xc99f60, 0xc5af60, 0xcab3e0, 0xc9d3e0, 0xc6b5e0, 0xc5d5e0, 0xd517e0, 0xd4a7e0,
   0xcd1be0, 0xccabe0],
  [0xfab460, 0xf73460, 0xf9d460, 0xef5460, 0xfaa660, 0xeb5660, 0xf9aa60, 0xeb3a60, 0xf5ac60,
   0xeeac60, 0xeabc60, 0xe9dc60, 0xfab2a0, 0xf732a0, 0xf9d2a0, 0xef52a0, 0xfa96a0, 0xe756a0,
   0xf99aa0, 0xe73aa0, 0xf59ca0, 0xee9ca0, 0xe6bca0, 0xe5dca0, 0xfaa2e0, 0xeb52e0, 0xf562e0,
   0xeae2e0, 0xfa94e0, 0xe754e0, 0xf4e4e0, 0xe6e4e0, 0xe8eae0, 0xe56ae0, 0xea9ce0, 0xe6ace0,
   0xf9a360, 0xeb3360, 0xed6360, 0xe9e360, 0xf99560, 0xe73560, 0xece560, 0xe5e560, 0xe8e760,
   0xe56760, 0xe99d60, 0xe5ad60, 0xeab3a0, 0xe9d3a0, 0xe6b5a0, 0xe5d5a0, 0xf517a0, 0xf4a7a0,
   0xed1ba0, 0xecaba0],
  [0xd1f468, 0xce7468, 0xd3a668, 0xdd4668, 0xd17668, 0xca7668, 0xcfa868, 0xdd3868, 0xcd7868,
   0xc9f868, 0xd13e68, 0xcd4e68, 0xd1f2a8, 0xce72a8, 0xd396a8, 0xdcc6a8, 0xd0f6a8, 0xc676a8,
   0xcf98a8, 0xdcb8a8, 0xccf8a8, 0xc5f8a8, 0xd0bea8, 0xcccea8, 0xd3a2e8, 0xdd42e8, 0xd394e8,
   0xdcc4e8, 0xdd18e8, 0xcb98e8, 0xdca8e8, 0xc7a8e8, 0xd11ee8, 0xd0aee8, 0xc8cee8, 0xc54ee8,
   0xcfa328, 0xdd3328, 0xcf9528, 0xdcb528, 0xdd1728, 0xcb9728, 0xdca728, 0xc7a728, 0xcd1f28,
   0xccaf28, 0xc8bf28, 0xc53f28, 0xd1a3e8, 0xce23e8, 0xd133e8, 0xcd43e8, 0xd195e8, 0xce15e8,
   0xd0b5e8, 0xccc5e8, 0xca17e8, 0xc627e8, 0xc8c7e8, 0xc547e8, 0xc999e8, 0xc5a9e8, 0xc8b9e8,
   0xc539e8],
  [0xf1e468, 0xee6468, 0xf32668, 0xf94668, 0xf16668, 0xea6668, 0xef2868, 0xf93868, 0xed6868,
   0xe9e868, 0xf13c68, 0xed4c68, 0xf1e2a8, 0xee62a8, 0xf316a8, 0xf8c6a8, 0xf0e6a8, 0xe666a8,
   0xef18a8, 0xf8b8a8, 0xece8a8, 0xe5e8a8, 0xf0bca8, 0xeccca8, 0xf322e8, 0xf942e8, 0xf314e8,
   0xf8c4e8, 0xf918e8, 0xeb18e8, 0xf8a8e8, 0xe728e8, 0xf11ce8, 0xf0ace8, 0xe8cce8, 0xe54ce8,
   0xef2328, 0xf93328, 0xef1528, 0xf8b528, 0xf91728, 0xeb1728, 0xf8a728, 0xe72728, 0xed1d28,
   0xecad28, 0xe8bd28, 0xe53d28, 0xf1a3a8, 0xee23a8, 0xf133a8, 0xed43a8, 0xf195a8, 0xee15a8,
   0xf0b5a8, 0xecc5a8, 0xea17a8, 0xe627a8, 0xe8c7a8, 0xe547a8, 0xe999a8, 0xe5a9a8, 0xe8b9a8,
   0xe539a8],
  [0xf63470, 0xf2b470, 0xf5c470, 0xeec470, 0xf1d470, 0xee5470, 0xf62670, 0xf2a670, 0xf54670,
   0xf15670, 0xf5a870, 0xeea870, 0xf53870, 0xed5870, 0xf1aa70, 0xee2a70, 0xf13a70, 0xed4a70,
   0xf632b0, 0xf2b2b0, 0xf5c2b0, 0xeec2b0, 0xf1d2b0, 0xee52b0, 0xf616b0, 0xf296b0, 0xf4c6b0,
   0xf0d6b0, 0xf598b0, 0xee98b0, 0xf4b8b0, 0xecd8b0, 0xf19ab0, 0xee1ab0, 0xf0bab0, 0xeccab0,
   0xeac2f0, 0xea52f0, 0xe6c4f0, 0xe654f0, 0xea98f0, 0xe6a8f0, 0xe8d8f0, 0xe558f0, 0xea1af0,
   0xe62af0, 0xe8caf0, 0xe54af0, 0xeab330, 0xe9d330, 0xe6b530, 0xe5d530, 0xea9730, 0xe6a730,
   0xe8d730, 0xe55730, 0xe99b30, 0xe5ab30, 0xe8bb30, 0xe53b30, 0xea3370, 0xe9c370, 0xe63570,
   0xe5c570, 0xea1770, 0xe62770, 0xe8c770, 0xe54770, 0xe99970, 0xe5a970, 0xe8b970, 0xe53970]
]

private def allMaskB : Nat :=
  mk6
    0xfffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def triMaskB (t m : Nat) : Nat :=
  let k := 3 * t + m
  if k ≤ 29 then
    if k ≤ 14 then
      if k ≤ 7 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffffff0
                0xfffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffff000ffffffffffffffff0000ffffffffffff0000ffffff
                0xffffffffffffffffffffffc00ffffffffffffc00ffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 2 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffafafddff77fffffffffffffffffff
                0xffffffffffffffffffffffffffffffffddcffcafcaffffffffffff
                0xffffffffffffffffffffddcffcafcaffffffffffffffffffffffff
                0xffff000fffffffffffff000fffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffff00000000000000fffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 5 then
            if k ≤ 4 then
              mk6
                0xfffffffff55f5d57d7fffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffff0000
                0xffffffffffff0000ffffffffffffffffffffffffffffc00fffffff
                0xfffffc00ffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffafafddff77fffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffddfff3fcf5cf5ffffffffffff
                0xfffffffffffffffffddfff3fcf5cf5ffffffffffffffffffffffff
                0xfffffff000fffffffffffff000ffffffffffffffffffffffffffff
          else
            if k ≤ 6 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffff00000000000000ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffb6dafeeffff7ddf7fffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffb6dafeeffff
                0x7ddf7fffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffff0000ffffffffffffffffffffffffffffff000
                0xfffffffffff000ffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 11 then
          if k ≤ 9 then
            if k ≤ 8 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfafff5ef6bbdafffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffafff5ef6bbdafffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffeefeeff77f77fffffffffffffffffffffffff
                0xffffffffff000fffffffffffff000fffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffff000000000000
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 10 then
              mk6
                0xfffffffffffffffffffd7dbf3dbf3fff5ffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffd7dbf3dbf3
                0xfff5ffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffff0003fffffffffff000fffffffffffffff
                0xffffffffffffff00ffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffaebffefbbeebfffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffaebffefbbeebfffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffefbefbfffddffcffffffffff
                0xffffbd6bd6fff5f3aafffffffffffffffffffffffffff000ffffff
        else
          if k ≤ 13 then
            if k ≤ 12 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xff00000000000000ffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffff5ff773f773fd7ffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffff5ff773f773f
                0xd7ffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffc000fffffffffff000ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffaebffefbbeebffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffae
              0xbffefbbeebffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffefbefbfffd
              0xdffcffffffffffffffffbd6bd6fff5f3aaffebeabafaafffffffff
    else
      if k ≤ 22 then
        if k ≤ 18 then
          if k ≤ 16 then
            if k ≤ 15 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffff00000000000000ffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffffffffb6dafeeffff7ddf7f
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffb6dafeeffff7ddf7fffffffffffffffffffffffffffffffff
                0xfffffffffffaf5af5ffffdbd76f5ffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffff000fffffffffff0
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 17 then
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffffffe
                0xbff5ffb6f6dbdfffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffebff5ffb6f6dbdfffffffffffffffffff
                0xfffffffffffffffffffffffffffffeefeeff77f77fffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffff000fffffffffffff000ffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffff00000000000000ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 20 then
            if k ≤ 19 then
              mk6
                0xfffffffffffffffffffffffffffffffffffd7dbf3dbf3fff5ff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffd7dbf3dbf3fff5ffffffffffffffffffffffffffffffffff
                0xfffffffffffdbfdbfaafffffc93fffffffffffffffffffffffffff
                0xffffffffffffffffffffffff000fffffffffffffffffffffffffff
                0xff00ffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffebfb7beffefdb7fffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffebfb7beffefdb7fffff
                0xffffffffffffffffffffffffffffffffffffffffffefbefbfffddf
                0xfcffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffff57d57d5f3fff55ffffffffffffffffffffffffffffff000fff
          else
            if k ≤ 21 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffff0000000000
                0xffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffffffffff5ff773f773fd7ffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffff5ff773f773fd7ffffffffffffffffffffffffffffffffffff
                0xfffffffffff77f77f55ff24fffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffff000ffffffffffff00ffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 26 then
          if k ≤ 24 then
            if k ≤ 23 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffebfb7beffefdb7ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffebfb
                0x7beffefdb7ffffffffffffffffffffffffffffffffffffffffffff
                0xffefbefbfffddffcffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffff57d57d5f3fff55ffb6bd6daf5fffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffefdfefd
                0xffffffff3ffff77affffffffffff3fffde9ffffffffffffffaffff
                0xffffffff3ffff3fffffffffffffff0ffffffffffffffffffffffff
                0xffff0fffffffffffffff7a7f9fffb7fffffeffffeeeffffff7cfff
                0xdd7ffffffbfffffffffbfffde7fffebfdffffc3fffffffffffffff
          else
            if k ≤ 25 then
              mk6
                0xff3ffffffffffffffffffffffffffffffffffff0fffffffffff
                0xfff3ffffffffffffffffffffffffffffffcfffffffffffffffffff
                0xffffffffffffffb7dffc7cffff7ef7feffffffffffffbfeffff3ff
                0xfffbd6f5ffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffdff7b7ffff7dedffffffffffdffefffbdffffb
                0x6ff7fffff6fffffbfefff3fff9fffffdff7ffffffffff3ffffffff
            else
              mk6
                0xfffffffff0fffffffffffffffffffffffffffffffffffcfffff
                0xfffffff0fffffffffffffffffffffffffffffffffcfffffffbfffb
                0xfffff3ffff7f7ffdffdffffff7ddfffff97fffffffffffffffffff
                0xffffeffbfffffffffffff1ffffffffffffff0fffffffffffffffff
                0xffffffffffffff3ff9fdfdf7fffe5fffffffffffffffffdfefffde
                0xb7ffffffffffffffffffffd75fff7dffffffffffffffffffffffff
        else
          if k ≤ 28 then
            if k ≤ 27 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffddffddf
                0xffffffffcffffba7fffffffffffff7a4fffffffffffffff3ffffff
                0xffffffffffaffcffffffffffffffff0fffffffffffff0fffffffff
                0xffffffffffffffffffffa7bffb79fffffff7cfffdd7ffffffeffff
                0xeeeffffde7fffebfdffffffffbfffffffffbffffffffffffefbefb
            else
              mk6
                0xffcfffffffffffffffffffffffffffffffffffff0ffffffffff
                0xfffcfffffffffffffffcffffffffffffffffffffffffffffffffff
                0xffffffffffffff7bf1f7ff3fffbbbfffdfff3fffffbd6f5fffffff
                0xfffffbfeffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffeffb7bffdedff7fffbdffffb6ff7ffffffffff
                0xdffef3fff9fffffdff7ffffff6fffffbfefffffffffeefffffffff
          else
            mk6
              0xfffffffffffffc3fffffffffffffffffffffffffffffffff3ff
              0xffffffffffc3ffffffffffffffcfffffffffffffffffffffbfffbf
              0xffffffcffff7dfdf7ffffffffde7fe5ffffffffffffeffbfffffff
              0xffffffffffffffffffffffffc7fffffffffffff0ffffffffffffff
              0x3fffffffffffffffff9edffde5ffffffdfefffdeb7ffffffffffff
              0xffffffd75fff7dffffffffffffffffffffffffffffffffffffffff
  else
    if k ≤ 44 then
      if k ≤ 37 then
        if k ≤ 33 then
          if k ≤ 31 then
            if k ≤ 30 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffff3ffff77a
                0xfffffffffefdfefdffffffffffffcfffe9efffffffffffffedffff
                0xffffffffcffffffeffffbfffffffffff7a7f9fffb7fffffeffffee
                0xeffffff7cfffdd7ff0ffffffffffffffffffffffffffff0fffffff
                0xffffffffbfffffffffbffffe5febffffefffffc3ffffffffffffff
            else
              mk6
                0xfffff3fffffffffffffffff0fffffffffffffffffffffffffff
                0xfffff3fffffffffffffffffffffffffffffff3ffffffffffffffb7
                0xdffc7ffffffffffffffffff37effff7fbffffffffeffffdfffffcf
                0xef5fff9effffffffffffffffffffdff7b7ffff7dedffffffffffdf
                0xfefffbdffffb6ff7ffffffffffffffffffffffffffffffffffffff
                0xffffffff7dffbffffdffff3fbeffdffffff7ffffffffffff3fffff
          else
            if k ≤ 32 then
              mk6
                0xffffffffff0ffffffffffffffffffcfffffffffffffffffffff
                0xffffffff0fffffffffffffffffffffffffffffffff33ffff7f7ffd
                0xffdffffffffbfffbffffffffddf7ffffd7bfffffffffffffffffff
                0xffbfffefffffffffffeffffffdbff9fdfdf7fffe5fffffffffffff
                0xffffdfefffdeb7ffffffffff0fffffffffffffffffffffffffffff
                0xff3fffffffffffffffffffe9f7dffff7ffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffcffffba7
                0xfffffffffddffddffffffffffffffa7b3ffffffffffffffcffffff
                0xfffffffffedffffdfffbffffffffffffa7bffb79fffffff7cfffdd
                0x7ffffffeffffeeefff0fffffffffffff0fffffffffffffffffffff
                0xfffffffe5febffffefffffffbfffffffffbffffffffffefbfffdbf
        else
          if k ≤ 35 then
            if k ≤ 34 then
              mk6
                0xfffffcffffffffffffffffff0ffffffffffffffffffffffffff
                0xfffffcffffffffffffffff3fffffffffffffffffffffffffffff7b
                0xf1f7fffffffffffffffffffcbbffeffffdfffcfef5fff9efffffff
                0xffeffffdffffffffffffffffffffeffb7bffdedff7fffbdffffb6f
                0xf7ffffffffffdffeffffffffffffffffffffffffffffffffffffff
                0xffffff3fbeffdffffff7ffff7dffbffffdffffffffefdfffffffff
            else
              mk6
                0xffffffffffffffc3ffffffffffffffff3ffffffffffffffffff
                0xfffffffffffc3ffffffffffffff3ffffffffffffffffcffff7dfdf
                0x7fffffffffbfffbfffffffffe7fdf5effffffffffbfffeffffffff
                0xffffffffffffffffffdfff6fffffff9edffde5ffffffdfefffdeb7
                0xfffffffffffffffffffffffffff0ffffffffffffff3fffffffffff
                0xffffffe9f7dffff7ffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 36 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffff77a3fff
                0xfffffffff77a3ffffffffffffffffffff77fffffffffffffd7ffff
                0xfffffffff3fffff7fdfffbfffcfbfffffdefffffdbfffffdfeefff
                0xdffffffbfddcffbffffffdefffffdbfffffdfeefffdffffffbfddc
                0xffbfffffffffffffffffffcffffffffffffffffc3fffffffffffff
            else
              mk6
                0xffffffff3ffffffffffffffffff0fffffffffffffff0fffffff
                0xfffffffffffffffffffffffffffffffffffffffcffffffffb7ffff
                0xf7f3dfffffb7fffff7f3dffffffffffffffffffffdff7fffffffff
                0x39ee7bffffffdfffefffffdffbfffffffffffffffffffffffdffff
                0xfbfffe7fb6fffffdfffffffffffffffffffffdfffffbfffe7fb6ff
                0xfffdfffffffffffffffffffffffffffffffffffffffffffffff3ff
      else
        if k ≤ 41 then
          if k ≤ 39 then
            if k ≤ 38 then
              mk6
                0xfffffffffff0ffffffffffffffffff3fffffffffffffff3ffff
                0xffffffffffffffffffffffffffffffffffffffffffccff7ffdff7f
                0xffeffcff7ffdff7fffefffffefefffffeeffffffffffffffffffff
                0xfeffbfffffffff7fdff7ffffffdffffefbfeffffbfffffffffffff
                0xffffefbfeb7ffdfffffefbfeffffbfffffffffffffffffefbfeb7f
                0xfdffffffffffffffffffffffffffffff0fffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffba7cfff
                0xfffffffffba7cffffffffffffffffddfffffffffffffffff3fffff
                0xfffffffffd7ffffbfeffff3eefffffffdfdffdbffffffffbfddcff
                0xbffffffdfeefffdfffffdfdffdbffffffffbfddcffbffffffdfeef
                0xffdfffcffffffffffffffffffffffffffffffffffffffdbfdbffff
          else
            if k ≤ 40 then
              mk6
                0xffffffffcfffffffffffffffffff0fffffffffffffff0ffffff
                0xffffffffffffffffffffffffcfffffffffffffffffffffff7bffff
                0xcf7dffffff7bffffcf7dfffffffffffffffffff39ee7bfffffffff
                0xffdff7ffffffefffbffffeffff7ffffffffffffffffffe7fb6ffff
                0xfdfffffffdfffffbfffffffffffffffffe7fb6fffffdfffffffdff
                0xfffbffffffffffffffffffffffffffffffffffffffddffffffffff
            else
              mk6
                0xfffffffffffffffc3fffffffffffffffcfffffffffffffffcff
                0xfffffffffffffffffffffffffffcfffffffffffffffff3dfdffff7
                0xbffffff3dfdffff7bfffffffdfdffbbfffffffffeffbffffffffff
                0xffffffffffffffdf7fff7ff7fffffffdbffbfbffffffefbfeb7ffd
                0xfffffffffffffffffffdbffbfbffffffefbfeb7ffdffffffffffff
                0xffffffffffffffff0fffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 43 then
            if k ≤ 42 then
              mk6
                0xffffffffffffffffffffffefdfefdffffffff3ffff77affffff
                0xffffff3fffde9ffffffffffffffaffffffffffff3fffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffff3fffffffffffffff0fffffffffffffffffffff
                0xfffffff0fffffffff7afffdff9fbfbffeffffffefdbfff7ffffcfd
                0xfedfffbffffffffffff7de7ffffffbeffdffffffff0fffffffffff
            else
              mk6
                0xffffffffffffffeefffffffffffffffffffffffffffb7dffc7c
                0xffff7ef7feffffffffffffbfeffff3fffffbd6f5ffffffffffffff
                0xffffffffff0ffffffffffffff3ffffffffffffffffffffffffffff
                0xffcfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffff7b7dffffffbedefffffffffdfffdbdfffffff6
                0xbffbff6ffffffff7efffff9f3ffffffeffbffffffffffcffffffff
          else
            mk6
              0xffffeefeefffffffffffffffbfffbfffff3ffff7f7ffdffdfff
              0xfff7ddfffff97fffffffffffffffffffffffeffbffffffffffffff
              0xffffffffffffffffcffffffffffff0ffffffffffffffffffffffff
              0xfffffffffcfffffffffffe3ffffffffffffff0ffffffffffffffff
              0xffffffffffffffcfdfdf9ffbfff5effffffffffffffffefffdffeb
              0xebffffffffffffffffff75fffdffb7ffffffffffffffffffffffff
    else
      if k ≤ 52 then
        if k ≤ 48 then
          if k ≤ 46 then
            if k ≤ 45 then
              mk6
                0xffffffffffffffffffffffddffddfffffffffcffffba7ffffff
                0xfffffff7a4fffffffffffffff3ffffffffffffffffafffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffcffffffffffffffff0fffffffffffff0ffffff
                0xfffffffffffffffffa7fffefbfbf9fff7ffffcfdfedfffeffffffe
                0xfdbfde7ffffffbeffdffffbffffffffffff7ffffffffffffbf7bf7
            else
              mk6
                0xffffffffffbbfffffffffffffffffffffffffffffff7bf1f7ff
                0x3fffbbbfffdfff3fffffbd6f5ffffffffffffbfeffffffffffffff
                0xfffffffffff0fffffffffffffcfffffffffffffffcffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffb7beffffedeffbbdfffffff6bffbfffffffffd
                0xfffdff9f3ffffffeffbfff6ffffffff7effffffbbfffffffffffff
          else
            if k ≤ 47 then
              mk6
                0xffffdbfdbffffffffffffffbfffbfffffffcffff7dfdf7fffff
                0xfffde7fe5ffffffffffffeffbfffffffffffffffffffffffffffff
                0xfffffffffffffffffff3ffffffffffffc3ffffffffffffffcfffff
                0xfffffffffffffffffffffffff8ffffffffffffff0fffffffffffff
                0xcfffffffffffffffedfff9fe5efffffefffdffebebffffffffffff
                0xffff75fffdffb7ffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffff3ffff77afffffffffefdfefdffffff
                0xffffffcfffe9efffffffffffffedffffffffffffcfffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffefffffff7ffffffff7afffdff9fbfbffeffffffefd
                0xbfff7ffffcfdfedfffff0ffffffffffffffffffffffffffff0ffff
                0xfffffbffffffffffff7fe5ffffbefffffefffffffff0ffffffffff
        else
          if k ≤ 50 then
            if k ≤ 49 then
              mk6
                0xfffffffffffffefdfffffffffffb7dffc7fffffffffffffffff
                0xf37effff7fbffffffffeffffdfffffcfef5fff9effffffff0fffff
                0xfffffffffffffffffffffffffff3ffffffffffffffffffffffffff
                0xfffff3ffffffffffffffffffffff7b7dffffffbedefffffffffdff
                0xfdbdfffffff6bffbffffffffffffffffffffffffffffffffffffff
                0xfffff7dfffff7fffdffffbeff3ffeffffffbffffffffffffcfffff
            else
              mk6
                0xfeefffefdfffffffff3ffff7f7ffdffdffffffffbfffbffffff
                0xffddf7ffffd7bfffffffffffffffffffffbfffefffffffffffffff
                0xcfffffffffffffffffffffffffffff0fffffffffffffffffffffff
                0xffffffffff3ffffffeffffffef7fdfdf9ffbfff5efffffffffffff
                0xfffefffdffebebfffffffffff0ffffffffffffffffffffffffffff
                0xffcfffffffffffffffff9f7ffe7ffffbffffffffffffffffffffff
          else
            if k ≤ 51 then
              mk6
                0xfffffffffffffffffffffcffffba7fffffffffddffddfffffff
                0xfffffffa7b3ffffffffffffffcfffffffffffffffedfffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffdffffff7fffffffffa7fffefbfbf9fff7ffffcfdfe
                0xdfffeffffffefdbffffff0fffffffffffff0ffffffffffffffffff
                0xffffe5ffffbefffffefffbffffffffffff7ffffffffffbf7fff77f
            else
              mk6
                0xfffffffffbf7fffffffffffffff7bf1f7ffffffffffffffffff
                0xfcbbffeffffdfffcfef5fff9efffffffffeffffdfffffffff0ffff
                0xfffffffffffffffffffffffffffcffffffffffffffff3fffffffff
                0xffffffffffffffffffffffffffffb7beffffedeffbbdfffffff6bf
                0xfbfffffffffdfffdffffffffffffffffffffffffffffffffffffff
                0xfffffbeff3ffeffffffbf7dfffff7fffdfffffbf7fffffffffffff
      else
        if k ≤ 56 then
          if k ≤ 54 then
            if k ≤ 53 then
              mk6
                0xfdbfffdf7ffffffffffcffff7dfdf7fffffffffbfffbfffffff
                0xffe7fdf5effffffffffbfffeffffffffffffffffffffffffffffff
                0xfff3fffffffffffffffffffffffffffffc3ffffffffffffff3ffff
                0xfffffffffffffffffdfffbdfffffedfff9fe5efffffefffdffebeb
                0xffffffffffffffffffffffffffff0fffffffffffffcfffffffffff
                0xffff9f7ffe7ffffbffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffff77a3ffffffffffff77a3fffffffff
                0xfffffffffff77fffffffffffffd7fffffffffffff3ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffff7fffffdfff7fe7feffdfffbffffdf7ffdfffefdfff
                0x7fffbfffdfefcfefffdfffbffffdf7ffdfffefdfff7fffbfffdfef
                0xcfeffffffffffffffffffffffcffffffffffffffffff0fffffffff
          else
            if k ≤ 55 then
              mk6
                0xfffffffffffffddffffffffb7fffff7f3dfffffb7fffff7f3df
                0xfffffffffffffffffffdff7fffffffff39ee7bffffffffffffff0f
                0xffffffffffffff0fffffffffffffffffffffffffffffffffffffff
                0xfffffffcfffffefdffffffefdfffffffffffffffffffffffdfffff
                0xf7e7ffff6bfffffeffffffffffffffffffffdffffff7e7ffff6bff
                0xfffefffffffffffffffffffffffffffffffffffffffffffffffcff
            else
              mk6
                0xefdefdffffffffffffcff7ffdff7fffeffcff7ffdff7fffefff
                0xffefefffffeefffffffffffffffffffffeffbfffffffffffffffff
                0xf3fffffffffffffff3ffffffffffffffffffffffffffffffffffff
                0xffffffffffc7fdfffffbffffffefefbffffdfffbffffffffffffff
                0xfffbfffebebffeffefbffffdfffbfffffffffffffffffbfffebebf
                0xfefffffffffffffffffffffffffffffff0ffffffffffffffffffff
        else
          if k ≤ 58 then
            if k ≤ 57 then
              mk6
                0xffffffffffffffffffffffba7cffffffffffffba7cfffffffff
                0xfffffffddfffffffffffffffff3ffffffffffffffd7fffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffbfffffeff9ffbdfffdffff7fdf7fffffbfffdfefcf
                0xefffdfffefdfff7ffdffff7fdf7fffffbfffdfefcfefffdfffefdf
                0xff7ffffffcfffffffffffffffffffffffffffffffffff77f77ffff
            else
              mk6
                0xfffffffff77ffffffffffff7bffffcf7dffffff7bffffcf7dff
                0xfffffffffffffffff39ee7bfffffffffffdff7fffffffffffffff0
                0xfffffffffffffff0ffffffffffffffffffffffffffffffcfffffff
                0xfffffffffffffbfefffff7ffffbfffffffffffffffe7ffff6bffff
                0xfeffffffdffffff7ffffffffffffffe7ffff6bfffffeffffffdfff
                0xfff7ffffffffffffffffffffffffffffffffff77ffffffffffffff
          else
            mk6
              0xdf7df7ffffffffffffff3dfdffff7bffffff3dfdffff7bfffff
              0xffdfdffbbfffffffffeffbffffffffffffffffffffffffffffffff
              0xfffcfffffffffffffffcfffffffffffffffffffffffffffffcffff
              0xfffffffffffdf7ffffffbffbffffdbfffff7bffffffbfffebebffe
              0xffffffffffffffffdbfffff7bffffffbfffebebffeffffffffffff
              0xfffffffffffffffff0ffffffffffffffffffffffffffffffffffff

private def crMaskB (k : Nat) : Nat :=
  if k ≤ 24 then
    if k ≤ 12 then
      if k ≤ 6 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffafafddff77fffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffafafddff77fffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfafff5ef6bbdafffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffddcffcafcaffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if k ≤ 2 then
              mk6
                0xffffffffffffffffffffffffffffffffffffffffffffffffffe
                0xbff5ffb6f6dbdfffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffddcffcafcaffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffff3ffffffffffffffffff0fffffffffffffff0fffffff
                0xfffffffffffffffffffffffffffffffffffffffcffffffffffffff
                0xfffffffffffffffffffffffffffffffff77fffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffdefffffdbffffffffffff
                0xfffffffffffffffffffffdefffffdbffffffffffffffffffffffff
                0xffffffffffffffffffffffcfffffffffffffffffffffffffffffff
        else
          if k ≤ 5 then
            if k ≤ 4 then
              mk6
                0xffffffffcfffffffffffffffffff0fffffffffffffff0ffffff
                0xffffffffffffffffffffffffcfffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffddfffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffdfdffdbfffffffffffffff
                0xffffffffffffffffffffdfdffdbfffffffffffffffffffffffffff
                0xffffffcfffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffafff5ef6bbdafffffffffffffffffff
                0xfffffffffffffffffffffffffffffddfff3fcf5cf5ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffebff5ffb6f6dbdfffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffddfff3fcf5cf5ffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 9 then
          if k ≤ 8 then
            if k ≤ 7 then
              mk6
                0xfffffffffffffddffffffffffffffffffffffffffffffffffff
                0xfffffffffff77fffffffffffffffffffffffffffffffffffffff0f
                0xffffffffffffff0fffffffffffffffffffffffffffffffffffffff
                0xfffffffcffffffffffffffffffffffdfffbffffdf7ffffffffffff
                0xffffffffffffffffffdfffbffffdf7ffffffffffffffffffffffff
                0xfffffffffffffffffffffffffcffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffff77ffffffffffffffffffffffffffffffffffffffff
                0xfffffffddffffffffffffffffffffffffffffffffffffffffffff0
                0xfffffffffffffff0ffffffffffffffffffffffffffffffcfffffff
                0xfffffffffffffffffffffffffffffdffff7fdf7fffffffffffffff
                0xfffffffffffffffffdffff7fdf7fffffffffffffffffffffffffff
                0xfffffffffcffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffff000ffffffffffff000
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 11 then
            if k ≤ 10 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffff000ffffffffffff
                0xfffffffffff000ffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffeefeeff77f77fffffffffffff
                0xfffffffffffffffffeefeeff77f77fffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffff00ffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
    else
      if k ≤ 18 then
        if k ≤ 15 then
          if k ≤ 14 then
            if k ≤ 13 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffefbefbfffddf
                0xfcffffffffffffffffffffffffffffefbefbfffddffcffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffbfffb
                0xffffffffffffffffffffffffffffffffffffffffffffbfefffffff
                0xfffffffffffffffffffff1ffffffffffffff0fffffffffffffffff
                0xffffffffffffff3fffffffffffffffffffffffffdffeffffffffff
                0xfffffffff6fffffbfefffffffffffffffffffffffffff3ffffffff
          else
            mk6
              0xffffffffffffffffffffffffbfffbffffffffffffffffffffff
              0xffffffffffffffffffffffbfefffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffe3ffffffffffffff0ffffffffffffffff
              0xffffffffffffffcffffffffffffffffffffffffdfffdffffffffff
              0xffffff6ffffffff7effffffffffffffffffffffffffffcffffffff
        else
          if k ≤ 17 then
            if k ≤ 16 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffefbefbfffddffcffffffffffffffffffffffffffffefbefbfffd
                0xdffcffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffbfffbf
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffbfeffffffffffffffffc7fffffffffffff0ffffffffffffff
                0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xdffefffffffffffffffffffff6fffffbfefffffffffeefffffffff
          else
            mk6
              0xfffffffffffffffffffffffbfffbfffffffffffffffffffffff
              0xfffffffffffffffffffffffffffffffffffffbfeffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffff8ffffffffffffff0fffffffffffff
              0xcffffffffffffffffffffffffffffffffffffffffffffffffffffd
              0xfffdffffffffffffffffff6ffffffff7effffffbbfffffffffffff
      else
        if k ≤ 21 then
          if k ≤ 20 then
            if k ≤ 19 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffff000ffffffffffff000ffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffff000fffffffffffffffffffffff0
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffff00ffffffffff
              0xff00ffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 23 then
            if k ≤ 22 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffbfffbfffffffffffffffffffffffffeffffdfffffff
                0xffffffffffffffffffeffffffdbfffffffffffffffffffffffffdf
                0xfeffffffffffffffffffffff0fffffffffffffffffffffffffffff
                0xff3fffff7dffbffffdffffffffffffffffffffffffffffff3fffff
            else
              mk6
                0xffffffffffffffffffffffffffffffffffffffffbfffbffffff
                0xfffffffffffffffffffeffffdfffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffeffffffef7ffffffffffffffffffffffffdff
                0xfdfffffffffffffffffffffff0ffffffffffffffffffffffffffff
                0xffcff7dfffff7fffdfffffffffffffffffffffffffffffffcfffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffbfffbfffffffffffffffffffffffffffffffffffffff
              0xffeffffdffffffffffdfff6fffffffffffffffffffffffffffffff
              0xffffffffffffdffefffffffffff0ffffffffffffff3fffffffffff
              0xffffffffffffffffffffffff7dffbffffdffffffffefdfffffffff
  else
    if k ≤ 37 then
      if k ≤ 31 then
        if k ≤ 28 then
          if k ≤ 26 then
            if k ≤ 25 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffbfffbfffffff
                0xffffffffffffffffffffffffffffffffffeffffdffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffdfffbdfffffffffffffffffffffffffffffff
                0xfffffffffffdfffdffffffffffff0fffffffffffffcfffffffffff
                0xfffffffffffffffffffff7dfffff7fffdfffffbf7fffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffff33ffffffffffffb7fedfffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffff33ffdf7df7ffffffffffcfffffffffffff
                0xcffffffff3fffffffffffffff3ffffffffffffffffffffffffffff
          else
            if k ≤ 27 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffff9
                0xfffffffffffffff9ffffffffffffffffd9bfffffffffffffffffff
                0xfffffffffffffffffffffffffffff9ffffff9fffffffffffffffff
                0xffffdfffffffff7ff9ffffff9fffffffffffffffffffffdfffffff
                0xff7ffffffffffffffffffffd57ffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffff9ffff
                0xffffffff7f7f7f7ffffffffffffffffffe7fffffffffffffffffff
                0xfffffffffffffffffffffbffffffffffffffffffffffffffffffff
                0xffffefffffffffbffffff9ffffff9fffffffffffffffffffffefde
                0xfdffffffffffffffffffffdfffffffffdfffffffffffffffffffff
        else
          if k ≤ 30 then
            if k ≤ 29 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffff7fffffdfffff
                0xfff7fff7ffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffff7fffffdffffffff7fff7ffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffdbfdbffffffccffffffffffffffffffffffffa
                0xaffffffffffffffffffff7df7dffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff9f
                0xffffffffffffff9ffffffffffffff66fffffffffffffffffffffff
                0xffffffffffffffffffffffffffffff9ffffffff9ffffdfffffffff
                0x7fffffffffffffffff9ffffffff9ffffdfffffffff7fffffffffff
                0xfffffffd57ffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffff9fffff
              0xffffffffdff7dff7ffffffffffffff9fffffffffffffffffffffff
              0xffffffffffffffffffffffffefffffffffffffffffffefffffffff
              0xbfffffffffffffffffff9ffff9ffffffffffefdefdffffffffffff
              0xffffffdfffffffffdfffffffffffffffffffffffffffffffffffff
      else
        if k ≤ 34 then
          if k ≤ 33 then
            if k ≤ 32 then
              mk6
                0xffffffffffffffffffffffffffffffffffffffff7fffffff7ff
                0xfffdffffffdfffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffff7fffffff7fffffdffffffdfffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffefbefbffccfffffffffffffaafffffffffffff
                0xfffff7df7dffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff33
                0xffffffffffffffffffffffffffffef7fbdffffffffffffffffffff
                0xffffffffffffffffffffffffffffffff33ffdf7df7ffffffffffcf
                0xffffffffffffcfffffffffffffffffffffffffffffffffffffffff
                0xffffffff3fffffffffffffff3fffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffff7f7f7f7f
              0xfffffffffff9ffffffffffffffffffffe7ffffffffffffffffffff
              0xfffffffffffffffffffffffffdfffffff9ffffff9fffffffffffff
              0xffffffffefdefdffffffffffffffffffffffffffffffffefffffff
              0xffbfffffffffffffffffffefffffffffefffffffffffffffffffff
        else
          if k ≤ 36 then
            if k ≤ 35 then
              mk6
                0xfffffffffffffffffffffff7fffffdfffffffffffffffffffff
                0xfffff7ff7fffffffffffffffffffffffffffffffffffffff7fffff
                0xdffffffffffffffffffffffffff7ff7fffffffffffffffffffffff
                0xffffffffffffffffffffffffffffdbfdbffffffccfffffffffffff
                0xfffffffffffaafffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffff6ff6ffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffdff7dff7
                0xffffffffff9ffffffffffffffffff9ffffffffffffffffffffffff
                0xffffffffffffffffffffff7fffffffff9ffff9ffffffffffefdefd
                0xffffffffffffffffffffffffffffffffefffffffffbfffffffffff
                0xffffffefffffffffefffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffffff7fffffff7ffffffffffffffffff
              0xfffffdfffffdfffffffffffffffffffffffffffffffffffff7ffff
              0xfff7fffffffffffffffffffffffdfffffdffffffffffffffffffff
              0xffffffffffffffffffffffffffffefbefbffccfffffffffffffaaf
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffff6ff6ffffffffffffffffffffffffffffffffffffffffffff
    else
      if k ≤ 43 then
        if k ≤ 40 then
          if k ≤ 39 then
            if k ≤ 38 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffff33ffff
                0xffffffffff33ffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffffffffffffffffffffcffff
                0xfffffffffcfffffffffffffffffffffffffffcfffffffffffffcff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffffffff7ff7ffffffffffff7ff7ffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffff7f
                0xf7ffffffffffff7ff7ffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffaaffffffffffffffffffffffffffffffffffffffffaaff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffffffffff7fffdfffffffffff7fffdff
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffff7
              0xfffdfffffffffff7fffdffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffaaffff
              0xffffffffffffffffffffffffffffffffffffaaffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if k ≤ 42 then
            if k ≤ 41 then
              mk6
                0xfffffffffffffffffffffffffffffffffffffffffff33ffffff
                0xffffffb7fedfffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffff33ffffffdbfdbfffffffffcfffffffffffffc
                0xffffff3fffffffffffffff3fffffffffffffffffffffffffffffff
            else
              mk6
                0xffffffffffffffffffffffffffff9fffffffffffffff9ffffff
                0xffffffffffd9bfffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffff9ffff9ffffffffffffffff
                0xfffffffdffffffdfffff9ffff9fffffffffffffffffffffffdffff
                0xffdfffffffffffffffffd57fffffffffffffffffffffffffffffff
          else
            mk6
              0xffffffffffffffffffffffff9ffffffffffff7f7f7f7fffffff
              0xfffffffffffe7fffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffff7fffffffffffffffffffffffffffffff
              0xfffffffeffffffefff9ffffffff9fffffffffffffffffffffffeef
              0xeefffffffffffffffffffffffdfffffffdffffffffffffffffffff
      else
        if k ≤ 46 then
          if k ≤ 45 then
            if k ≤ 44 then
              mk6
                0xfffffffffffffffffffffffffff9fffffffffffffff9fffffff
                0xfffffff66fffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffffffffff9ffffff9ffffffdffffff
                0xdffffffffffffffffffff9ffffff9ffffffdffffffdfffffffffff
                0xffffd57fffffffffffffffffffffffffffffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffff9fffffffffffffdff7dff7ffffff
                0xffffffff9fffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffffffdfffffffffffffffffffffeffffff
                0xeffffffffffffffff9ffffff9ffffffffffffeefeeffffffffffff
                0xfffffffffdfffffffdffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffffffff33ffffffffffffffffffffff
              0xffffffef7fbdffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xfffffffffffffffffffffffffffff33ffffffdbfdbfffffffffcff
              0xfffffffffffcffffffffffffffffffffffffffffffffffffffffff
              0xfffff3fffffffffffffff3ffffffffffffffffffffffffffffffff
        else
          if k ≤ 48 then
            if k ≤ 47 then
              mk6
                0xfffffffffffffffffffff7f7f7f7ffffffffffff9ffffffffff
                0xffffffffffe7ffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffefffff9ffffffff9ffffffffffffff
                0xfffffffffeefeefffffffffffffffffffffffffffffffffffeffff
                0xffeffffffffffffffffffffffefffffffeffffffffffffffffffff
            else
              mk6
                0xfffffffffffffffffffffdff7dff7ffffffffff9fffffffffff
                0xfffffff9ffffffffffffffffffffffffffffffffffffffffffffff
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
                0xfffffffffffffffffffffbfffffff9ffffff9ffffffffffffeefee
                0xfffffffffffffffffffffffffffffffffffeffffffefffffffffff
                0xfffffffffefffffffeffffffffffffffffffffffffffffffffffff
          else
            mk6
              0xfffffffffffffffffffffff33ffffffffffffff33ffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
              0xffffffffffffffffffffffffffffffffffffffffffffffffcfffff
              0xffffffffcfffffffffffffffffffffffffffcfffffffffffffcfff
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def forbMaskB (t m : Nat) : Nat :=
  let k := 3 * t + m
  if k ≤ 29 then
    if k ≤ 14 then
      if k ≤ 7 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              0x20120
            else
              0x12000000000
          else
            if k ≤ 2 then
              0x0
            else
              0x20100
        else
          if k ≤ 5 then
            if k ≤ 4 then
              0x480000000000000
            else
              0x1
          else
            if k ≤ 6 then
              0x20000
            else
              0x1200
      else
        if k ≤ 11 then
          if k ≤ 9 then
            if k ≤ 8 then
              0x9
            else
              0x100080
          else
            if k ≤ 10 then
              0x1000
            else
              0x80002000000
        else
          if k ≤ 13 then
            if k ≤ 12 then
              0x800480
            else
              0x0
          else
            0x400010000000
    else
      if k ≤ 22 then
        if k ≤ 18 then
          if k ≤ 16 then
            if k ≤ 15 then
              0x0
            else
              0x240000
          else
            if k ≤ 17 then
              0x49
            else
              0x10000
        else
          if k ≤ 20 then
            if k ≤ 19 then
              0x200000
            else
              0x2000080000200
          else
            if k ≤ 21 then
              0x90000
            else
              0x0
      else
        if k ≤ 26 then
          if k ≤ 24 then
            if k ≤ 23 then
              0x10000400001000
            else
              0x4100000000
          else
            if k ≤ 25 then
              0x8000800
            else
              0x80000000000
        else
          if k ≤ 28 then
            if k ≤ 27 then
              0x20802000000
            else
              0x4000
          else
            0x400000000000
  else
    if k ≤ 44 then
      if k ≤ 37 then
        if k ≤ 33 then
          if k ≤ 31 then
            if k ≤ 30 then
              0x4000000000
            else
              0x200100000
          else
            if k ≤ 32 then
              0x2000001000000
            else
              0x20080000000
        else
          if k ≤ 35 then
            if k ≤ 34 then
              0x800000
            else
              0x10000008000000
          else
            if k ≤ 36 then
              0x0
            else
              0x8000000002
      else
        if k ≤ 41 then
          if k ≤ 39 then
            if k ≤ 38 then
              0x80000041000000
            else
              0x2000000000
          else
            if k ≤ 40 then
              0x2
            else
              0x400000208000000
        else
          if k ≤ 43 then
            if k ≤ 42 then
              0x104000000000000
            else
              0x200004000800
          else
            0x0
    else
      if k ≤ 52 then
        if k ≤ 48 then
          if k ≤ 46 then
            if k ≤ 45 then
              0x820080000000000
            else
              0x20004000
          else
            if k ≤ 47 then
              0x0
            else
              0x100000000000000
        else
          if k ≤ 50 then
            if k ≤ 49 then
              0x8000100100000
            else
              0x40000000000
          else
            if k ≤ 51 then
              0x802000000000000
            else
              0x800800000
      else
        if k ≤ 56 then
          if k ≤ 54 then
            if k ≤ 53 then
              0x200000000000
            else
              0x0
          else
            if k ≤ 55 then
              0x200004000000010
            else
              0x1040000000000
        else
          if k ≤ 58 then
            if k ≤ 57 then
              0x80000000000000
            else
              0x20000000010
          else
            0x8200000000000

private def crInfoB (k : Nat) : Nat × Nat × Nat × Nat :=
  if k ≤ 24 then
    if k ≤ 12 then
      if k ≤ 6 then
        if k ≤ 3 then
          if k ≤ 1 then
            if k ≤ 0 then
              (0, 1, 1, 1)
            else
              (0, 1, 2, 1)
          else
            if k ≤ 2 then
              (0, 1, 5, 1)
            else
              (0, 0, 12, 2)
        else
          if k ≤ 5 then
            if k ≤ 4 then
              (0, 0, 13, 2)
            else
              (1, 1, 2, 1)
          else
            (1, 1, 5, 1)
      else
        if k ≤ 9 then
          if k ≤ 8 then
            if k ≤ 7 then
              (1, 0, 18, 2)
            else
              (1, 0, 19, 2)
          else
            (2, 2, 3, 2)
        else
          if k ≤ 11 then
            if k ≤ 10 then
              (2, 2, 4, 2)
            else
              (2, 1, 5, 1)
          else
            (3, 2, 4, 2)
    else
      if k ≤ 18 then
        if k ≤ 15 then
          if k ≤ 14 then
            if k ≤ 13 then
              (3, 1, 6, 1)
            else
              (3, 0, 8, 0)
          else
            (3, 0, 14, 0)
        else
          if k ≤ 17 then
            if k ≤ 16 then
              (4, 1, 7, 1)
            else
              (4, 0, 9, 0)
          else
            (4, 0, 15, 0)
      else
        if k ≤ 21 then
          if k ≤ 20 then
            if k ≤ 19 then
              (5, 2, 6, 2)
            else
              (5, 2, 7, 2)
          else
            (6, 2, 7, 2)
        else
          if k ≤ 23 then
            if k ≤ 22 then
              (6, 0, 10, 0)
            else
              (6, 0, 16, 0)
          else
            (7, 0, 11, 0)
  else
    if k ≤ 37 then
      if k ≤ 31 then
        if k ≤ 28 then
          if k ≤ 26 then
            if k ≤ 25 then
              (7, 0, 17, 0)
            else
              (8, 2, 9, 2)
          else
            if k ≤ 27 then
              (8, 1, 10, 1)
            else
              (8, 1, 12, 1)
        else
          if k ≤ 30 then
            if k ≤ 29 then
              (8, 0, 14, 0)
            else
              (9, 1, 11, 1)
          else
            (9, 1, 13, 1)
      else
        if k ≤ 34 then
          if k ≤ 33 then
            if k ≤ 32 then
              (9, 0, 15, 0)
            else
              (10, 2, 11, 2)
          else
            (10, 1, 12, 1)
        else
          if k ≤ 36 then
            if k ≤ 35 then
              (10, 0, 16, 0)
            else
              (11, 1, 13, 1)
          else
            (11, 0, 17, 0)
    else
      if k ≤ 43 then
        if k ≤ 40 then
          if k ≤ 39 then
            if k ≤ 38 then
              (12, 2, 13, 2)
            else
              (12, 0, 18, 0)
          else
            (13, 0, 19, 0)
        else
          if k ≤ 42 then
            if k ≤ 41 then
              (14, 2, 15, 2)
            else
              (14, 1, 16, 1)
          else
            (14, 1, 18, 1)
      else
        if k ≤ 46 then
          if k ≤ 45 then
            if k ≤ 44 then
              (15, 1, 17, 1)
            else
              (15, 1, 19, 1)
          else
            (16, 2, 17, 2)
        else
          if k ≤ 48 then
            if k ≤ 47 then
              (16, 1, 18, 1)
            else
              (17, 1, 19, 1)
          else
            (18, 2, 19, 2)

private def triEdgeB (k : Nat) : Nat × Nat :=
  if k ≤ 59 then
    if k ≤ 29 then
      if k ≤ 14 then
        if k ≤ 7 then
          if k ≤ 3 then
            if k ≤ 1 then
              if k ≤ 0 then
                (10, 0)
              else
                (10, 4)
            else
              if k ≤ 2 then
                (4, 10)
              else
                (4, 0)
          else
            if k ≤ 5 then
              if k ≤ 4 then
                (0, 4)
              else
                (0, 10)
            else
              if k ≤ 6 then
                (15, 1)
              else
                (15, 4)
        else
          if k ≤ 11 then
            if k ≤ 9 then
              if k ≤ 8 then
                (4, 15)
              else
                (4, 1)
            else
              if k ≤ 10 then
                (1, 4)
              else
                (1, 15)
          else
            if k ≤ 13 then
              if k ≤ 12 then
                (19, 2)
              else
                (19, 4)
            else
              (4, 19)
      else
        if k ≤ 22 then
          if k ≤ 18 then
            if k ≤ 16 then
              if k ≤ 15 then
                (4, 2)
              else
                (2, 4)
            else
              if k ≤ 17 then
                (2, 19)
              else
                (20, 2)
          else
            if k ≤ 20 then
              if k ≤ 19 then
                (20, 5)
              else
                (5, 20)
            else
              if k ≤ 21 then
                (5, 2)
              else
                (2, 5)
        else
          if k ≤ 26 then
            if k ≤ 24 then
              if k ≤ 23 then
                (2, 20)
              else
                (21, 2)
            else
              if k ≤ 25 then
                (21, 6)
              else
                (6, 21)
          else
            if k ≤ 28 then
              if k ≤ 27 then
                (6, 2)
              else
                (2, 6)
            else
              (2, 21)
    else
      if k ≤ 44 then
        if k ≤ 37 then
          if k ≤ 33 then
            if k ≤ 31 then
              if k ≤ 30 then
                (22, 3)
              else
                (22, 4)
            else
              if k ≤ 32 then
                (4, 22)
              else
                (4, 3)
          else
            if k ≤ 35 then
              if k ≤ 34 then
                (3, 4)
              else
                (3, 22)
            else
              if k ≤ 36 then
                (23, 3)
              else
                (23, 5)
        else
          if k ≤ 41 then
            if k ≤ 39 then
              if k ≤ 38 then
                (5, 23)
              else
                (5, 3)
            else
              if k ≤ 40 then
                (3, 5)
              else
                (3, 23)
          else
            if k ≤ 43 then
              if k ≤ 42 then
                (24, 3)
              else
                (24, 6)
            else
              (6, 24)
      else
        if k ≤ 52 then
          if k ≤ 48 then
            if k ≤ 46 then
              if k ≤ 45 then
                (6, 3)
              else
                (3, 6)
            else
              if k ≤ 47 then
                (3, 24)
              else
                (20, 8)
          else
            if k ≤ 50 then
              if k ≤ 49 then
                (20, 11)
              else
                (11, 20)
            else
              if k ≤ 51 then
                (11, 8)
              else
                (8, 11)
        else
          if k ≤ 56 then
            if k ≤ 54 then
              if k ≤ 53 then
                (8, 20)
              else
                (21, 8)
            else
              if k ≤ 55 then
                (21, 12)
              else
                (12, 21)
          else
            if k ≤ 58 then
              if k ≤ 57 then
                (12, 8)
              else
                (8, 12)
            else
              (8, 21)
  else
    if k ≤ 89 then
      if k ≤ 74 then
        if k ≤ 67 then
          if k ≤ 63 then
            if k ≤ 61 then
              if k ≤ 60 then
                (23, 9)
              else
                (23, 11)
            else
              if k ≤ 62 then
                (11, 23)
              else
                (11, 9)
          else
            if k ≤ 65 then
              if k ≤ 64 then
                (9, 11)
              else
                (9, 23)
            else
              if k ≤ 66 then
                (24, 9)
              else
                (24, 12)
        else
          if k ≤ 71 then
            if k ≤ 69 then
              if k ≤ 68 then
                (12, 24)
              else
                (12, 9)
            else
              if k ≤ 70 then
                (9, 12)
              else
                (9, 24)
          else
            if k ≤ 73 then
              if k ≤ 72 then
                (25, 10)
              else
                (25, 11)
            else
              (11, 25)
      else
        if k ≤ 82 then
          if k ≤ 78 then
            if k ≤ 76 then
              if k ≤ 75 then
                (11, 10)
              else
                (10, 11)
            else
              if k ≤ 77 then
                (10, 25)
              else
                (26, 10)
          else
            if k ≤ 80 then
              if k ≤ 79 then
                (26, 12)
              else
                (12, 26)
            else
              if k ≤ 81 then
                (12, 10)
              else
                (10, 12)
        else
          if k ≤ 86 then
            if k ≤ 84 then
              if k ≤ 83 then
                (10, 26)
              else
                (20, 13)
            else
              if k ≤ 85 then
                (20, 16)
              else
                (16, 20)
          else
            if k ≤ 88 then
              if k ≤ 87 then
                (16, 13)
              else
                (13, 16)
            else
              (13, 20)
    else
      if k ≤ 104 then
        if k ≤ 97 then
          if k ≤ 93 then
            if k ≤ 91 then
              if k ≤ 90 then
                (21, 13)
              else
                (21, 17)
            else
              if k ≤ 92 then
                (17, 21)
              else
                (17, 13)
          else
            if k ≤ 95 then
              if k ≤ 94 then
                (13, 17)
              else
                (13, 21)
            else
              if k ≤ 96 then
                (23, 14)
              else
                (23, 16)
        else
          if k ≤ 101 then
            if k ≤ 99 then
              if k ≤ 98 then
                (16, 23)
              else
                (16, 14)
            else
              if k ≤ 100 then
                (14, 16)
              else
                (14, 23)
          else
            if k ≤ 103 then
              if k ≤ 102 then
                (24, 14)
              else
                (24, 17)
            else
              (17, 24)
      else
        if k ≤ 112 then
          if k ≤ 108 then
            if k ≤ 106 then
              if k ≤ 105 then
                (17, 14)
              else
                (14, 17)
            else
              if k ≤ 107 then
                (14, 24)
              else
                (25, 15)
          else
            if k ≤ 110 then
              if k ≤ 109 then
                (25, 16)
              else
                (16, 25)
            else
              if k ≤ 111 then
                (16, 15)
              else
                (15, 16)
        else
          if k ≤ 116 then
            if k ≤ 114 then
              if k ≤ 113 then
                (15, 25)
              else
                (26, 15)
            else
              if k ≤ 115 then
                (26, 17)
              else
                (17, 26)
          else
            if k ≤ 118 then
              if k ≤ 117 then
                (17, 15)
              else
                (15, 17)
            else
              (15, 26)

private def pluckInfoB (k : Nat) : Nat × Nat × Nat × Nat :=
  if k ≤ 69 then
    if k ≤ 34 then
      if k ≤ 17 then
        if k ≤ 8 then
          if k ≤ 4 then
            if k ≤ 2 then
              if k ≤ 1 then
                if k ≤ 0 then
                  (1, 8, 0, 13)
                else
                  (1, 8, 2, 7)
              else
                (1, 9, 0, 14)
            else
              if k ≤ 3 then
                (1, 9, 3, 7)
              else
                (0, 15, 1, 10)
          else
            if k ≤ 6 then
              if k ≤ 5 then
                (0, 15, 4, 7)
              else
                (1, 11, 0, 16)
            else
              if k ≤ 7 then
                (1, 11, 5, 7)
              else
                (1, 12, 0, 17)
        else
          if k ≤ 13 then
            if k ≤ 11 then
              if k ≤ 10 then
                if k ≤ 9 then
                  (1, 12, 6, 7)
                else
                  (2, 9, 0, 18)
              else
                (2, 9, 3, 8)
            else
              if k ≤ 12 then
                (0, 19, 2, 10)
              else
                (0, 19, 4, 8)
          else
            if k ≤ 15 then
              if k ≤ 14 then
                (5, 8, 0, 20)
              else
                (5, 8, 2, 11)
            else
              if k ≤ 16 then
                (6, 8, 0, 21)
              else
                (6, 8, 2, 12)
      else
        if k ≤ 26 then
          if k ≤ 22 then
            if k ≤ 20 then
              if k ≤ 19 then
                if k ≤ 18 then
                  (0, 22, 3, 10)
                else
                  (0, 22, 4, 9)
              else
                (5, 9, 0, 23)
            else
              if k ≤ 21 then
                (5, 9, 3, 11)
              else
                (6, 9, 0, 24)
          else
            if k ≤ 24 then
              if k ≤ 23 then
                (6, 9, 3, 12)
              else
                (0, 25, 4, 11)
            else
              if k ≤ 25 then
                (0, 25, 5, 10)
              else
                (0, 26, 4, 12)
        else
          if k ≤ 30 then
            if k ≤ 28 then
              if k ≤ 27 then
                (0, 26, 6, 10)
              else
                (5, 12, 0, 27)
            else
              if k ≤ 29 then
                (5, 12, 6, 11)
              else
                (2, 14, 1, 18)
          else
            if k ≤ 32 then
              if k ≤ 31 then
                (2, 14, 3, 13)
              else
                (1, 19, 2, 15)
            else
              if k ≤ 33 then
                (1, 19, 4, 13)
              else
                (5, 13, 1, 20)
    else
      if k ≤ 52 then
        if k ≤ 43 then
          if k ≤ 39 then
            if k ≤ 37 then
              if k ≤ 36 then
                if k ≤ 35 then
                  (5, 13, 2, 16)
                else
                  (6, 13, 1, 21)
              else
                (6, 13, 2, 17)
            else
              if k ≤ 38 then
                (1, 22, 3, 15)
              else
                (1, 22, 4, 14)
          else
            if k ≤ 41 then
              if k ≤ 40 then
                (5, 14, 1, 23)
              else
                (5, 14, 3, 16)
            else
              if k ≤ 42 then
                (6, 14, 1, 24)
              else
                (6, 14, 3, 17)
        else
          if k ≤ 48 then
            if k ≤ 46 then
              if k ≤ 45 then
                if k ≤ 44 then
                  (1, 25, 4, 16)
                else
                  (1, 25, 5, 15)
              else
                (1, 26, 4, 17)
            else
              if k ≤ 47 then
                (1, 26, 6, 15)
              else
                (5, 17, 1, 27)
          else
            if k ≤ 50 then
              if k ≤ 49 then
                (5, 17, 6, 16)
              else
                (2, 22, 3, 19)
            else
              if k ≤ 51 then
                (2, 22, 4, 18)
              else
                (2, 23, 3, 20)
      else
        if k ≤ 61 then
          if k ≤ 57 then
            if k ≤ 55 then
              if k ≤ 54 then
                if k ≤ 53 then
                  (2, 23, 5, 18)
                else
                  (2, 24, 3, 21)
              else
                (2, 24, 6, 18)
            else
              if k ≤ 56 then
                (5, 19, 2, 25)
              else
                (5, 19, 4, 20)
          else
            if k ≤ 59 then
              if k ≤ 58 then
                (6, 19, 2, 26)
              else
                (6, 19, 4, 21)
            else
              if k ≤ 60 then
                (6, 20, 2, 27)
              else
                (6, 20, 5, 21)
        else
          if k ≤ 65 then
            if k ≤ 63 then
              if k ≤ 62 then
                (5, 22, 3, 25)
              else
                (5, 22, 4, 23)
            else
              if k ≤ 64 then
                (6, 22, 3, 26)
              else
                (6, 22, 4, 24)
          else
            if k ≤ 67 then
              if k ≤ 66 then
                (6, 23, 3, 27)
              else
                (6, 23, 5, 24)
            else
              if k ≤ 68 then
                (5, 26, 4, 27)
              else
                (5, 26, 6, 25)
  else
    if k ≤ 104 then
      if k ≤ 87 then
        if k ≤ 78 then
          if k ≤ 74 then
            if k ≤ 72 then
              if k ≤ 71 then
                if k ≤ 70 then
                  (8, 14, 7, 18)
                else
                  (8, 14, 9, 13)
              else
                (8, 15, 7, 19)
            else
              if k ≤ 73 then
                (8, 15, 10, 13)
              else
                (11, 13, 7, 20)
          else
            if k ≤ 76 then
              if k ≤ 75 then
                (11, 13, 8, 16)
              else
                (12, 13, 7, 21)
            else
              if k ≤ 77 then
                (12, 13, 8, 17)
              else
                (9, 15, 7, 22)
        else
          if k ≤ 83 then
            if k ≤ 81 then
              if k ≤ 80 then
                if k ≤ 79 then
                  (9, 15, 10, 14)
                else
                  (11, 14, 7, 23)
              else
                (11, 14, 9, 16)
            else
              if k ≤ 82 then
                (12, 14, 7, 24)
              else
                (12, 14, 9, 17)
          else
            if k ≤ 85 then
              if k ≤ 84 then
                (11, 15, 7, 25)
              else
                (11, 15, 10, 16)
            else
              if k ≤ 86 then
                (12, 15, 7, 26)
              else
                (12, 15, 10, 17)
      else
        if k ≤ 96 then
          if k ≤ 92 then
            if k ≤ 90 then
              if k ≤ 89 then
                if k ≤ 88 then
                  (11, 17, 7, 27)
                else
                  (11, 17, 12, 16)
              else
                (9, 19, 8, 22)
            else
              if k ≤ 91 then
                (9, 19, 10, 18)
              else
                (8, 23, 9, 20)
          else
            if k ≤ 94 then
              if k ≤ 93 then
                (8, 23, 11, 18)
              else
                (8, 24, 9, 21)
            else
              if k ≤ 95 then
                (8, 24, 12, 18)
              else
                (8, 25, 10, 20)
        else
          if k ≤ 100 then
            if k ≤ 98 then
              if k ≤ 97 then
                (8, 25, 11, 19)
              else
                (8, 26, 10, 21)
            else
              if k ≤ 99 then
                (8, 26, 12, 19)
              else
                (12, 20, 8, 27)
          else
            if k ≤ 102 then
              if k ≤ 101 then
                (12, 20, 11, 21)
              else
                (9, 25, 10, 23)
            else
              if k ≤ 103 then
                (9, 25, 11, 22)
              else
                (9, 26, 10, 24)
    else
      if k ≤ 122 then
        if k ≤ 113 then
          if k ≤ 109 then
            if k ≤ 107 then
              if k ≤ 106 then
                if k ≤ 105 then
                  (9, 26, 12, 22)
                else
                  (12, 23, 9, 27)
              else
                (12, 23, 11, 24)
            else
              if k ≤ 108 then
                (12, 25, 10, 27)
              else
                (12, 25, 11, 26)
          else
            if k ≤ 111 then
              if k ≤ 110 then
                (14, 19, 13, 22)
              else
                (14, 19, 15, 18)
            else
              if k ≤ 112 then
                (13, 23, 14, 20)
              else
                (13, 23, 16, 18)
        else
          if k ≤ 118 then
            if k ≤ 116 then
              if k ≤ 115 then
                if k ≤ 114 then
                  (13, 24, 14, 21)
                else
                  (13, 24, 17, 18)
              else
                (13, 25, 15, 20)
            else
              if k ≤ 117 then
                (13, 25, 16, 19)
              else
                (13, 26, 15, 21)
          else
            if k ≤ 120 then
              if k ≤ 119 then
                (13, 26, 17, 19)
              else
                (17, 20, 13, 27)
            else
              if k ≤ 121 then
                (17, 20, 16, 21)
              else
                (14, 25, 15, 23)
      else
        if k ≤ 131 then
          if k ≤ 127 then
            if k ≤ 125 then
              if k ≤ 124 then
                if k ≤ 123 then
                  (14, 25, 16, 22)
                else
                  (14, 26, 15, 24)
              else
                (14, 26, 17, 22)
            else
              if k ≤ 126 then
                (17, 23, 14, 27)
              else
                (17, 23, 16, 24)
          else
            if k ≤ 129 then
              if k ≤ 128 then
                (17, 25, 15, 27)
              else
                (17, 25, 16, 26)
            else
              if k ≤ 130 then
                (19, 23, 18, 25)
              else
                (19, 23, 20, 22)
        else
          if k ≤ 135 then
            if k ≤ 133 then
              if k ≤ 132 then
                (19, 24, 18, 26)
              else
                (19, 24, 21, 22)
            else
              if k ≤ 134 then
                (20, 24, 18, 27)
              else
                (20, 24, 21, 23)
          else
            if k ≤ 137 then
              if k ≤ 136 then
                (20, 26, 19, 27)
              else
                (20, 26, 21, 25)
            else
              if k ≤ 138 then
                (23, 26, 22, 27)
              else
                (23, 26, 24, 25)

private def certB_0_0 : List Nat := [
  0x3402a00a40250020021007c00500a0022001c01e0010020006c017001801a00580030054002,
  0x31002400000c400000000310024000011800000c400000000310024046005001300ec00e,
  0x31000000000c4009004c03b0000034000000000d000a00c40000000031002400000c4000,
  0xd000000c400000bc00000c402f002400a0000031000000000c40090000031000000000c4009,
  0x900f000000f00000000000002401300ec00e0000031000000000c400900e4033000000c,
  0x2f0028037000000000bc00a002c0090000000000000900f4000000000000240140000000,
  0x3400e00a802900000000000034000000000d000a003803700c00000000000002800b00c4000,
  0xe402d000002d0000031036c8dd0230043026003200b0013013c00000c400900e400c005003b,
  0x2400b000003900b400000b400000e400c0000034000000000d000a0000031000000000c4009,
  0x5002d036085d02b0050022804300b0000013c00c0000034000000000d000a00dc00000c4000,
  0x11803901e402c006404f002802d0000000000000900f40000000000002403d00000000000009,
  0x900d0000000002f000002f002400a00b400c0000000000000900cc0da63f40bb,
  0xa4008008401f0000000000000b00d003303698fd02ec04600e407900b0019013c00a00e402d,
  0xc4000000003100240340098000009800000c400000c402f0024034002801400ec00d003802a,
  0x2f009800a002400000d002600000260000034002800000d0026000002600000340028000,
  0x68000013c00a00000340098000009800000d000a00c40dd72e80bb013804d01e403a00cc04f,
  0xf4000000002f000002f002403d000000000bc00000bc0090050026036085d02b00500228037,
  0x2400c009800a0000000000000900d4027000000000000090040026000000000bc00000bc009,
  0x2403900cc0000000000002400c00d0026000000000bc00000bc00900e4000000002f000002f,
  0x240340098000009800000c400000c402f0024034002801400ec00d003802a00a40000000000,
  0x2400000d002600000260000034002800000d002600000260000034002800000c40000000031,
  0x340098000009800000d000a00c40dd72e80bb013804d01e403a00cc04f000002f009800a,
  0xb40d821740ac014008a010c02c000004f0030026036085d02b005002280370068000013c00a,
  0x2b0050022804300b0000013c00c0098000000002f000002f002402d000000000bc00000bc009,
  0x2f000002f002402d003002600280000000000002403300b40000000000002402d036085d,
  0x900e403300b40000000000002402d00300340098000000002f000002f002403900b4000,
  0xc802f004c050000003400cc026000002f009800000d003300bc00a0024039003800c0000000,
  0x116c050022804200bc00001440db117408c010809800d402f004804f03ac55e117408c0108098,
  0xbc00000bc00900e802e000000000bc00000bc0090048026002802d03e085f03705dd,
  0x2003b00c400d00d000e00bc009002800000000000024035009c0000000000002401000cc026,
  0x7401201380e821780cc176c050022803600740000140000009400000a8029000002a00a4025,
  0x140000009400000a8029000002a00a40250020042005003e003c01000980cc00d80aa00d4079,
  0xa40250020035009c0cc01680aa0164079007401201380ee2b6c0bd21a0074022805a0074000,
  0xa8029000004200f4000010801400d000000000000024000010800000000420050034003802a,
  0x30025000003900cc02d000002d00300340000000000000b00000420000000010801400d000e,
  0x36c45d0230042026003500bc012013c0eb157845d0230042026003200bc01301400000024033,
  0x24037003400b008401f001402a00a400800a0000000000000240420000000010801400cc02d,
  0xd800c00c4030033003d02a803201e4026004c04e000002d000003600b400000d800c00c4030,
  0x4f00000330440046037c03c033003902a803501e4026004c052002802d000003600b4000,
  0x900e002c00000000000009004403600b400c00ac0d81f740ac012808a00f4026,
  0xd00cc0da61f40bb011803901e4026004c04f002802d0000000000000900e002c,
  0x3003800b000000b400000b4000003001100c00da61f40bb010003301e4026004c04f002402b,
  0xb0013013c00900dc02b000003700d800b00e400c00ec00d0038021007c00000b400000b4000,
  0xe402d000003700ac00000d802b000003700d800b00b400000c4030036c8dd02300430260032,
  0x2402b002c00000c40000000031002403400cc026036987d02ec04600e40790098013013c00a,
  0x21740ac014008a010c02c000004f003000000d002600000260000034002803700ac00000c4000,
  0x90098000000002f000002f0024026036085d02b005002280370068000013c00a00b40d8,
  0x2802d00300000000000002403300980da61f40bb011803901e4026004c04f002802d0000000,
  0x11803901e4026004c04f002803900b4000000000000240340098000000002f000002f0024026,
  0x2b0000030002c034003802f002400a000002b000002b000000b00d003300980da61f40bb
]
private def certB_0_1 : List Nat := [
  0xf800f0040026033003602a803501e401d004804e03a085e03305db014008a00d801d0000050,
  0x2e000004100480330030035009c0cc01680aa01640790074012013800000b80000104012,
  0xb400000d00000000034003802d00000db237408c010c09800c802c004c04f0000009010402e,
  0x2e402e01e8026006c013013c00500000000000009010403a00b8000000000000240410048033,
  0x10809800c802f004c050000003400cc026000003400cc02f002800900e400e0030025036ce7d,
  0x3705dd116c050022804200bc00001440db117408c010809800d402f004804f03ac55e117408c,
  0x780000000000002404100d4027004003a00b80000000000002401200cc026002802d03e085f,
  0x26000002f009800000bc00a00dc0310034030002c00900a80290020028001c021007c005,
  0x3c02f009800a008c0cc00f809b00c4088009401401380d81f740ac012808a00c4014000004f,
  0xb00400260000000000000b00c80240000000000000b00c80240000000000000b,
  0x26c0550220025005004e00000260000026000000a00fc011003c0230000000000000b00d4027,
  0x236c0bd1fa004a02280370068000014000a00000260000026000000a00c400d00c80240330062,
  0xc402f0024034002803b003400e00a802900000260000026000000a00c4000009800000980ee,
  0xbc009009800000dc03003748db02e403e01e8037009401a013c00000dc030002c031008c000,
  0x26c0310220025005004e000003700c000b00c400900d00260000031008c00000bc0230000031,
  0xcc04f000002f009800a008c009000003700c0000000003700c000b00c40230000023033003e,
  0xdc01a000004f002800000d0026000002600000340028031008c0dd72e80bb013804d01e403a,
  0xbc023000002f002402d036085d02b0050022804300b0000013c00c00980d821740ac014008a,
  0x21740ac014008a010c02c000004f00300260000023000002f008c00000bc00900b4000008c000,
  0xbc00900b400c009800a00000230000023000000900cc02d00000230000023000000900b40d8,
  0x8c000002401000d00260000023000002f008c00000bc00900e402d0000023000002f008c000,
  0x8c000008c00000c000900e400e00d800b0030000008c000008c0000024035009c000008c000,
  0xb40cc01080aa010407900bc02401380f8217c0dc177445b014008a010802f00000510000030,
  0x40033009800000e40000000039003803a00b8000008c00000bc023000002f0024012009800a,
  0x2403b003800d00a8029002002800000230000023000000900d4027000002300000230000009,
  0x2f009800000d002f002802b0000034009800000bc026000003400bc00a00dc030002c031,
  0x2b0000037002c034009800000dc02b000002b0000037002c02f009800a008c00000d0026,
  0x98000009800000d000a00c802400000340098000009800000d000a003c031008c00000dc02b,
  0x8c00000bc023000003100bc00900980d821740ac014008a00dc01a000004f002803b0000034,
  0xc4023000002f008c00000c402f0024026002800000c40230000023000003100240260000031,
  0x8c000008c00000c400900e403300b400000c402300000230000031002402d00300340098000,
  0x8c000009800000bc026002802303607dd02b004a02280310050000013c00900ec00e0000031,
  0x2b004a02280310050000013c00900000260000026036085d02b005002280370068000013c00a,
  0xd00260330052026c04b022003900d004e00280230000034009800000bc026002802303607dd,
  0x2c031008c00000dc02b000002b002c026000003700ac00000ac00b00bc02600280230024000,
  0x2c00c00000260000026000000a00c8024000000f00dc03000ac00000b400000d802d003002b,
  0x3607dd02b004a022803d0098000013c00000c4030008c000008c00000c403000240370034036,
  0xb8000008c00000bc023000002f0024012009800a00b40dd48e80bb010804101e402e009c04f,
  0x8c000002401000cc0260000023000002f008c00000bc0090104035009c00000d4027004003a,
  0xec00e00dc00d002c000008c000008c000002404100e802e00000410048035009c000008c000,
  0x3c02c03f8a5f256c0bd1fa006e022806000a40000144000000002900000290020044004c011,
  0x116c050022803c00a4000014400000000290000029002003f0090000000002900000290020024,
  0x1a2c05300f008800b402801400ed20f870c014c09b00f008800a8029014000803e085f03705dd,
  0x37055d116c04a022803c00a4000014400000c4030008c000008c00000c403000240ec20f809d,
  0x9000000c8024003c03800b000000000290000029002001100bc0260028023002402b03e07df,
  0xa004f03a923e23340ac00e8033022002a00a40500020026000000000a400000a400800fc032,
  0xa400000a40080100013003c030008c00000dc000000003700340dd22e80ac00e8033022002d,
  0xb000000000290000029002003f004403200900d81f740ac01b808a0154014000004f0000000,
  0x2400a000000000a400000a400800dc031000000000000290000029002003700c400d00fc038,
  0x1100370220025005004f001c00000000280000028001c03900cc00c00ec0340038031003402f
]
private def certB_0_2 : List Nat := [
  0x176c0500228036007400001400ee16e40bd10ec04502600280070015014000000a00da8d740ac,
  0x980dd42e80bb00d803501e401c005404f03607dd02b004a02280310050000013c0e821780cc,
  0x220025005004f001c00000000280000028001c04501040120118040004c042005003e003c010,
  0x22805a007400001400ee2ae40bd24ec06902600280070015014000000a00da8d740ac01a005b,
  0xa8028001c029009400800d402703750ba02ec05a01640790070015013c0ee2b6c0bd21a0074,
  0x900d0000008c000008c000002400000c00000000030002c0230000023000000900d000e,
  0x2403b0034034003802a00a000700a40dd48e80bb00a802901e401c005404f00000230000023,
  0x2403900cc02d000002d0030034000002300000230000009000000000c402300000230000031,
  0x70050002400000c402300000230000031002403b0034034003802a00a0000008c000008c000,
  0xb40d821740ac014008a010c02c000004f003000000c402303b99b90330ff802a804e0134033,
  0xa007900700150138000008c000008c000002403900cc02d000002d0030034000003300b4000,
  0x116c050022804200bc000014400000000280000028001c03900d000e00cc00c00940cc00b40aa,
  0x22806600bc000014400000000280000028001c0450108014010401200cc02d03e085f03705dd,
  0x1c03900d0000000000000a000000a000700e4034003804100e802e03f8adf256c0bd21a0074,
  0x1f001402800880070100013003c03b003803700c000b00c400d002400000000280000028,
  0x3b8a5b02f47e801b808a0150017000005000000220000000007c000007c00500a0000000001f,
  0x7c000007c005010001300a000001000000000000007c000007c005010001300a0022001c024,
  0x3a085e03305db014008a00c001700000500000000007c000007c005008800001000000000000,
  0x280ec20f809d142c05300c0088006c01601400ed20f858c014c09b00c008800600170140005,
  0xac028037455b02e403e01e80300094017013c007000002500000290000029009400800d0026,
  0x23340ac011803f0220018005c050001402d0000000007c000007c00500d802d003002a00a4008,
  0x940cc00b809b009c088006c016013800500000dd22e80ac011803f022001b005804f03a90be,
  0x3a07de033055b012808a00c0017000005000000260375c5a02ed9291ce003e00d802e013c00a,
  0xc40000000000007c000007c00500c400d00a0022001c046005004400fc0110100013003c023,
  0x500000000007c000007c005008800000c40000000000007c000007c00500c400d00a0000,
  0x6c01601400ed34f8a8c01dc09b01500880060017014000503b8adb02f486801d008a0150017,
  0x18807a0150025005c04f001c000008800000a000000a0022001c0ec34f809d282c0770150088,
  0x1f000001f001403800ac0dd516c0b9018807a015003d00d404f002c02c00a00dd296c0b9,
  0xa80290094008007c00500a0022001c03200900ee296c0bd1fa006e0228054005c0000140000,
  0x3402a00a4000010003c0000040004c0310000000000000a00000400000000010001300c400d,
  0xdc030000000b00c40000000000002800000000000028040000000000000000028040004c031,
  0xdc030000000000dc030002c0260000026000000a00c400d00a8029002001f0000000000000a,
  0x98000009800000280310000026000002603b88db02f47e8012808a00dc01a00000500028000,
  0x2280370068000013c00a00ec00000d002600000260000034002803b0038031003402a00a4000,
  0xdc01a000005000280dd4ae80ac014c048022001b005804f00000260000026036085d02b0050,
  0x2800000dc030000000b0098000009800000280310000026000002603b88db02f47e8012808a,
  0x37443a02b003f00d008800b801b013c00000c000b00980da8cf40bb00d803501e402f009004f,
  0xa8029000002a00a4025002003b00c400d00d000e002800000cc02d000003300300260000030,
  0xbc024014000000a8029000002a00a40250020031036a33d02ec03600d407900bc024013c000,
  0x20042005001000980e821780cc176c0500228036007400001400ee6c7009d64ac04d00d8079,
  0x1d008a016801d0000050036a33d02ec05a016407900bc024013c00000a8029000002a00a4025,
  0xc000b00a80290000030000000000c000b00a8029009400800d402703b8adb02f4868,
  0x2c000003f0044030002c01f001402a00a400800a000000c00000000030002c0250000030,
  0xac0ea42f88cd02b004600fc0880060017014000000d802d003002b0000000000000a00fc02c,
  0x980000028040004c031003401f0000000000000a00fc03800b00000000000002803f0044030,
  0xac0d81f740ac012808a00f4026000004f002c00000980000098000002804000000000098000,
  0xc000b00d000e002800000980000098000002803700c002b000002b002c031000003000ac000,
  0xac00000c000b004002603a085e03305db014008a00d801d0000050000003000ac00000ac000,
  0xb809b009c088006c0160138005000003000ac00000ac00000c000b00d4027000003000ac000,
  0xac00000ac00000dc030002c031003402603750ba02ec03600d407900b8027013c00a00940cc
]
private def certB_0_3 : List Nat := [
  0xfc02c0000000007c000007c00500fc01100dc0310034030002c0220000031000000000dc030,
  0x4403000ac0f81f7c0dc157445b012808a00f002900000510000044010000000000440100013,
  0x297c95b02f47e801b808a01800290000051000003700c4000000003700c400d0110040004c03f,
  0xc4000000001f000001f0014000011004000000000110040004c03700c400d00fc03800b00fe,
  0xdc00d002c021007c005007800400a80290020028001c000011004000f00000110040004c037,
  0x2803100c00cc00f40aa00c807900980130138000000002f000002f002803100c0009,
  0x2403800b000000e002c000001100d802d003002b03607dd02b004a022803d0098000013c000,
  0x2402b0000000000000900cc0ee19640bd14a00aa01180390080013014000a00b40000000000,
  0xa00e002c0000000000000a004403003b865902f452802a804000cc020004c050,
  0x2402b0000030033003d02a803201e4026004c04e00000300024036002c039003800c008401f,
  0xb40d821740ac014008a010c02c000004f000003003b865902f452802a804000cc020004c050,
  0xc000900d800b00e802e036085d02b0074022806700b0000013c000000000000240450050012,
  0x80013014000900ac0000000000002403600ac00000c00cc00f40aa00c807900980130138000,
  0x3b8b5902f4a2802a806a0174020004c050004003a00b800000c00ee19640bd14a00aa0100033,
  0x2401200cc02603b865902f452802a804600e4020004c050002802d000000000000090104027,
  0x74000014000000ac00000c000b00d000e00bc00900280000000000002403a00b80000000000,
  0x2403e003c01000980cc00d80aa00d4079007401201380e821780cc176c0500228036,
  0x230043026003200b0013013c00000240330030035009c0cc01680aa016407900740120138000,
  0x34009008401f001401e000002b000002b000000b00cc02d0000000000000900b4000036c8dd,
  0x13c000009800000bc026000002f002802b0000026000002f009800000bc00a00dc030002c031,
  0x2c032009000000ac00000ac000002c00f00bc026002802303607dd02b004a02280310050000,
  0x9c00000ac00000ac000002c010009800000ac00000ac000002c032009000000ac00000ac000,
  0x50000013c00000c002b000002b0000030002c040004c00f008c00000ac00000ac000002c035,
  0x2280370068000014000a00000260000026000000a00c400d00c802403607dd02b006e0228055,
  0x2c031003402f002400a00000260000026000000a00c4000009800000980ee236c0bd1fa004a,
  0x42e80bb00d803501e401c005404f03607dd02b004a02280310050000013c00000ac00000dc030,
  0xd402703750ba02ec05a01640790070015013c000008c000008c000002403e003c01000980dd,
  0x8c0000024034000002300000230000009000003900cc02d000002d000003900cc00c00d000e,
  0x228030005c0000140000000001f000001f001403b003803700c000b00c400d0024000008c000,
  0x14c030022001b005805003b483e1630053026c0300220018005c05000140e821780cc176c050,
  0xfc0880060017014000500b4000000001f000001f001403600b400c00ac00003b083e027450b,
  0x156c04a0228030005c000014000003748ba02b004600fc088006c016013c0ea42f88cd02b0046,
  0x1f000001f001402c0000000007c000007c005011003f0044040004c00f008c0e81f780cc,
  0xac00000000000028030002c01f001403200900ee296c0bd1fa006e0228054005c0000140000,
  0xac00000ac00000dc030002c031003401f000002d000002d000000c00c002b0000000000000a,
  0x9800000280310000026000002603b88db02f47e8012808a00dc01a0000050002800000dc030,
  0xcc00c00c002b000002b0000030002c026000003000ac00000ac00000c000b00280000098000,
  0x1e4020000404f0038025036cdfd02e402e01e8020006c00d013c005000003300b400000b4000,
  0x1c802e01e4020001c04f00500ee1ce80bd19640a8014402e008000001400dd45ec0ba013802e,
  0x80015003404f0010000000001e000001e001004500e802e004803900b400c00f40dd45ec0ba,
  0x2a004b00a0020000005003750fb02e804800a00790080001013c00d00880db37f40b900a007a,
  0x11003800b001100dc02b002c03c03750fb02e806c00a00790080007013c01303b86ba02f4659,
  0xa400800a0007008401f001401e001001b005c0060000000007c000007c00500c4030008c009,
  0x2b004a02280310050000013c000009800000bc026000002f002803700c400d00c000b002402a,
  0x2c032009000000c8024000000f00bc0260028023033003e026c0310220025005004e03607dd,
  0x98000002803f004400f008c0000000000002c035009c0000000000002c01000980000000000,
  0x13c000009800000980000028031003403200900cc018809b0154088009401401380000098000,
  0xd000e00cc00c002802a00a400000980000098000002803103744d902700a8012c0340038000,
  0x136009b0110037009400e01440d821740ac014008a00dc01a000004f0000023000002f0024039,
  0x26c068016c02500380510000023000002f008c00000bc0090104012004002603f18ff03746a9
]
private def certB_0_4 : List Nat := [
  0xbc023033003e026c0310220025005004e0000030002c02f0024035009c0fc63fc0dd1aa44d8,
  0xd4027000003003a469e03304d8026c03f00d002500380500000030002c0230000000000000b,
  0x10402e03a4b9e03309d8026c069017802500380500000023000002f008c00000bc0090104012,
  0xe80250038051000002300000230000009010401200400260000023000002f008c00000bc009,
  0x11403a009400e0140000008c000008c00000240330030035009c0ff52e80ae0330ba92760069,
  0x8c00000c000900e400e00d800b0030000008c000008c000002403300b40e91a780cc136009b,
  0x1080aa010407900bc02401380f8217c0dc177445b014008a010802f00000510000030008c000,
  0x8c00000bc023000002f002403a00b8000008c00000bc023000002f0024012009800a00b40cc,
  0xa8029002002800000230000023000000900d402700000230000023000000900400330098000,
  0x8c000009800000bc02600280230000026000002f009800000bc00a00c40300024037003400b,
  0x7c00e014000900ac0d81f740ac012808a00f4026000004f00000260000026000000a00c4030,
  0x2b004500e8088007c00e013c00000bc026002803600b400c008c0ed61f980a02b003e00c4088,
  0x4c01100ac0da5ff40ac00fc034022001f003804f0000033009800000bc026002802d03697fd,
  0xc008c00900e002c03607dd02b006e02280610098000013c00000c002300000230024044,
  0x8c00000c403000240370034036002c00c000002d000002d000000c00c0023000002d000002d,
  0x48e80bb010804101e402e009c04f03607dd02b004a022803d0098000013c00000c4030008c000,
  0x8c00000bc023000002f002403a00b8000008c00000bc023000002f0024012009800a00b40dd,
  0x38037003400b00000230000023000000900d402700000230000023000000900400330098000,
  0xa4000014400000c4030008c000008c00000c4030002402c000000000a400000a4008004403b,
  0xb402801400ed20f870c014c09b00f008800a8029014000803e085f03705dd116c050022803c,
  0x22803c00a4000014400000c4030008c000008c00000c403000240ec20f809d1a2c05300f0088,
  0x2003800b000000000290000029002001100bc0260028023002402b03e07df037055d116c04a,
  0xcc08800b4028013c0ea48f88cd02b003a00cc08800a80290140008009800000000290000029,
  0x4c00f00c0023000003300b40ed48f88ca02ec042010407900e8033014000c03748ba02b003a,
  0xdc031003403200900ee136409d0cb00a801bc03400380060140000000002900000290020040,
  0x290000029002003700c40dd136409c02a004b00d000e000004f000000000a400000a4008,
  0x500ee16e80bd13640a8014401c003800001400dd3fec0ba013801c01e400e000404f0038000,
  0x22001f003804f003004200d40270040034009800a00f40dd3fec0ba01c801c01e400e001c04f,
  0x1e400e000404f003400000b4025000002d00a400000a4025002003900cc0da5ff40ac011403a,
  0x1b001601e400e001c04f004c0ee14e80bd13640a8012c016003800001400dd3dec0ba0120016,
  0xc00da5ff40ac00fc034022001f003804f002c04000c8024003c031008c00900f00dd3dec0ba,
  0x8401f001401e001000000b002b008800000b002b00a000000a0022001c04400fc0380044037,
  0xbc00a00ac000009800000bc026000002f002803700c000b00c400d002402a00a400800a0007,
  0xb003c02f009800a008c0d81f740ac012808a00c4014000004f0000026000002f0098000,
  0x40026000002b000002b000000b00c8024000002b000002b000000b00c8024000002b000002b,
  0x26000000a0100013003c023000002b000002b000000b00d4027000002b000002b000000b,
  0x260000026000000a00c400d00c802403b84d9027432c02a006f00d000e00180500000026,
  0xb80790080001013c00e00000260000026000000a00c40dd136409c02a004b00d000e000004f,
  0x2e807200b80790080007013c01403b873a02f465902a005100b80200000050037517b02e804e,
  0x3750fb02e804800a00790080001013c00d00000230000023000000900e402d003003d037517b,
  0x2c03c03750fb02e806c00a00790080007013c01303b86ba02f465902a004b00a00200000050,
  0x500374ffb02e804e00700790038001013c00e000000000a4008011003800b001100dc02b,
  0xd0026002803d0374ffb02e807200700790038007013c01403b85ba02f44d902a0051007000e,
  0x13c00d0000025033002d02a802801e401c005404e000002a00a000700a40080108035009c010,
  0x38007013c01303b853a02f44d902a004b005800e00000500374f7b02e804800580790038001,
  0xdc03000ac00000ac00b00a00070100032009000f00c4023002403c0374f7b02e806c0058079,
  0x1c01e001003b003800d011801d005001c004c020005c00600580030000000007c0050088000,
  0xc40000000031002402a00a400000c40000000031002402a00a40250020021007c00500a0022,
  0xc40090000031000000000c400900a80290000031000000000c400900a80290020021007c000,
  0xa400800a0000009400000c40000000031002402a00a400000a8029009400800000310000000
]
private def certB_0_5 : List Nat := [
  0xc400900000340098000009800000d000a008401f0000031000000000c4009008401f001402a,
  0x7800000c400000000310024025036ce7d02e402e01e8026006c013013c00500000310000000,
  0x154088009401401380070000031008c000008c00000c4009011003f0044040003c021007c005,
  0xa000700c802303b42fe0a280bb015803101e400800040500024024000002c00a00cc018809b,
  0x28001c032008c0ea09f818d02ec05900c0079002000101400090100024000000000a0000,
  0x280000028001c04000f800f0108010000000000a000000a000700c8031008c0000000028,
  0x9f818d02ec05f00d80790020001014000a010802703750ba02ec05a01640790070015013c000,
  0x1f0014031002404400fc011010000f000002500000290000029009400800d403400980ea,
  0x3b42fe0a280bb018803d01e40080004050002c000000001f000001f0014031008c000000001f,
  0xc402303a827e06340bb016403001e4008000405000240400090000000001f000001f0014038,
  0x7c000007c0050088000000001f000001f00140280000000007c000007c00500a0022001c032,
  0x20021007c00000a8029000002a00a40250020021007c00500a0022001c01e001003b0000000,
  0x25000002a00a400000a80290094008000000000c40000000031002402a00a400000a8029,
  0x9801b004c04f00140000000031000000000c4009008401f0000021007c00500a80290020028,
  0x980d821740ac014008a00dc01a000004f0028021007c005007800000940db39f40b900b807a,
  0xa000701080100098000000000000a8028000002a00a000700a4000000002a00a000700a4008,
  0x3305db014008a00d801d0000050002800000000280000028001c04200d4027000000000a0000,
  0xb40aa00a00790070015013800000a8028000002a00a000700a400000a4025002002603a085e,
  0x1404400fc011010000f00c402303a085e03305db014008a00c00170000050002400000940cc,
  0x1f00140280000000007c000007c00500a0022001c04000c80240000000000001f000001f,
  0xa000000a8028008800700a400000a402500200210078004007c00500280000088000000001f,
  0xa400800a0022001c0210078004009801f03b12be03205c9026c05301200390058050000002a,
  0x8401e036ce7d02e402e01e8026006c013013c00000a80290020028000000000a8029000002a,
  0x280000028001c03903b12be0320749026c053012004500a005000000280000028001c00c,
  0x1e00100450104012010003e003c042004003403752ba02b00530120088006c016013c000,
  0x3004200d40ea4af90cd02ec05a0164079014c0480140000000001e000001e0010000000001e,
  0x14045010401200e403300000000078000007800400b402900000000078000007800400a4008,
  0x270098000009c026007c000007c005011404100e8000009c0260000027009801f000001f,
  0xa4008008401f000002a00a400000a80290094008008401f00140280088007007800400ec00e,
  0x7c00500a802900200280000025000002a00a400000a80290094008000000000a8029000002a,
  0x8401f001401e0000025036ce7d02e402e01e8026006c013013c0050000000008401f0000021,
  0xa000000a0007008c00000000280000028001c02303607dd02b004a02280310050000013c009,
  0x140009000000000a000000a000700980e81f780cc156c04a02280360074000014000a0000000,
  0x1404000c80240000000007c000007c005010000f008c0e81f780cc156c04a0228030005c000,
  0x8401e001001f001402f036d97d02e405201e804a00e4031013c0090028000000001f000001f,
  0x10801000d00cc014809b012c08800e40340138000008c0210078000008401e0010026007c000,
  0x26007c0ea42f88cd02b0052012c08800600170140000008401e001001f001404000f800f,
  0x14807a012804500f404f002c00c010803503b50be23280bb016805901e4052012c0500000026,
  0x10401200e40330330052026c04b0220045010004e00000000078000007800400d80db6bf40b9,
  0xa0022001c01e0010009000000000780000078004011404100e8000000001e000001e0010045,
  0x3c02b002c028000004000c800000c8000010000f00dc0000000021007c000008401f001400b,
  0x28021007c005008c01e036987d02ec04000cc0790098013013c000010003200000320000040,
  0x9000000000280000028001c040003c026000004000c802400000320090000010000f00bc026,
  0x26404c00cc01c013c0ee66e40cc3fe00aa013804d00cc01c014000e000004000c80240000032,
  0x8401f001401e001000b011003f0044040003c031000000000a000000a000703745b802ec051,
  0x21007c005007800400dc03000000230000000008401f001402300780000000021007c000,
  0x7800400e000b0000000007c000007c005008c0000000021007c005008c01e0000000008401f,
  0x900230078000008801e0010028001c00b010003200000230000000008401f00140230078000,
  0x8c000009002300780000000021007c000008401f001401e001002b00a000000900230088000,
  0x7c005009002300780000000021007c000008401f001401e001004400fc01100dc0300000024
]
private def certB_0_6 : List Nat := [
  0x8401f0000021007c0050078004011003f00e0000000001f000001f0014024008c0000000021,
  0x20001013800e0000000007c000007c00500900230000000008401f0014024008c01e0000000,
  0x1dc05d022000d0020050004003d036c81d023007702600510020000013c0cc01dc0aa0138079,
  0x34008013c00a011404103b5bbe592c09c01dc069022001f0020050004804203b5a3e532c09c,
  0x1403a00e40330375bbb02700770114088007c008013c00c00d40340375a3b027007700e4088,
  0x210078004009c026007c0ed4af90ca02b007701b008800600170140000008401e001001f,
  0x13800d000000000780000078004009c02603752ba02b007701b0088006c016013c000008401e,
  0x22000d0020050003c03c036c79d0230071026004b0020000013c0cc01c40aa01200790020001,
  0x13c009011003f03b5b3e572c09c01c4063022001f0020050004404003b59be512c09c01c4057,
  0xdc0300375b3b027007100fc088007c008013c00b00c803103759bb027007100cc0880034008,
  0x8c0000000021007c005009002300780000000021007c000008401f001401e001001d0050038,
  0xa80290020028001c00000900230000024008c01e000001e0010000000001f000001f0014024,
  0x78000007800400ac000000001e000001e001000b01140430048044004404600740140070013,
  0x3b437e0a280bb01a004301e40080004050003004300b8000000001e000001e001002b0000000,
  0xb40ea09f820d02ec06b01080790020001014000c011402e00000000078000007800400e802d,
  0xf40790020001014000b00b0000000001f000001f001403a00b4000000001e000001e001003a,
  0x780000078004011402e000000000780000078004010c02e004803800ac0ed0bf828a02ec062,
  0x7800400d802d003003800ac0ea09f820d02ec06500f00790020001014000b011002c0000000,
  0xe002b000004500e802e03b523e23280bb019806501e404600fc050004802d00000000078000,
  0x7800400dc0dd196409c02a004b0100020000004f000004500b800000b8000011401200dc00d,
  0x36c81d023007702600510020000013c0cc01dc0aa01380790020001013800e00000000078000,
  0x68ec09c01dc039022000d002004f002804203b5a3e532c09c01dc05d022000d0020050004003d,
  0x33007102a804801e4008000404e0034000009c0260000027009801f000001f001403500d00dd,
  0x1000ed66f944b0270071015c0880034008014000f00f00db1e7408c01c4098012c008000004f,
  0x8c00000900230078000007800400b001100c803103759bb027007100cc0880034008013c009,
  0xb807a008001b003404f001400000900230000024008c01e000001e001004400fc02c0000024,
  0x2f465902a005100b80200000050037517b02e804e00b80790080001013c00e00940db37f40b9,
  0x78000007800400e802e000000000780000078004004803400cc026002803900b400c03b873a,
  0x43ec0ba012002801e4020000404f0034022036cdfd02e402801e8020005400d013c0040000000,
  0x110011007001300c4030008c00900dc02b002c0ee1ae80bd19640a8012c028008000001400dd,
  0x18000000001f000001f001404400e002c004403c0000000007c000007c005011003800b0000,
  0x28001c04200f8010011003f0044040003c04600740140070013008401f001401e0010017,
  0x7c00e014000000000280000028001c042009c00000000280000028001c03e009c0000000028,
  0x40032008c0ed0bf828a02ec05600c40790020001014000900900ed61f980a02b00620154088,
  0x2000101400090100024000000000a000000a00070108027000000000a000000a000700f8027,
  0x22001f0038050000000000a000000a0007011003f0044032008c0ea09f818d02ec05900c0079,
  0x10801000c400d00c8023000002c000002c00a000000a0007011003f03a97fe4d340ac018c058,
  0xa000000a000700c40dd136409c02a004b00d000e000004f0000042009c000009c000,
  0x20050004803d036c81d023007702600510020000013c0cc01dc0aa01380790020001013800e,
  0x2003a00e40dd6eec09c01dc045022001f002004f003004503b5bbe592c09c01dc069022001f,
  0x12c008000004f033007102a804801e4008000404e003400000b802d000002e00b40290000029,
  0x7c008013c00b01100ed6cf95cb0270071018c088007c008014001100f00db1e7408c01c4098,
  0xfc024000002c00ac00000b002b00a000000a0007009000f00e00370375b3b027007100fc088,
  0x1400dd3fec0ba013801c01e400e000404f003800000b002b000002c00ac0280000028001c040,
  0x3697fd02b004500e8088007c00e013c00c00d002600280ee16e80bd13640a8014401c0038000,
  0xa400000a40250020042007401400d4027000000000a000000a0007010801d005001000e4033,
  0x1e400e000404f003400000b4025000002d00a400000a4025002004200f400000b4025000002d,
  0x7c00e013c00b00c402300240ee14e80bd13640a8012c016003800001400dd3dec0ba0120016,
  0x1000320090000000001f001404400fc011010000f007001300dc03003697fd02b003f00d0088,
  0xfc038004404000c8024003c03c0000000007c005011003f00e0000000001f001404400fc011
]
private def certB_0_7 : List Nat := [
  0x10000f011801d005001c004c02a00a400800a0007008401f001401e0010000000001f0014044,
  0x10801001000240000042009c00000f802700400240000042009c00000f8027000004200f8010,
  0x23007702600510020000013c0cc01dc0aa01380790020001013800e0000042009c000009c000,
  0x12c008000004f033007102a804801e4008000404e0034000008c000008c000002403d036c81d,
  0x3200c40230000032008c00901000240000032008c009009000f00f00db1e7408c01c4098,
  0xb400c03b873a02f465902a005100b80200000050037517b02e804e00b80790080001013c00e,
  0xa00790080001013c00d00000230000023000000900e802e0000023000002300000090048039,
  0x90000003c023002403700ac00b03b86ba02f465902a004b00a0020000005003750fb02e8048,
  0x700790038001013c00e000000000a400800c8024000000f00c4030008c00000c80240000032,
  0xa8028001c0290020034009800a03b85ba02f44d902a0051007000e00000500374ffb02e804e,
  0xb40aa00a007900700150138000008c000008c0000024035009c000008c000008c0000024010,
  0x1400dd3dec0ba012001601e400e000404f003400000d4027000001000e403300b400c00940cc,
  0xac00000ac00b010000f007001300a000700c402300240ee14e80bd13640a8012c0160038000,
  0x7c0050100032009000f00f000000dc03000ac00000ac00b0100032009000000dc030,
  0x3803c000004000c80240000040003c01c004c03700c002b002c022
]
private def certB_0 : List (List Nat) := [
  certB_0_0, certB_0_1, certB_0_2, certB_0_3, certB_0_4, certB_0_5,
  certB_0_6, certB_0_7
]

private def certB_1_0 : List Nat := [
  0x780040080006000c03900d8033003003400bc00a00dc030002c031002403b006400e006000d,
  0x1c021007c0050078000000002a00a400800a00000000021007c000008401f00140280088007,
  0x1f001400f000000000a000000a00070000000006c01a0000000006c01a00080280000028,
  0x80000068000000001a000802a00a400800a00070000000007c000007c0050090000000001f,
  0x8401f001401e001000000880db37f40b900a007a0080015003404f00100000068000000001a,
  0x80000090000003c01f0014000009c00000400000000000006c000000001b0008006,
  0x1c40990048011002405100100000000000001000000000000010046007401400700130008000,
  0x1c01c004c020006c00600680000374cbc01c40aa00540880040009013c0fc32fca0e02b49b8,
  0x1001c004c000000000000100000000000001001c0000000000000000100280000028,
  0x10025001402a001c00800d8000000001c000000000000040070013008001b00000000070000,
  0x11009b00dc08800ac01a01380dd176c0b9011007a00c002b005c04f000000000000020088021,
  0x1802d03b45de116c0b9011007a00f002b00a405003745db02e404401e803600ac01d013c0cc,
  0x7c000007c00500a8028000001b0068000000001b006800200a8028001c020000c029,
  0x4000802003b58fe60280ac0110037022001f0038050000001b0068000000001b0068002,
  0x1000000000000068000000001a000800300a8028001c02900000000000004006c01a0000000,
  0x800dd3be80ac01100370220022003c04f000c00000880dd3be80ac01100370220028005404f,
  0x6800200a0022001c020001801f00780030084004001402f0000000006c01a00000020000005,
  0x10c09800e002000640500030000006c01a0000000006c01a0008028000001b0068000000001b,
  0x1400ee19640bd14a00aa0118039008001301400000068000000001a000803603b471e19640bb,
  0xe4036003002603745db02e403801e80300064017013c0ec177808d12e00aa00e00190044003,
  0x29000002900200210078000006c01a0000000006c01a000802100780040080006007c003,
  0x1e8020006c00d013c0000068000000001a00080290020000006c01a0000000006c01a0008000,
  0x80000090000003c0000000000006c000000001b0008006008401e001001f036cdfd02e402e,
  0x6c006008400400680dd34f007702a801b0220010002404f0000000008400000840040074014,
  0x8001b0000000008001b0018000008001b0000000008001b00180210000020006c0000000020,
  0x12e00aa011002b00440030140000007c0000068000000001a000801f000c02a001c00800d8000,
  0x6c01a00080290080006007c00300b40ed177845b02e404401e803c00ac02901400ec177808d,
  0xa4000006c000000001b0008029001801f000001a0000000006800200a4000006c01a0000000,
  0xb40000020045005000f004803900000200000029000001b0068000000802900800060000000,
  0x517935d02300660260056011c03101400ed537935b02e407401e8066013c047014000000b4000,
  0x802e00b40000000000000800800d4027004003a036d35d02300660260059011c030013c0eb,
  0xc02e00b4000000001f000001f000c0080104035009c0000000000000802e00b40000000000,
  0x1080140110040004c03f004403e003c01000d00000000000000802e00b4000000001f000001f,
  0x1d0070000007401c0000002010c000007401c000001d00700000008045010c0410048046,
  0x16803d00ec04f037545b02e406e01e805a012403b013c0dd536c0b901d007a016804f00ec04f,
  0xc021001000500e403600cc00c00d40cc01680aa016407900ec03001380dd516c0b9018807a,
  0xec09b00c0088006001701380dd12e00bb00ec0990060011000c04f00000000094008007c01e,
  0x8401e00000210078004007c003000000000000020000000000000200a8007002002700980cc,
  0x804100b8000000000000080410048000006800000080000000000000801f0000000,
  0x74000007400000080420050000000000000080000000000000802a001c02500200270098000,
  0x420000000007400000740000008042005002500000000000002010800000740000008000,
  0xc05003745db02e404401e803000ac017013c0000000022001002900a000600a80070020036,
  0x84004001402d03b45de116c0b9011007a00f002b00a405003b075e023463802a804400ac023,
  0x8401e00000210078004007c003009c026033003b026c0300220018005c04e00000000000002,
  0x803a00b80000000000000804100480270098000006800000080000000000000801f0000000,
  0x9c0260000005003c0450108014010401200e403300000000000002010403a00b80000000000,
  0x4d7408c0198098016404700c004f03ad45e4d7408c0198098015804700c405000000270098000,
  0x5c04e000000000880070084004001404100e80ed537935b02e407401e8066013c04701400db,
  0x802e00b40000000000000802e00b400000000000008008009c026033003b026c0300220018,
  0x200b802d00940000000000000802e00b400000000000008025002002700980000000000
]
private def certB_1_1 : List Nat := [
  0x6c01a0000000006c01a000802a00a4008008001e000c0220010028001800700d800c0000000,
  0x3b055e02344b802a803e0094011000c050000001b0068000000001b006800200b402a00a4000,
  0xf8025008c00301400dd156c0b900f807a00c0025005c04f033003e026c0310220025005004e,
  0x6c01a000803400bc00a008000300a4028001802d00a800800ac0ec1b7808d18e00aa,
  0x1400000098000009801f000001f0014034000001b0068000000001b006800200bc000006c01a,
  0xa00000000000001001b00680000000000001000200800ed61f980a02b003e00c4088007c00e,
  0x200980000000000000800500bc00000000000068000000001a000800300d002f0028029,
  0x39e80ac00f80310220022003c04f000c0000000000000c0350000000000000200400340000000,
  0xc404f0028039000001b00680000008034000001b0068000000802f000003400bc00a00800dd,
  0x2600000260000005010c03f004400f0114014004803400cc0db61f40b9011807a00f8039,
  0x13c04701400db4d7408c0198098016404700c004f03ad45e4d7408c0198098015804700c4050,
  0x98000009c026008400000840050088004001c04100d401000e80ed537935b02e407401e8066,
  0xa800800ac0dd156c0b900f807a00c0025005c04f033003e026c0310220025005004e0000027,
  0x374e7a02b003e00c408800b801b013c00500b802d00000270098000009c026000000500b802d,
  0x802a00a4025002002800880070080006008401f001401e000c00400bc00a00000270098025,
  0x98013013800b00a0000006c01a0000000006c01a000802a00a4000006c01a0000000006c01a,
  0x61f40bb010003301e4026004c04f000001b0068000000001b006800200ac0cc00f40aa00c8079,
  0x14a00aa01180390080013014000000d800c03b469e19640bb00f409800c8020004c050002c0da,
  0x8028008800700800060098021007c0ee19640bd14a00aa0100033008001301400ee19640bd,
  0xa4008006c01a000000000a8029000002a00a4008000000000a8029000002a00a4008006c01a,
  0x6c01a000802b033003d02a803201e4026004c04e002c028000000000a8029000002a,
  0x1a7865902ec03d02600320080013014000b036987d02ec04000cc0790098013013c000006c01a,
  0x8001301400ee19640bd14a00aa0118039008001301400000068000000001a000803600300ed,
  0xc0260084005008c0ec157808d12e00aa00c8013004400301400ee19640bd14a00aa0100033,
  0x2c02a00a400800a0000000002a00a400000a80290020028001c01b00680020080006007c01e,
  0x28001c04600740140070013000000000a400000a4008000000000dc02b000002b0000037,
  0x680dd66ec09c01c4033022000d002004f0375a3b027007700e40880034008013c0000000028,
  0xdc02b000002b0000037002c02a00a400800a0000000002a00a400000a80290020028001c01b,
  0x68000000001a000802b0000037002c02a00a400800a0007000000000a400000a40080000000,
  0x80015003404f036cdfd02e402e01e8020006c00d013c0000068000000001a000803700ac000,
  0x70000000800000700000070000000804400fc0110100013003c01f00780db37f40b900a007a,
  0x6c0060000000000803e00d4027004003200900cc01b809b0154088012403201380000070000,
  0x9000000000000008039000000000000020000000000000200e400c00d4027000001b0000000,
  0xdc00b00d40270330074026c05b022004f00e004e000001d000001d000000201080140040032,
  0x7000000700000008040004c035009c000000000000080370000000000000200000000000002,
  0x70013000800000000000008040000001c03b84d906b409c02a006f016000e00180500008000,
  0x374d3c01dc0aa006c0880040009013c0000100032009000000c80240000040003c0460074014,
  0x20006c0000000020006c006010001c004c00f00680dd32f007102a80150220010002404f,
  0x20006c0000000020006c00600f8035009c01000c8024033006e026c055022004900c804e,
  0xdc00b007000000dc0000000037002c040007001300c80240000037000000000dc00b00d4027,
  0x4c03e003c01000a0022001c020001801e000c00400d00000000000001c04000000370000000,
  0xe803301400cc01b809b015408801240320138000007001b00680000070000006c01a0008040,
  0x1b006800200a8029000002a00a40250020021007c00500d40ed42f88ca02ec05a0164079,
  0x1b0068002009c026000001b0068000000001b0068002009c026008401f000001b0068000,
  0xf40aa00c80790098013013800b00a0000009400000a8029000002a00a4025002001b0068000,
  0x13c000006c01a0000000006c01a000800000e403300b400000d802d003002a00a400800ac0cc,
  0xac028001c0ed1a7865902ec03d02600320080013014000b036987d02ec04000cc0790098013,
  0x2a804000cc020004c050000001a0000000006800200e4033000001a0000000006800200d800c,
  0x5003e003c0100098021001402303b055e02344b802a8032004c011000c05003b865902f4528,
  0x13c000000001f0078000007401c0068000007401c000001a000801f00780030118040004c042
]
private def certB_1_2 : List Nat := [
  0x7800300d402703b50be23280bb016805901e403a00cc05003754db02e407401e805a013c03b,
  0xcc08800b4028013c00000a8028000002a00a000700a400000a4008006c01a0008020001801f,
  0x1080000074000010801d005001b006800000e4033000000000e4033003000003748ba02b003a,
  0xcc00c007c01e036cdfd02e402e01e8020006c00d013c0000068000000001a00080290020000,
  0x7c00e013c00603b523e23280bb010804101e403a00cc0500000000000000200dc036002c039,
  0x4803900cc0dd10e80ac011403a0220022003c04f0000000000000203697fd02b004500e8088,
  0x2000180420074014000800000b802d000002e00b4000002004100e800000000000008041,
  0xcc000000003900cc00c010801d005001a0374d3c01dc0aa006c0880040009013c0000080000,
  0x10801400f800f004002600000000000008010800000e4033000000000e4033003001d0000039,
  0x29f005a026c01c01e400f002804f000001e0068003007401c000001d007000000080460100013,
  0x9c0dd42e80bb016805901e401c005404f03754db02e407401e805a013c03b013c00000680dd,
  0x2c0dd48e80bb010804101e401c005404f000003700d800b00e40330030020001801e000c035,
  0x802d00a400000a4025002003900cc0cc01140aa010007900e8033013800000d800000dc036,
  0x1a000803900cc000000003900cc00c00a0007000002d0094000006c01a0000000006c01a,
  0x5404f000003700d800b00e4033003001e036cdfd02e402801e8020005400d013c0000068000,
  0x13c000000000000080da5ff40ac011403a022001f003804f00180dd48e80bb010804101e401c,
  0x2ff80cb2628066007007900380070140002010401200e4033037443a02b004500e8088008800f,
  0x80006007001300080000000000000804100e80dd2ff0066026c01c01e400f002804f00000ec,
  0x9400000000250020042007401400680dd32f007102a80150220010002404f00000200000000,
  0x4c00f00c4000008001b0000000008001b00180420000020006c0000000020006c0060074000,
  0x8401f0000021007c0050078004008001b001801a000c002011003f00440460050040,
  0x230078000007800400a00070000000007c000007c005008c0000000021007c005008c01e,
  0xdc030000000000dc030002c023007800403a8afe02b4a0c015002801e4020001c0500000023,
  0x780030000022001c00400dc030002c01d00700ec27f80cb2628054005807900380070140000,
  0x8c000000001e0000000008401f001401e000c02303744b802ec03502640120044003013c000,
  0x430000045010c01200ac000008c022000002300000220010007000002200000000088007,
  0x1e000001e000c02b0000007008c00000ac0000088007001003700c00000000000000c045,
  0x1401e0010020006c0060068003007401c000002b008800000ac0000088007008c00000ac000,
  0x10000000001f000001f00140230000000008401f001402300780000000021007c000008401f,
  0x42000003e000004200f8010008c01e0010000008c0000000021007c005008c01e000001e,
  0x4002303744b802ec03502640120044003013c00400680dd27f0054026c01601e400f002804f,
  0x15003d00d404f002c00000000000014023000002700000270084005010800000f8000010803e,
  0x22003600d4050002804500e80000000000001804300e801200d800c00e00dd516c0b9018807a,
  0xe4034013800a00e400000d00dd5ee80ac01a8063022003900d004f03a90be37340ac01a8063,
  0x15004f00d404f000001d0070000007401c0000002011403a004803400cc0cc011809b00fc088,
  0x1401e0068003000800403b4d3e2a30077026c054022003600d405000280dd536c0b901d007a,
  0x264035004c00b01540ee207009d14a407b01dc039004c00801400000098021007c000008401f,
  0x1c000000200f8035009c010009802100140230500a03020810f01dc054037404f02ec039,
  0x338a0a02e05c901dc05400e40160144000000001f0078000007c01e000c04200d4027000001c,
  0x1c000000200e80dd536c0b901a007a015004300d404f00300120108035004003403ecd3f,
  0x1c000001c000000200e803900cc00000e800000e4033003004400fc0110114041000001c,
  0xc80dd516c0b901b807a015004900d404f0000038037545b02e406201e805400f4035013c00b,
  0x138000008401f0000021007c00500880070078003001003900d80330030034002803700c000b,
  0x7401201380000068000000001a0008021007c000008401f00140cc00d80aa00d40790074012,
  0x1c01f00780030084005009002303744b802ec03502640120044003013c0cc00d80aa00d4079,
  0x3750ba02ec03600d40790070015013c000006800000080000000000000801f00780000000000,
  0x300a80080000040000001c0000002000001c000001c0000002010001300880070090023,
  0x100000000001c000001c0000002010001300880dd42e80bb00d803501e402e009c04f0000000,
  0xac01d013c0cc011009b00dc08800ac01a013800000000000008025001402a001c00800d8000,
  0xc022001002a001c02d03b45de116c0b9011007a00f002b00a405003745db02e404401e8036
]
private def certB_1_3 : List Nat := [
  0x8c022036a35d02b004400dc0880094014013c0dd12e00bb00d40990048011000c04f000001e,
  0x24008c000001002c0000024008c0000090023000000400fc01100a800000000000008024,
  0x3be80ac01100370220028005404f001000000900230000024008c000001003f00b00000090023,
  0x1a000000000680020088007008401e001001f000c00500000000000002009002300880dd,
  0x6800200d80000068000000001a000803900d800c0090023000001a00000000068002,
  0x980ec177808d12e00aa00e0019004400301400dd8ce80ac011c03c0220018005c04f000001a,
  0x840dd12e00bb00d40990048011000c04f00000000088007007c01e000c021001003900d800c,
  0x8c000006800000080000000000000801f00780000068000000001a000801f00780030090023,
  0x802a001c00800d800000680000008000007c0000068000000001a000801f000c024,
  0x6800200a800000a8007007c00300b40ed177845b02e404401e803c00ac0290140000,
  0x12e00bb00d40990048011000c04f001000000900230000024008c0210078004007c000000001a,
  0x48035009c0da8cf40bb016805901e404700f004f00400390000024008c000009002300840dd,
  0x100410048035009c00000900230000024008c0210000021001003a0000000007c000007c003,
  0x2000001d000001d00000020114042005004100e800000900230000024008c0210000021,
  0x26000002600000050114041004803900d80330030042005001000d00000114042000001d,
  0x1e805a00f403b013c000011003f0044046010001300d80dd536c0b901a007a016804300ec04f,
  0x900230000024008c0000010040000001d0070000007401c0000002011003f037545b02e4062,
  0xcc00c00d40dd536c0b901d007a016804f00ec04f036a33d02ec05a0164079011c03c013c000,
  0x2640120044003013c000009c02600000270098021007c000008401f001401e000c00400e4036,
  0x9002300000000000002009c02600000000000002009c0260084005009002303744b802ec035,
  0x1002a001c00800d800000000000008027009800000000000008027009800000000000008005,
  0x1000500b40ed177845b02e404401e803c00ac02901400000090023008800000900230000022,
  0x8c0000010027009800000900230000024008c02100000210010027009800000900230000021,
  0x1400000074000007400000080450108014010c03f0044041004803900cc00000900230000024,
  0x108014001404100e80cc01980aa0194079011c03c01380ed537935b02e407401e8066013c047,
  0x1d000001d000000201140420050027009800001140420000000007400000740000008045,
  0x450108000000001d000001d00000020114042005002700980000114042000001d0000002,
  0x24008c0220000024008c01e0000022007800400a80290020020000c028001800700d800c,
  0x6c01a0008024008c01e000001b0068000000001b0068002008801e001002d00a8029,
  0x3304d8026c03f00d00250038050000001b0068000000001b006800200900230088000006c01a,
  0x3b06de023463802a803e0094023000c05003b055e02344b802a803e0094011000c05003a469e,
  0x6c00200fc03800b000000e002c000003f004402900a000600d000a00b402a002002b,
  0x100050000020037443a02b003f00d0088008800f013c0030000000000000300a4028000001b,
  0x40034000001a0000002000001f000001a00000000068002007c003009800000900230000021,
  0x800400d40dd536c0b901d007a016804f00ec04f000001d000001d00000020108014,
  0x11809b00fc08800e4034013800a00e400000000000008024008c00000000000008024008c000,
  0x501140420050041004803503b50be23280bb016805901e404600fc050004003400cc0cc,
  0x80280018007010403a03b54de4d6c0b901d007a019804f011c05000000270098000009c026,
  0x200b802d00a800800ac0ec1b7808d18e00aa00f8025008c0030140000006c000000001b,
  0x6c006006800300080460050044010001300fc01100dc0300000000000000200b802d0000000,
  0x1000000900230000024008c01e000001e001000000900230000024008c01e000001e0010020,
  0x2b0000022001c004007401c03b0b7e032c98a018001601e400e001c0500000024008c01e,
  0x1c004007401c000002b008800000ac00000880070090023000002b000002b00000070090023,
  0x1401e0068003009002303744b802ec03502640120044003013c000007801a000c02b0000022,
  0x2804f000001a000c02b0000022001c024008c0000000021001401a000001e0000000008401f,
  0x3b54de4d6c0b901d007a018004f0104050000002b008800000680dd2df0060026c01601e400f,
  0x14a407b01dc039004c0080140000000800403e90bf0338d4c2e2c077018008800d8035014400a,
  0x200900230500b83020810f01dc060037404f02ec0390264035004c00b01540ee207009d,
  0x8c000001004200d401000d00fb34fc0ce2e280b8172407701800390058051000001c000001c,
  0xc0040110040004c03f00e00ed517935b02e406e01e80600124041014000000900230000024
]
private def certB_1_4 : List Nat := [
  0x13c000007001a000001c000001a000802c00ac000007001a000001c000001a0008022001c01e,
  0x200d00260000026000003400280070084005009002303744b802ec03502640120044003,
  0x7c01e006800300700000070000007c01e000001f007801a000c00200b002b000001c000001c,
  0xd40790070015013c00a00000340098000009800000d000a00b002b000001a000001f0078000,
  0x6c00200a000600880070090023000002c00ac00000b002b000000700d002603750ba02ec036,
  0x39003002a002002c00ac0dd18e00bb01040990090023000c04f000001c006c0000070000,
  0x1e400e001c04f000001a000c00200b002b008800000700000070000000800000e402d000002d,
  0x68003000804600500000068000000001a000c01c0000000000000300700dd3dec0ba01b0016,
  0x7401c03b84d906b409c02a006f016000e00180500000024008c000009002300780000078004,
  0x1001a0000024008c000009002300780040000024008c0000090023007800000780040068003,
  0x1d806f022003600d4050002800000900230000024008c0dd12e00bb00d40990048011000c04f,
  0x2b007601bc0880108041014000c00d00dd5ee80ac01d806f022003900d004f03a90be37340ac,
  0x24008c0000090023000000400e403303757ba02b007601bc0880114040013c0ea48f8dcd,
  0x13c0000068000000001a000802c00ac0000068000000001a0008022001c01e000c0040110040,
  0xac000000001f0078000007c01e000c0070084005009002303744b802ec03502640120044003,
  0x5404f0028000000001f0078000007c01e000c02c00ac00000d002600000260000034002802c,
  0x1b00080280018022001c024008c0000000000000803400980dd42e80bb00d803501e401c,
  0xa4028000002900a000600a800800b002b037463802ec0410264024008c003013c000006c000,
  0x280000068000000001a000c00000000000068003000802c00ac022000000000000020000000,
  0x22001f000804f001800c0098021007c00500780040375a3b027005300e40880034002013c003,
  0x2b0053012008800b4028013c0000000000000802a00a000700b402900200dd6eec09c014c045,
  0x1c809b014c088001c0020138002005003903b083e032874b014c0450220022000c05003752ba,
  0x1c80aa01c4079014c04801380000108035009c00000d402700000420040046007001300740cc,
  0x9c00000000000008035009c010011403a004803d037427a02b0072014c0880028003013c0cc,
  0xe4088004000301400ec4af80c8172409b014c04800e40160140000000000000080420104035,
  0xa000700b402900200dd6eec09c014c045022001f000804f001800c00d00ec20f80ca172c053,
  0xb800000e802e00000450048046007001300740cc01c809b014c088001c0020138002005002a,
  0x4003d037427a02b0072014c0880028003013c0cc01c80aa01c4079014c0480138000011403a,
  0x12008800b4028013c00000000000008045010403a00b80000000000000803a00b80120108035,
  0x220007000804e000801400e403303b083e032874b014c0450220022000c05003752ba02b0053,
  0x12005000000000000003010003e003c04501040120108010011801c004c01d0330072026c053,
  0x98000009c0260000005011004300440450104012010803503a92be43340bb016805901e4053,
  0x44003013c000007c0030014045010403a03a92be49340bb019806501e405301200500000027,
  0x37483c014c0aa006c0880040003013c000007c000007c003009c02603744b802ec03b0264018,
  0x9e80ac01c8053022000a000c04f033007202a807101e4053012004e00000000000003009c026,
  0x13c00000b802d0000025002001f007800300840040014045010403a004804200d401000f40dd,
  0x7c003009c02603b52be43280ac014c0480220018005c05003744b802ec03b02640180044003,
  0xb4000002001f000001a00000000068002000002e00b400000b802d00a400000a40080080006,
  0x1c025002002700980dd20f005302a801b0220010000c04f000002e00b40000000000000802e,
  0x1b0008029001802e00b40ed4af924a02b0053012008800a802901400000000000000802a,
  0x68003000802e00b4025037483c014c0aa00b40880088003013c00000a4000006c000,
  0x28023007800403759bb027004d00cc0880034002013c00300240000068000000001a000c000,
  0x200d800c0375b3b027004d00fc088007c002013c006002c0190038026008401f001402f,
  0xdc0ec1ef80ca1b2c04d00fc088008800301400dd72e80bb013804d01e404600fc04f0000000,
  0x2b006c01340880028003013c0000000000001801c033006c026c04d0220007000804e0008013,
  0x13403f022001f000804f001800b000000000000020100032009000000c8024003c03c037427a,
  0x3286cb013403f0220022000c05000000320090000000000000080320090000003c0dd6cec09c,
  0x220022000c050000000000000020375bbb02700530114088007c002013c006003003703b07be,
  0x28003013c00000700cc01b009b0134088001c0020138002004c03903b083e032874b014c045,
  0xd00dd72e80bb013804d01e403a00cc04f00380000000000000803c037427a02b006c0134088
]
private def certB_1_5 : List Nat := [
  0x28003014000003b0cbe2834054026c04d02200070008050000803e003c0100098021007c005,
  0x80420050035009c0ed42f88ca02ec05a016407900e803301400ec27f809d1f2c0540134088,
  0x3004200f40dd09e80ac01c8053022000a000c04f000001d0330072026c0530220007000804e,
  0x13c000000000000180ec29f80cb262805a0070079003800701400020040026000003900cc000,
  0xda5ff40ac011403a022001f003804f001800c00d40270374a7c016809b0070079003c00a,
  0x152c04d00cc0880040003014000000dc000002c03900cc0dd10e80ac011403a0220022003c04f,
  0xa400800d800c00ac028001c0dd6cec09c013403f022001f000804f001800b00c40ec1ef80ca,
  0x28003013c0000000000000c01c033006c026c04d0220007000804e0008013006400e00b402a,
  0x804f000c00a00000000000002011003800b000000e002c004403c037427a02b006c0134088,
  0xd00ec20f80ca172c05300e408800400030140000000000000080dd68ec09c014c039022000d,
  0xf00dd09e80ac01b004d022000a000c04f000001c033006c026c04d0220007000804e0008013,
  0x26c03f022003900d004e00280390375cba02ec04e0134079011803f013c00e00000000000002,
  0x30408cd019809e01340ac011803f02200070008055000801200b402a00a400800d00330330046,
  0x1402d0000000000000200e802e03b0bfe027484b0198053022000a000c050000013f330c112,
  0x3b07be03286cb013403f0220022000c050000002600940dd10e80ac00fc034022002e006c04f,
  0xfc011010000f011801d005001c033006c026c04d0220007000804e0008013006400e00dc030,
  0xc04f000001e000001e000c02303744b802ec03502640120044003013c00000780030010044,
  0x13c0000078003001004400fc011010003200000000000003008c0dd1ef004d02a80150220010,
  0x1340aa00540880040003013c00000780000078003009002303744b802ec03502640120044003,
  0x2ec03502640120044003013c0000078003001004400fc03800000000000003009002303747bc,
  0x3009002303747bc01340aa00540880040003013c00000780000078003009002303744b8,
  0xc800f00f00dd09e80ac01b004d022000a000c04f0330077026c06c022004e013404e0000000,
  0x6800200b002b000001a0000000006800200880070078003001004400fc0380044040,
  0xac0280000028001c020001801e000c024008c0dd12e00bb00d40990048011000c04f000001a,
  0xb002b0000000000000200b002b000000700780000068000000001a000800000b002b000002c,
  0x1b0000000006c00200a00060088007009002303747bc01340aa00540880040003013c000,
  0x13c00000a0000006c000000001b0008028001802c00ac0dd18e00bb01040990090023000c04f,
  0x68000000001a000c00000000000068003000802c00ac02203747bc01340aa009c0880088003,
  0xc00a011801d005004400fc011010000f00700cc01b009b0134088001c0020138002004c000,
  0x1003403b083e03285cb014c0390220010000c05000000dd68ec09c014c039022000d000804f,
  0x1ef004d02a80150220010000c04f000001e000001e000c023000000400f4000008c000008c000,
  0x375a3b027005300e40880034002013c00300280460074014011003f004404000c8000008c0dd,
  0x1c03d0000024008c0000090023000000400d00ec20f80ca172c05300e408800400030140000,
  0x14c039022000d000804f000c00a011801d005004400fc038000002b0000000000000300ac000,
  0x900230000024008c000001003403b083e03285cb014c0390220010000c05000000dd68ec09c,
  0x1e000001e000c024008c0dd12e00bb00d40990048011000c04f000001e000c00400f4000,
  0xf00dd09e80ac01b004d022000a000c04f0000024008c0dd1ef004d02a80150220010000c04f,
  0x9002300780040375a3b027005300e40880034002013c003002804400fc038004404000c800f,
  0x114088007c002013c006003003403b083e03285cb014c0390220010000c0500000024008c000,
  0x801400e403303b083e032874b014c0450220022000c050000000000000020375bbb0270053,
  0x200f40dd09e80ac01c8053022000a000c04f000001d0330072026c0530220007000804e,
  0x0
]
private def certB_1 : List (List Nat) := [
  certB_1_0, certB_1_1, certB_1_2, certB_1_3, certB_1_4, certB_1_5
]

private def rootT2B : Nat := 3

private def certB_20_0 : List Nat := [
  0x6000d00a80290094008008401f001401b0068015000802800880070080017001801e0058003,
  0xc4009004c03b006400000c4000000003100240000000031000000000c4009004c03b006400e,
  0xd00d9147407c02a805200e4013001404f002800000c40000000031002400000000310000000,
  0x1404f002800000f000000f00000000000002401300ec01900380180000031000000000c4009,
  0x36451d01f00aa0130033004c005013c0090000000000000900d00d9147407c02a805200e4013,
  0x3802a00a400000000190000019003803700c00d91a7407c02a804c00fc025001404f002c031,
  0xc40000000031002400000c40000000031002400000c40000000031002401400ec0180034019,
  0x36451d01f00aa0130033004c005013c00900dc0d91a7407c02a804c00fc025001404f002c000,
  0xc400900ec018003402d0360d5d02b0050022804300b0006013c00c006400000c4030,
  0x2802d0000031036451d01f00aa0130033004c005013c0090000000000000900ec0180000031,
  0x1f00aa01480450094005013c00c0000000000000900cc0da63f40bb011803901e402c006404f,
  0x8401f0000000000000b00d0033036451d01f00aa0148039004c005013c00a00e402d036469d,
  0x2400000c40000000031002400000c40000000031002401400ec0180034019003802a00a4008,
  0x98000009800000d000a00c40d9147407c02a804c00cc013001404f002400000c40000000031,
  0xbc00000c402f002403b006000d00980d835740ac014008a00dc01a001804f00280190000034,
  0xc40d9147407c02a804c00cc013001404f0024000000002f000002f002403b006000000c4000,
  0x147407c02a805200e4013001404f002800000000000024035009c000000000000240100098000,
  0x3802a00a40000000000002403900cc0d91a7407c02a80520114025001404f003003400980d9,
  0xc40000000031002400000c40000000031002400000c40000000031002401400ec0180034019,
  0x2801900000340098000009800000d000a00c40d9147407c02a804c00cc013001404f0024000,
  0x2402d0360d5d02b0050022804300b0006013c00c00980d835740ac014008a00dc01a001804f,
  0x35740ac014008a010c02c001804f0030026000000000bc00000bc00900b4000000002f000002f,
  0x36451d01f00aa0148039004c005013c00a0000000000000900cc02d0000000000000900b40d8,
  0x6400e00300000000000002403900cc02d036469d01f00aa01480450094005013c00c00d0026,
  0x26003500bc012013c0eb157845d0230042026003200bc013014000000c400900ec0180034039,
  0x116c050022804200bc00601440fc1efc50e01f445b013408a010802f0048051036c45d0230042,
  0x2f000002f0024019000000000bc00000bc00900e40190038026002802d03e0d5f03705dd,
  0x1d008a016c01a001804f0000042005001000cc026036451d01f00aa0148039004c005013c000,
  0x2003100bc00900ec0180034034006400e0028000010800000000420050035009c0d835740ac,
  0xd8079007401201400cc00d80aa00d407900740120138000009400000a8029000002a00a4025,
  0x4c03e003c042005001000980e835780cc176c0500228036007400601400ed1ef850c013409b,
  0x18050033005a02a805901e401d004804e0000025000002a00a400000a802900940080118040,
  0x6400000000000024034006400e00a8029009400800d402703a0d5e0330adb01d008a016801d,
  0x2c034006400e00a8029000004200f40000000000002404200500340000033000000000cc00c,
  0x13c00c00d000000cc02d000002d0360d5d02b0050022804300b0006013c00c00640000000000,
  0xe4034006400e00cc00c00940000000000002403900cc02d036469d01f00aa01480450094005,
  0x9006400000e4034006400e00cc02d03e0d5f03705dd116c050022804200bc0060144000,
  0x20021007c00500ec01900380180034046007401400700130000000000000900e40340000000,
  0x2a00a40250020000000002a00a400000a80290020021007c00000a8029000002a00a4025,
  0xa4008008401f000002a00a400000a80290094008008401f001403b0064000009400000a8029,
  0x148039004c005013c00a0000025000002a00a400000a80290094008000000000a8029000002a,
  0x7c000008401f001403900cc0d91a7407c02a80520114025001404f0030034036451d01f00aa,
  0x8401f000002a00a400000a80290094008008401f001403b006400e006000000980000098021,
  0x4c005013c00a0000025000002a00a400000a80290094008000000000a8029000002a00a4008,
  0xcc013001404f002400000980000098021007c000008401f0014034036451d01f00aa0148039,
  0x7c005010000f00dc030036469d01f00aa013003f0094005013c00b00c40d9147407c02a804c,
  0x1dc05d004c00801400100000000008401f0000021007c00501000320000000008401f0000021,
  0x1004f002804501040ee347009d2ea407b01dc0690094008014001201080ee347009d28a407b,
  0x24004013c00c00d40ee207009d14a407b01dc039004c00801400dd05e80bb017c03601e4009,
  0x21007c00500e803303b881c02746a901ec0770114025002005003741fa02ec06b0108079
]
private def certB_20_1 : List Nat := [
  0x14001101000ee327009d28a407b01c4057004c008014000f00000270098000009c026008401f,
  0x1400dd05e80bb016403001e4009001004f002404400fc0ee327009d2ea407b01c40630094008,
  0x2005003741fa02ec06500f00790024004013c00b00c80ee1e7009d14a407b01c4033004c008,
  0x3c00dc031000003c006000000dc031006000d00e003003b879c02746a901ec07100fc025,
  0xc40000000031002401c004c03b006400e006000d00a80290094008008401f001401b0068015,
  0x31000000000c4009000001c000001c004c03b006400000c4000000003100240000070000,
  0x4c03b006400e006000000c400000000310024034036451d01f00aa0148039004c005013c00a,
  0x900d00d9147407c02a805200e4013001404f002800000f000000f001c000001c,
  0xc00d91a7407c02a804c00fc025001404f002c031036451d01f00aa0130033004c005013c009,
  0x31000000000c4009007401400ec0180034019003802a00a4000000001900000190038037,
  0x1a7407c02a804c00fc025001404f002c00000c40000000031002400000c40000000031002401d,
  0x2404600700130074014006400000c4030036451d01f00aa0130033004c005013c00900dc0d9,
  0x2400000ec0180000031000000000c400900ec018003403d0074000000000000240000000000,
  0x364b9d01f00aa01d8069009400b013c01200f400000c40d9147407c02a804c00cc013001404f,
  0x4c005013c00a00e402d036469d01f00aa01480450094005013c00c00000000000009011402e,
  0x34019003802a00a4008008401f00000000060000006000d00d0033036451d01f00aa0148039,
  0xc40000000031002400000c40000000031002401d0000031000000000c4009007401400ec018,
  0x5001900000340098000009800000d000a00c40d9147407c02a804c00cc013001404f0024000,
  0xc40000000031002403b006000d00f401d0000000000000900000000000009011801c004c01d,
  0x174013002c04f004003d0000031036451d01f00aa0130033004c005013c009000003b0060000,
  0x980d9147407c02a805200e4013001404f002800000000000024042009c0d9287407c02a8076,
  0x3802a00a400000000180000018003403900cc0d91a7407c02a80520114025001404f0030034,
  0x31002400000c40000000031002401d0000031000000000c4009007401400ec0180034019,
  0x500190000031036451d01f00aa0130033004c005013c009000001d000001d005000000c4000,
  0xec0180000031000000000c400900ec018003403d007400000000000000009011801c004c01d,
  0x1f00aa01d805d004c00b013c01000f400000c40d9147407c02a804c00cc013001404f0024000,
  0x13c00c00d0026036451d01f00aa0148039004c005013c00a0000000000000901080270364a1d,
  0x34039006400e003000000000180000018003403900cc02d036469d01f00aa01480450094005,
  0x230042026003500bc012013c0eb157845d0230042026003200bc013014000000c400900ec018,
  0x697007d116c050022804200bc00c01400fc1efc50e01f445b013408a010802f0048051036c45d,
  0x1404f000000000bc00000bc0090064000000002f000002f0024039006400e009800a00b40ee,
  0x1f40ba3c64074016802f003005000000420074014004003300980d9147407c02a805200e4013,
  0x3800a0000000000000900e403400000000000009006400000e4034006400e00d402703b9f5b,
  0x1e401d004804e0000025000002a00a400000a8029009400800c402f002403b006000d00d0019,
  0x6974050026c03601e401d003004f03b47be143004d026c03601e401d0048050033003602a8035,
  0x250000000000000900a8029000002a00a402500200460070013010801d005001000980dc,
  0x20035009c0dc7d74074026c05a01e401d003004f03b4cbe2830071026c05a01e401d0048050,
  0x10801d00500340000000007000000700130064000000003b006000d00d0019003802a00a4025,
  0x500190000042000001d0000042007401400d0019003802a00a40000000000002404200f4000,
  0x3002500000000000009010803d0000042007401400d0000010803d000003d0074000010801d,
  0x26003500bc012013c0eb157845d0230042026003200bc0130140000002403900d00190038033,
  0x9010401200cc02d03b9a5c01f445b014008a010802f0030050036c45d0230042,
  0x1401b0068015000802a00a400800a000000e40340000019000003900d0019003804100e802e,
  0xc00cc00f40aa00c80790098013013800000c40300024037002c03b006400e006000d008401f,
  0xc00da61f40bb010003301e4026004c04f002403700ac00000c40000000031002402b0000031,
  0xb400000c40000000031002402d0360d5d02b0050022804300b0006013c00c00ec0190000031,
  0xc400000000310024034036451d01f00aa0148039004c005013c00a0000031000000000c4009,
  0x1f00aa0148039004c005013c00a000003c000003c00000000000009004c03b006400e0060000,
  0xa00ac00b00c40d9147407c02a804c00cc013001404f002400000000000024034036451d,
  0xc400900e400c00ec01800340190038021007c00000b400000b4000003003700c002b0000000
]
private def certB_20_2 : List Nat := [
  0x2403900b400000c40000000031002402d0000031036c8dd0230043026003200b0013013c000,
  0x98000009800000d000a00c40d9147407c02a804c00cc013001404f002400000c40000000031,
  0x2b005002280370068006013c00a00b40d835740ac014008a010c02c001804f00300190000034,
  0x11803901e4026004c04f002802d000000000000090098000000002f000002f00240260360d5d,
  0x5003400980d9147407c02a805200e4013001404f00280000000000002403300980da61f40bb,
  0xc402f002403b006000d00d0019003800a0000000000000900f400000e403300b400000b400c,
  0x7400601400ed1ef850c013409b00d8079007401201400cc00d80aa00d407900740120138000,
  0x22805a0074006014000000000000024042005003e003c01000980e835780cc176c0500228036,
  0x2403900cc00c00d00190038035009c0cc01680aa0164079007401201380e835780cc2b6c074,
  0xb0006013c00c006400000e403300b400000b4000036c8dd0230043026003200b0013013c000,
  0xb40000000000002402d00300340000000000000900cc02d000002d0360d5d02b00500228043,
  0xac00000ac00000dc00b006000d008401f0014046007401400700130000000000000900e4033,
  0xc400900ec01800340190038021007c00000dc02b000002b002c000000000000240180000037,
  0x4500b800000b80000114012000004500b800000b80000114012006400000000310000000,
  0xb000000b0000000000000240440044042009c00000b80000000000002404501040120108010,
  0x1ac04201e4009001004f003004500b80ed6ef964b027007701a4088007c00801400120000044,
  0x9008401f0000021007c00500e802d0375bbb02700770114088007c008013c0dd07e80bb,
  0x6cec09c01c403f022001f002004f03b0cbe032868b01c403c01e40090010050002c0000000000,
  0x8401f001404000fc0ee327009d28a407b01c4057004c008014000f011003800b001100ac0dd,
  0xc4009007001300ec01900380180034021007c005006c01a00540000000021007c000,
  0x31002401c004c03b006400000c40000000031002400000c40000000031002401c0000031,
  0x148039004c005013c00a0000031000000000c40090000031000000000c4009007000000c4000,
  0x700000000000002401c004c03b006400e006000000c400000000310024034036451d01f00aa,
  0x1404f002400000000000024034036451d01f00aa0148039004c005013c00a000003c000003c,
  0xa00f000000dc03000ac00000ac00b007001300c40d9147407c02a804c00cc013,
  0x31000000000c4009007400000c40000000031002401d005003b006000d006400e008401f,
  0x2600000340028031036451d01f00aa0130033004c005013c0090000031000000000c4009,
  0xec018003403d0074000000000000240000000000002404600700130074014006400000d0026,
  0x36451d01f00aa0130033004c005013c0090000000000000900ec0180000031000000000c4009,
  0x1404f002800000000000024042009c0d9287407c02a80760174013002c04f004003d0000031,
  0x2403d000003900cc02d000002d003001d005003400980d9147407c02a805200e4013,
  0x48050033003602a803501e401d004804e000003100bc00900ec0180034034006400e0028000,
  0x10801d005001000980dc6974050026c03601e401d003004f03b47be143004d026c03601e401d,
  0xd40270371f5d01d009b0168079007400c013c0000000000002403400000190000034006400e,
  0x240420074014006400000000000024042000000000000090074000010801d0050034006400e,
  0x10803d00000000000009010801d005003400000000000009010803d000003d00740000000000,
  0xec0180034039006400e0030025036ce7d02e402e01e8026006c013013c00500000000000009,
  0x3ac55e117408c010809800c802f004c050000001b00680150000000006c01a005400200c4009,
  0x3005003f07bf143807d116c04d022804200bc01201440db117408c010809800d402f004804f,
  0x1b006801500080430044045005001200cc026002802d03b9a5c01f445b014008a010802f,
  0x1d008a019802f00300500360e9d02300aa019806500bc012013c000007401b0068015000001d,
  0x680150000000006c01a005400200e4034006400e0104035009c01000e802e03b9f5c01f495b,
  0x54000000001b0068015000803900d0000006c01a0054000000001b00680150008019000001b,
  0x24037002c03b006400e006000d008401f001401a005400200a80290020028001c000006c01a,
  0xac00000c40000000031002402b000003100c00cc00f40aa00c80790098013013800000c4030,
  0x10c02c001804f003003b006400000c403003b865902f452802a804000cc020004c0500024037,
  0x1404f002800000c40000000031002402d0000031000000000c400900b40d835740ac014008a,
  0x2401300ec01900380180000031000000000c400900d00d9147407c02a805200e4013,
  0x13c0090000000000000900d00d9147407c02a805200e4013001404f002800000f000000f0000,
  0xa00dc03000ac0000000000002802b002c031036451d01f00aa0130033004c005
]
private def certB_20_3 : List Nat := [
  0xc40db237408c010c09800c802c004c04f00000310024039003003b006000d006400e008401f,
  0x130033004c005013c0090000031000000000c400900e402d0000031000000000c400900b4000,
  0x2b005002280370068006013c00a006400000d0026000002600000340028031036451d01f00aa,
  0x4c050000000000bc00000bc00900b40d835740ac014008a010c02c001804f00300260360d5d,
  0x900b40d835740ac014008a010c02c001804f003002603b865902f452802a804600e4020,
  0x3001400d0026036451d01f00aa0148039004c005013c00a0000000000000900cc02d0000000,
  0x2b0000030002c02f0024034006400e00280000000000002403d000003900cc02d000002d,
  0xf800f004002603a0d5e03305db014008a00d801d0018050033003602a803501e401d004804e,
  0x30034006400e00d4027033005a02a805901e401d004804e000003400000190000034006400e,
  0x2d0360d5d02b0050022804300b0006013c00c006400000e403300b400000b400000e4033,
  0x8401f0014046007401400700130000000000000900e403300b400000b400c00d000000cc02d,
  0x3301fa019403001e40090010050002404400b00000000000002402c000000000000090110011,
  0x10c02c0000044010c01100b8000011002c0000044010c0110114012008401f000000003ad89e,
  0x400000108041009c0ee2d640bd28a00aa01a805d00800130140010011402e000004400b0000,
  0x11002c000002c00000440044042009c0cc01680aa016407900740120138000010003e003c042,
  0x5e80bb017c03601e4009001004f002804203b8d1c0274a2901ec077017401300200500040000,
  0x98000009c026008401f0000021007c00500d40ee207009d14a407b01dc039004c00801400dd,
  0x1e4009001004f002404003b8c9c0274a2901ec071015c0130020050003c00000000000024027,
  0x21007c00500b001100c80ee1e7009d14a407b01c4033004c00801400dd05e80bb0164030,
  0x6000d008401f001401a00540000000021007c000008401f001404400fc02c0000000008401f,
  0xc40090000031000000000c4009007000000c40000000031002401c004c03b006400e,
  0x31002400000c40000000031002401c0000031000000000c4009007001300ec0190000031,
  0x380180000031000000000c400900d00d9147407c02a805200e4013001404f002800000c4000,
  0x1404f00280000000000002403c0000000000000900f001c00000000000009007001300ec019,
  0x36451d01f00aa0130033004c005013c0090000000000000900d00d9147407c02a805200e4013,
  0xec01800340190038021007c0000000000002803c000003700c002b000002b002c01c004c031,
  0x2800000d002600000260000034002801d000000000c40000000031002404600700130074014,
  0x9800000d000a00c40d9147407c02a804c00cc013001404f002400000d002600000260000034,
  0x90000042009c000009c0000108010011801c004c01d005001900000340098000,
  0xcc013001404f00240000000000002403b006000000c40000000031002403b006000d00f401d,
  0xa01080270364a1d01f00aa01d805d004c00b013c01000f400000c40d9147407c02a804c,
  0xb400c007401400d0026036451d01f00aa0148039004c005013c00a0000035009800000d4026,
  0xac00000c000b00bc00900d0019003800a000002b000002b000000b00f400000e403300b4000,
  0x7401400400260371a5d014009b00d8079007400c013c0cc00d80aa00d407900740120138000,
  0x1d009b0168079007400c013c0cc01680aa0164079007401201380000000000002403e003c042,
  0x130033004c005013c0090000031000000000c400900ec0180034034006400e00d40270371f5d,
  0x2404200f400000f401d00000000000009010801d00500190000031036451d01f00aa,
  0x2a402e008001b004c05100140000000000002404200f400000000000024042007401400d0000,
  0x801200cc026002802d03746fc010809b00b80790084004013c00c00940ff19680ce14a043c,
  0x2ff0066026c02e01e4021002804f0000000000000903b0bfe032cb0a019802e01e4020001c050,
  0x54000000001a005400200e40340000019000003900d0019003804100d4027004003a00b80dd,
  0x6000d00a0020005c0060088007011003f00440460074014010000f00700130008016000001a,
  0x34020005c000000002100000210014000000002100000210014018000000000840000084005,
  0x210000021001402900a0020005c00600a800800000000060000000002100000210014018,
  0x9801b004c04f0014000000002100000210014020005c00000000210000021001402900a0000,
  0x188025004400901400070000020005c00000a000000a0020005c00600940db39f40b900b807a,
  0x5c006010c01200e002b03742fa02ec06200f40790024004013c00b00b00ec297808d26e00aa,
  0x240510014000008001700000280000028008001700180450000020005c00000a000000a0020,
  0x28042009c0100374d3c01dc0aa006c0880040009013c0fc34fca8e02b49b801dc0990060011,
  0x6ef964b027007701a4088007c0080140006004803500980dd05e80bb017c03601e4009001004f
]
private def certB_20_4 : List Nat := [
  0x2e009400000b80000094008011404103b0d3e0328c4b01dc0690220022002405000000ed,
  0x4400901440dd26e00bb01640990048011002404f03b0a5e02349b802a8056004c0110024050,
  0x8400500a80290020028008001b005c0060088007006801503f0cbf28380ad26e00710264012,
  0x3e600bb012409900c8013004404f000000000bc00000bc00a00c40300024037002c0180034025,
  0xc8013004404f00240370374f9802ec049026403e0094011013c0000000000002803100c00dd,
  0xf000000f001c000001c004c03b006400e00600000000000002803100c00dd3e600bb0124099,
  0x13c00900dc0d91a7407c02a804c00fc025001404f002c00000f000000f001c000001c004c000,
  0xc400900ec018003401900380210000000000000a00c4030036451d01f00aa0130033004c005,
  0xd000a00c40dd3e600bb012409900c8013004404f0000034009800000bc026000003400bc00a,
  0xcc013001404f0024037036469d01f00aa013003f0094005013c00b000003400980000098000,
  0x900000000000009011801c004c01d0050019000003100c00d9147407c02a804c,
  0x2403b006000000c40dd3e600bb012409900c8013004404f0000031002403b006000d00f401d,
  0x1d8069009400b013c01200f400000c40d9147407c02a804c00cc013001404f00240000000000,
  0x13c00a00e40d91a7407c02a80520114025001404f0030000000000000240450364b9d01f00aa,
  0x24033003000a009400000000180000018003403400cc026036451d01f00aa0148039004c005,
  0x2e404401e803600ac01d013c0cc00d80aa00d407900740120138000006000000c4018003402f,
  0x2b6c0b901a007a016802b007404f000003400000190000034006400e0104012004002603745db,
  0x10801d00500340000000007000000700130064000000003b006000d00d00190038035009c0dd,
  0x4c011013c00000c40300024037002c03b006000d006400e008400500a8029000004200f4000,
  0x4404f00240370374f9802ec049026403e0094011013c00000c40300374f9802ec0490264032,
  0x11801c004c01d0050019000000000740000074014000003100c00dd3e600bb012409900c8013,
  0x374f9802ec0490264032004c011013c00000c400900ec018003403d007400000000000000009,
  0x374f9802ec0490264032004c011013c00000c400900ec018003403d000000000ec0180000031,
  0x4c005013c00a00e402d036469d01f00aa01480450094005013c00c000000000ec0180000031,
  0xc000900dc00b00ec018003401900380210000000000000b00d0033036451d01f00aa0148039,
  0x3e600bb012409900f8025004404f000003100c00dd3e600bb012409900c8013004404f0000031,
  0x2a804c00fc025001404f002c00000c40300374f9802ec0490264032004c011013c00900dc0dd,
  0x700130074014006400000c4030036451d01f00aa0130033004c005013c00900dc0d91a7407c,
  0x4c011013c00000c400900ec018003403d007400000000000024000009800000980000028046,
  0x1f00aa0130033004c005013c0090000000000000900ec01800000310374f9802ec0490264032,
  0x300000000000002404500b80d92e7407c02a807601a4025002c04f004803d0000031036451d,
  0x980d9147407c02a805200e4013001404f002803900b40d91a7407c02a80520114025001404f,
  0x4804e0000018000003700c4018003403000bc009002c00a00000000060000006000d00d0033,
  0x10409b00d80790074012013c0dd156c0b900f807a00d8025007404f033003602a803501e401d,
  0x1680aa0164079007401201380000000000002401d0000042007401400f800f0040026037189d,
  0x3d0074000010801d00500190000042000001d0000042007401400d00190038035009c0cc,
  0xc400900ec0180034039006400e00300210014000010803d0000042007401400d0000010803d,
  0x48051036c45d0230042026003500bc012013c0eb157845d0230042026003200bc0130140000,
  0x9800a00b40ee697582c014009b010807900bc01e01400fc1efc50e01f445b013408a010802f,
  0x740000074014006400003b901802f48eb013c09900c80130044050000002f0024039006400e,
  0x5001000cc026036451d01f00aa0148039004c005013c00000f4000000002f000002f002403d,
  0x9010401200d402703ba0dc0275e2b01d005a01e402f007805000000000000009010801d,
  0x4c0500000031002403b006000d00e4019003800c00940000000000002404100e802e0000000,
  0x22804200bc01201440db117408c010809800d402f004804f03ac55e117408c010809800c802f,
  0x5001200cc026002802d03b9a5d60b0050026c04201e402f007805003f07bf143807d116c04d,
  0x104035009c01000e802e03b9f5d74b0074026c06601e402f007805000000000000009011401d,
  0x7001300dc030002c03100240180034020006c017000003900d0000006400000e4034006400e,
  0x84000008400501000dd3e600bb01b40990158013004404f000000000840000084005010000f,
  0x3b006400e000000000840000084005000000000840000084005011801d005001c0000000,
  0xc8013004404f0374f9802ec049026403e0094011013c00000000000084000008400500ec019
]
private def certB_20_5 : List Nat := [
  0x124035013c0000000021000002100140400070013003c03700c000b00c40dd3e600bb0124099,
  0x210000021001401c000000000840000084005010001c004c032037545b02e406e01e8054,
  0x70013003c03700c00dd3e600bb012409900f8025004404f0000000008400000840050100000,
  0xec019003803f0044032037545b02e406e01e80540124035013c000000002100000210014040,
  0x4c03b006400e00600000110040000001c0000044010001c004c03f00e0000000003b0064000,
  0x13c0dd3e600bb01b40990188025004404f000000000840000084005011003f0044040003c01c,
  0x188025004404f000000000840000084005011003f00440400374f9802ec06d0264056004c011,
  0x21001404600f401d005003c007000000000210000021001404400fc0dd3e600bb01b4099,
  0x1d805d004c00b013c01000f4000009400000a800000a80250020000000002a000002a0020021,
  0x1f00aa01c0057004c00b013c00f00f0000009c000009c021000002100140420364a1d01f00aa,
  0x2800000000210000021001404400fc0d92e7407c02a8070018c025002c04f00440400364a1d,
  0xe4033036469d01f00aa01480450094005013c00c00d00d9147407c02a805200e4013001404f,
  0x1404f0024000009800000980210000021001403d00000260000026008400000840050074014,
  0x7001300dc030036469d01f00aa013003f0094005013c00b00c40d9147407c02a804c00cc013,
  0x840050100032003c03c0000000008400000840050100032000000000840000084005010000f,
  0x2803700c000b00c4009006000d008400500a4028008001b005c00600a800800000000084000,
  0xc40dd3e600bb012409900c8013004404f000000000bc00000bc00a00ac000000002f000002f,
  0x380180000040000001c0000040007001300c800000dc03000ac00000ac00000dc030002c00f,
  0x3c00700000000000002401c004c00000f000000f001c00000000000009007001300ec019,
  0x3700c002b000002b002c01c004c031036451d01f00aa0130033004c005013c009000003c,
  0xd0026000002f009800000d002f0028031002403b006000d006400e00840000000000002803c,
  0x340098000009800000d000a00dc030002c0310374f9802ec0490264032004c011013c000,
  0xc002b000002b002c031036451d01f00aa0130033004c005013c009000003700c002b000002b,
  0x6000d00f401d00000000000009000002b000002b000000b011801c004c01d00500190000037,
  0x240000000000002403b006000000c40dd3e600bb012409900c8013004404f0000031002403b,
  0x364a1d01f00aa01d805d004c00b013c01000f400000c40d9147407c02a804c00cc013001404f,
  0x7401400d0026036451d01f00aa0148039004c005013c00a000002d000002d000000c0108027,
  0xc000b00d0019003802f002400a000002b000002b000000b00f400000e403300b400000b400c,
  0x5003e003c01000980cc00d80aa00d40790074012013800000ac00000c000b006400000ac000,
  0x38035009c0cc01680aa0164079007401201380000000000002401d00000000000009010801d,
  0x50019000000000c40dd3e600bb012409900c8013004404f0000031002403b006000d00d0019,
  0x10803d00000000000009010801d0050034000004200f400000f401d00000000000009010801d,
  0x2f002802b000000000bc00000bc00a00dc030002c03100240180034021001402900a0000,
  0x7001300c800000b000000fc011003c0310374f9802ec0490264032004c011013c000000002f,
  0x900f001c00000000000009007001300ec01900380180000040000001c0000040,
  0x13c0090000000000000900d00d9147407c02a805200e4013001404f00280000000000002403c,
  0x2803c000003700c002b000002b002c01c004c031036451d01f00aa0130033004c005,
  0x34009800000bc026000003400bc00a00dc030002c031002403b006000d006400e0084000,
  0x3c0310374f9802ec0490264032004c011013c00000d0026000002f009800000d002f002802b,
  0xcc013001404f002400000d002600000260000034002803200000340098000009800000d000a,
  0x4c01d0050019000003c00000340098000009800000d000a007001300c40d9147407c02a804c,
  0x3b006000000c40dd3e600bb012409900c8013004404f0000031002403b006000d011801c,
  0x4404f00000310024046007001300ec018003403d00740000108027000002700000420040000,
  0x2800000980000098000002803b00600000000046007000000c40dd3e600bb012409900c8013,
  0x2d000000c01080270364a1d01f00aa01d805d004c00b013c01000f400000980000098000,
  0x45004801d005003400980d9147407c02a805200e4013001404f00280000000000002402d,
  0x2c033003002f002400a000003900cc02d000002d003003d000004500b80000000000002402e,
  0x3c01000980cc00d80aa00d40790074012013800000d802b000003600c000b00b400000d8030,
  0xd4027033005a02a805901e401d004804e0000000000000900b800000000000024041004803e,
  0x13c00900000310374f9802ec0490264032004c011013c00000c400900ec0180034034006400e
]
private def certB_20_6 : List Nat := [
  0x900f401d00000000000009010801d00500190000031036451d01f00aa0130033004c005,
  0x340210014020006c017000004200f400000000000024042007401400d0000010803d0000000,
  0x3b006400000ec019003802b000000000ec019000003b006400e00dc030002c0310024018,
  0x1b807a015004900d404f00000400070013003c0310374f9802ec0490264032004c011013c000,
  0x2401c004c03b006400e006000001000000000000002801c0000040007001300c80dd516c0b9,
  0x1f00aa0148039004c005013c00a0000000000000900f00000000000002403c00700000000000,
  0xac00b007001300c40d9147407c02a804c00cc013001404f002400000000000024034036451d,
  0xbc00a007001300c400900ec018003401900380210000000000000a00f000000dc03000ac000,
  0x3c0310374f9802ec0490264032004c011013c000000001c0000034009800000bc0260000034,
  0xcc013001404f002400000d002600000260000034002803200000340098000009800000d000a,
  0x4c01d0050019000003c00000340098000009800000d000a007001300c40d9147407c02a804c,
  0x3b006000000c40dd3e600bb012409900c8013004404f0000031002403b006000d011801c,
  0x310024046007001300ec018003403d007400000f000000f003b006000000ec0180034000,
  0x70000011801c004c03b00600000000046007000000c40dd3e600bb012409900c8013004404f,
  0x364a1d01f00aa01d805d004c00b013c01000f400000f0000011801c004c00000f0000011803c,
  0x980d9147407c02a805200e4013001404f0028000000001c0000000000000900700130108027,
  0x6000000c40dd3e600bb012409900c8013004404f00000310024018003401d0050034,
  0xac00000dc030002c03b00c40180034034006400e00bc009002800000000180000018003403d,
  0xd80aa00d40790074012013800000ec018000002b000003700c000b00ec031006000d0064000,
  0x164079007401201380000000000002401d00000000000009010801d005003e003c01000980cc,
  0x3e600bb012409900c8013004404f0000031002403b006000d00d00190038035009c0cc01680aa,
  0x240420074014006400000c40d9147407c02a804c00cc013001404f002400000c40dd,
  0xf400000000000024042007401400d00000000000002404200f40000000000002403d0074000,
  0x2c033003002f002400a00940db39f40b900b807a009801b004c04f001400000000000024042,
  0x5c0dd15f0036026c02e01e4021001004f0000028008001b005c00600e4034006400e00d8030,
  0x10c03f004403e003c041004801000980cc00d80aa00d4079007401201380000064000008001b,
  0x740120138000008001b005c0dd29f005a026c02e01e4021002804f0000028008001b005c006,
  0x84004013c00000a0020006c017001803600c000b00240330030035009c0cc01680aa0164079,
  0x4804f03ac55e117408c010809800c802f004c0500000020006c01703746fc010809b00b8079,
  0x1e4021002804f0000028008001b005c006003c041004803300b40db117408c010809800d402f,
  0xbc012013c0eb297895d0230066026005600bc0130140000008001b005c0dd2ff0066026c02e,
  0x5c00000a000000a0020006c017001803900d0019003804100e802e036c95d02300660260059,
  0x8001b005c00600e40340000020006c01700000280000028008001b005c0060064000008001b,
  0x20006c01700000280000028
]
private def certB_20 : List (List Nat) := [
  certB_20_0, certB_20_1, certB_20_2, certB_20_3, certB_20_4, certB_20_5,
  certB_20_6
]

private def certB_21_0 : List Nat := [
  0x6400e006000d00a80290020028001c01b00680150008020005c006007c01e00580030084005,
  0x8c00000d0026000002f009800a008c00000d0026000002f009800000d002f0028031002403b,
  0x980d835740ac014008a00dc01a001804f002803b006400000d0026000002600000340028031,
  0x1404f003000000c40230000023000003100240260000031008c00000bc023000003100bc009,
  0x2401300ec01900380180000031008c000008c00000c400900e40d91a7407c02a80520114025,
  0x114025001404f003000000f000000f0000008c000008c0d833740ac012808a00c4014001804f,
  0x13c00b000002300000230360cdd02b004a02280310050006013c00900e40d91a7407c02a8052,
  0xa00c4030008c000009800000bc02600280230024037036469d01f00aa013003f0094005,
  0x240260000031008c00000c402f0024034002803b006000d006400e00a802900000260000026,
  0x1404f002c00000c4023000002300000310024034009800000c4023000002f008c00000c402f,
  0x2280370068006013c00a006400000c4030008c000008c00900dc0d91a7407c02a804c00fc025,
  0x2f008c00000bc00900b40d835740ac014008a010c02c001804f00300260360d5d02b0050,
  0x360d5d02b0050022804300b0006013c00c0098000008c00000bc023000002f002402d0000023,
  0x2a80520114025001404f0030000008c000008c000002403300b4000008c000008c000002402d,
  0x3800c00000230000023000000900f400000d00330098000009800a005003900b40d91a7407c,
  0x1ef868c013409b010807900bc024014000000c402300000230000031002403b006000d00e4019,
  0x190000039006400e0048026002802d03e0d5f03705dd116c050022804200bc00601440ed,
  0x8c00000bc00900e4000006400000e4019003803a00b8000008c00000bc023000002f0024039,
  0x240420050035009c00000e40340000019000003900d0019003801000cc0260000023000002f,
  0xd002f0028031002403b006400e006000d00a8029002002800000420000000008c000008c000,
  0x2600000340028031008c00000d0026000002f009800a008c00000d0026000002f0098000,
  0xbc023000003100bc00900980d835740ac014008a00dc01a001804f002803b006400000d0026,
  0x2f008c00000c402f0024026002800000c40230000023000003100240260000031008c000,
  0xc4014001804f002403b006400e006000000c4023000002300000310024034009800000c4023,
  0x3308db012808a00dc01a001805000280230000026000002f009800a008c0d833740ac012808a,
  0xf4000008c000008c0d833740ac012808a00c4014001804f00240140000026000002603a0cde,
  0xbc026002802b002c0230024013000002300000230360cdd02b004a02280310050006013c009,
  0xac00000980000098000002802b002c031008c000009800000bc026002803700ac0000098000,
  0x980000028031008c000009800000bc0260028023002403c00000260000026000000a00dc030,
  0x10802f00180510000031008c000008c00000c400900ec039006400e006000d00300000098000,
  0x1e402e009c05003e0cdf037055d116c04a022804200bc00601440f8357c0dc177445b014008a,
  0x2f002404100d40270000035009c00001040100048026002802d03b07be027470b0134042,
  0x2403900000190000023000002f008c00000bc00900e4019003803a00b8000008c00000bc023,
  0x8c000002403900d0000006400000e4034006400e00400330098000008c00000bc023000002f,
  0x2300000230000009010403a00b8000008c000008c00000240410048035009c000008c000,
  0x2900000290020044004c02c000000000a400000a4008004403b006400e00dc018003400b,
  0x14000803e0d5f03705dd116c050022803c00a400601440000000029000002900200440000000,
  0xc403000240ec20f809d1a2c05300f008800b402801400ed20f870c014c09b00f008800a8029,
  0x28023002402b03e0cdf037055d116c04a022803c00a4006014400000c4030008c000008c000,
  0x3e0cdf0370a5d256c06e022806000a40060144000000002900000290020044004c01100bc026,
  0x20026000000000a400000a400800fc0320090000000002900000290020032009000f00e002c,
  0xdc01800340dd22e80ac00e8033022002d00a004f03a923e23340ac00e8033022002a00a4050,
  0x1804f000003700c4000006000000dc031006000d0100013003c030008c00000dc0000060000,
  0x18054000000000a400000a40080110040004c03f004403200900d833740ac01b808a0154014,
  0x29002003700c4018003403f00e002c04a0ce202440ff25740ae01b809c018005800a4015,
  0x740140070013000000000a400000a400800dc031000000000a400000a400800600000000029,
  0x8c000008c00000240180000031008c000008c00000c4009006000d00a80290020028001c046,
  0x31008c000008c00000c400900ec0180034019003802a00a400000c402300000230024000,
  0x10401001140120000042009c000009c00001080100000042009c000009c00001080100064000,
  0x2404201040270000027004004500b80000108041009c000009c000008c000008c0000024042
]
private def certB_21_1 : List Nat := [
  0x31008c000008c00000c400900ec0190038018003402a00a400800a0000008c000008c000,
  0xec01900380180000031008c000008c00000c40090000031008c000008c00000c400900ec019,
  0x10c01101140120000031008c000008c00900000190000031008c000008c009006400e0000000,
  0x24004013c00c011402e037523a02ec066019407900b8027013c000008c000008c0000024044,
  0xa400800dc018003400b011001100000230000023000000900e802d03741fa02ec06b0108079,
  0x2900000290020023002402b03b99dc01f445b012808a00f00290030050000000000a4000,
  0xac0dd07e80bb019403c01e4009001004f002c04400b0000000002900000290020030008c000,
  0x340080140010000000000a400000a4008010003f0090000000002900000290020024003c038,
  0x34008013c0dd05e80bb017c03601e4009001004f0028042009c0ed68f94cb02700770174088,
  0x3004501040ed6ef964b027007701a4088007c008014001200d40260375a3b027007700e4088,
  0xa400800e80330375bbb02700770114088007c008013c0dd07e80bb01ac04201e4009001004f,
  0x34008013c0ec32f80ca142c07100c007900240040140009000002e00b400000b802d00a4000,
  0x3b5b3e572c09c01c4063022001f0020050004404000c8024003c02303759bb027007100cc088,
  0xc00dd6cec09c01c403f022001f002004f03741fa02ec06500f00790024004013c00b011003f,
  0x68015000000000a400000a400800b002b000000000a8029002002c00ac0280000028001c038,
  0x7000000c402300000230000031002401c004c03b006400e006000d00a80290020028001c01b,
  0xc4009007001300ec0190000031008c000008c00000c40090000031008c000008c00000c4009,
  0xc402300000230000031002400000c402300000230000031002401c0000031008c000008c000,
  0x380180000031008c000008c00000c400900e40d91a7407c02a80520114025001404f0030000,
  0x2a80520114025001404f003000000f000000f001c000002300000230000009007001300ec019,
  0x4c037036469d01f00aa013003f0094005013c00b00000230000023000000900e40d91a7407c,
  0x6000d006400e00a8029000003100c00230000023002403c000003100c00230000023002401c,
  0xc40090000031008c000008c00000c4009007400000c402300000230000031002401d005003b,
  0xc002300000230024037036469d01f00aa013003f0094005013c00b0000031008c000008c000,
  0xf401d000002300000230000009000002300000230000009011801c004c01d00500190000031,
  0x230024000008c000008c000002403b006000000c402300000230000031002403b006000d,
  0x2300000230000009011402e0364b9d01f00aa01d8069009400b013c01200f400000c4023,
  0xf400000d00330098000009800a007401400e402d036469d01f00aa01480450094005013c00c,
  0x14000000c402300000230000031002403b006000d00e4019003800c000002300000230000009,
  0x9800a00b40ee697007d116c050022804200bc00c01400ed1ef868c013409b010807900bc024,
  0x3b9f5c01f495b01d008a019802f00300500000023000002f008c00000bc009011401d0050012,
  0x2f008c00000bc0090104035009c000008c00000bc023000002f0024035009c01000e802e,
  0x1f40ba3c64074016802f0030050000002300000230000009010801d005001000cc0260000023,
  0xa0000008c000008c000002404100e802e000002300000230000009010401200d402703b9f5b,
  0x31002401c0000000011801d00000460074014007001300ec0190038018003402a00a4008,
  0x230000031002401c004c03b006400000c402300000230000031002400000c40230000023,
  0x740140000031008c000008c00000c40090000031008c000008c00000c4009007000000c4023,
  0x2401c004c03b006400e006000000c402300000230000031002403d00000340098000009800a,
  0x7401400000230000023000000900f0000008c000008c000002403c0070000008c000008c000,
  0xdc02b000002b002c023002401c004c000008c000008c000002403d000002300000230000009,
  0xac00b00c40230000026000002f009800a008c00900f0000000001900000190038031008c000,
  0x300500000031008c000008c00000c400900ec039006400e006000d003000000dc03000ac000,
  0x1e402e009c05003b99dc01f445b012808a010802f003005003b9a5c01f445b014008a010802f,
  0x140000008c00000bc023000002f002404500740140048026002802d03b07be027470b0134042,
  0x23000002f008c00000bc00900d4027004003a00b80ee7d7007d256c074022806600bc00c,
  0x8c000008c0000024042007401400400330098000008c00000bc023000002f002404100d4027,
  0xb8000008c000008c00000240410048035009c0ee7d6c07d02e8f1901d005a00bc00c0140000,
  0x70013004403b006400e00dc018003400b000003900d0000006400000e4034006400e010403a,
  0xa4008009000f00b00ee7b7007d256c06e022806000a400c0140000000002900000290020044,
  0x3b9a5c01f445b014008a00f00290030050000000000a400000a400800fc024000000000a4000
]
private def certB_21_2 : List Nat := [
  0x240ec20f809d1a2c05300f008800b402801400ed20f870c014c09b00f008800a80290140008,
  0x8c00900ac0ee677007d116c04a022803c00a400c014000000c4030008c000008c00000c4030,
  0x7b7007d256c06e022806000a400c01400000000029000002900200440070013004402f009800a,
  0x9800000000290000029002003f00c8024000000000a400000a400800c8024003c03800b00ee,
  0x14000c03748ba02b003a00cc08800b4028013c0ea48f88cd02b003a00cc08800a80290140008,
  0x3c030008c00000dc000006000000dc018003403300b40ed48f88ca02ec042010407900e8033,
  0x7b6c07d02e8e9901b805400a400c014000000dc0310000018000003700c401800340400070013,
  0x256c06e022806000a400c0140000000002900000290020044010001c004c03f004403200900ee,
  0x2900000290020018000000000a400000a400800dc031006000d00fc03800b00ee7b7007d,
  0x2c0310024018003401a005400200a80290020028001c00000000290000029002003700c4000,
  0x9800000bc026000003400bc00a00ec019003802b0000026000002f009800000bc00a00dc030,
  0xd00190038026000000000ec019000003b006400e00bc0260028023000000000ec0190000034,
  0x26000000a00c802400000260000026000000a003c031008c00000d000000ec019000003b,
  0x9800000bc02600280230360cdd02b004a02280310050006013c00900ec01900380180000026,
  0x98000009800a0050000009800000980e833780cc236c04a02280370068006014000a008c000,
  0xbc02600280230024000008c000008c0d833740ac012808a00c4014001804f002403d0000034,
  0x13007900e803301380dd72e80bb013804d01e403a00cc04f003802600000000064000006400e,
  0x2803c00000260000026000000a01000320090000010000f004c031008c00000d00cc01440aa,
  0xb0000008c000008c000002404400fc011010000f011801d005001c004c00000980000098000,
  0xbc0260028032008c0dd0be80bb015803101e4009001004f0024024000002300000230000009,
  0x9800000bc0260028032008c0dd05e80bb016403001e4009001004f002404000900000098000,
  0x10802703b5a3e532c09c01dc05d022000d00200500040000009800000980000028032008c000,
  0x2403500980dd68ec09c01dc039022000d002004f037417a02ec05f00d80790024004013c00a,
  0x1c4033022000d002004f03b0cbe032850b01c403001e400900100500024000008c000008c000,
  0x6000d0068015000003c00c400000f00180000031006000d0100032009000f008c0dd66ec09c,
  0xd002f002802b0000034009800000bc026000003400bc00a00dc030002c031002403b006400e,
  0x2c034009800000dc02b000002b0000037002c02f009800a008c00000d0026000002f0098000,
  0xd000a00c802400000340098000009800000d000a003c031008c00000dc02b000002b0000037,
  0x7400000c40230000023000003100240460074014007001300ec019000003400980000098000,
  0x31008c000008c00000c40090000031008c000008c00000c4009007000000f4000011803d,
  0x9800000dc03000ac00000ac00000dc030002c031008c00000bc023000003100bc009009800a,
  0x380180000031008c000008c00000c400900f400000c402300000230000031002401d0050034,
  0x8c000002403c00000230000023000000900f001c000002300000230000009007001300ec019,
  0x8c009007001300000230000023000000900f400000d00260000026002801d0050000008c000,
  0xc802400000260000026000000a010000f00c4023000004000c802400000320090000010000f,
  0x100032009000f00c4023000003700ac00000ac00b008c00900f0000009800000980000028040,
  0x2401f00780db37f40b900a007a0080015003404f036cdfd02e402e01e8020006c00d013c000,
  0x1b0054002005c00600e403600cc00c00ec034006400e00bc00a00dc030002c031006000d,
  0x22001f00380500018036000001b00540000008017000001500000000054002000001b0054000,
  0x640dd3be80ac01100370220022003c04f00000150000000005400203b58fe60280ac0110037,
  0x5c000000001b00540000360d5d02b005002280370068006013c002005c00600d8033003003b,
  0xdc01a001804f00080ed63f980a02b004400dc088007c00e014000600d8000006c0150000002,
  0xec019003802f00980dd3be80ac01100370220022003c04f000001500000d835740ac014008a,
  0x2005c000005400000000150008000006c0150000000006c0150008017001803900d800c,
  0x48039000001700000290000029005c00600b400000540000000015000800800d8000006c015,
  0xec0190000015000000000540020104035009c00000d4027004003a00000170000000005c006,
  0x37071d196409b014004300800060144002000001b0054000000001b0054002005c00600d800c,
  0x5c00600b400000540000000015000800800d8000006c0150000002005c000005400003e0d5f,
  0x804100d40270000035009c01000e8000005c00000000170018012000001700000290000029,
  0x29005c00600b40d91c7407c02a8052011402b001404f0020036003000000540000000015
]
private def certB_21_3 : List Nat := [
  0x16405300c005003ac2fe0a3408c01c8098015805300c4050000000f005003900000170000029,
  0xd00190038040004c03e003c010009800000540000000015000803d03b427e062c08c01c8098,
  0x516c0b901b807a016804900ec04f0000034000003b00640000070015000001c0000015000803b,
  0x15000803900d8033003003b00d00190038035009c0cc01680aa016407900ec03001380dd,
  0x2b004500e8088008800f013c00003697fd02b004500e8088007c00e013c00600d80000054000,
  0x14004200e800e0018053000803600cc00c00ec01900000170000000005c00600e4033037443a,
  0xda5ff40ac011403a022001f003804f00180360000015000011835840ff1c2c0dd136409c,
  0x3804f0018036003003400000170000000005c00600cc0dd10e80ac011403a0220022003c04f,
  0x17001803900cc0dd10e80ac011403a0220022003c04f00000da5ff40ac011403a022001f,
  0xb400c00a8029002002b00a000703b587e60280ac00f8031022001f00380500018000005c000,
  0x13c00a00b400000540000000015000802600000150000000005400200bc026000002f0028036,
  0xf8031022002e006c04f00000150000000005400200cc026036d87d02e404601e803e00e4031,
  0x2280310050006013c00200ec01900380180374e7a02b003e00c4088008800f013c0dd39e80ac,
  0x5c00600f4000005c000000001700180460074014010001c004c00f0360cdd02b004a,
  0x2c015037417a02ec05900c00790024004013c0dd0be80bb015803101e4009001004f0000017,
  0x78050000000000a80290020028000000000a8029000002a00a400800a0007006c0170018030,
  0xc009b00a00790084004013c000000002a00a400800a000703b99dd60b004a026c03c01e4029,
  0x180000000000001c03c0000000000000700f001c000000000000070070013006c01703744fc,
  0x13c00000f000000f001c000001c004c02b00a000703b587e60280ac00f8031022001f0038050,
  0x3c01000d0026036d97d02e405201e804a00e4031013c00a0374e7a02b003e00c4088008800f,
  0x1e403b00c004e000001d005400000740d833740ac012808a00c4014001804f0008042005003e,
  0x5400000740d833740ac012808a00c4014001804f000800f010801400d4027033005a02a8059,
  0x3b427e062c08c01c8098016405300c005003ac2fe0a3408c01c8098015805300c4050000001d,
  0x50006013c00200e4033000001500000d833740ac012808a00c4014001804f000800c010803d,
  0x5003e004004400fc0110100013003c02f009800a008c00000540000360cdd02b004a0228031,
  0x35740ac01d008a016c01a001804f0008046000001d0070015000001d007000000540020118042,
  0x170000000005c0060070000000001b005c006005400200f8035009c000007401c00540d8,
  0x7401c0054000007401c00000150008046010801400d402700000000060000006000d0070015,
  0x7000000540020108000007401c00540ee13641ad02700a801d405e003800601400020118000,
  0x26c055022003d00c804e002c0ed61f980a02b00620154088007c00e0140006000001c0054000,
  0x1880550220022003c04f000000000600000070015000001c0000015000801800340380330062,
  0x154014001804f000803b006400e00f0018033006e026c055022004900c804e00340dd39e80ac,
  0x2b006e01540880148039013c000006c0170000000006c017001801c00540d833740ac01b808a,
  0x2a00a400000a80290020028001c01b005c006005400200f8035009c01000c8024037597a,
  0xa400800a0007000000000a400000a400800000000060000000002a00a4008006000d00a0000,
  0x5c00600000170000000005c006011801d005001c004c00000000290020000000002a,
  0x6c017001801c004c03b006400e006000d005400000000170000000005c00600740140000017,
  0x37000000000dc00b00000000070000007001300ec01900000000070000006c0170000000,
  0x37000000b007001300000000000008000003c000003c0070000007001300ec0190038018,
  0xe400c010801400ec01800340190038035009c000006c0170000000006c017001803c,
  0x2b005e015c088013804d01400000054000000001500080420000039000000000e400c0000039,
  0x54002010803d0000000000000c00f400000000000030042005003b006000d00640ea72f97cd,
  0x17800e0018050000803d000001d005400000740000054002010801400ec01800000150000000,
  0x15c088014404c013c00000540000000015000804200f4000007401503b84d906b409c02a0075,
  0x1e405e015c050000001d0070015000001d007000000540020118013010801403757ba02b005e,
  0x150000000005400200e400000540000000015000800c010803d03b5cbe5f280bb01c8071,
  0x8000007401c0054000007401c0000015000804501040120118040004c042005001000c8024,
  0x804400fc0000074015000001d000001500080110100000007401c0054000007401c0000015,
  0xf403b006400e00600da8f740ac01d005b022004900c804f00340000074015000001d0000015,
  0x3759fa02b0074016c0880130033013c00000740150360d5d02b0074022805b0068006013c002
]
private def certB_21_4 : List Nat := [
  0x7001500000170000000005c0060070000000001b005c00600540020100013006000d00d4027,
  0x7401c00540ee13641ad02700a801bc0580038006014000201180140000037000000000dc00b,
  0x15000804400fc00000540000000015000801101000cc01d809b01bc08801740580138000,
  0x38006014000200f00000070015000001c00000150008040004c03b006400e00600000054000,
  0x540020100013000001500000000054002010003c000001c00540ee13641ad02700a801bc058,
  0x540000000015000804000f00dd4ee80ac01bc058022005200e404f000001c00540000070000,
  0xf00000070015000001c00000150008037000001c005400000700000054002002c040004c000,
  0x1180420050040004c035009c000005400000000150008037000001500000000054002002c040,
  0x60000006000d007401c0054000005c0000000017001801d0070000000001b005c0060054002,
  0x180000018003401d007001503b84d906b409c02a0075017800e001805000080460000000,
  0x804501040000070015000001c0000015000801201080dd4ee80ac01d405e022004c00cc04f,
  0x74014007001503b84d906b409c02a006f016000e001805000080000070015000001c0000015,
  0x10000000f001800000180034042000003c0060000006c0170000000006c01700180180034046,
  0x18c0580220022003c04f0000038000000b03a97fe4d340ac018c058022001f00380500018011,
  0xb000000b0000001c03c006000000e003700000380000037002c018003404400fc0dd24e80ac,
  0x54002011404100480460100013010801400f800f004002600000150000000005400200f0000,
  0x124032013c00d000001d0070015000001d00700000054002000001d0070015000001d0070000,
  0x3b84d902743ac02a007500e800e0018050000803d00ec0190038018036a3dd02b0074016c088,
  0x42f88ca02ec05a016407900e803301400ee52e40bd4eec075026004c00e803301400000074015,
  0x1d0070015000001d007000000540020118042005004400fc0110100013003c035009c0ed,
  0x7401c00540ee13641ad02700a801d405e003800601400020104000010c000010c0410048046,
  0x2c0ed61f980a02b00620154088007c00e0140006000001c0054000007000000540020108000,
  0x154088008800f013c0000070015000001c000001500080380330062026c055022003d00c804e,
  0x1b808a0154014001804f000803c00600cc01b809b01540880124032013800d0374e7a02b0062,
  0x8042005003b006000d00d00190038032009000000d000000ec019003801c00540d833740ac,
  0x108000007401503b84d906b409c02a0075017800e001805000080000074015000001d0000015,
  0x30042005003b006000d00640dd72e80bb013804d01e403a00cc04f000001500000000054002,
  0x804200f400000cc0000000033003003d000001d00540000074000005400200cc0000000033,
  0x38006014000200f40000074015000001d00000150008042005003b006000000540000000015,
  0x1e403a00cc04e000001500000000054002010803d000001d00540ee13641ad02700a801d405e,
  0xe8033013c000007401c0054000007401c00000150008046004c0420050034033005102a804c,
  0x540000000015000803900cc00000540000000015000800c010803d0375cba02ec07201c4079,
  0x70015000001d007000000540020118040004c042005003b006000d00d001900380320090000,
  0xcc00c010800000e4033000000000e403300300dd72e80bb01c807101e403a00cc04f000001d,
  0x4c042005003b006000d00640dd72e80bb013804d01e403a00cc04f000003900cc0000000039,
  0x3b807102f405002a804901e403a00cc052000001d0070015000001d007000000540020118040,
  0x5003b006000000cc0000000033003004200f4000010000001180000118040004c03d0440072,
  0x540ee13641ad02700a801d405e0038006014000200f40000074015000001d00000150008042,
  0x4c0420050034033005102a804c01e403a00cc04e000001500000000054002010803d000001d,
  0xf40dd72e80bb01c807101e403a00cc04f000001d0070015000001d007000000540020118040,
  0xfc0110100013003c023000002d000002d000000800e40330000015000000000540020030042,
  0x8043000001d0070015000001d00700000054002011404301040120118042005003e0040044,
  0x700150360d5d02b0074022805b0068006013c0020118000007401c0054000007401c0000015,
  0x980dd536c0b9017007a015003700d404f002803e009c000006c0170000000006c017001801d,
  0x6000000c4018003401c0054000005c0000000017001801c0000000006c01700180150008035,
  0x7000000540020118042005003500980cc017c09b015008800d8035013800a009c00000c4000,
  0x5400000700000054002010800000c4000006000000c40180034046000001d0070015000001d,
  0x5c000000001b005c006007401c0054000007401c00000150008046010801400d4026000001c,
  0x140006000001c005400000700000054002010800000c4000006000000c40180034046000001b,
  0x37545b02e406201e805400f4035013c00b00b0028001c0ea5ff80ad573006300d0088007c00e
]
private def certB_21_5 : List Nat := [
  0xd404f00340dd39e80ac01880550220022003c04f000003100000180000031006000d00e002b,
  0x7001503b84d9027432c02a006f00d000e0018050000803c00600dd516c0b901b807a0150049,
  0x26c054022003600d40500028000006c0170000000006c017001803d00ec01900380460074014,
  0x1b005c000000001b005c00600980dd5ee80ac01d806f022003900d004f03b4d3e2a30077,
  0x540000000015000803700d8030002c03900cc00c00ec031006000d00d0019003800a00c8024,
  0xc000b03b58fe60280ac0110037022001f00380500018000005c0000000017001803700c0000,
  0x3804f001800b00c40dd3be80ac01100370220022003c04f000003700c000000d800000dc036,
  0x37443a02b003f00d0088008800f013c0000054000000001500080da5ff40ac00fc034022001f,
  0x1804f0008019000001500000000054002010003c000002b000002b0000007010001300dc030,
  0xdc0790024004013c000005c00000000170018042007401400400d835740ac014008a00dc01a,
  0xc4018003403600c000b00cc00c00540dd05e80bb017c03601e4009001004f037437a02ec05c,
  0x6c0170000000006c017001803b006000000ec03700c40180034030000003b006000000ec037,
  0x3b58fe60280ac0110037022001f00380500018000006c0170000000006c017001803700c4000,
  0x1100370220022003c04f0374efa02b004400dc08800a0015013c00000b402a00a400800a0007,
  0x7401c0054000007401c0000015000804501040120118040004c042005001000980dd3be80ac,
  0x1d0070015000001d0070000005400203b58fe60280ac01a005b022001f00380500018000,
  0x3404400fc0000074015000001d0000015000801101000dd3be80ac01a005b0220022003c04f,
  0x13c00200f40190330074026c05b022004f00e004e003800000f0031000003c006000000c4018,
  0xd40270000031000003b006000000ec031006000d00740150360d5d02b0074022805b0068006,
  0x1c01c0054000005c0000000017001801c0000000006c01700180150008040004c031006000d,
  0x16004e000001d007001503b84d906b409c02a006f016000e0018050000804600500000000000,
  0x1500000000054002011003f00000150000000005400200440400330076026c06f022005d,
  0x2a006f016000e0018050000803c000001c005400000700000054002010001300ec0190038018,
  0x14809b012c08800e4034013800000540000000015000804000f0000007001503b84d906b409c,
  0x70015000001c0000015000803700c00000070015000001c0000015000800b010001300c40cc,
  0x6000d00d402700000150000000005400200dc030000001500000000054002002c04000f0000,
  0x1080000118000007401c0054000007401c000001500080460108014010001300ec0190038031,
  0x10001300ec019000003700c0000000003700c000b010000000dc030000000000dc030002c000,
  0x1c00540ee13641ad02700a801bc05800380060140002000001c005400000700000054002,
  0x1600880148039013c0000070015000001c00000150008040004c000005400000000150008040,
  0x1c00000150008040004c03b006400e006000000540000000015000804003753ba02b006f,
  0x54002010003c000001c00540ee13641ad02700a801bc0580038006014000200f00000070015,
  0x5400000700000054002002c040004c0310330052026c04b022003900d004e00000150000000,
  0x1c03700c000000540000000015000800b010003c000002b000002b000000700dc030000001c,
  0x54000007401c0000015000804501040120118040004c0420050010009800000ac00000ac000,
  0x38050001801d0070015000001d00700000054002000001b005c000000001b005c006007401c,
  0x11404100480400374efa02b0068016c088008800f013c00003a97fe02b564c01a403a022001f,
  0x1e805a013c03b013c00e000003400000190000034006400e000001d005400000740000054002,
  0xc4018003401d00540ee136409d0eb00a801d403a0038006014000200f401903754db02e4074,
  0x80460108014010001300ec034006400e00c40180034035009c00000c400000ec018000003b,
  0x10000000dc030000000000dc030002c00001080000118000007401c0054000007401c0000015,
  0x5c0000000017001803d000004000000460100013010801400ec019000001500000000054002,
  0x15000804200f400000e4033000000c010801400d000000540000000015000804200f4000,
  0x5c00600f0000010803d000004600f400001180420050040004c03b006400e00600000054000,
  0x74015000001d000001500080420050034000001500000000054002010003c00000170000000,
  0xc000000d0000006400000d0019003800b010001300c400000540000000015000804200f4000,
  0x3697fd02b003f00d0088007c00e013c006002c04000f000000d0000006400000d00190038037,
  0x700130008016000002b000002b000000700dc030037443a02b003f00d0088008800f013c000,
  0x80017000000000800170018045010c041004804200f8010011003f0044040003c0460074014,
  0x37437a02ec05c00dc0790024004013c00a00f80270000020005c0000000020005c006010c000
]
private def certB_21_6 : List Nat := [
  0xbc00900d4026037417a02ec05f00d80790024004013c00a01080270000000000000800d4026,
  0x8001700180450104000010c0000114043010401200d40260000023000002f008c000,
  0xbe80bb018803d01e4009001004f002c02c0330062026c0550220025005004e001c0000080017,
  0x15408800b801b013c0000080017000002900a000000a40280080017001802a002003800ac0dd,
  0x9800a00f80270040032008c0dd0be80bb015803101e4009001004f00240240374e7a02b0062,
  0x5c0000000020005c00600d402f009800a01080270000020005c0000000020005c00600d402f,
  0x37417a02ec05900c00790024004013c009010002400000000060000006000d00d40260000020,
  0x9c0000080017000000000800170018035009c0000000000001c042004002f009800a00c8023,
  0x3b50be23280bb016805901e403a00cc05000400260000020005c0000000020005c0060108035,
  0x11004300fc011011404100480420040032008c00000d0000006400000d0019003804200d4027,
  0x5c006011003f00000430000044010c03f0044000008001700000000080017001804400fc000,
  0xc4018003403500980dd0de80bb017003701e4009001004f00280270000020005c0000000020,
  0xc4018003403500980dd05e80bb017c03601e4009001004f0028042009c00000c40000060000,
  0x8001700180180000020005c0000000020005c00600c40180034035009800000c40000060000,
  0x34f007702a801b0220010002404f0000020005c0000000020005c00600c400000800170000000,
  0x3402a00a400800a0007008001b005c00600680150374cbc01c40aa00540880040009013c0dd,
  0x3100c000900ec019000003100c00230000023000003100c000900ec0190038037002c018,
  0x12409900f8025004404f000003100c00230000023000003100c0009000003100c00230000023,
  0xd000a00ec019003803100c0023000000000ec019000003b006400e008c00900dc0dd3e600bb,
  0x2300000230000009007001300ec0190038018000000000ec019000003400980000098000,
  0x2a80520114025001404f0030000008c000008c000002403c00000230000023000000900f001c,
  0x36469d01f00aa013003f0094005013c00b000003c000003c0070000007001300e40d91a7407c,
  0x34019003802a00a400000c4030008c000008c00900f000000000190000019003801c004c037,
  0xe402d000003600b400000c4030008c000008c00000c4030002403900d800c00dc00b00ec018,
  0x1c000003100c00230000023002401c004c0370374f9802ec049026403e0094011013c000,
  0xb400000c4030008c000008c00900e400c00dc0d91a7407c02a804c00fc025001404f002c000,
  0x26000000a000000000ec018000003b006000d011801c004c01d0050019000003900b4000,
  0x980000098000002803b006000000000460070000011801c004c03b006000d00f401d0000026,
  0xc011402e0364b9d01f00aa01d8069009400b013c01200f4000009800000980000028000,
  0x6000d007401400e402d036469d01f00aa01480450094005013c00c000003a00b400000e802d,
  0x2403700d800b00ec0180034039006400e003000000000180000018003403d00000000060000,
  0x10807900bc02401400cc01080aa010407900bc024013800000c4030008c000008c00000c4030,
  0x11401d0050012009800a00b40ee697582c014009b010807900bc01e01400ed1ef868c013409b,
  0x9c01000e802e03b9f5d74b0074026c06601e402f00780500000023000002f008c00000bc009,
  0xcc026000003900000190000039006400e0104035009c000008c00000bc023000002f0024035,
  0xd402703ba0dc0275e2b01d005a01e402f0078050000002300000230000009010801d0050010,
  0x19000003900d0019003804100e802e000003900d0000006400000e4034006400e0104012,
  0x23000003100240460074014007001300ec0190038018003402a00a400800a000000e4034,
  0x7000000c402300000230000031002400000c4023000002300000310024046007400000c4023,
  0xc4009011801d005001c004c03b006400000dc02b000002b0000037002c00000000460074014,
  0x2c00000dc02b000002b0000037002c01c000003d000004600f401d0000031008c000008c000,
  0x12004e0000031008c000008c00000c4009011801c004c01d005000000dc02b000002b0000037,
  0x5001c004c03b006400e006000000dc02b000002b0000037002c03d033007202a807101e4053,
  0x2b000000b00f000000ac00000ac000002c03c007000000f4000011803d0074000011801d,
  0x4402b002c01c004c00000d00260000026002803d000003900b400000b400c0074014000002b,
  0x19000003100c002300000230024019003803700ac000011003800b000000e002c0000044,
  0x38018003400c00000000064000006400e00dc02b00000000064000006400e00ac00b00f0000,
  0x10804101e402e009c04f000003100c00230000023000003100c000900dc036002c03b00e4019,
  0x677582c012809b010807900bc01e01400ee697582c014009b010807900bc01e01400dd48e80bb,
  0x230000009010c011011401d005001200b40ec1ef809d1c2c04d010807900b802701400ee
]
private def certB_21_7 : List Nat := [
  0xb80ee7d75d2c01d009b019807900bc01e01400dd48e80bb019806501e402e009c04f0000023,
  0x6400000e4019003804100d40270000023000002f008c00000bc00900d40270040026002803a,
  0xd0000008c000008c0000024019000003900d0019003804100d40270040033009800000e4000,
  0xa400000a4008011001c004c01100ec0190038037006000d002c000008c000008c0000024039,
  0x90000000002900000290020024003c02c03b9edd74b006e026c06001e402900780500000000,
  0x697582c014009b00f007900a401e014000000c803100c00230000032008c00000c4030002403f,
  0x3b083e027468b014c03c022002d00a005003b483e1c30053026c03c022002a00a405000200ee,
  0x677582c012809b00f007900a401e014000000c4030008c000008c00000c4030002403900b400c,
  0x18007900a401e01400000000029000002900200440070013004402f009800a008c00900ac0ee,
  0xdc018003403f00c8024000000000a400000a400800c8024003c03800b00ee7b75d2c01b809b,
  0xcc08800b4028013c0ea48f88cd02b003a00cc08800a80290140008009800000dc0000060000,
  0x6000000dc018003403300b40ed48f88ca02ec042010407900e8033014000c03748ba02b003a,
  0x1e40290078050000000000a400000a4008011003f00440400070013003c030008c00000dc000,
  0x78050000000000a400000a40080110040007001300fc01100c802403ba05c0275dab01b8054,
  0x6000000000290000029002003700c4018003403f00e002c03b9edd74b006e026c06001e4029,
  0x11004000f00000110040007001300dc0310000044010003c000003c007000001100400070013,
  0x23000003100c000900e40360030037002c03b006400e006000d00a80290020028001c000,
  0x3100c000900e402d000003100c00230000023000003100c000900d802d000003100c0023,
  0xc400900e402d0000031008c000008c00000c400900d802d003002b000003100c00230000023,
  0xd000a00c4030008c00000d0026000002f009800a008c00900dc02b0000031008c000008c000,
  0x7400000c40230000023000003100240460074014007001300ec019000003400980000098000,
  0x74014007000000c402300000230000031002403d0000031008c000008c00000c4009011803d,
  0x2402c004400000c402300000230000031002403d0000031008c000008c00000c4009011803d,
  0x11801c004c01d005000000c402300000230000031002404400b000000c402300000230000031,
  0x31002401c004c03d033007202a807101e4053012004e0000031008c000008c00000c4009,
  0x5001c004c03b006400e00600000000031008c000008c00000c4009007000000c40230000023,
  0x23000000900f4000008c000008c000002404600f401d000002300000230000009011801d,
  0x8c000002401d005003c000003d000002300000230000009011803d007401400f001c0000023,
  0x14804b013c000008c000008c000002404600700130074014000003d000003d0074000008c000,
  0x70013000003c000003c0070000008c000008c000002401c004c03d0375cba02ec07201c4079,
  0x11001100dc02b00000260000026000000a00c40230000026000002f009800a008c00900ac00b,
  0x6400e00ac00b00f000000c4030008c000008c009011003800b000000c4030008c000008c009,
  0x8c009011003800b001100dc02b000000000c4023000002300240190000031008c000008c009,
  0x5c0cc00a009b0084088005401001380cc00b809b0084088006c010013800000c4030008c000,
  0x1c0000000000001c03700c000b00c4009011801d005001c004c03b006400e006000d008001b,
  0x700d00260000000000000700bc0260028023000002b033003e026c0310220025005004e,
  0x28031002404600740000000000001c04000c802400000000000007010000f00c40230000000,
  0xc40230000000000000700d0026000002f009800a008c00000d0026000002f009800000d002f,
  0x31002402700400000000000001c04000c802403754db02e407401e8054013c035013c00f,
  0x4ae80ac01dc06c022002d00a004f000002a000002a001c0000020042009c00000c40230000023,
  0x8c00000d0026000002f009800000d002f00280310024046007401400700000000000001c0dd,
  0x310024027004000000d0026000002600000340028031008c00000d0026000002f009800a,
  0x700d402600000340028042009c0dd50e009c02a407601bc05d00d004f0000023,
  0x8c00000d0026000002f009800000d002f00280310024024003c0000000000001c03500d0026,
  0xb00d92e7407c02a8070018c025002c04f001c01101000240000034009800000bc0260028032,
  0x2c000002c00000070074014011003f037493a02b0063016008800b801b013c00000a8008,
  0x10000f011801d005001c004c03b006400000b000000b0000001c00000b000000b0000001c01d,
  0x900000000000001c042009c00000f802700400240000042009c00000f8027000004200f8010,
  0x310024007011803d00740000000000001c042009c0000000000001c02700000420040040,
  0x310024000000002a0020031008c000000002a00200230000031002400000c40230000023
]
private def certB_21_8 : List Nat := [
  0x8c00000c400901080270000031008c000008c00000c4009009c01000f400000c40230000023,
  0x310024000000002a000002a0020007011803d0074014007000000c402300000000000007,
  0x9c01000f400000c4023000002300000310024000000002a0020031008c000000002a0020023,
  0x7008c00000c40090108027037543802700a901d806f0174034013c000008c00000c4009,
  0xf400000f401d000001d0050032008c0000000000001c0310024024003c00000c40230000000,
  0x22002e006c04f000002a002002c0364b9d01f00aa01c0063009400b013c00700440400090000,
  0xb000000b0000001c03d007400000b000000b0000001c01d005004400fc0dd24e80ac018c058,
  0x10002400000240000040003c026002804600700130074014000002c000002c000000700f4000,
  0x2a807101e4053012004e000000000000070108035009c0000000000001c04200400340098000,
  0xb40000020039000002d036471d01f00aa014804500ac005013c0080030026002803d0330072,
  0x600000000000000000700700000000000001c01c004c04200d40270040034009800000b4000,
  0x1e404a00c404e0024024000002300000230000009010000f011801d005001c004c03b006400e,
  0x20007011803d00740000108027000002700000420040040009000000c8023033006d02a8056,
  0x40003c000000002a00200400090000000002a00200240000040003c000000002a000002a,
  0x2300000230369e7d02ec07601740790128031013c009009c01000f400001000240000024,
  0x2a000002a0020007011803d007401400f001c000004000900000090000010000f0108027,
  0x8c000008c00000240000020000008c000008c0000024000008c000008c000002402a0020000,
  0x22002d00a004f000002a000002a001c0000020042009c00000000000020027004003d0000000,
  0x50032008c0da79f40bb01c005701e404a00c404f0024024003c03c00000dd36e80ac01d806f,
  0x2a8070018c025002c04f001c03d007400000740140044040009000000f400000f401d000001d,
  0xb0000001c03d007400000b000000b0000001c01d005004400fc00000f400000b00d92e7407c,
  0x12803900c404f0024026002804600700130074014000002c000002c000000700f400000b0000,
  0x9c000010801000d00260330052026c04b022003900d004e000002f008c0db65f40b9014807a,
  0xe4031013c009009800a00f40dd72e80bb01c807101e4052012c04f000000000000070108035,
  0xd00260330052026c04b022003900d004e0000000000000800bc023036d97d02e405201e804a,
  0x13c007002c023002401c004c00000f000000f001c0000000000000700700130108035009c010,
  0x90000000002a00200320090000000002a0020040003c02b036469d01f00aa013003f0094005,
  0x9000f01100380000000000000800ac000000002a002002b0000007011001100dc0000100032,
  0x8c00000b002b000002c00ac000001c04000fc032009000000b002b000002c00ac000001c032,
  0x9000000b00cc018809b01540880094014013800700000000000007011003f0044040003c031,
  0xd008800b801b013c00000a800800ac0d91a7407c02a804c00fc025001404f001c00b0100032,
  0x3c023002403c0000000000000800ac000000002a002002b000000700dc030037443a02b003f,
  0xcc04e0375cba02ec04e013407900e8033013c00e00980000000000001c02f009800a00c8024,
  0x36469d01f00aa013003f0094005013c007002c04000c80240000034033005102a804c01e403a,
  0x13003f0094005013c007002c04000c8024003c031008c00000ac00000ac000001c037000002b,
  0x2400a000002c00ac00000b002b0000007011003f00e001100dc030000002b036469d01f00aa,
  0x8020005c00600dc03600c000b00e4033003003b00d00190038031006000d0078016000c02f,
  0x220025005004f001c0000068015000000000680150008000006c01a0054000000001b0068015,
  0x2600280070015014000000a4028000002900a0020005c00600b402a00200da8d740ac0110037,
  0x677404a026c03601e401d003004f0371a5d014009b00d8079007400c013c0ee16e40bd10ec045,
  0x2c03900cc00c00ec031006000d00d00190038016037457c00d809b0070079003c004013c0dc,
  0x68015037417a02ec05f00d80790024004013c002009c00000680150000002004003700d8030,
  0xa4028000002900a0020005c00600b402a00200da8d740ac01100370220025005004f001c000,
  0x2c033003003b00c4018003401903b85b902f443b011409800a001c00540500000020005c000,
  0x1c000006c01a00540000008020005c000000001b006801500000020080017001803700d8030,
  0x5c00000a4028000002900a0020005c00600b402a00200da8d740ac01100370220025005004f,
  0x80017001803600c000b00cc00c00ec01803b85b902f443b011409800a001c00540500000020,
  0x1100370220025005004f001c000006c01a00540000008020005c000000001b00680150000002,
  0xa001c00540500000020005c00000a4028000002900a0020005c00600b402a00200da8d740ac,
  0x4c042005003e003c01000980dd42e80bb00d803501e401c005404f03b85b902f443b0114098
]
private def certB_21_9 : List Nat := [
  0x78016000c01d00700000094000000002500200150008044010c03f004404501040120118040,
  0x1e400f002804f0000000008001b005c006007801a0058003007401c005400000580000078000,
  0x7404f002003a03754db02e406801e805a010c03b013c00c000001a00580dd29f005a026c01c,
  0x5400200a80da8d740ac01a005b0220025005004f001c02e00b40dd2b6c0b901a007a016802b,
  0x168079007400c013c003033002d02a802801e401c005404e000001d0070015000001d0070000,
  0x1d007a016804f00ec04f003801603b0cfe0274a8b01d005a01e401c003c0500371f5d01d009b,
  0x8001b005c0000000020006c0170018046010001c004c01d0068015000803d00640dd536c0b9,
  0x3750ba02ec05a01640790070015013c000008001b005c0000000020006c01700180460070000,
  0x24034006400e006c01a005400200a8028001c02900940080080017001801e005800300d4027,
  0xc4014001804f0024018000001800340340000023000002300000090064000008c000008c000,
  0x10800000d0000006400000d0019003804200740140000000008c000008c0d833740ac012808a,
  0x3b006000d0064000000003b006000d00d0019003801b0068015000002300000230000009,
  0xa40dd48e80bb00a802901e401c005404f000004200f4000010801d0050034000000000ec018,
  0x30019000003900cc02d000002d000003900cc00c00d0019003801b0068015000802a00a0007,
  0x2a80520114025001404f0030034000003300b400000b40d835740ac014008a010c02c001804f,
  0xd0000006400000d00190038042007401400000230000023000000900e403300b40d91a7407c,
  0x6400e006c01a005400000f4034000003d006400000d00190038042000002300000230000009,
  0x3d0074000010801d005001900000230000023000000901080000074000010801d0050034,
  0x8c000008c000002403900cc02d036469d01f00aa01480450094005013c00c00d0000010803d,
  0x2400000c402300000230000031002403b006000d00d0019003801b0068015000802a00a0000,
  0x2b0050022804300b0006013c00c006400000c402303b99b90330ff802a804e01340330070050,
  0xf4000008c000008c0000024042005003400000230000023000000900cc02d000002d0360d5d,
  0x100500024000008c000008c00000240460070013010801d0050000008c000008c0000024042,
  0x14000c0108000008c0dd66ec09c01c4033022000d002004f03b0cbe032850b01c403001e4009,
  0x900cc02d0375bbb02700770114088007c008013c0ec34f80ca1c2c07701080790024004,
  0x2400000c402300000230000031002403b006000d00d0019003801b006801500000230000023,
  0x8c000008c00000240420074014006400000c402303b99b90330ff802a804e01340330070050,
  0x2300000230000009010801d0050034000002300000230000009010803d000003d0074000,
  0xd001900380330030025033002d02a802801e401c005404e000002300000230000009010803d,
  0x3b07be027470b013404201e401c00540500000031008c000008c00000c400900ec0180034039,
  0x68015000804300440450108014010401200cc02d03b9a5c01f445b014008a010802f0030050,
  0x19802f0030050037523a02ec06601940790070015013c000007401b0068015000001d000001b,
  0x6c01a005400200ec018003403900d0019003804100e802e03b9f5c01f495b01d008a,
  0x6c01a005400201140420050019000001b00680150000000006c01a0054002000001b0068015,
  0x6c01a0054000000001b00680150008045010803d000003d000001d006c01a00540000074000,
  0x8045010803d000001d006c01a00540000074000006c01a00540020114042005003900d0000,
  0x10801400d0019003801a005400200a80290020028001c000006c01a0054000000001b0068015,
  0x2d0360d5d02b0050022804300b0006013c00c00640000108000000002300000230000009,
  0x74014000004200f4000008c000008c0000024042005003400000230000023000000900cc02d,
  0x13c0ec32f80ca142c07100c007900240040140009000002300000230000009011801c004c042,
  0xf401900000230000023000000900d00190038042000002303759bb027007100cc0880034008,
  0x1400090000031008c000008c00000c400900ec0180034034006400e0068015000003d00d0000,
  0x2300000230000009010801d00500190000031008c0ee66e40cc3fe00aa013804d00cc01c,
  0x9010801d0050034000002300000230000009010803d00000230000023000000900f401d,
  0x1bf0042026c02e01e4021001004f0030025000002300000230000009010803d00000230000023,
  0xb8079008400a013c00003b0bfe032cb0a019802e01e4020001c0500008041004803300b40dd,
  0x540020064000006801500000000068015000803900d0019003804100e802e0374bfc019809b,
  0xa007a0080015003404f000001a0054000000001a005400200e4034000001a0054000000001a,
  0x2b004500e8088007c00e013c00603746fc010809b0070079003c004013c00c00780db37f40b9,
  0x3fec0ba01c801c01e400e001c04f00080420050034006400e00a8028001c02d00a400803697fd
]
private def certB_21_10 : List Nat := [
  0x2c034000004100e802e000003a00b8000010401200640000108000000001d005400000740dd,
  0x2b004500e8088008800f013c0cc00b40aa00a00790070015013800000ac00000d802b0000036,
  0x10c0110114042007401403b0bfe032c98a019801c01e400e001c05000080410048033037443a,
  0x70079003c00a013c0dd48e80bb019806501e401c005404f000002d009400000b40000094008,
  0x5400200b802d00000250020031002403b006000d00e4034006400e010403a0374bfc019809b,
  0x374ffb02e807200700790038007013c00201140420050023000002e00b402500000150000000,
  0x5400200c8024000001500000000054002003c031008c000011404200000000074015000001d,
  0x13c00201140420050031008c0ee66e40cc3fe00aa013804d00cc01c014000900000150000000,
  0xa800700940080064000011404200000000074015000001d0374ffb02e807200700790038007,
  0x48e80bb00a802901e401c005404f03751ba02ec02a008c079007000f013c00000a4028005c006,
  0x13800000a8028001c0290000045010803d000003d0000045010801400a4017001802e00b40dd,
  0x8045010801400b802d00940cc00b40aa0088079007000f01380cc00b40aa00a00790070015,
  0x2a0075017800e0018050000803d000001d005400000740dd3fec0ba01c801c01e400e001c04f,
  0x8045010801400e4034000001500000000054002011404200f4000007401503b84d906b409c,
  0xb40000094008007401500000170000000005c00600740dd3fec0ba01c801c01e400e001c04f,
  0x15000802e00b40000054000000001500080250020045010803d000002e00b4025000002e,
  0x6400e011804200740140070013000801600000150000000005400200b802d00940000054000,
  0x8001700180000080017000000000000280000028001c020005c00600ec0180034034,
  0x800170000000008001700180240000020005c0000000020005c006010000f00640000080017,
  0xcc000010002400000240000040003c00c00d0000000003b006000000ec01800340400090000,
  0x7c008014000600480420000020005c0000000020005c006011404100e800001140410048039,
  0x1040ec34f80ca312c07701a40880088009014000000b802900200ed6ef964b027007701a4088,
  0x375bbb02700770114088007c008013c00600e80dd07e80bb01ac04201e4009001004f0030045,
  0x80017001803900d0019003803a00cc0ec34f80ca1d2c077011408800880090140000,
  0x5c0000000020005c00600f403900d0000008001700000000080017001803d00640000080017,
  0x10801d005003b006000d00d0019003801a00540dd32f007102a80150220010002404f0000020,
  0x26c0210220015004004e0000028001c00000000280000028001c020006c01700180460070013,
  0x6c017000000000000280000028001c020006c01700180000000000001c020006c0170330028,
  0x11801c0000020006c0170000000008001b005c006011801c004c031002401d0000020,
  0x20006c017001803900cc000008001b005c0000000020006c017001800000e40330030023,
  0x6c017001803200900dd536c0b901d007a015004f00d404f003c031008c000008001b005c000,
  0x5c00600b80d9307407c02a807601a402b002c04f00200120108000008001b005c0000000020,
  0x6c0170000000008001b005c006007001301140410000020006c01700000290000029008001b,
  0x8001b005c0000000020006c0170018000008001b005c0000000020006c017001801c0000020,
  0x5c00601180420074014007001300c402303b99b90330ff802a804e013403300700500024000,
  0x22004e013404e03b437e0a2c0b901d007a01b004f01340500000020006c0170000000008001b,
  0x6000d011801c004c0420074014006400001080000074000010801d005003c0330077026c06c,
  0x330028026c0210220015004004e0000028001c00000000280000028001c020006c017001803b,
  0x6c017000000000000280000028001c020006c017001803b00600000000000001c020006c017,
  0x51240cc3fe00aa01c8071015c01c014400f0000020006c0170000000008001b005c0060000020,
  0x8001b005c00600c802303b99b90330ff802a807201c403300700500000009010002403f99bf,
  0x8001b005c00000a4028008001b005c00600a8007009400800f401d0000020006c0170000000,
  0x23000000900a4028008001b005c00600a8007037523a02ec02a00a40790070015013c000,
  0x23000000900a4028008001b005c00600a8000008c000008c0000024020006c0170000023,
  0x700150138000008c000008c0000024020006c01700000230000023000000900a40280000023,
  0x84004013c0ee697582c014009b010807900bc01e014000600cc00c00940cc00b40aa00a0079,
  0x1d009b019807900bc01e0140006010401200cc02d0000020006c01703746fc010809b00b8079,
  0x6c017001804100e802e0000020006c0170374bfc019809b00b8079008400a013c0ee7d75d2c,
  0x1802e0364c1d01f00aa01d806900ac00b013c008004804200f4000008001b005c0000000020,
  0x2a0364b9d01f00aa01d8069009400b013c007008001b005c00000a400000a4020006c017
]
private def certB_21_11 : List Nat := [
  0x1c02e000003a00cc00000e800000cc00c00940080114041033002d02a802801e401c005404e,
  0xa4028000002900a0020006c017001802a0000020006c017000002900a0020006c017001802a,
  0x1e402f00780500018033003002e00940cc00b40aa00a007900700150138000008001b005c000,
  0xe803300b4000008001b005c0dd1bf0042026c02e01e4021001004f03b9a5d60b0050026c042,
  0xac005013c00800300460070013010801d00500340000020006c0170000000008001b005c006,
  0x4803900cc000008001b005c00000a400000a4020006c017001802d036471d01f00aa0148045,
  0x5c0000000020006c0170018045010403a0000020006c0170000000008001b005c0060114041,
  0xf00dd72e80bb01c807101e4052012c04f033007202a807101e4053012004e0034000008001b,
  0x1c7407c02a8052011402b001404f002000c010803d0000020006c0170000000008001b005c006,
  0x94008011404100e801200e40330000020006c01700000290000029008001b005c00600b40d9,
  0x8001b005c00600b802d0094000008001b005c00000a400000a4020006c017001802e00b4000,
  0x20006c0170000000
]
private def certB_21 : List (List Nat) := [
  certB_21_0, certB_21_1, certB_21_2, certB_21_3, certB_21_4, certB_21_5,
  certB_21_6, certB_21_7, certB_21_8, certB_21_9, certB_21_10, certB_21_11
]

private def certB_22_0 : List Nat := [
  0x5003b006400e00800170018016000c04400fc0110100013003c03700c40180034030002c009,
  0x1d009b0150079005c00c013c000007401c006c01a0054000007401c000001b00680150008046,
  0x6974050026c03001e4017003004f000001c006c01a00540000070000006c01a00540020371f5d,
  0x14c030022001b005805003b483e1630053026c0300220018005c050001401b006801500080dc,
  0x68015000001c000001a005400200a0007000001c006c01a0054000007000003b083e027450b,
  0x801603744fc00c009b0058079003c004013c0dd13f0030026c02801e4021001004f000001c,
  0x350810a163c077033803002ec018005c0790024004015000500000000000005011801d005001c,
  0x28008001b005c0060088007007001a00540000374d3c01dc0aa006c0880040009013c130,
  0x1c000000000000140220000020006c01700000280000028008001b005c0060000020006c017,
  0xa000000a0020006c017001801a0058003005400200b00dd296c0b9018807a0150025005c04f,
  0xc01c00540dd0be80bb018803d01e4009001004f03744fc00c009b0058079003c004013c000,
  0x1801a00580dd13f0030026c01601e400f001004f00000280000028008001b005c0060068016,
  0x13c0dc7b7406e026c05401e4017003004f000c000008001b005c00000a000000a0020006c017,
  0x1403b006400e011801d005001c0068015000801603744fc00c009b0058079003c004,
  0x6c01601400ed34f8a8c01dc09b0150088006001701400050000000000000500f403b0064000,
  0x6400e00580030090000008001b005c0000000020006c01700180ec34f809d282c0770150088,
  0x7c000007c00500000220000028000002800880070100013006c01a00540020080017001803b,
  0x4c01b0068015037417a02ec05900c00790024004013c000000001f000001f00140400000000,
  0x2800880070100000000001f000001f001401c0000022000002800000280088007010001c,
  0x2ec05900c00790024004013c000000001f000001f001401a005400200a000700000220000028,
  0x13c0dd13f0030026c02801e4021001004f0000040000001c000004000700130068015037417a,
  0x1403403ec83f03745ca01f0509014c03900c0016014400a0371a5d014009b00c0079005c00c,
  0xc0050005002603b083e027450b014c030022001b0058050033003b026c0300220018005c04e,
  0x13f0030026c01601e400f001004f00000000080017001803d03b427e062c08c01c80980164053,
  0x5c00600ec019003804000700130068015037417a02ec05900c00790024004013c00200580dd,
  0x880000000022001c020006c017000000000000050000022000002800000280088007008001b,
  0x697582c014009b00f007900a401e014000000a000000a0022001c020006c017001803b0064000,
  0x9f818b02300720260059014c030014001400000000000005008001b005c000000000000140ee,
  0x20f809d142c05300c0088006c01601400ed20f858c014c09b00c00880060017014000500f40ed,
  0x1400050000000000000500f403b00640000000000001403b006400e011801d005001c00000ec,
  0x8001b005c0060374dba02b007601bc088006c016013c0ea42f8dcd02b007601bc0880060017,
  0x1402c0364b9d01f00aa01c0063009400b013c00700440400000020006c0170000000,
  0xc0180000000000000500b00220000000000000500b000000000000014022001c04400fc000,
  0xec019003801603744fc00c009b0058079003c004013c0dc677404a026c03001e4017003004f,
  0x1004f033006d02a806201e404a00f404e00000000000005011003f0044040003c01c004c002,
  0x70013003c01a00540ec32f80ca142c07100c0079002400401400dd05e80bb016403001e4009,
  0x33006d02a806201e404a00f404e0000020006c0170000000008001b005c006011003f0044040,
  0x3b4d3e2a30077026c0540220018005c050001403d00000000000005011803d007401400f001c,
  0x8001b005c006011003f00440400070013009000003b0d3e0274a0b01dc054022001b0058050,
  0x8001b005c006011003f033006d02a806201e404a00f404e0000020006c0170000000,
  0x1d806f0220018005c050001403d00000000000005011803d007401400f001c0000020006c017,
  0x18c079012803d013c011010003c00000dd36e80ac01d806f022001b005804f03a90be37340ac,
  0x14804b00e4016013c00a0000020006c0170000000008001b005c006011003f0369ffd02ec070,
  0x220018005c04e001403900cc0db6bf40b9014807a012804500f404f0030034037453802700a9,
  0x7401a00540000074002005002603b083e027450b014c030022001b0058050033003b026c030,
  0x30031006000d00ac0dd156c0b900f807a00c0025005c04f001c0000068015000000200f4000,
  0x680150000000006c01a005400200ec019003802900a0020005c006005800300b402a0020036,
  0xa0000006c01a0054000000001b006801500080dc6974050026c03001e4017003004f000001b,
  0x80dc6974050026c03001e4017003004f000001a0054000000001a005400200ec0190038029,
  0x5c00600fc011003c01603744fc00c009b0058079003c004013c000006801500000000068015
]
private def certB_22_1 : List Nat := [
  0x5c00000a4028000002900a0020005c00600e002c0000020005c00000a4028000002900a0020,
  0x1402900a0020006c017001801a00540dd05e80bb016403001e4009001004f00080240000020,
  0x11803f00e4016013c00a00000000000005008001b005c0000000000001402900a00000000000,
  0x22e80ac011803f022001b005804f033003b026c0300220018005c04e0014033037453802700a9,
  0x26c01601e400f001004f000002900a000000a402800800170018016000c02d00a800800980dd,
  0xb4025000003900d00000068015000000200ec019000003b00e4034006400e00580dd13f0030,
  0x5400003a0d5e03305db014008a00c00170018050000803b006400000ec03900d0019003800f,
  0x12809b00c0079005c00c013c0030060000005c00000a000000a00170018024000003900d0000,
  0x5011003f004401c0008040004c00f00580dd13f0030026c01601e400f001004f03719dd,
  0x280000028008001b005c006011003f004401c00680150000000000000500e002c0000000,
  0x68015000803c0000020006c01700000280000028008001b005c00600e002c0000020006c017,
  0xc0088006001701400050000020006c01700000280000028008001b005c00600ec019003801c,
  0x1e4009001004f000802400000ec20f809d142c05300c0088006c01601400ed20f858c014c09b,
  0x5c05000140000000000001402d00a800800d800c00ec019003801a00540dd05e80bb0164030,
  0xa0020006c01700180dd22e80ac011803f022001b005804f03a90be23340ac011803f0220018,
  0x22001b005805003b483e1630053026c0300220018005c0500014000008001b005c00000a0000,
  0xfc0110100013003c023000004000f000000f001c0000040007001303b083e027450b014c030,
  0x7c000007c005006c01a0054002011801400800170018016000c03700c000b00c40180034044,
  0x13c000000001f000001f001401d007001b00680150000000007c000007c005007401c0000000,
  0xa0007000001c006c01a00540000070000006c01a00540020371f5d01d009b0150079005c00c,
  0x3c004013c0dd19f003c026c02801e4021001004f000001c0068015000001c000001a0054002,
  0x1500880060017014000500000000000005011801d005001c0008016037467c00f009b0058079,
  0x50088007007001a00540000374d3c01dc0aa006c0880040009013c0ed34f8a8c01dc09b,
  0xc022001c000000000000140220000020006c01700000280000028008001b005c0060000000,
  0xfc034009400e0140000007001b0068015000001c000001b0068015000802800800170018016,
  0x5c00600b402a0020036003002b0374f9802ec049026403e0094011013c0e91a780cc136009b,
  0x220018005c0500014000005c00000a4028000001c006c015000001c000001b005400200a4028,
  0x70015000001c000001500080dd22e80ac011803f022001b005804f03a90be23340ac011803f,
  0x5c006008800700dc030000001a00580dd27f0054026c01601e400f002804f000001a0058003,
  0x5800300700ec27f80cb2628054005807900380070140000008001a0058003006c0150008028,
  0x27f0054026c01601e400f002804f00000200068016000c01c006c015000002000580000000020,
  0x5400000700020080016037513a02ec024008c079005800f013c003005c000008001a00580dd,
  0xa0000007001b00540000070000006c015000802900a0017001802a002002b000001c006c01a,
  0x2000580cc009c0aa0088079005800f0138003005c0000070015000001c00000150008029,
  0x25033002e026c027022001b005804e001402d037523a02ec042010407900b8027013c00c,
  0x27f80cb2628054005807900380070140000000001f000001f001401a0058003005400200ac022,
  0x1f000001f001401a00580030070015000000000580000000016000c046007401400700ec,
  0xc000b00ec019003801800000000000005006801603749fc015009b0058079003c00a013c000,
  0xf402000180510008000007001b0068015000001c000001b00680150008020005c0060058003,
  0x37467c00f009b0058079003c004013c000007001a005400000700f8337c0dc1a74659026c04a,
  0x880070000020006c0170000000008001b005c006007001a00540000000000001401c0008016,
  0xac000007001b00540000070002005c000007001b00540000070000006c0150008028005c006,
  0x5c0500014000005c00000a0000007001b00540000070000006c0150008028005c00600d800c,
  0x1c000001500080dd22e80ac011803f022001b005804f03a90be23340ac011803f0220018,
  0x580790038007014000000ac022000002b0000022001c01a0058003005400200c00000070015,
  0x160000000005800300f400000580000000016000c046007401400700ec27f80cb2628054,
  0x3749fc015009b0058079003c00a013c00000ac022000002b0000022001c01a00580030070015,
  0x42f88cd02b0052012c088006001701400050000020006c0170000000008001b005c0060068016,
  0x700000054002010803e00400460050034009800a03748ba02b0052012c088006c016013c0ea,
  0xc000b00f4000007401c0054000007401c0000015000804200d4027000001d0070015000001d
]
private def certB_22_2 : List Nat := [
  0xb402a0020036003002b036469d01f00aa013003f0094005013c007002c03100000300000000,
  0xfc04e0375cba02ec04e0134079011803f013c00e0000017000002900a000000a4028005c006,
  0x22001b005804f03a90be23340ac011803f0220018005c0500014039033005102a804c01e4046,
  0x140000008001a0058003006c0150008028005c006008800700dc03000000dd22e80ac011803f,
  0xc01c006c015000002000580000000020005800300700ec27f80cb262805400580790038007,
  0x5800f013c003005c000008001a00580dd27f0054026c01601e400f002804f00000200068016,
  0xa0017001802a002002b000001c006c01a005400000700020080016037513a02ec024008c079,
  0x5c0000070015000001c0000015000802900a0000007001b00540000070000006c0150008029,
  0x1c00000150008025033002e026c027022001b005804e0014000007001b00540000070002,
  0x27f80cb26280540058079003800701400000068016000c0460050015000802b00880000070015,
  0x1600000000058003011801d005001c00000e835780cc2b6c0740228054005c00601400ec,
  0x580dd27f0054026c01601e400f002804f0000000007c000007c0050068016000c01c0054000,
  0x1e80540094017013c00700e00dd516c0b9018807a015003d00d404f002c0000000000001401a,
  0xa4028000002900a0017001802e00b402a002003a00d800c010c01200b002b0374a5b02e4062,
  0x36e80ac01a8063022001b005804f03a90be37340ac01a80630220018005c0500014000005c000,
  0x70015000001c0000015000803500980cc017c09b015008800d8035013800a010402700400dd,
  0x7b7406e026c05401e4017003004f000c03c00600dd516c0b901b807a015004900d404f0034000,
  0xec01900380460074014007001a005400200580ec31f809d282c06e0150079005800f01400dc,
  0x220018005c0500014000008001b005c0000000020006c01700180000000000001403f004403d,
  0xec0190038042009c01003b0d3e0274a0b01dc054022001b005805003b4d3e2a30077026c054,
  0x10001300a0022001c020005c006005800300dc030002c031006000d00c8024000003d000003d,
  0x1401c006c01a0054000000001f000001f001401c0000000007c000007c005006c01a0054002,
  0x1f001401c006c01a0054000000001f000001f001401b00680150008000000001f000001f,
  0x9400b013c0dd0be80bb018803d01e4009001004f000001b006801500080110100000000001f,
  0x3741fa02ec06500f00790024004013c000006c01a0054002011003f0364b9d01f00aa01c0063,
  0x1401c0000000007c000007c005006c01a0054002010001300a80290020028000001b0068015,
  0x184026001804f000803f0044000000001f000001f001401c006c01a0054000000001f000001f,
  0x11003f00b000000b0011010000000fc02c000002c000001c006c01a00540d833740ac01b808a,
  0x6c0160138005000001b006801503741fa02ec06500f00790024004013c000006c01a0054002,
  0x38022000001b00680150000000006c01a005400200b400000d800c00940cc00b809b009c088,
  0xa400c0140000007001b0068015000001c000001b00680150008044010001300fc01100ec019,
  0xf00790024004013c000006c01a00540020110040004c03f00b00ee7b7007d256c06e0228060,
  0x697007d116c050022803c00a400c014000001100400000000007001b006801503741fa02ec065,
  0x3b083e027468b014c03c022002d00a005003b483e1c30053026c03c022002a00a405000200ee,
  0x54002011003f0044040004c02a00a400800a0007000001b00680150000000006c01a0054002,
  0xec019000003b006400e000004400fc02c000002c000001c0068015000001c000001a,
  0x1004f0028025033002e026c027022001b005804e001400000b400000d802d00000360030040,
  0x1e400f001004f037467c00f009b00a00790084004013c00000980dd15f0036026c02e01e4021,
  0x14400500000000000005011801d005004400fc011010001c004c00200580dd19f003c026c016,
  0x1004f00000dd34f007702a801b0220010002404f03f0d3f2a380ad26e007702640180044009,
  0x1c403c01e4009001005003741fa02ec06500f00790024004013c0dd0be80bb018803d01e4009,
  0x188025004404f00000000000005011003f0044022001c0400070013006801503b0cbe032868b,
  0x1402900a0020006c017001802a00200000000000001404400fc0dd3e600bb01b4099,
  0x280000028008001b005c00600000000000005008001b005c0000000000001402900a0000,
  0x7401400700000000000001404400fc02c00000000000005011003f00440220000020006c017,
  0x20006c017001803d00ec0190000020006c0170000000008001b005c00600ec0190038046,
  0x26c07601bc039005805003a90be37340ac01d806f022003600d40500028000008001b005c000,
  0x9400b013c0070044040000003d00d000000f403b006400000ec034006400e03b0dbe03205c9,
  0x1c04400fc000008001b005c00000a000000a0020006c017001802c0364b9d01f00aa01c0063,
  0x500b00220000020006c01700000280000028008001b005c00600b000000000000014022
]
private def certB_22_3 : List Nat := [
  0x1b00680150008040004c03b006400e00d800c00a0020005c006005800300880070000000,
  0x540000070000006c01a0054002010001300ec01900000400000000007001b0068015000001c,
  0xfc08800600170140005036469d01f00aa01480450094005013c0000100000000001c006c01a,
  0x1b00680150008033009800a03748ba02b004600fc088006c016013c0ea42f88cd02b0046,
  0x2ec049026403e0094011013c0e91a780cc136009b00fc034009400e0140000006c01a0054000,
  0x70000006c015000802900a00170018044010001300fc01100b402a0020036003002b0374f98,
  0xb801200e002c033006e026c061022004900f804e0000017000002900a0000007001b0054000,
  0x2900a000000a4028005c00600e802e0000017000002900a000000a4028005c006010c03a,
  0xa0000011004000000000110040004c02900a0017001803f00e002c000001b00540000008017,
  0xfc088006001701400050000044010000000000440100013005c00000580000000016000c029,
  0x1e404600fc0500040033009800a03748ba02b004600fc088006c016013c0ea42f88cd02b0046,
  0x15000802d009400000580000000016000c02d00a800800d402703b50be23280bb0168059,
  0x8001a0058003006c0150008028005c00600880070110040004c03f004403700c00000054000,
  0x6c015000002000580000000020005800300700ec2df80cb2628060005807900380070140000,
  0x13c003005c000008001a00580dd2df0060026c01601e400f002804f00000200068016000c01c,
  0x1802a002002b000001c006c01a005400000700020080016037513a02ec024008c079005800f,
  0x70015000001c0000015000802900a0000007001b00540000070000006c015000802900a0017,
  0x2ec042010407900b8027013c00c000002000580cc009c0aa0088079005800f0138003005c000,
  0x1401a0058003005400200ac0220000025033002e026c027022001b005804e001402d037523a,
  0x16000c046007401400700ec2df80cb2628060005807900380070140000000001f000001f,
  0x18009b0058079003c00a013c000000001f000001f001401a0058003007001500000000058000,
  0x10001300fc03803b545e4d6c0b901b807a018004901040500000000000000500680160374b7c,
  0x3dec0ba01b001601e400e001c04f00000200068016000c01b005400200a00170018022001c044,
  0x8001a005800000000200068016000c01c006c015000002000580000000020005800300700dd,
  0x2ec0650264024008c009013c0020080016037513a02ec024008c079005800f013c003005c000,
  0x540000070000006c015000802900a0017001802a002002c00ac000007001b00680150374b38,
  0x9c0aa0088079005800f0138003005c0000070015000001c0000015000802900a0000007001b,
  0x1c00540000070000005400200940cc00b809b009c088006c0160138005000002000580cc,
  0x3750fb02e806c00a00790080007013c000008001b005c0060068016000c015000802c00ac022,
  0x70015000000000580000000016000c046007401400700dd3dec0ba01b001601e400e001c04f,
  0x5c0000000020006c017001801a0058000000001f00140000000020006c017001801a0058003,
  0x70015000002c00ac022000002c00ac0000088007005400200ec01900380460050000008001b,
  0x5400200f403b00640000000000001401a00580000000000007c000007c0050068016000c01d,
  0xb002b0000022001c01d007001503b84d906b409c02a006f016000e0018050000001a0058003,
  0x42f8dcd02b007601bc08800600170140005000002c00ac022000001a0058000000001a0058003,
  0x980ea42f8dcd02b007601bc08800d8035014000a0374dba02b007601bc088006c016013c0ea,
  0x58003006c0150008028005c00600880070110040000002c00ac022000002c00ac0000088007,
  0x5800000000200068016000c00c006c01500000200058000000002000580030000000008001a,
  0x8c009013c0020080016037513a02ec024008c079005800f013c003005c0000000000008001a,
  0x1b005400200a4028005c00600a800800b002b000001b00680150374b3802ec0650264024,
  0x33002702a802201e4016003c04e000c01700000150000000005400200a4028000001b0054000,
  0xb002b0088000005400000000150008025033002e026c027022001b005804e00140000080016,
  0x580000000016000c01d0050000000001f0014000000001f000001f001401a00580030054002,
  0x58000000001f00140000000000007c000007c005008001b005c0060068016000c0150000000,
  0x11003f0044030002c040004c03b006400e0060000008001b005c0000000020006c017001801a,
  0x2b004a022803d0098006013c002000001c0068015000001c000001a005400200880070058003,
  0x677007d116c04a022803c00a400c0140000000001f000001f001401c0068015000001c0360cdd,
  0x5c006007001a00540000000000001401c0008016037467c00f009b0058079003c004013c0ee,
  0x880070054002011003f033006d02a806201e404a00f404e0000020006c0170000000008001b,
  0x1804f05504d9048c20f03440f801b00db019409c012803c00d000e0018056000001a0058003
]
private def certB_22_4 : List Nat := [
  0x1e4009001004f03e0cdf037055d116c04a022803c00a400601440d833740ac012808a00f4026,
  0x300500000000007c000007c00500b000000880070068016000c01c00540dd07e80bb019403c,
  0x22001c01a00580dd19f003c026c01601e400f001004f03b99dc01f445b012808a00f0029,
  0x68015000001c000001b0068015000802800800170018016000c022001c00000b0022000002c,
  0x6801500000000000005007000200580e91a780cc136009b00fc034009400e0140000007001b,
  0x54002011003f004402d00a800800d800c00ac000008001b005c00000a0020006c017001801c,
  0x54002011003f00e002c000001c00540000070000005400200e002c000001c00540000070000,
  0xfc088006c016013c0ea42f88cd02b004600fc08800600170140005000001c00540000070000,
  0xa00170018022001c04400fc01100c000000580000000016000c033009800a03748ba02b0046,
  0x1802a002002b000001c006c015000001c0008017000001c006c015000001c000001b0054002,
  0x6c015000001c0008017000002900a0000007001b00540000070000006c015000802900a0017,
  0x374b7c018009b0058079003c00a013c0000068016000c01c005400000700000054002000001c,
  0x700ec2df80cb26280600058079003800701400000068016000c015000802b00880000068016,
  0x580dd2df0060026c01601e400f002804f000001a00580030070015000001600000000058003,
  0x1e400e001c04f00000200068016000c01b005400200a00170018022001c04400fc038000001a,
  0x374b3802ec0650264024008c009013c002005c000007001b005400000700dd3dec0ba01b0016,
  0x1c006c015000001c000001b005400200a4028005c00600a800800b002b000001c006c015,
  0x540000070002005c00000a000000a00170018000007001b00540000070002005c00000a4028,
  0x700dd3dec0ba01b001601e400e001c04f000001a0058003005400200b002b0088000007001b,
  0xf000000680160000000000001f000001f001401a00580030070015000001600000000058003,
  0x7c000007c0050000000007c000007c005008001b005c0060068016000c015000804600f4014,
  0x8001b005c0060068016000c01d007001503b84d906b409c02a006f016000e00180500000000,
  0x1b005c000000001b005c006007c0050000000007c000007c0050000000007c000007c005,
  0x22000002800000280088007008001b005c0060068016000001b005c000000001b005c006,
  0x22003600d4050002803d000000000880000000022001c0000014020006c01700000000000005,
  0x1bc0880060017014000503b0dbe03205c9026c07601bc039005805003a90be37340ac01d806f,
  0x8016000c04200d402700400260374dba02b007601bc088006c016013c0ea42f8dcd02b0076,
  0x7ff40bb01c006301e404a00f404f002c011010003c00000160000000007001a00540000068015,
  0x2005003a469e03304d8026c03f00d00250038050000001a00580030054002008800700e00da,
  0x18036003002c00ac0d92e7407c02a8070018c025002c04f03b879c02746a901ec07100fc025,
  0x22001b005804f03a90be23340ac011803f0220018005c0500014000005c00000a000000a0017,
  0x1e400f001004f000001a00580030088007005400200c000b011003f00000dd22e80ac011803f,
  0x157445b012808a00f002900180510360cdd02b004a022803d0098006013c0dd19f003c026c016,
  0x7c00500b000000880070068016000c01503741fa02ec06500f00790024004013c0f8337c0dc,
  0x19f003c026c01601e400f001004f03b99dc01f445b012808a00f002900300500000000007c000,
  0x5400200a00170018022001c038000002c00880000000000001402c0000022001c01a00580dd,
  0x26402200240080158002005c000006c01503b879c02746a901ec07100fc0250020050000001b,
  0xa4028005c00600a800800b002b000001b00541541e880e308c008101c40ed019403f02ec024,
  0x58003000001b00540dd32f007102a80270220022002404f0008017000002900a0000,
  0x8001a0058003006c0150000000006c0150008028005c006008800700e00300000016,
  0xa800800b002b000001b00540dd2ce00bb01940990090023002404f000801700000200068016,
  0x9c0880088009013c002005c00000a4028000001b0054000000001b005400200a4028005c006,
  0x8020005c006005800300b002b008800000580000000016000c000006c0150374cbc01c40aa,
  0x8001700180160000015000000000540020000000006c01a0054000000001b0068015,
  0x23340ac014804b0220018005c05000140340330052026c04b022003900d004e00280000080017,
  0x42f88ca02ec05a0164079014804b014001000980dd22e80ac014804b022001b005804f03a90be,
  0x1d007001a0054000007401c000001a005400200580030118040004c0420050035009c0ed,
  0x10803d0375cba02ec07201c4079014804b013c000007401c0068015000001d00700020058000,
  0x220045010004e00000150000000005400200d80db6bf40b9014807a012804500f404f002c00c,
  0x13c007002c040004c031000001500000000054002011404100e801200e40330330052026c04b
]
private def certB_22_5 : List Nat := [
  0x802900a0017001804400fc01100b402a0020036003002b036469d01f00aa013003f0094005,
  0xa000000a4028005c00600e002c0000017000002900a0000007001b00540000070000006c015,
  0x11803f013c00e0000017000002900a000000a4028005c006011003f00e002c00000170000029,
  0x11803f0220018005c0500014039033005102a804c01e404600fc04e0375cba02ec04e0134079,
  0xe002c000003800b0000011003f00440dd22e80ac011803f022001b005804f03a90be23340ac,
  0x64000006400e006c0150008028005c0060088007011003f004403700c0000011003f,
  0x58079003c00a013c000008001a0058003007001b0054000008001600000000080016000c01c,
  0x802000580dd44e80bb009002301e4016003c04f000c017000002000680160374b7c018009b,
  0x6c015000001c000001b005400200a4028005c00600a800800ac000007001b0068015000001c,
  0x802900a0000008001a00580dd2df0060026c01601e400f002804f00000200068016000c01c,
  0x138005000002000580cc009c0aa0088079005800f0138003005c0000070015000001c0000015,
  0x58003005400200ac022000001c00540000070000005400200940cc00b809b009c088006c016,
  0xc046007401400700ec2df80cb2628060005807900380070140000000001f000001f001401a,
  0x26c02801e4021002804f0000020006c017001801a00580030070015000000000580000000016,
  0x1c04400fc0380000000000000500680160374b7c018009b0058079003c00a013c0dd2df0060,
  0x580790038007013c000000001f000001f00140200068016000c01b005400200a00170018022,
  0x200068016000c012007001b0054000008001600000000080016000c01c0374f7b02e806c,
  0x13c0020080016037513a02ec024008c079005800f013c003005c0000000000008001a0058000,
  0x802900a0017001802a002002c00ac000007001b00680150374b3802ec0650264024008c009,
  0x138003005c0000070015000001c0000015000802900a0000007001b00540000070000006c015,
  0x5400200940cc00b809b009c088006c0160138005000002000580cc009c0aa0088079005800f,
  0x7c000007c005008001b005c0060068016000c015000802c00ac022000001c00540000070000,
  0x5001c0374f7b02e806c00580790038007013c0dd43ec0ba01b002801e4020001c04f0000000,
  0x6c017001801a00580030070015000001600000000058003000001600000000058003011801d,
  0x6c0170000000008001b005c00600680160000000007c0050000000000001f000001f0014020,
  0x3002a002003800b001100ac0d91a7407c02a804c00fc025001404f001c00b010003c0000020,
  0x23340ac011803f0220018005c050001402d0000017000002900a000000a4028005c00600d802d,
  0x7c008013c000006c0150008028005c00600000dd22e80ac011803f022001b005804f03a90be,
  0xd802d003002a002004400fc03800b0000005c00000a0000006c0150375b3b027007100fc088,
  0x3a90be23340ac011803f0220018005c050001402d0000017000002900a000000a4028005c006,
  0x5400200940cc00b809b009c088006c016013800500000dd22e80ac011803f022001b005804f,
  0xc006c0150008028005c0060088007011003f00e001100dc03000000150000000,
  0x580000000000007c000007c005008001a0058003006c0150000020005800000000200058003,
  0x264024008c009013c0020080016037513a02ec024008c079005800f013c003005c000008001a,
  0x2d000002d000000c00a4028005c00600a800800b002b000001b00680150374b3802ec065,
  0x140000080016033002702a802201e4016003c04e000c01700000150000000005400200a4028,
  0x58003005400200b002b0088000005400000000150008025033002e026c027022001b005804e,
  0x5800300740140000000007c0050000000000001f000001f0014020006c017001801a,
  0x7c000007c005008001b005c0060068016000c0150000016000000000580030000016,
  0x20006c017000000000000000014020006c017001801a0058000000001f0014000
]
private def certB_22 : List (List Nat) := [
  certB_22_0, certB_22_1, certB_22_2, certB_22_3, certB_22_4, certB_22_5
]


/-! ### Pure-kernel certificate verification for Chirotopes `T₁` and `T₂` -/

private def detPosANat (i j : Nat) : Bool :=
  if h1 : i < 8 then
    if h2 : j < 8 then StepList.detPosEightA ⟨i, h1⟩ ⟨j, h2⟩ else false
  else false

private def detPosBNat (i j : Nat) : Bool :=
  if h1 : i < 8 then
    if h2 : j < 8 then StepList.detPosEightB ⟨i, h1⟩ ⟨j, h2⟩ else false
  else false

private lemma detPosANat_irrefl : ∀ i : Fin 8, detPosANat i.val i.val = false := by decide
private lemma detPosANat_tot :
    ∀ i j : Fin 8, i ≠ j → detPosANat i.val j.val = true ∨ detPosANat j.val i.val = true := by
  decide
private lemma detPosBNat_irrefl : ∀ i : Fin 8, detPosBNat i.val i.val = false := by decide
private lemma detPosBNat_tot :
    ∀ i j : Fin 8, i ≠ j → detPosBNat i.val j.val = true ∨ detPosBNat j.val i.val = true := by
  decide

private lemma hpMetaA_ok : hpMetaCheck detPosANat hpSpecA = true := by decide
private lemma triMetaA_ok : triMidCheck detPosANat triListA triEdgeA = true := by decide
private lemma crMetaA_ok : crMetaCheck detPosANat triListA crListA crInfoA = true := by decide
set_option maxRecDepth 2000 in
private lemma pluckMetaA_ok :
    pluckMetaCheck detPosANat pluckQuadA pluckInfoA = true := by decide
set_option maxRecDepth 4000 in
private lemma forbMetaA_ok : forbMetaCheck forbMaskA triEdgeA pluckInfoA = true := by decide
set_option maxRecDepth 4000 in
private lemma lenA_ok : survPackedValA.flatten.length = 1292 := by
  rw [List.length_flatten]; decide
set_option maxRecDepth 4000 in
private lemma allMaskA_ok : allMaskA = (1 <<< 1292) - 1 := by decide

private lemma survPackedA_eq :
    survPackedValA = pairs21.map fun ab =>
      ((blockCycles8 ab).filter fun c => !isElimHP detPosANat hpSpecA c).map pack8 := by
  decide

set_option maxRecDepth 4000 in
private lemma triMasksA_lo_ok :
    (List.range 10).all (fun t => (List.range 3).all fun m =>
      triMaskA t m == maskOfPacked survPackedValA fun c =>
        let (a, b, d) := triListA.getD t (0, 0, 0)
        if m == 0 then !isBadMidP c b a d
        else if m == 1 then !isBadMidP c a b d
        else !isBadMidP c a d b) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma triMasksA_hi_ok :
    (List.range 10).all (fun t0 => let t := t0 + 10
      (List.range 3).all fun m =>
        triMaskA t m == maskOfPacked survPackedValA fun c =>
          let (a, b, d) := triListA.getD t (0, 0, 0)
          if m == 0 then !isBadMidP c b a d
          else if m == 1 then !isBadMidP c a b d
          else !isBadMidP c a d b) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma crMasksA_lo_ok :
    (List.range 25).all (fun r =>
      crMaskA r == maskOfPacked survPackedValA fun c =>
        let (_, _, _, _, u, v, wL, wR) := crListA.getD r (0, 0, 0, 0, 0, 0, 0, 0)
        !isCR4P c wL u v wR) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma crMasksA_hi_ok :
    (List.range 25).all (fun r0 => let r := r0 + 25
      crMaskA r == maskOfPacked survPackedValA fun c =>
        let (_, _, _, _, u, v, wL, wR) := crListA.getD r (0, 0, 0, 0, 0, 0, 0, 0)
        !isCR4P c wL u v wR) = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certA_0_ok :
    (checkTree triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA 200
      (allMaskA &&& triMaskA 0 0) (forbMaskA 0 0) 1 ⟨0, 0, [], certA_0⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certA_1_ok :
    (checkTree triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA 200
      (allMaskA &&& triMaskA 0 1) (forbMaskA 0 1) 2 ⟨0, 0, [], certA_1⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certA_20_ok :
    (checkTree triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA 200
      (allMaskA &&& triMaskA 0 2 &&& triMaskA rootT2A 0) (forbMaskA 0 2 ||| forbMaskA rootT2A 0)
      (4 ||| 1 <<< (3 * rootT2A)) ⟨0, 0, [], certA_20⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certA_21_ok :
    (checkTree triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA 200
      (allMaskA &&& triMaskA 0 2 &&& triMaskA rootT2A 1) (forbMaskA 0 2 ||| forbMaskA rootT2A 1)
      (4 ||| 1 <<< (3 * rootT2A + 1)) ⟨0, 0, [], certA_21⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certA_22_ok :
    (checkTree triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA 200
      (allMaskA &&& triMaskA 0 2 &&& triMaskA rootT2A 2) (forbMaskA 0 2 ||| forbMaskA rootT2A 2)
      (4 ||| 1 <<< (3 * rootT2A + 2)) ⟨0, 0, [], certA_22⟩).isSome = true := by
  decide

private lemma hpMetaB_ok : hpMetaCheck detPosBNat hpSpecB = true := by decide
private lemma triMetaB_ok : triMidCheck detPosBNat triListB triEdgeB = true := by decide
private lemma crMetaB_ok : crMetaCheck detPosBNat triListB crListB crInfoB = true := by decide
set_option maxRecDepth 2000 in
private lemma pluckMetaB_ok :
    pluckMetaCheck detPosBNat pluckQuadB pluckInfoB = true := by decide
set_option maxRecDepth 4000 in
private lemma forbMetaB_ok : forbMetaCheck forbMaskB triEdgeB pluckInfoB = true := by decide
set_option maxRecDepth 4000 in
private lemma lenB_ok : survPackedValB.flatten.length = 1284 := by
  rw [List.length_flatten]; decide
set_option maxRecDepth 4000 in
private lemma allMaskB_ok : allMaskB = (1 <<< 1284) - 1 := by decide

private lemma survPackedB_eq :
    survPackedValB = pairs21.map fun ab =>
      ((blockCycles8 ab).filter fun c => !isElimHP detPosBNat hpSpecB c).map pack8 := by
  decide

set_option maxRecDepth 4000 in
private lemma triMasksB_lo_ok :
    (List.range 10).all (fun t => (List.range 3).all fun m =>
      triMaskB t m == maskOfPacked survPackedValB fun c =>
        let (a, b, d) := triListB.getD t (0, 0, 0)
        if m == 0 then !isBadMidP c b a d
        else if m == 1 then !isBadMidP c a b d
        else !isBadMidP c a d b) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma triMasksB_hi_ok :
    (List.range 10).all (fun t0 => let t := t0 + 10
      (List.range 3).all fun m =>
        triMaskB t m == maskOfPacked survPackedValB fun c =>
          let (a, b, d) := triListB.getD t (0, 0, 0)
          if m == 0 then !isBadMidP c b a d
          else if m == 1 then !isBadMidP c a b d
          else !isBadMidP c a d b) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma crMasksB_lo_ok :
    (List.range 25).all (fun r =>
      crMaskB r == maskOfPacked survPackedValB fun c =>
        let (_, _, _, _, u, v, wL, wR) := crListB.getD r (0, 0, 0, 0, 0, 0, 0, 0)
        !isCR4P c wL u v wR) = true := by
  decide

set_option maxRecDepth 4000 in
private lemma crMasksB_hi_ok :
    (List.range 25).all (fun r0 => let r := r0 + 25
      crMaskB r == maskOfPacked survPackedValB fun c =>
        let (_, _, _, _, u, v, wL, wR) := crListB.getD r (0, 0, 0, 0, 0, 0, 0, 0)
        !isCR4P c wL u v wR) = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certB_0_ok :
    (checkTree triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB 200
      (allMaskB &&& triMaskB 0 0) (forbMaskB 0 0) 1 ⟨0, 0, [], certB_0⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certB_1_ok :
    (checkTree triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB 200
      (allMaskB &&& triMaskB 0 1) (forbMaskB 0 1) 2 ⟨0, 0, [], certB_1⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certB_20_ok :
    (checkTree triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB 200
      (allMaskB &&& triMaskB 0 2 &&& triMaskB rootT2B 0) (forbMaskB 0 2 ||| forbMaskB rootT2B 0)
      (4 ||| 1 <<< (3 * rootT2B)) ⟨0, 0, [], certB_20⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certB_21_ok :
    (checkTree triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB 200
      (allMaskB &&& triMaskB 0 2 &&& triMaskB rootT2B 1) (forbMaskB 0 2 ||| forbMaskB rootT2B 1)
      (4 ||| 1 <<< (3 * rootT2B + 1)) ⟨0, 0, [], certB_21⟩).isSome = true := by
  decide

set_option maxRecDepth 2000 in
private lemma certB_22_ok :
    (checkTree triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB 200
      (allMaskB &&& triMaskB 0 2 &&& triMaskB rootT2B 2) (forbMaskB 0 2 ||| forbMaskB rootT2B 2)
      (4 ||| 1 <<< (3 * rootT2B + 2)) ⟨0, 0, [], certB_22⟩).isSome = true := by
  decide

set_option maxRecDepth 4000 in
private lemma treatProb_le_two_sevenths_of_isChirotopeEightA {s : StepList 8}
    (h : s.IsChirotopeEightA)
    (hdist : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i) (s.steps j)| ≠ |det2 (s.steps k) (s.steps l)|) :
    s.treatProb ≤ 2 / 7 := by
  refine treatProb_le_two_sevenths_of_cert (N := 1292) (by omega)
    hpSpecA triListA crListA pluckQuadA survPackedValA allMaskA
    triMaskA crMaskA forbMaskA crInfoA triEdgeA pluckInfoA rootT2A
    certA_0 certA_1 certA_20 certA_21 certA_22
    (fun i j hij => h i j (by simpa [detPosANat, i.isLt, j.isLt] using hij))
    detPosANat_irrefl detPosANat_tot hdist
    hpMetaA_ok survPackedA_eq lenA_ok allMaskA_ok
    triMetaA_ok crMetaA_ok pluckMetaA_ok forbMetaA_ok
    (fun t ht m hm => by
      by_cases h10 : t < 10
      · have h1 := List.all_eq_true.mp triMasksA_lo_ok t (List.mem_range.mpr h10)
        exact beq_iff_eq.mp (List.all_eq_true.mp h1 m (List.mem_range.mpr hm))
      · have hsub : t - 10 + 10 = t := by omega
        rw [← hsub]
        have h1 := List.all_eq_true.mp triMasksA_hi_ok (t - 10) (List.mem_range.mpr (by omega))
        exact beq_iff_eq.mp (List.all_eq_true.mp h1 m (List.mem_range.mpr hm)))
    (fun r hr => by
      by_cases h25 : r < 25
      · exact beq_iff_eq.mp (List.all_eq_true.mp crMasksA_lo_ok r (List.mem_range.mpr h25))
      · have hsub : r - 25 + 25 = r := by omega
        rw [← hsub]
        exact beq_iff_eq.mp
          (List.all_eq_true.mp crMasksA_hi_ok (r - 25) (List.mem_range.mpr (by omega))))
    (by decide) certA_0_ok certA_1_ok certA_20_ok certA_21_ok certA_22_ok

set_option maxRecDepth 4000 in
private lemma treatProb_le_two_sevenths_of_isChirotopeEightB {s : StepList 8}
    (h : s.IsChirotopeEightB)
    (hdist : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i) (s.steps j)| ≠ |det2 (s.steps k) (s.steps l)|) :
    s.treatProb ≤ 2 / 7 := by
  refine treatProb_le_two_sevenths_of_cert (N := 1284) (by omega)
    hpSpecB triListB crListB pluckQuadB survPackedValB allMaskB
    triMaskB crMaskB forbMaskB crInfoB triEdgeB pluckInfoB rootT2B
    certB_0 certB_1 certB_20 certB_21 certB_22
    (fun i j hij => h i j (by simpa [detPosBNat, i.isLt, j.isLt] using hij))
    detPosBNat_irrefl detPosBNat_tot hdist
    hpMetaB_ok survPackedB_eq lenB_ok allMaskB_ok
    triMetaB_ok crMetaB_ok pluckMetaB_ok forbMetaB_ok
    (fun t ht m hm => by
      by_cases h10 : t < 10
      · have h1 := List.all_eq_true.mp triMasksB_lo_ok t (List.mem_range.mpr h10)
        exact beq_iff_eq.mp (List.all_eq_true.mp h1 m (List.mem_range.mpr hm))
      · have hsub : t - 10 + 10 = t := by omega
        rw [← hsub]
        have h1 := List.all_eq_true.mp triMasksB_hi_ok (t - 10) (List.mem_range.mpr (by omega))
        exact beq_iff_eq.mp (List.all_eq_true.mp h1 m (List.mem_range.mpr hm)))
    (fun r hr => by
      by_cases h25 : r < 25
      · exact beq_iff_eq.mp (List.all_eq_true.mp crMasksB_lo_ok r (List.mem_range.mpr h25))
      · have hsub : r - 25 + 25 = r := by omega
        rw [← hsub]
        exact beq_iff_eq.mp
          (List.all_eq_true.mp crMasksB_hi_ok (r - 25) (List.mem_range.mpr (by omega))))
    (by decide) certB_0_ok certB_1_ok certB_20_ok certB_21_ok certB_22_ok

private lemma dist_relabel8 {s : StepList 8} (σ : Equiv.Perm (Fin 8))
    (hdist : ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 (s.steps i) (s.steps j)| ≠ |det2 (s.steps k) (s.steps l)|) :
    ∀ i j k l : Fin 8, i < j → k < l → (i, j) ≠ (k, l) →
      |det2 ((s.relabel σ).steps i) ((s.relabel σ).steps j)| ≠
        |det2 ((s.relabel σ).steps k) ((s.relabel σ).steps l)| := by
  intro i j k l hij hkl hne
  change |det2 (s.steps (σ i)) (s.steps (σ j))| ≠ |det2 (s.steps (σ k)) (s.steps (σ l))|
  have hab : σ i ≠ σ j := fun h => ne_of_lt hij (σ.injective h)
  have hcd : σ k ≠ σ l := fun h => ne_of_lt hkl (σ.injective h)
  have hmin1 : min (σ i) (σ j) < max (σ i) (σ j) := by
    rcases lt_or_gt_of_ne hab with h | h <;> simp [h.le, h]
  have hmin2 : min (σ k) (σ l) < max (σ k) (σ l) := by
    rcases lt_or_gt_of_ne hcd with h | h <;> simp [h.le, h]
  have hpair_ne : (min (σ i) (σ j), max (σ i) (σ j)) ≠ (min (σ k) (σ l), max (σ k) (σ l)) := by
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rcases lt_or_gt_of_ne hab with h1' | h1' <;> rcases lt_or_gt_of_ne hcd with h2' | h2'
    · simp only [min_eq_left h1'.le, max_eq_right h1'.le, min_eq_left h2'.le,
        max_eq_right h2'.le] at h1 h2
      exact hne (Prod.ext (σ.injective h1) (σ.injective h2))
    · simp only [min_eq_left h1'.le, max_eq_right h1'.le, min_eq_right h2'.le,
        max_eq_left h2'.le] at h1 h2
      have hi := σ.injective h1; have hj := σ.injective h2; omega
    · simp only [min_eq_right h1'.le, max_eq_left h1'.le, min_eq_left h2'.le,
        max_eq_right h2'.le] at h1 h2
      have hj := σ.injective h1; have hi := σ.injective h2; omega
    · simp only [min_eq_right h1'.le, max_eq_left h1'.le, min_eq_right h2'.le,
        max_eq_left h2'.le] at h1 h2
      exact hne (Prod.ext (σ.injective h2) (σ.injective h1))
  have heq1 : |det2 (s.steps (σ i)) (s.steps (σ j))| =
      |det2 (s.steps (min (σ i) (σ j))) (s.steps (max (σ i) (σ j)))| := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, det2_swap, abs_neg]
  have heq2 : |det2 (s.steps (σ k)) (s.steps (σ l))| =
      |det2 (s.steps (min (σ k) (σ l))) (s.steps (max (σ k) (σ l)))| := by
    rcases lt_or_gt_of_ne hcd with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, det2_swap, abs_neg]
  rw [heq1, heq2]
  exact hdist _ _ _ _ hmin1 hmin2 hpair_ne

/-! ### Confirmation of `MainConjecture` for `n = 8` and updated band reductions -/

/-- Confirmation of `MainConjecture` for `n = 8` (upper bound): every admissible `8`-step list
has treat probability at most `2 / 7`. -/
theorem treatProb_eight_le (s : StepList 8) : s.treatProb ≤ 2 / 7 := by
  by_cases hd2 : s.HasClosedDepthTwo
  · have h := s.treatProb_le_of_closedDepthTwo (by omega) hd2
    norm_num at h
    exact h
  · obtain ⟨s', hs'_le, hnd, hdist⟩ := exists_perturb_strong_eight s
    refine le_trans hs'_le ?_
    by_cases hd2' : s'.HasClosedDepthTwo
    · have h := s'.treatProb_le_of_closedDepthTwo (by omega) hd2'
      norm_num at h
      exact h
    · obtain ⟨σ, hσ⟩ := exists_relabel_isChirotopeEight s' hd2' hnd
      rw [← s'.treatProb_relabel σ]
      rcases hσ with hA | hB
      · exact treatProb_le_two_sevenths_of_isChirotopeEightA hA (dist_relabel8 σ hdist)
      · exact treatProb_le_two_sevenths_of_isChirotopeEightB hB (dist_relabel8 σ hdist)

/-- Confirmation of `MainConjecture` for `n = 8`: the maximum treat probability is `2 / 7`. -/
theorem maxTreatProb_eight : maxTreatProb 8 = 2 / 7 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 8) (by omega)).1
    exact hs ▸ treatProb_eight_le s
  · have h := two_div_sub_one_le_maxTreatProb (n := 8) (by omega)
    norm_num at h
    exact h

/-- Combining `maxTreatProb_three` through `maxTreatProb_eight` and the Closed Tukey-Depth-2
Upper Bound (`StepList.treatProb_le_of_closedDepthTwo`), `MainConjecture` reduces to step lists
with `n ≥ 9` and Tukey depth `≥ 3` (`¬ s.HasClosedDepthTwo`). -/
theorem mainConjecture_iff_ge_nine_and_not_hasClosedDepthTwo :
    MainConjecture ↔
      ∀ (n : ℕ), 9 ≤ n → ∀ (s : StepList n), ¬ s.HasClosedDepthTwo →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_eight_and_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hns
    exact h n (by omega) s hns
  · intro h n hn s hns
    by_cases h9 : 9 ≤ n
    · exact h n h9 s hns
    · have h8 : n = 8 := by omega
      subst h8
      norm_num
      exact treatProb_eight_le s

/-- **Intermediate-Depth Band Reduction of `MainConjecture`**: combining the confirmed small cases
`n ≤ 8`, the Closed Tukey-Depth-2 Upper Bound, and `StepList.treatProb_le_two_div_of_highDepth`,
`MainConjecture` reduces to step lists with `n ≥ 9` whose Tukey depth is at least `3` and at most
`⌊4 √(n log n)⌋`. -/
theorem mainConjecture_iff_ge_nine_intermediate_depth :
    MainConjecture ↔
      ∀ (n : ℕ), 9 ≤ n → ∀ (s : StepList n),
        ¬ s.HasClosedDepthTwo →
        s.HasClosedDepth ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_intermediate_depth]
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn s hnd2 hdepth
    by_cases h9 : 9 ≤ n
    · exact h n h9 s hnd2 hdepth
    · obtain rfl : n = 8 := by omega
      norm_num
      exact treatProb_eight_le s

end Rwd
