/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.GeneralConicalTailClosure

/-!
# Sharp (`K`-Free, Linear Aspect-Ratio) General Conical-Tail Closure

Sharpens `Rwd.GeneralConicalTailClosure.treatProb_le_two_div_of_conicalTail_boundedRatio` by
preserving the full `|B|` factor in `|B| - 2k ≥ |B| / 2` (instead of degrading `|B|` to `|C|`).
This eliminates the aspect-ratio parameter `K` and replaces the quadratic condition
`120 * (2 R^2 + 1) * (K + 1)^2 * log (n + 2) ≤ |C|` with the strictly sharper, parameter-free
condition:
$$120 \cdot (2 R^2 + 1) \cdot |H|^2 \cdot \ln(n + 2) \le |B| \cdot |C|^2.$$

For any 3-cone or 3-ray core `H = B ∪ C` (`|H| ≤ 2 |B|`), this reduces to
`480 * (2 R^2 + 1) * |B| * log (n + 2) ≤ |C|^2` — **linear** in the aspect ratio `K = |B| / |C|`
rather than quadratic `K^2`, dropping the aspect-ratio-free overlap with `RangeRetaining` from
`n^{2/5}` down to `n^{1/3} (log n)^{2/3}`.

## Main Results

* `Rwd.GeneralConicalTailLinear.treatProb_le_two_div_of_conicalTail_sharp`: Parameter-free
  conical-tail closure with unconstrained core noise `H \ (B ∪ C)`.
-/

@[expose] public section

namespace Rwd

namespace GeneralConicalTailLinear

open StepList ThreeConeDepth ConeComplementGeneralSubGap

/-- Universal log-factor bound: for `3 ≤ d`, `3 * d ≤ n`, and `144 ≤ n`,
`12 * d * (3 + log (d * (d - 1))) ≤ (n + 2)^2`. -/
private lemma inner_log_le_sq_any_d' {n d : ℕ} (hd3 : 3 ≤ d) (h3d : 3 * d ≤ n) (hn : 144 ≤ n) :
    12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) ≤ ((n : ℝ) + 2) ^ 2 := by
  have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hn_R : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3_R : 3 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3d
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : (8 : ℝ) ≤ (Real.exp 1) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    linarith
  have hlog_d : Real.log (d : ℝ) ≤ 3 + (d : ℝ) / 8 := by
    have heq : (d : ℝ) = 8 * ((d : ℝ) / 8) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have hsub : Real.log ((d : ℝ) / 8) ≤ (d : ℝ) / 8 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlog_sq : Real.log ((d : ℝ) * ((d : ℝ) - 1)) ≤ 2 * Real.log (d : ℝ) := by
    have hle : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    calc Real.log ((d : ℝ) * ((d : ℝ) - 1))
        ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hpos hle
      _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
  by_cases hd48 : d ≤ 48
  · have hd48_R : (d : ℝ) ≤ 48 := by exact_mod_cast hd48
    have hlog_le : Real.log ((d : ℝ) * ((d : ℝ) - 1)) ≤ 18 := by linarith
    have h1 : 12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) ≤ 12 * (48 * 21) := by
      nlinarith
    nlinarith
  · have hd48_R : (48 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 48 ≤ d)
    have hinner : 12 * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))) ≤ 9 * (d : ℝ) := by linarith
    have h1 : 12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) ≤ 9 * (d : ℝ) ^ 2 := by
      nlinarith
    nlinarith

/-- Sharp Regime 2 arithmetic helper preserving the full `nB` factor in `nB - 2k ≥ nB / 2`. -/
private lemma tail_regime2_params_sharp {n nA m nB nC R : ℕ}
    (hR1 : 1 ≤ R) (hCB : nC ≤ nB) (hBC_le_m : nB + nC ≤ m) (hsum : nA + m = n)
    (hC_min : 16 * (2 * R ^ 2 + 1) ≤ nC)
    (hsharp : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2) * Real.log ((n : ℝ) + 2) ≤
      (nB : ℝ) * (nC : ℝ) ^ 2)
    (hA_ge : 2 * R ^ 2 * m ≤ nA) :
    let c := 2 * R ^ 2
    let L₀ := nA / (R ^ 2 * m)
    let k := nC / (8 * (c + 1))
    4 ≤ n ∧ 4 ≤ m ∧ 1 ≤ c ∧
    2 * (m + 1) ≤ n + 1 ∧
    n + 1 ≤ c * L₀ * (m + 1) ∧
    2 * k ≤ nB ∧ 2 * k ≤ nC ∧
    8 * (c + 1) * (k + 1) ≤ m + 1 ∧
    48 * ((c + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) ∧
    ((m * (m - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
      2 * (k : ℝ) * (((nB - 2 * k) * (nC - 2 * k) : ℕ) : ℝ) := by
  intro c L₀ k
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hC48 : 48 ≤ nC := by nlinarith
  have hm4 : 4 ≤ m := by omega
  have hc1 : 1 ≤ c := by dsimp only [c]; omega
  have hn4 : 4 ≤ n := by omega
  have hR2m_pos : 0 < R ^ 2 * m := by positivity
  have hL₀_ge2 : 2 ≤ L₀ := (Nat.le_div_iff_mul_le hR2m_pos).mpr (by nlinarith)
  have h2m : 2 * (m + 1) ≤ n + 1 := by
    have : 2 * m ≤ nA := by nlinarith
    omega
  have hcL₀m : n + 1 ≤ c * L₀ * (m + 1) := by
    have hdiv : nA < (L₀ + 1) * (R ^ 2 * m) := by
      have := Nat.lt_div_mul_add hR2m_pos (a := nA)
      dsimp only [L₀]; nlinarith
    have hstep : (L₀ + 1) * (R ^ 2 * m) + m ≤ c * L₀ * m := by
      dsimp only [c]
      have : (R ^ 2 + 1) * m ≤ L₀ * R ^ 2 * m := by nlinarith
      nlinarith
    have hmul : c * L₀ * m ≤ c * L₀ * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    omega
  have h8c_pos : 0 < 8 * (c + 1) := by positivity
  have hk_ge2 : 2 ≤ k := (Nat.le_div_iff_mul_le h8c_pos).mpr (by dsimp only [c]; linarith [hC_min])
  have h8ck : 8 * (c + 1) * k ≤ nC := Nat.mul_div_le nC (8 * (c + 1))
  have hkC4 : 4 * (2 * k) ≤ nC := by
    have h1 : 8 * k ≤ 8 * (c + 1) * k := Nat.mul_le_mul_right k (by omega)
    linarith
  have hkC : 2 * k ≤ nC := by omega
  have hkB : 2 * k ≤ nB := by omega
  have hkm : 8 * (c + 1) * (k + 1) ≤ m + 1 := by
    have h1 : 8 * (c + 1) ≤ nC := by dsimp only [c]; linarith [hC_min]
    have hm_ge : 2 * nC ≤ m := by omega
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact Real.log_nonneg (by linarith)
  have hmlog : 48 * ((c + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hBC_le_m3 : (nB : ℝ) * (nC : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
      have hB : (nB : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : nB ≤ m)
      have hC : (nC : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : nC ≤ m)
      have hC2 : (nC : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2
      have hmul := mul_le_mul hB hC2 (sq_nonneg _) hm_pos.le
      linarith [show (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 by ring]
    have h120m : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ (m : ℝ) := by
      have h1 : (120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) * (m : ℝ) ^ 2 ≤
          (m : ℝ) * (m : ℝ) ^ 2 := by
        have hrew : (120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) * (m : ℝ) ^ 2 =
            120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by ring
        linarith [hsharp, hBC_le_m3, hrew, show (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hc_eq : ((c + 1 : ℕ) : ℝ) = ((2 * R ^ 2 + 1 : ℕ) : ℝ) := rfl
    rw [hc_eq]
    have hpos1 : (0 : ℝ) ≤ ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by positivity
    push_cast at h120m hpos1 ⊢; linarith
  have hklog : ((m * (m - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
      2 * (k : ℝ) * (((nB - 2 * k) * (nC - 2 * k) : ℕ) : ℝ) := by
    have hC_lt : nC < (k + 1) * (8 * (c + 1)) := by
      have := Nat.lt_div_mul_add h8c_pos (a := nC)
      change nC < k * (8 * (c + 1)) + 8 * (c + 1) at this
      linarith
    have hC_le_16 : nC ≤ 16 * (c + 1) * k := by
      have hk2 : k + 1 ≤ 2 * k := by omega
      calc nC ≤ (k + 1) * (8 * (c + 1)) := hC_lt.le
        _ ≤ (2 * k) * (8 * (c + 1)) := Nat.mul_le_mul_right _ hk2
        _ = 16 * (c + 1) * k := by ring
    have hC_half : nC ≤ 2 * (nC - 2 * k) := by omega
    have hB_half : nB ≤ 2 * (nB - 2 * k) := by omega
    have hprod_nat : nB * nC ^ 2 ≤
        32 * (c + 1) * (2 * k * ((nB - 2 * k) * (nC - 2 * k))) := by
      have h1 : nB * nC ≤ 4 * ((nB - 2 * k) * (nC - 2 * k)) := by
        calc nB * nC ≤ (2 * (nB - 2 * k)) * (2 * (nC - 2 * k)) := Nat.mul_le_mul hB_half hC_half
          _ = 4 * ((nB - 2 * k) * (nC - 2 * k)) := by ring
      calc nB * nC ^ 2 = nC * (nB * nC) := by ring
        _ ≤ (16 * (c + 1) * k) * (4 * ((nB - 2 * k) * (nC - 2 * k))) :=
              Nat.mul_le_mul hC_le_16 h1
        _ = 32 * (c + 1) * (2 * k * ((nB - 2 * k) * (nC - 2 * k))) := by ring
    have hprod_R : (nB : ℝ) * (nC : ℝ) ^ 2 ≤
        32 * ((c + 1 : ℕ) : ℝ) *
          (2 * (k : ℝ) * (((nB - 2 * k) * (nC - 2 * k) : ℕ) : ℝ)) := by
      exact_mod_cast hprod_nat
    have hm2_le : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : m * (m - 1) ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
      exact_mod_cast this
    have h1 : 32 * ((c + 1 : ℕ) : ℝ) * (((m * (m - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) ≤
        (nB : ℝ) * (nC : ℝ) ^ 2 := by
      have hc_eq : ((c + 1 : ℕ) : ℝ) = ((2 * R ^ 2 + 1 : ℕ) : ℝ) := rfl
      rw [hc_eq]
      have hmul : 32 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) *
          (((m * (m - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) ≤
          32 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) := by
        gcongr
      have hpos : 0 ≤ ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2) * Real.log ((n : ℝ) + 2) := by
        positivity
      linarith [hmul, hsharp, hpos]
    have hc1_pos : (0 : ℝ) < 32 * ((c + 1 : ℕ) : ℝ) := by positivity
    exact le_of_mul_le_mul_left (le_trans h1 hprod_R) hc1_pos
  exact ⟨hn4, hm4, hc1, h2m, hcL₀m, hkB, hkC, hkm, hmlog, hklog⟩

/-- **Sharp (`K`-Free) General Conical-Tail Closure with Arbitrary Unconstrained Core Noise**:
For any planar `StepList n` with `s.HasClosedDepth d` (`3 ≤ d`, `3 * d ≤ n`), any `GL₂(ℝ)` map `L`,
any core `H ⊆ Fin n` (`m = |H|`, `A = univ \ H`, `m ≤ 2 * |A|`) containing disjoint `B, C ⊆ H`
(`|C| ≤ |B|`), and any `R ≥ 1, α > 0, y₀ > 0, y_max ≥ 0`:
if `B ⊆ {y ≥ y₀, x > α y}`, `C ⊆ {y ≥ y₀, x < -α y}`,
`A ⊆ {0 < -y ≤ y_max, |x| ≤ α (-y)}`, `|A| * y_max ≤ R^2 * m * y₀`,
`16 * (2 * R^2 + 1) ≤ |C|`, and
`120 * (2 * R^2 + 1) * |H|^2 * log (n + 2) ≤ |B| * |C|^2`,
then `s.treatProb ≤ 2 / ((n : ℝ) - 1)` — with **zero** aspect-ratio parameter `K` and **zero**
constraints on `H \ (B ∪ C)`. -/
theorem treatProb_le_two_div_of_conicalTail_sharp {n d R : ℕ}
    (hd3 : 3 ≤ d) (h3d : 3 * d ≤ n) (hR1 : 1 ≤ R)
    (s : StepList n) (hdepth : s.HasClosedDepth d)
    (L : Plane ≃ₗ[ℝ] Plane) {α y₀ y_max : ℝ}
    (hα : 0 < α) (hy₀ : 0 < y₀) (hymax_nn : 0 ≤ y_max)
    (H B C : Finset (Fin n)) (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC_disj : Disjoint B C)
    (hCB : C.card ≤ B.card)
    (hA_ge_half_m : H.card ≤ 2 * (Finset.univ \ H).card)
    (hC_min : 16 * (2 * R ^ 2 + 1) ≤ C.card)
    (hsharp : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((H.card : ℝ) ^ 2) *
      Real.log ((n : ℝ) + 2) ≤ (B.card : ℝ) * (C.card : ℝ) ^ 2)
    (hscale : ((Finset.univ \ H).card : ℝ) * y_max ≤ (R : ℝ) ^ 2 * (H.card : ℝ) * y₀)
    (hB : ∀ b ∈ B, y₀ ≤ (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1)
    (hC : ∀ c ∈ C, y₀ ≤ (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2)
    (hA : ∀ a : Fin n, a ∉ H →
      0 < -(L (s.steps a)).2 ∧ -(L (s.steps a)).2 ≤ y_max ∧
      |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let s' := s.mapLinear L
  rw [← s.treatProb_mapLinear L]
  let A : Finset (Fin n) := Finset.univ \ H
  have hsum_n : A.card + H.card = n := by
    have hdisj : Disjoint A H := Finset.sdiff_disjoint
    have hu : A ∪ H = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ H)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hBC_le_H : B.card + C.card ≤ H.card := by
    rw [← Finset.card_union_of_disjoint hBC_disj]
    exact Finset.card_le_card (Finset.union_subset hBH hCH)
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hC48 : 48 ≤ C.card := by nlinarith
  change H.card ≤ 2 * A.card at hA_ge_half_m
  have hn144 : 144 ≤ n := by omega
  have h3A : n ≤ 3 * A.card := by omega
  have hn24 : 24 ≤ n := by omega
  have hn24_R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  by_cases hA_small : A.card < 2 * R ^ 2 * H.card
  · -- Regime 1: `|A| < 2 * R^2 * |H|`, closed by triple-rich 3-cone bound
    have hdepth' : s'.HasClosedDepth d := by
      rcases hdepth with ⟨U, ℓ, hUcard, ⟨x₀, hx₀U, hx₀⟩, hle⟩
      refine ⟨U, ℓ.comp L.symm.toLinearMap, hUcard, ⟨x₀, hx₀U, ?_⟩, fun i hi => ?_⟩
      · simpa [s', StepList.mapLinear] using hx₀
      · simpa [s', StepList.mapLinear] using hle i hi
    have hAB_det : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s'.steps a) (s'.steps b) := fun a ha b hb => by
      change 0 < det2 (L (s.steps a)) (L (s.steps b))
      have ha_not : a ∉ H := (Finset.mem_sdiff.mp ha).2
      have ⟨ha1, _, ha2⟩ := hA a ha_not
      have ⟨hb1, hb2⟩ := hB b hb
      have hb_pos : 0 < (L (s.steps b)).2 := by linarith
      have hax : -(α * -(L (s.steps a)).2) ≤ (L (s.steps a)).1 := (abs_le.mp ha2).1
      simp only [det2]; nlinarith
    have hBC_det : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s'.steps b) (s'.steps c) := fun b hb c hc => by
      change 0 < det2 (L (s.steps b)) (L (s.steps c))
      have ⟨hb1, hb2⟩ := hB b hb
      have ⟨hc1, hc2⟩ := hC c hc
      have hb_pos : 0 < (L (s.steps b)).2 := by linarith
      have hc_pos : 0 < (L (s.steps c)).2 := by linarith
      have h1 : α * (L (s.steps b)).2 * (L (s.steps c)).2 <
          (L (s.steps b)).1 * (L (s.steps c)).2 := mul_lt_mul_of_pos_right hb2 hc_pos
      have h2 : (L (s.steps b)).2 * (L (s.steps c)).1 <
          (L (s.steps b)).2 * (-α * (L (s.steps c)).2) := mul_lt_mul_of_pos_left hc2 hb_pos
      have h3 : 0 < α * (L (s.steps b)).2 * (L (s.steps c)).2 := by positivity
      simp only [det2]; linarith
    have hCA_det : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s'.steps c) (s'.steps a) := fun c hc a ha => by
      change 0 < det2 (L (s.steps c)) (L (s.steps a))
      have ha_not : a ∉ H := (Finset.mem_sdiff.mp ha).2
      have ⟨hc1, hc2⟩ := hC c hc
      have ⟨ha1, _, ha2⟩ := hA a ha_not
      have hc_pos : 0 < (L (s.steps c)).2 := by linarith
      have hax : (L (s.steps a)).1 ≤ α * -(L (s.steps a)).2 := (abs_le.mp ha2).2
      simp only [det2]; nlinarith
    refine treatProb_le_two_div_of_contains_threeCone_rich hn24 hd3 s' hdepth' A B C
      hAB_det hBC_det hCA_det ?_
    have hn_le : n ≤ (2 * R ^ 2 + 1) * H.card := by
      calc n = A.card + H.card := hsum_n.symm
        _ ≤ (2 * R ^ 2 + 1) * H.card := by nlinarith
    have hlog_le :
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
          2 * Real.log ((n : ℝ) + 2) := by
      have hpos :
          0 < 12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) := by
        have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        have h1 : (1 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
        have h2 : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := Real.log_nonneg h1
        positivity
      calc Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))
          ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
            Real.log_le_log hpos (inner_log_le_sq_any_d' hd3 h3d hn144)
        _ = 2 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    -- From `120 * (2 R^2 + 1) * |H|^2 * log(n+2) ≤ |B| * |C|^2 ≤ |B| * |C| * |H|`, cancel `|H|`!
    have h120 : 120 * (n : ℝ) * Real.log ((n : ℝ) + 2) ≤ (B.card : ℝ) * (C.card : ℝ) := by
      have hm_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
      have hC_le_H : (C.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega : C.card ≤ H.card)
      have hBC_H : (B.card : ℝ) * (C.card : ℝ) ^ 2 ≤
          ((B.card : ℝ) * (C.card : ℝ)) * (H.card : ℝ) := by
        have hrew : (B.card : ℝ) * (C.card : ℝ) ^ 2 =
            ((B.card : ℝ) * (C.card : ℝ)) * (C.card : ℝ) := by
          ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hC_le_H (by positivity)
      have hH_bd : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ) * Real.log ((n : ℝ) + 2) ≤
          (B.card : ℝ) * (C.card : ℝ) := by
        have h1 : (120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ) * Real.log ((n : ℝ) + 2)) *
            (H.card : ℝ) ≤ ((B.card : ℝ) * (C.card : ℝ)) * (H.card : ℝ) := by
          have hrew : (120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ) * Real.log ((n : ℝ) + 2)) *
              (H.card : ℝ) = 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((H.card : ℝ) ^ 2) *
              Real.log ((n : ℝ) + 2) := by ring
          linarith [hsharp, hBC_H, hrew]
        exact le_of_mul_le_mul_right h1 hm_pos
      have hn_R : (n : ℝ) ≤ ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ) := by exact_mod_cast hn_le
      calc 120 * (n : ℝ) * Real.log ((n : ℝ) + 2)
          ≤ 120 * (((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ)) * Real.log ((n : ℝ) + 2) := by gcongr
        _ = 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (H.card : ℝ) * Real.log ((n : ℝ) + 2) := by ring
        _ ≤ (B.card : ℝ) * (C.card : ℝ) := hH_bd
    have h3A_R : (n : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast h3A
    have hprod1 : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h20 : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
        40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by
      calc 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
              Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))
          ≤ 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * Real.log ((n : ℝ) + 2)) := by
            have hfac : 0 ≤ 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
            exact mul_le_mul_of_nonneg_left hlog_le hfac
        _ = 40 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) * Real.log ((n : ℝ) + 2) := by ring
        _ ≤ 40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by gcongr
    have h40 : 40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
        (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
      have h1 : 120 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
          (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h120 (show (0 : ℝ) ≤ (n : ℝ) by linarith)
        linarith
      have h2 : (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) ≤
          3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right h3A_R
          (by positivity : 0 ≤ (B.card : ℝ) * (C.card : ℝ))
        linarith
      linarith
    linarith
  · -- Regime 2: `2 * R^2 * |H| ≤ |A|`, closed by `ConeComplementGeneralSubGap`
    push Not at hA_small
    obtain ⟨hn4, hm4, hc1, h2m, hcL₀m, hkB, hkC, hkm, hmlog, hklog⟩ :=
      tail_regime2_params_sharp hR1 hCB hBC_le_H hsum_n hC_min hsharp hA_small
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hm_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
    have hL₀_ymax : ((A.card / (R ^ 2 * H.card) : ℕ) : ℝ) * y_max ≤ y₀ := by
      have hL₀_le : ((A.card / (R ^ 2 * H.card) : ℕ) : ℝ) *
          ((R : ℝ) ^ 2 * (H.card : ℝ)) ≤ (A.card : ℝ) := by
        have hnat : (A.card / (R ^ 2 * H.card)) * (R ^ 2 * H.card) ≤ A.card :=
          Nat.div_mul_le_self A.card (R ^ 2 * H.card)
        exact_mod_cast hnat
      have hdiv : ((A.card / (R ^ 2 * H.card) : ℕ) : ℝ) ≤
          (A.card : ℝ) / ((R : ℝ) ^ 2 * (H.card : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr hL₀_le
      calc ((A.card / (R ^ 2 * H.card) : ℕ) : ℝ) * y_max
          ≤ ((A.card : ℝ) / ((R : ℝ) ^ 2 * (H.card : ℝ))) * y_max :=
            mul_le_mul_of_nonneg_right hdiv hymax_nn
        _ = ((A.card : ℝ) * y_max) / ((R : ℝ) ^ 2 * (H.card : ℝ)) := by ring
        _ ≤ ((R : ℝ) ^ 2 * (H.card : ℝ) * y₀) / ((R : ℝ) ^ 2 * (H.card : ℝ)) :=
            div_le_div_of_nonneg_right hscale (by positivity)
        _ = y₀ := by field_simp [hR_pos.ne', hm_pos.ne']
    exact treatProb_le_two_div_of_coneComplement_generalSubGap hn4 hm4 hc1 h2m hcL₀m
      s' H rfl B C hBH hCH hBC_disj hkB hkC hkm hmlog hklog hα hy₀ hymax_nn hL₀_ymax hB hC hA

end GeneralConicalTailLinear

end Rwd
