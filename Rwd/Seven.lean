/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth

/-!
# Exact Confirmation of `MainConjecture` for `n = 7` (`p*(7) = 1 / 3`)

This file proves `p*(7) = 1 / 3` (`treatProb_seven_le`, `maxTreatProb_seven`) via an elementary,
zero-turning-number argument:

* **Monotone Bimodal Opposite-Turn Crossing Lemma (`not_isSimpleWalk_of_monotoneBimodal`)**:
  for every `n ≥ 4`, if a linear functional `ℓ` partitions a cyclic walk into one strictly ascending
  block `a₁, …, a_p` followed by one strictly descending block `b₁, …, b_q` with opposite-sign
  turnarounds `(b_q ∧ a₁)(a_p ∧ b₁) < 0`, then the 1D Intermediate Value Theorem forces a
  self-intersection.
* **Algebraic 7-Ray Chirotope Uniqueness (`StepList.IsAlternatingSeven`,
  `exists_relabel_isAlternatingSeven`)**: every general-position `7`-step list with
  `¬ s.HasClosedDepthTwo` can be relabeled to the unique `3`-regular tournament chirotope
  `det2 s_i s_{i+d} > 0` for `d ∈ {1, 2, 3}` (and `< 0` for `d ∈ {4, 5, 6}`).
* **Kernel-Verified Finite Certificate**: Lemma 1 eliminates `112` of the `360` unoriented cycles
  (leaving `248`), and pure kernel reduction over the `14` origin-enclosing triples with `4`-vector
  Grassmann-Plücker pruning certifies at most `120` surviving simple cycles (`p(s) ≤ 1 / 3`).
* **Updated Band Reductions**: `mainConjecture_iff_ge_eight_and_not_hasClosedDepthTwo` and
  `mainConjecture_iff_intermediate_depth` (`n ≥ 8`, `3 ≤ d ≤ ⌊4 √(n log n)⌋`).
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### Monotone bimodal opposite-turn crossing lemma (1D IVT) -/

/-- Helper: if `f : ℝ → ℝ` is strictly increasing on each unit interval `[r, r + 1]`
for `a ≤ r < b`, then `f` is strictly increasing on `[a, b]`. -/
private lemma strictMonoOn_Icc_of_unit_steps_seven {a b : ℕ} {f : ℝ → ℝ}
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

/-- **Monotone Bimodal Opposite-Turn Crossing Lemma**: for `n ≥ 4`, if a linear functional `ℓ`
partitions the cyclic walk `π` into a strictly ascending block `0, …, p - 1` (`ℓ > 0`, `p ≥ 1`)
followed by a strictly descending block `p, …, n - 1` (`ℓ < 0`, `p < n`), and the two turnarounds
satisfy `(b_q ∧ a₁)(a_p ∧ b₁) < 0`, then `γ_{s, π}` is not simple. -/
theorem not_isSimpleWalk_of_monotoneBimodal {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p < n) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hA : ∀ i : Fin n, i.val < p → 0 < ℓ (s.steps (π i)))
    (hB : ∀ i : Fin n, p ≤ i.val → ℓ (s.steps (π i)) < 0)
    (hturn : det2 (s.steps (π ⟨n - 1, by omega⟩)) (s.steps (π ⟨0, by omega⟩)) *
      det2 (s.steps (π ⟨p - 1, by omega⟩)) (s.steps (π ⟨p, hpn⟩)) < 0) :
    ¬ s.IsSimpleWalk π := by
  have hn0 : 0 < n := by omega
  let w : Plane := (ℓ (1, 0), ℓ (0, 1))
  have hℓ_eq : ∀ v : Plane, ℓ v = w.1 * v.1 + w.2 * v.2 := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [w]
    ring
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have h0 : 0 < ℓ (s.steps (π ⟨0, hn0⟩)) := hA ⟨0, hn0⟩ (by dsimp; omega)
    by_contra hle
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    rw [hℓ_eq, h1, h2] at h0
    linarith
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
    rw [this]
    have hc := s.continuous_walk π
    fun_prop
  have hyw_0 : yw 0 = 0 := by simp [yw, y]
  have hyw_n : yw (n : ℝ) = 0 := by
    dsimp only [yw, y]; rw [s.walk_n π, map_zero]
  have hA_mono : StrictMonoOn yw (Set.Icc (0 : ℝ) p) := by
    simpa using strictMonoOn_Icc_of_unit_steps_seven (a := 0) (b := p) (f := yw)
      fun r _ hrb x hx z hz hxz => by
        let idx : Fin n := ⟨r, by omega⟩
        change ℓ (s.walk π x) < ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hpos : 0 < ℓ (s.steps (π idx)) := hA idx hrb
        nlinarith
  have hB_anti : StrictAntiOn yw (Set.Icc (p : ℝ) n) := by
    have hmono : StrictMonoOn (fun t => -yw t) (Set.Icc (p : ℝ) n) :=
      strictMonoOn_Icc_of_unit_steps_seven fun r hr1 hr2 x hx z hz hxz => by
        let idx : Fin n := ⟨r, hr2⟩
        change -ℓ (s.walk π x) < -ℓ (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hneg : ℓ (s.steps (π idx)) < 0 := hB idx hr1
        nlinarith
    intro x hx z hz hxz
    have hlt := hmono hx hz hxz
    linarith
  set ymax : ℝ := yw p
  have hymax_pos : 0 < ymax := by
    have := hA_mono ⟨le_rfl, Nat.cast_nonneg p⟩ ⟨Nat.cast_nonneg p, le_rfl⟩
      (by exact_mod_cast hp1 : (0 : ℝ) < (p : ℝ))
    rwa [hyw_0] at this
  have hA_img : yw '' Set.Icc (0 : ℝ) p = Set.Icc 0 ymax := by
    have h := hyw_cont.continuousOn.image_Icc_of_monotoneOn (Nat.cast_nonneg p) hA_mono.monotoneOn
    simpa [hyw_0] using h
  have hB_img : yw '' Set.Icc (p : ℝ) n = Set.Icc 0 ymax := by
    have h := hyw_cont.continuousOn.image_Icc_of_antitoneOn
      (by exact_mod_cast hpn.le) hB_anti.antitoneOn
    simpa [hyw_n] using h
  have eA_bij : Function.Bijective (fun t : Set.Icc (0 : ℝ) p =>
      (⟨yw t.val, hA_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc 0 ymax)) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hA_mono.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hA_img] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨⟨t, ht⟩, rfl⟩
  have eB_bij : Function.Bijective (fun t : Set.Icc (p : ℝ) n =>
      (⟨yw t.val, hB_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc 0 ymax)) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hB_anti.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hB_img] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨⟨t, ht⟩, rfl⟩
  let eA : Set.Icc (0 : ℝ) p ≃ₜ Set.Icc 0 ymax :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ eA_bij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _)
  let eB : Set.Icc (p : ℝ) n ≃ₜ Set.Icc 0 ymax :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ eB_bij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _)
  let h : Set.Icc 0 ymax → ℝ := fun z =>
    ξ (s.walk π (eA.symm z).val) - ξ (s.walk π (eB.symm z).val)
  have h_cont : Continuous h := by
    have hξ_cont : Continuous ξ := by
      change Continuous (fun v : Plane => v.1 * w.2 - v.2 * w.1); fun_prop
    exact ((hξ_cont.comp (s.continuous_walk π)).comp
        (continuous_subtypeVal.comp eA.symm.continuous)).sub
      ((hξ_cont.comp (s.continuous_walk π)).comp
        (continuous_subtypeVal.comp eB.symm.continuous))
  let a1 : Plane := s.steps (π ⟨0, hn0⟩)
  let ap : Plane := s.steps (π ⟨p - 1, by omega⟩)
  let b1 : Plane := s.steps (π ⟨p, hpn⟩)
  let bq : Plane := s.steps (π ⟨n - 1, by omega⟩)
  have ha1_pos : 0 < y a1 := hA ⟨0, hn0⟩ (by dsimp; omega)
  have hap_pos : 0 < y ap := hA ⟨p - 1, by omega⟩ (by dsimp; omega)
  have hb1_neg : y b1 < 0 := hB ⟨p, hpn⟩ le_rfl
  have hbq_neg : y bq < 0 := hB ⟨n - 1, by omega⟩ (by dsimp; omega)
  let ε : ℝ := min (min (y a1) (y ap)) (min (-y b1) (-y bq)) / 3
  have hε_pos : 0 < ε :=
    div_pos (lt_min (lt_min ha1_pos hap_pos) (lt_min (by linarith) (by linarith))) (by norm_num)
  have hε_a1 : 3 * ε ≤ y a1 := by
    dsimp only [ε]; linarith [min_le_left (min (y a1) (y ap)) (min (-y b1) (-y bq)),
      min_le_left (y a1) (y ap)]
  have hε_ap : 3 * ε ≤ y ap := by
    dsimp only [ε]; linarith [min_le_left (min (y a1) (y ap)) (min (-y b1) (-y bq)),
      min_le_right (y a1) (y ap)]
  have hε_b1 : 3 * ε ≤ -y b1 := by
    dsimp only [ε]; linarith [min_le_right (min (y a1) (y ap)) (min (-y b1) (-y bq)),
      min_le_left (-y b1) (-y bq)]
  have hε_bq : 3 * ε ≤ -y bq := by
    dsimp only [ε]; linarith [min_le_right (min (y a1) (y ap)) (min (-y b1) (-y bq)),
      min_le_right (-y b1) (-y bq)]
  have hya1_le_ymax : y a1 ≤ ymax := by
    have h1 : y a1 = yw 1 := by
      dsimp only [yw, y]
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, s.walk_nat π (by omega)]
      have hs0 := s.waypoint_succ π ⟨0, hn0⟩
      rw [s.waypoint_zero, zero_add] at hs0
      simpa [a1] using congrArg ℓ hs0.symm
    rw [h1]
    exact hA_mono.monotoneOn ⟨by norm_num, by exact_mod_cast hp1⟩
      ⟨Nat.cast_nonneg p, le_rfl⟩ (by exact_mod_cast hp1)
  have hε_lt_hi : ε < ymax - ε := by linarith
  -- Evaluate `h` at `zLo = ε`
  let tA0 : ℝ := ε / y a1
  let tB0 : ℝ := (n : ℝ) - ε / (-y bq)
  have htA0_step : tA0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos hε_pos ha1_pos).le, (div_le_one ha1_pos).mpr (by linarith)⟩
  have htB0_step : tB0 ∈ Set.Icc (((n - 1 : ℕ) : ℝ)) (n : ℝ) := by
    have hdiv_le : ε / (-y bq) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hdiv_pos : 0 < ε / (-y bq) := div_pos hε_pos (by linarith)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]; exact ⟨by dsimp [tB0]; linarith, by dsimp [tB0]; linarith⟩
  have hwalk_tA0 : s.walk π tA0 = (ε / y a1) • a1 := by
    have hmem : tA0 ∈ Set.Icc (((⟨0, hn0⟩ : Fin n).val : ℝ))
        (((⟨0, hn0⟩ : Fin n).val : ℝ) + 1) := by simpa using htA0_step
    rw [s.walk_eq_on_Icc π ⟨0, hn0⟩ hmem]
    simp [tA0, a1]
  have hwalk_tB0 : s.walk π tB0 = -(ε / (-y bq)) • bq := by
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    have hmem : tB0 ∈ Set.Icc (((⟨n - 1, by omega⟩ : Fin n).val : ℝ))
        (((⟨n - 1, by omega⟩ : Fin n).val : ℝ) + 1) := by simpa [hcast] using htB0_step
    rw [s.walk_eq_on_Icc π ⟨n - 1, by omega⟩ hmem]
    have hlast : s.waypoint π (n - 1) = -bq := by
      have hsucc := s.waypoint_succ π ⟨n - 1, by omega⟩
      have hne : n - 1 + 1 = n := by omega
      rw [hne, s.waypoint_self] at hsucc
      exact eq_neg_of_add_eq_zero_left hsucc.symm
    have hdiff : tB0 - ((n - 1 : ℕ) : ℝ) = 1 - ε / (-y bq) := by dsimp [tB0]; linarith [hcast]
    rw [hdiff, hlast, sub_smul, one_smul]
    change -bq + (bq - (ε / (-y bq)) • bq) = (-(ε / (-y bq))) • bq
    rw [neg_smul]
    abel
  let zLo : Set.Icc 0 ymax := ⟨ε, hε_pos.le, by linarith⟩
  have heA_lo : (eA.symm zLo).val = tA0 := by
    have hmem : tA0 ∈ Set.Icc (0 : ℝ) p :=
      ⟨htA0_step.1, le_trans htA0_step.2 (by exact_mod_cast hp1)⟩
    have hy0 : yw tA0 = ε := by
      dsimp only [yw, y]; rw [hwalk_tA0, map_smul, smul_eq_mul]
      have h1 : ℓ a1 ≠ 0 := ha1_pos.ne'
      dsimp only [y]; field_simp [h1]
    have h0 : eA ⟨tA0, hmem⟩ = zLo := Subtype.ext hy0
    exact congrArg (fun x : Set.Icc (0 : ℝ) p => x.val) (eA.symm_apply_eq.mpr h0.symm)
  have heB_lo : (eB.symm zLo).val = tB0 := by
    have hmem : tB0 ∈ Set.Icc (p : ℝ) n :=
      ⟨le_trans (by exact_mod_cast (show p ≤ n - 1 by omega)) htB0_step.1, htB0_step.2⟩
    have hy0 : yw tB0 = ε := by
      dsimp only [yw, y]
      rw [hwalk_tB0, neg_smul, map_neg, map_smul, smul_eq_mul]
      have hne : ℓ bq ≠ 0 := by dsimp only [y] at hbq_neg; linarith
      dsimp only [y]; field_simp [hne]
    have h0 : eB ⟨tB0, hmem⟩ = zLo := Subtype.ext hy0
    exact congrArg (fun x : Set.Icc (p : ℝ) n => x.val) (eB.symm_apply_eq.mpr h0.symm)
  have hh_lo : h zLo = ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 bq a1) / (y a1 * (-y bq)) := by
    dsimp only [h]
    rw [heA_lo, heB_lo, hwalk_tA0, hwalk_tB0]
    have h1 : y a1 ≠ 0 := ha1_pos.ne'
    have h2 : y bq ≠ 0 := hbq_neg.ne
    dsimp only [ξ, y, det2] at h1 h2 ⊢
    rw [hℓ_eq a1] at h1 ⊢
    rw [hℓ_eq bq] at h2 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [h1, h2]
    ring
  -- Evaluate `h` at `zHi = ymax - ε`
  let tA1 : ℝ := (p : ℝ) - ε / y ap
  let tB1 : ℝ := (p : ℝ) + ε / (-y b1)
  have htA1_step : tA1 ∈ Set.Icc (((p - 1 : ℕ) : ℝ)) (p : ℝ) := by
    have hdiv_le : ε / y ap ≤ 1 := (div_le_one hap_pos).mpr (by linarith)
    have hdiv_pos : 0 < ε / y ap := div_pos hε_pos hap_pos
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; norm_num
    rw [hcast]; exact ⟨by dsimp [tA1]; linarith, by dsimp [tA1]; linarith⟩
  have htB1_step : tB1 ∈ Set.Icc (p : ℝ) ((p : ℝ) + 1) := by
    have hdiv_le : ε / (-y b1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hdiv_pos : 0 < ε / (-y b1) := div_pos hε_pos (by linarith)
    exact ⟨by dsimp [tB1]; linarith, by dsimp [tB1]; linarith⟩
  have hwalk_tA1 : s.walk π tA1 = s.waypoint π p - (ε / y ap) • ap := by
    have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp1]; norm_num
    have hmem : tA1 ∈ Set.Icc (((⟨p - 1, by omega⟩ : Fin n).val : ℝ))
        (((⟨p - 1, by omega⟩ : Fin n).val : ℝ) + 1) := by simpa [hcast] using htA1_step
    rw [s.walk_eq_on_Icc π ⟨p - 1, by omega⟩ hmem]
    have hsucc := s.waypoint_succ π ⟨p - 1, by omega⟩
    have hpeq : p - 1 + 1 = p := by omega
    rw [hpeq] at hsucc
    have hdiff : tA1 - ((p - 1 : ℕ) : ℝ) = 1 - ε / y ap := by dsimp [tA1]; linarith [hcast]
    rw [hdiff, hsucc, sub_smul, one_smul]
    change s.waypoint π (p - 1) + (ap - (ε / y ap) • ap) =
      s.waypoint π (p - 1) + ap - (ε / y ap) • ap
    abel
  have hwalk_tB1 : s.walk π tB1 = s.waypoint π p + (ε / (-y b1)) • b1 := by
    rw [s.walk_eq_on_Icc π ⟨p, hpn⟩ htB1_step]
    have hdiff : tB1 - (p : ℝ) = ε / (-y b1) := by dsimp [tB1]; ring
    rw [hdiff]
  let zHi : Set.Icc 0 ymax := ⟨ymax - ε, by linarith, by linarith⟩
  have heA_hi : (eA.symm zHi).val = tA1 := by
    have hmem : tA1 ∈ Set.Icc (0 : ℝ) p :=
      ⟨le_trans (Nat.cast_nonneg _) htA1_step.1, htA1_step.2⟩
    have hy1 : yw tA1 = ymax - ε := by
      dsimp only [yw, y, ymax]
      rw [hwalk_tA1, s.walk_nat π hpn.le, map_sub, map_smul, smul_eq_mul]
      have h1 : ℓ ap ≠ 0 := hap_pos.ne'
      dsimp only [y]; field_simp [h1]
    have h0 : eA ⟨tA1, hmem⟩ = zHi := Subtype.ext hy1
    exact congrArg (fun x : Set.Icc (0 : ℝ) p => x.val) (eA.symm_apply_eq.mpr h0.symm)
  have heB_hi : (eB.symm zHi).val = tB1 := by
    have hmem : tB1 ∈ Set.Icc (p : ℝ) n :=
      ⟨htB1_step.1, le_trans htB1_step.2 (by exact_mod_cast (show p + 1 ≤ n by omega))⟩
    have hy1 : yw tB1 = ymax - ε := by
      dsimp only [yw, y, ymax]
      rw [hwalk_tB1, s.walk_nat π hpn.le, map_add, map_smul, smul_eq_mul]
      have hne : ℓ b1 ≠ 0 := by dsimp only [y] at hb1_neg; linarith
      dsimp only [y]; field_simp [hne]; ring
    have h0 : eB ⟨tB1, hmem⟩ = zHi := Subtype.ext hy1
    exact congrArg (fun x : Set.Icc (p : ℝ) n => x.val) (eB.symm_apply_eq.mpr h0.symm)
  have hh_hi : h zHi = ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 ap b1) / (y ap * (-y b1)) := by
    dsimp only [h]
    rw [heA_hi, heB_hi, hwalk_tA1, hwalk_tB1]
    have h1 : y ap ≠ 0 := hap_pos.ne'
    have h2 : y b1 ≠ 0 := hb1_neg.ne
    dsimp only [ξ, y, det2] at h1 h2 ⊢
    rw [hℓ_eq ap] at h1 ⊢
    rw [hℓ_eq b1] at h2 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    field_simp [h1, h2]
    ring
  -- Opposite strict signs of `h zLo` and `h zHi` → IVT root in `[ε, ymax - ε]`
  have hprod_neg : h zLo * h zHi < 0 := by
    rw [hh_lo, hh_hi]
    have hden1 : 0 < y a1 * (-y bq) := mul_pos ha1_pos (by linarith)
    have hden2 : 0 < y ap * (-y b1) := mul_pos hap_pos (by linarith)
    rw [div_mul_div_comm]
    refine div_neg_of_neg_of_pos ?_ (mul_pos hden1 hden2)
    have hfac : 0 < ε * (w.1 ^ 2 + w.2 ^ 2) * (ε * (w.1 ^ 2 + w.2 ^ 2)) := by positivity
    have hrew : ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 bq a1) *
        (ε * ((w.1 ^ 2 + w.2 ^ 2) * det2 ap b1)) =
        (ε * (w.1 ^ 2 + w.2 ^ 2) * (ε * (w.1 ^ 2 + w.2 ^ 2))) *
          (det2 bq a1 * det2 ap b1) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg hfac hturn
  let clamp : ℝ → Set.Icc 0 ymax := fun z =>
    ⟨max 0 (min ymax z), le_max_left _ _, max_le hymax_pos.le (min_le_left _ _)⟩
  let H : ℝ → ℝ := fun z => h (clamp z)
  have hH_cont : Continuous H :=
    h_cont.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  have hclamp_eq : ∀ z : Set.Icc 0 ymax, clamp z.val = z := fun ⟨z, hz1, hz2⟩ => by
    ext; simp [clamp, min_eq_right hz2, max_eq_right hz1]
  have hH_lo : H ε = h zLo := congrArg h (hclamp_eq zLo)
  have hH_hi : H (ymax - ε) = h zHi := congrArg h (hclamp_eq zHi)
  have hex_root : ∃ zStar ∈ Set.Icc ε (ymax - ε), H zStar = 0 := by
    have hne0 : h zLo ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_neg; linarith
    rcases lt_or_gt_of_ne hne0
      with hlo_neg | hlo_pos
    · have hhi_pos : 0 < h zHi := by nlinarith
      exact intermediate_value_Icc hε_lt_hi.le hH_cont.continuousOn
        (by rw [hH_lo, hH_hi]; exact ⟨hlo_neg.le, hhi_pos.le⟩)
    · have hhi_neg : h zHi < 0 := by nlinarith
      exact intermediate_value_Icc' hε_lt_hi.le hH_cont.continuousOn
        (by rw [hH_lo, hH_hi]; exact ⟨hhi_neg.le, hlo_pos.le⟩)
  obtain ⟨zStar, hzStar_mem, hzStar_eq⟩ := hex_root
  have hzStar_Icc : zStar ∈ Set.Icc 0 ymax :=
    ⟨by linarith [hzStar_mem.1], by linarith [hzStar_mem.2]⟩
  let zS : Set.Icc 0 ymax := ⟨zStar, hzStar_Icc⟩
  have hh_zS : h zS = 0 := by
    have : H zStar = h zS := congrArg h (hclamp_eq zS)
    rwa [← this]
  let t1 : ℝ := (eA.symm zS).val
  let t2 : ℝ := (eB.symm zS).val
  have hy1 : y (s.walk π t1) = zStar := congrArg Subtype.val (eA.apply_symm_apply zS)
  have hy2 : y (s.walk π t2) = zStar := congrArg Subtype.val (eB.apply_symm_apply zS)
  have hξeq : ξ (s.walk π t1) = ξ (s.walk π t2) := sub_eq_zero.mp hh_zS
  have hwalk_eq : s.walk π t1 = s.walk π t2 := hxy_inj _ _ hξeq (hy1.trans hy2.symm)
  have ht1_lt_p : t1 < (p : ℝ) := lt_of_le_of_ne (eA.symm zS).property.2 fun hp_eq => by
    have : yw t1 = ymax := by rw [hp_eq]
    have : zStar = ymax := hy1.symm.trans this
    linarith [hzStar_mem.2]
  have ht2_gt_p : (p : ℝ) < t2 := lt_of_le_of_ne (eB.symm zS).property.1 fun hp_eq => by
    have : yw t2 = ymax := by rw [← hp_eq]
    have : zStar = ymax := hy2.symm.trans this
    linarith [hzStar_mem.2]
  have ht2_lt_n : t2 < (n : ℝ) := lt_of_le_of_ne (eB.symm zS).property.2 fun hn_eq => by
    have : yw t2 = 0 := by rw [hn_eq, hyw_n]
    have : zStar = 0 := hy2.symm.trans this
    linarith [hzStar_mem.1]
  have ht1_mem : t1 ∈ Set.Ico (0 : ℝ) n :=
    ⟨(eA.symm zS).property.1, lt_trans ht1_lt_p (by exact_mod_cast hpn)⟩
  have ht2_mem : t2 ∈ Set.Ico (0 : ℝ) n :=
    ⟨le_trans (Nat.cast_nonneg p) (eB.symm zS).property.1, ht2_lt_n⟩
  intro hsimp
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  have ht12 := hinj ht1_mem ht2_mem hwalk_eq
  linarith

/-! ### Algebraic 7-ray chirotope uniqueness (`IsAlternatingSeven`) -/

/-- A `7`-step list is in *alternating angular order* if every step `s_i` has strictly positive
determinant with `s_{i+1}`, `s_{i+2}`, and `s_{i+3}` (indices modulo `7`). -/
def IsAlternatingSeven (s : StepList 7) : Prop :=
  ∀ i : Fin 7,
    0 < det2 (s.steps i) (s.steps (i + 1)) ∧
    0 < det2 (s.steps i) (s.steps (i + 2)) ∧
    0 < det2 (s.steps i) (s.steps (i + 3))

end StepList

/-- **Algebraic uniqueness of the alternating `7`-ray chirotope**: every `7`-step list with
Tukey depth `≥ 3` (`¬ s.HasClosedDepthTwo`) and no collinear pair can be relabeled to
`IsAlternatingSeven`. -/
theorem exists_relabel_isAlternatingSeven (s : StepList 7) (hnd2 : ¬ s.HasClosedDepthTwo)
    (hnd : ∀ i j : Fin 7, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 7), (s.relabel σ).IsAlternatingSeven := by
  classical
  have hnoncol : ¬ ∀ i j : Fin 7, det2 (s.steps i) (s.steps j) = 0 := fun h =>
    hnd 0 1 (by decide) (h 0 1)
  have hnd2' : ¬ s.HasClosedDepth 2 := fun h => hnd2 ((s.hasClosedDepth_two_iff).mp h)
  let T : Fin 7 → Fin 7 → Prop := fun i j => 0 < det2 (s.steps i) (s.steps j)
  have hT_irrefl : ∀ i : Fin 7, ¬ T i i := fun i => by simp [T]
  have hT_asym : ∀ i j : Fin 7, T i j → ¬ T j i := fun i j hij hji => by
    dsimp [T] at hij hji; rw [det2_swap] at hji; linarith
  have hT_total : ∀ i j : Fin 7, i ≠ j → T i j ∨ T j i := fun i j hij => by
    rcases lt_or_gt_of_ne (hnd i j hij) with hlt | hgt
    · right; dsimp [T]; rw [det2_swap]; linarith
    · left; exact hgt
  let out : Fin 7 → Finset (Fin 7) := fun i => Finset.univ.filter fun j => T i j
  have hout_card : ∀ i : Fin 7, (out i).card = 3 := by
    intro i
    have hge : 3 ≤ (out i).card :=
      s.card_pos_det2_ge_of_not_hasClosedDepth hnoncol hnd2' i
    have hsub : out i ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr
        ⟨fun hji => hT_irrefl i (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    let neg : Finset (Fin 7) := Finset.univ.erase i \ out i
    have hneg_ge : 3 ≤ neg.card := by
      let ℓ : Plane →ₗ[ℝ] ℝ := -det2Linear (s.steps i)
      have hneg_iff : ∀ j : Fin 7, j ∈ neg ↔ 0 < ℓ (s.steps j) := by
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
      by_contra hlt
      push Not at hlt
      have hneg_ne : neg.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hℓ_sum : ∑ j : Fin 7, det2 (s.steps i) (s.steps j) = 0 := by
          have h0 := congrArg (det2Linear (s.steps i)) s.sum_eq_zero
          simpa [map_sum, det2Linear_apply] using h0
        have hall_ge : ∀ j : Fin 7, 0 ≤ det2 (s.steps i) (s.steps j) := fun j => by
          by_contra hj
          have : j ∈ neg := (hneg_iff j).mpr (by simp [ℓ]; linarith)
          rw [hemp] at this; exact Finset.notMem_empty j this
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (out i).card)
        have hpos_sum : 0 < ∑ j : Fin 7, det2 (s.steps i) (s.steps j) :=
          Finset.sum_pos' (fun j _ => hall_ge j)
            ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
        linarith
      obtain ⟨a, ha⟩ := hneg_ne
      apply hnd2'
      refine ⟨neg, ℓ, by omega, ⟨a, ha, (hneg_iff a).mp ha⟩, fun j hj => ?_⟩
      exact not_lt.mp fun hpos => hj ((hneg_iff j).mpr hpos)
    have hsum : (out i).card + neg.card = 6 := by
      have h1 : neg.card = (Finset.univ.erase i).card - (out i).card :=
        Finset.card_sdiff_of_subset hsub
      have h2 : (Finset.univ.erase i).card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hle : (out i).card ≤ 6 := h2 ▸ Finset.card_le_card hsub
      omega
    omega
  -- Grassmann-Plücker transitivity on `out 0` and on `in 0`
  have htrans_pos : ∀ a b c : Fin 7, T 0 a → T 0 b → T 0 c → T a b → T b c → T a c := by
    intro a b c h0a h0b h0c hab hbc
    have hg := det2_grassmann (s.steps 0) (s.steps a) (s.steps b) (s.steps c)
    dsimp only [T] at h0a h0b h0c hab hbc ⊢
    nlinarith [mul_pos h0a hbc, mul_pos h0c hab]
  have htrans_neg : ∀ a b c : Fin 7, T a 0 → T b 0 → T c 0 → T a b → T b c → T a c := by
    intro a b c ha0 hb0 hc0 hab hbc
    have hg := det2_grassmann (s.steps 0) (s.steps a) (s.steps b) (s.steps c)
    dsimp only [T] at ha0 hb0 hc0 hab hbc ⊢
    rw [det2_swap (s.steps a) (s.steps 0)] at hg
    rw [det2_swap (s.steps b) (s.steps 0)] at hg
    rw [det2_swap (s.steps c) (s.steps 0)] at hg
    nlinarith [mul_pos ha0 hbc, mul_pos hc0 hab]
  -- Helper: any transitive tournament on 3 distinct vertices forms a chain `x → y → z`, `x → z`.
  have chain3 : ∀ (S : Finset (Fin 7)), S.card = 3 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T a b → T b c → T a c) →
      ∃ x y z : Fin 7, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T x y ∧ T y z ∧ T x z ∧ S = {x, y, z} := by
    intro S hcard htr
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hmem_a : a ∈ ({a, b, c} : Finset (Fin 7)) := by simp
    have hmem_b : b ∈ ({a, b, c} : Finset (Fin 7)) := by simp
    have hmem_c : c ∈ ({a, b, c} : Finset (Fin 7)) := by simp
    rcases hT_total a b hab with h1 | h1 <;>
      rcases hT_total b c hbc with h2 | h2 <;>
      rcases hT_total a c hac with h3 | h3
    · exact ⟨a, b, c, hab, hac, hbc, h1, h2, h3, rfl⟩
    · exact absurd (htr a hmem_a b hmem_b c hmem_c h1 h2) (hT_asym c a h3)
    · exact ⟨a, c, b, hac, hab, hbc.symm, h3, h2, h1, by ext u; simp; tauto⟩
    · exact ⟨c, a, b, hac.symm, hbc.symm, hab, h3, h1, h2, by ext u; simp; tauto⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, h1, h3, h2, by ext u; simp; tauto⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, h2, h3, h1, by ext u; simp; tauto⟩
    · exact absurd (htr c hmem_c b hmem_b a hmem_a h2 h1) (hT_asym a c h3)
    · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, h2, h1, h3, by ext u; simp; tauto⟩
  -- Build chains `r₁ → r₂ → r₃` in `out 0` and `r₄ → r₅ → r₆` in `in 0`
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hT12, hT23, hT13, hout0⟩ :=
    chain3 (out 0) (hout_card 0) fun a ha b hb c hc =>
      htrans_pos a b c (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hc).2
  have hT01 : T 0 r₁ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₁ ∈ out 0)).2
  have hT02 : T 0 r₂ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₂ ∈ out 0)).2
  have hT03 : T 0 r₃ := (Finset.mem_filter.mp (by rw [hout0]; simp : r₃ ∈ out 0)).2
  have h01 : (0 : Fin 7) ≠ r₁ := fun h => hT_irrefl 0 (h ▸ hT01)
  have h02 : (0 : Fin 7) ≠ r₂ := fun h => hT_irrefl 0 (h ▸ hT02)
  have h03 : (0 : Fin 7) ≠ r₃ := fun h => hT_irrefl 0 (h ▸ hT03)
  let in0 : Finset (Fin 7) := Finset.univ.erase 0 \ out 0
  have hin0_card : in0.card = 3 := by
    have hsub : out 0 ⊆ Finset.univ.erase 0 := fun j hj =>
      Finset.mem_erase.mpr
        ⟨fun hj0 => hT_irrefl 0 (hj0 ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, hout_card 0]
  have hin0_T : ∀ x ∈ in0, T x 0 := fun x hx => by
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
    have hnot : ¬ T 0 x := fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    exact (hT_total 0 x hx0.symm).resolve_left hnot
  obtain ⟨r₄, r₅, r₆, h45, h46, h56, hT45, hT56, hT46, hin0⟩ :=
    chain3 in0 hin0_card fun a ha b hb c hc =>
      htrans_neg a b c (hin0_T a ha) (hin0_T b hb) (hin0_T c hc)
  have hT40 : T r₄ 0 := hin0_T r₄ (by rw [hin0]; simp)
  have hT50 : T r₅ 0 := hin0_T r₅ (by rw [hin0]; simp)
  have hT60 : T r₆ 0 := hin0_T r₆ (by rw [hin0]; simp)
  have h04 : (0 : Fin 7) ≠ r₄ := fun h => hT_irrefl 0 (h ▸ hT40)
  have h05 : (0 : Fin 7) ≠ r₅ := fun h => hT_irrefl 0 (h ▸ hT50)
  have h06 : (0 : Fin 7) ≠ r₆ := fun h => hT_irrefl 0 (h ▸ hT60)
  have hdisj : ∀ a ∈ ({r₁, r₂, r₃} : Finset (Fin 7)),
      ∀ b ∈ ({r₄, r₅, r₆} : Finset (Fin 7)), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have h1 : a ∈ out 0 := by rw [hout0]; exact ha
    have h2 : a ∈ in0 := by rw [hin0]; exact hb
    exact (Finset.mem_sdiff.mp h2).2 h1
  have h14 : r₁ ≠ r₄ := hdisj r₁ (by simp) r₄ (by simp)
  have h15 : r₁ ≠ r₅ := hdisj r₁ (by simp) r₅ (by simp)
  have h16 : r₁ ≠ r₆ := hdisj r₁ (by simp) r₆ (by simp)
  have h24 : r₂ ≠ r₄ := hdisj r₂ (by simp) r₄ (by simp)
  have h25 : r₂ ≠ r₅ := hdisj r₂ (by simp) r₅ (by simp)
  have h26 : r₂ ≠ r₆ := hdisj r₂ (by simp) r₆ (by simp)
  have h34 : r₃ ≠ r₄ := hdisj r₃ (by simp) r₄ (by simp)
  have h35 : r₃ ≠ r₅ := hdisj r₃ (by simp) r₅ (by simp)
  have h36 : r₃ ≠ r₆ := hdisj r₃ (by simp) r₆ (by simp)
  -- Helper: every vertex is one of `0, r₁, r₂, r₃, r₄, r₅, r₆`.
  have hcover : ∀ x : Fin 7, x = 0 ∨ x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ ∨ x = r₅ ∨ x = r₆ := by
    intro x
    by_cases hx0 : x = 0
    · left; exact hx0
    · by_cases hxo : x ∈ out 0
      · rw [hout0] at hxo; simp only [Finset.mem_insert, Finset.mem_singleton] at hxo; tauto
      · have hxi : x ∈ in0 := Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hxo⟩
        rw [hin0] at hxi; simp only [Finset.mem_insert, Finset.mem_singleton] at hxi; tauto
  -- Step 1: `out r₃ = {r₄, r₅, r₆}` since `r₃` loses to `0, r₁, r₂`.
  have hout3 : out r₃ = {r₄, r₅, r₆} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have h3x : T r₃ x := (Finset.mem_filter.mp hx).2
      rcases hcover x with hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h3x ⊢
      · exact absurd h3x (hT_asym 0 r₃ hT03)
      · exact absurd h3x (hT_asym r₁ r₃ hT13)
      · exact absurd h3x (hT_asym r₂ r₃ hT23)
      · exact absurd h3x (hT_irrefl r₃)
      · simp
      · simp
      · simp
    · rw [hout_card r₃, Finset.card_insert_of_notMem (by simp [h45, h46]), Finset.card_pair h56]
  have hT34 : T r₃ r₄ := (Finset.mem_filter.mp (by rw [hout3]; simp : r₄ ∈ out r₃)).2
  have hT35 : T r₃ r₅ := (Finset.mem_filter.mp (by rw [hout3]; simp : r₅ ∈ out r₃)).2
  have hT36 : T r₃ r₆ := (Finset.mem_filter.mp (by rw [hout3]; simp : r₆ ∈ out r₃)).2
  -- Step 2: `out r₄ = {0, r₅, r₆}` since `r₄` beats `0, r₅, r₆`.
  have hout4 : out r₄ = {0, r₅, r₆} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT40⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT45⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT46⟩
    · rw [hout_card r₄, Finset.card_insert_of_notMem (by simp [h05, h06]), Finset.card_pair h56]
  have hT14 : T r₁ r₄ := (hT_total r₁ r₄ h14).resolve_right fun h => by
    have : r₁ ∈ out r₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hout4] at this; simp [h01.symm, h15, h16] at this
  have hT24 : T r₂ r₄ := (hT_total r₂ r₄ h24).resolve_right fun h => by
    have : r₂ ∈ out r₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hout4] at this; simp [h02.symm, h25, h26] at this
  -- Step 3: `out r₆ = {0, r₁, r₂}` since `r₆` loses to `r₃, r₄, r₅`.
  have hout6 : out r₆ = {0, r₁, r₂} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have h6x : T r₆ x := (Finset.mem_filter.mp hx).2
      rcases hcover x with hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h6x ⊢
      · simp
      · simp
      · simp
      · exact absurd h6x (hT_asym r₃ r₆ hT36)
      · exact absurd h6x (hT_asym r₄ r₆ hT46)
      · exact absurd h6x (hT_asym r₅ r₆ hT56)
      · exact absurd h6x (hT_irrefl r₆)
    · rw [hout_card r₆, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hT61 : T r₆ r₁ := (Finset.mem_filter.mp (by rw [hout6]; simp : r₁ ∈ out r₆)).2
  have hT62 : T r₆ r₂ := (Finset.mem_filter.mp (by rw [hout6]; simp : r₂ ∈ out r₆)).2
  -- Step 4: `out r₂ = {r₃, r₄, r₅}` since `r₂` loses to `0, r₁, r₆`.
  have hout2 : out r₂ = {r₃, r₄, r₅} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have h2x : T r₂ x := (Finset.mem_filter.mp hx).2
      rcases hcover x with hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h2x ⊢
      · exact absurd h2x (hT_asym 0 r₂ hT02)
      · exact absurd h2x (hT_asym r₁ r₂ hT12)
      · exact absurd h2x (hT_irrefl r₂)
      · simp
      · simp
      · simp
      · exact absurd h2x (hT_asym r₆ r₂ hT62)
    · rw [hout_card r₂, Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45]
  have hT25 : T r₂ r₅ := (Finset.mem_filter.mp (by rw [hout2]; simp : r₅ ∈ out r₂)).2
  -- Step 5: `out r₁ = {r₂, r₃, r₄}` since `r₁` beats `r₂, r₃, r₄`.
  have hout1 : out r₁ = {r₂, r₃, r₄} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT12⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT13⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT14⟩
    · rw [hout_card r₁, Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hT51 : T r₅ r₁ := (hT_total r₅ r₁ h15.symm).resolve_right fun h => by
    have : r₅ ∈ out r₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hout1] at this; simp [h25.symm, h35.symm, h45.symm] at this
  let f : Fin 7 → Fin 7 := ![0, r₁, r₂, r₃, r₄, r₅, r₆]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [f, h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm, h05, h05.symm,
        h06, h06.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm,
        h16, h16.symm, h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm,
        h34, h34.symm, h35, h35.symm, h36, h36.symm, h45, h45.symm, h46, h46.symm,
        h56, h56.symm] at hxy ⊢
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i => ?_⟩
  fin_cases i
  · exact ⟨hT01, hT02, hT03⟩
  · exact ⟨hT12, hT13, hT14⟩
  · exact ⟨hT23, hT24, hT25⟩
  · exact ⟨hT34, hT35, hT36⟩
  · exact ⟨hT45, hT46, hT40⟩
  · exact ⟨hT56, hT50, hT51⟩
  · exact ⟨hT60, hT61, hT62⟩


/-! ### Helper lemmas for `IsAlternatingSeven`, Lemma 1, symmetry, and perturbation -/

private lemma det2_pos_of_isAlternatingSeven {s : StepList 7} (h : s.IsAlternatingSeven)
    (a b : Fin 7) (hd : (b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 3) :
    0 < det2 (s.steps a) (s.steps b) := by
  have hb : b = a + (b - a) := (add_sub_cancel a b).symm
  rw [hb]
  rcases hd with h1 | h2 | h3
  · have : b - a = 1 := Fin.ext h1
    rw [this]; exact (h a).1
  · have : b - a = 2 := Fin.ext h2
    rw [this]; exact (h a).2.1
  · have : b - a = 3 := Fin.ext h3
    rw [this]; exact (h a).2.2

private lemma det2_neg_of_isAlternatingSeven {s : StepList 7} (h : s.IsAlternatingSeven)
    (a b : Fin 7) (hd : (b - a).val = 4 ∨ (b - a).val = 5 ∨ (b - a).val = 6) :
    det2 (s.steps a) (s.steps b) < 0 := by
  have hba : (a - b).val = 1 ∨ (a - b).val = 2 ∨ (a - b).val = 3 := by
    have : (a - b) = -(b - a) := by abel
    rw [this]
    have hv := (b - a).isLt
    rcases hd with h4 | h5 | h6 <;>
      [have h0 : b - a = 4 := Fin.ext h4;
       have h0 : b - a = 5 := Fin.ext h5;
       have h0 : b - a = 6 := Fin.ext h6] <;>
      (rw [h0]; decide)
  have hpos := det2_pos_of_isAlternatingSeven h b a hba
  rw [det2_swap (s.steps a) (s.steps b)] at hpos
  linarith

/-- Linear functional `v ↦ w.1 * v.1 + w.2 * v.2` on `Plane`. -/
private def dotLinear (w : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := w.1 * v.1 + w.2 * v.2
  map_add' u v := by simp; ring
  map_smul' r v := by simp; ring

/-- Applying Lemma 1 (`not_isSimpleWalk_of_monotoneBimodal`) to an alternating `7`-step list:
if `π` places the `3` consecutive angular steps `{i, i+1, i+2}` at cyclic positions
`start, start+1, start+2` and the two turnarounds have opposite determinant sign, then `π` is not
simple. -/
private lemma not_isSimpleWalk_of_isAlternatingSeven_lemma1 {s : StepList 7}
    (h : s.IsAlternatingSeven) (π : Equiv.Perm (Fin 7)) (i start : Fin 7)
    (hu0 : (π start - i).val = 0 ∨ (π start - i).val = 1 ∨ (π start - i).val = 2)
    (hu1 : (π (start + 1) - i).val = 0 ∨ (π (start + 1) - i).val = 1 ∨
      (π (start + 1) - i).val = 2)
    (hu2 : (π (start + 2) - i).val = 0 ∨ (π (start + 2) - i).val = 1 ∨
      (π (start + 2) - i).val = 2)
    (hturn : det2 (s.steps (π (start + 6))) (s.steps (π start)) *
      det2 (s.steps (π (start + 2))) (s.steps (π (start + 3))) < 0) :
    ¬ s.IsSimpleWalk π := by
  let g : Equiv.Perm (Fin 7) := dihedralHom 6 (.r start)
  have hg : g ∈ dihedralSubgroup 7 := by rw [← range_dihedralHom 6]; exact ⟨.r start, rfl⟩
  rw [← s.isSimpleWalk_comp_dihedral π hg]
  let π' : Equiv.Perm (Fin 7) := π * g
  have hπ' : ∀ k : Fin 7, π' k = π (k + start) := fun _ => rfl
  -- Perturbed functional `ℓ(x) = det2 (-s_{i+3}) x - ε * ⟨s_{i+3}, x⟩`
  let w : Plane := s.steps (i + 3)
  have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra hle
    have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact s.nonzero (i + 3) (Prod.ext h1 h2)
  have hdet_pos : ∀ j : Fin 7, (j - i).val < 3 → 0 < det2 (-w) (s.steps j) := by
    intro j hj
    rw [det2_neg_left, det2_swap (s.steps j) w, neg_neg]
    have hdiff : ((i + 3) - j).val = 1 ∨ ((i + 3) - j).val = 2 ∨ ((i + 3) - j).val = 3 := by
      have : (i + 3) - j = 3 - (j - i) := by abel
      rw [this]
      interval_cases hji : (j - i).val
      · have : j - i = 0 := Fin.ext hji; rw [this]; decide
      · have : j - i = 1 := Fin.ext hji; rw [this]; decide
      · have : j - i = 2 := Fin.ext hji; rw [this]; decide
    exact det2_pos_of_isAlternatingSeven h j (i + 3) hdiff
  have hdet_neg : ∀ j : Fin 7, 3 < (j - i).val → det2 (-w) (s.steps j) < 0 := by
    intro j hj
    rw [det2_neg_left]
    have hdiff : (j - (i + 3)).val = 1 ∨ (j - (i + 3)).val = 2 ∨ (j - (i + 3)).val = 3 := by
      have : j - (i + 3) = (j - i) - 3 := by abel
      rw [this]
      have hlt : (j - i).val < 7 := (j - i).isLt
      interval_cases hji : (j - i).val
      · have : j - i = 4 := Fin.ext hji; rw [this]; decide
      · have : j - i = 5 := Fin.ext hji; rw [this]; decide
      · have : j - i = 6 := Fin.ext hji; rw [this]; decide
    have hpos := det2_pos_of_isAlternatingSeven h (i + 3) j hdiff
    linarith
  -- Choose `ε > 0` smaller than `|det2 (-w) s_j| / (1 + |dotLinear w s_j|)` for all `j ≠ i + 3`.
  let ratio : Fin 7 → ℝ := fun j =>
    if j = i + 3 then 1
    else |det2 (-w) (s.steps j)| / (1 + |dotLinear w (s.steps j)|)
  have hratio_pos : ∀ j : Fin 7, 0 < ratio j := by
    intro j
    dsimp only [ratio]
    split_ifs with hji
    · norm_num
    · have hne3 : (j - i).val ≠ 3 := fun h3 => hji (by
        have : j - i = 3 := Fin.ext h3
        calc j = i + (j - i) := (add_sub_cancel i j).symm
          _ = i + 3 := by rw [this])
      have hnz : det2 (-w) (s.steps j) ≠ 0 := by
        rcases lt_or_gt_of_ne hne3 with hlt | hgt
        · exact (hdet_pos j hlt).ne'
        · exact (hdet_neg j hgt).ne
      exact div_pos (abs_pos.mpr hnz) (by positivity)
  obtain ⟨j0, -, hj0_min⟩ := Finset.exists_min_image Finset.univ ratio ⟨0, Finset.mem_univ _⟩
  let ε : ℝ := ratio j0 / 2
  have hε_pos : 0 < ε := div_pos (hratio_pos j0) (by norm_num)
  have hε_lt : ∀ j : Fin 7, j ≠ i + 3 →
      ε * |dotLinear w (s.steps j)| < |det2 (-w) (s.steps j)| := by
    intro j hj
    have hle : ratio j0 ≤ ratio j := hj0_min j (Finset.mem_univ j)
    have hε_le : ε < ratio j := by dsimp only [ε]; linarith [hratio_pos j0]
    dsimp only [ratio] at hε_le
    simp only [hj, ↓reduceIte] at hε_le
    have hden : 0 < 1 + |dotLinear w (s.steps j)| := by positivity
    have hmul : ε * (1 + |dotLinear w (s.steps j)|) < |det2 (-w) (s.steps j)| :=
      (lt_div_iff₀ hden).mp hε_le
    nlinarith [abs_nonneg (dotLinear w (s.steps j))]
  let ℓ : Plane →ₗ[ℝ] ℝ := det2Linear (-w) - ε • dotLinear w
  have hℓ_pos : ∀ j : Fin 7, (j - i).val < 3 → 0 < ℓ (s.steps j) := by
    intro j hj
    have hne : j ≠ i + 3 := fun heq => by
      subst heq
      have : (i + 3 - i : Fin 7).val = 3 := by simp
      omega
    have hp := hdet_pos j hj
    have hlt := hε_lt j hne
    rw [abs_of_pos hp] at hlt
    have hab := le_abs_self (dotLinear w (s.steps j))
    dsimp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, det2Linear_apply]
    nlinarith
  have hℓ_neg : ∀ j : Fin 7, 3 ≤ (j - i).val → ℓ (s.steps j) < 0 := by
    intro j hj
    rcases eq_or_lt_of_le hj with h3 | hgt
    · have hjeq : j = i + 3 := by
        have : j - i = 3 := Fin.ext h3.symm
        calc j = i + (j - i) := (add_sub_cancel i j).symm
          _ = i + 3 := by rw [this]
      rw [hjeq]
      dsimp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, det2Linear_apply,
        dotLinear, LinearMap.coe_mk, AddHom.coe_mk]
      change det2 (-w) w - ε * (w.1 * w.1 + w.2 * w.2) < 0
      rw [det2_neg_left, det2_self, neg_zero]
      nlinarith
    · have hne : j ≠ i + 3 := fun heq => by
        subst heq
        have : (i + 3 - i : Fin 7).val = 3 := by simp
        omega
      have hn := hdet_neg j hgt
      have hlt := hε_lt j hne
      rw [abs_of_neg hn] at hlt
      have hab := neg_le_abs (dotLinear w (s.steps j))
      dsimp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, det2Linear_apply]
      nlinarith
  -- Show `{π' 0, π' 1, π' 2}` equals `{j | (j - i).val < 3}` so `π' k` has `3 ≤ (π' k - i).val`
  -- for `k ≥ 3`.
  have hU_mem : ∀ k : Fin 7, k.val < 3 → (π' k - i).val < 3 := by
    intro k hk
    interval_cases hkv : k.val
    · have hk0 : k = 0 := Fin.ext hkv
      rw [hk0, hπ', zero_add]; omega
    · have hk1 : k = 1 := Fin.ext hkv
      rw [hk1, hπ', add_comm 1 start]; omega
    · have hk2 : k = 2 := Fin.ext hkv
      rw [hk2, hπ', add_comm 2 start]; omega
  have hD_mem : ∀ k : Fin 7, 3 ≤ k.val → 3 ≤ (π' k - i).val := by
    intro k hk
    by_contra hlt
    push Not at hlt
    let U : Finset (Fin 7) := Finset.univ.filter fun j : Fin 7 => (j - i).val < 3
    have hU_card : U.card = 3 := by
      have hU_eq : U = {i, i + 1, i + 2} := by
        ext j
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hj
          interval_cases hji : (j - i).val
          · left; have : j - i = 0 := Fin.ext hji; exact sub_eq_zero.mp this
          · right; left; have : j - i = 1 := Fin.ext hji; exact eq_add_of_sub_eq' this
          · right; right; have : j - i = 2 := Fin.ext hji; exact eq_add_of_sub_eq' this
        · rintro (rfl | rfl | rfl) <;> simp
      rw [hU_eq]
      have h01 : i ≠ i + 1 := fun h0 => by
        have : (0 : Fin 7) = 1 := by simpa using congrArg (· - i) h0
        exact absurd this (by decide)
      have h02 : i ≠ i + 2 := fun h0 => by
        have : (0 : Fin 7) = 2 := by simpa using congrArg (· - i) h0
        exact absurd this (by decide)
      have h12 : i + 1 ≠ i + 2 := fun h0 => by
        have : (1 : Fin 7) = 2 := by simpa using congrArg (· - i) h0
        exact absurd this (by decide)
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    let S4 : Finset (Fin 7) := {0, 1, 2, k}
    have hS4_card : S4.card = 4 := by
      have hk0 : k ≠ 0 := fun h0 => by subst h0; simp at hk
      have hk1 : k ≠ 1 := fun h0 => by subst h0; simp at hk
      have hk2 : k ≠ 2 := fun h0 => by subst h0; simp at hk
      rw [Finset.card_insert_of_notMem (by simp [hk0.symm]),
        Finset.card_insert_of_notMem (by simp [hk1.symm]),
        Finset.card_pair hk2.symm]
    have himg_sub : S4.image π' ⊆ U := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hU_mem 0 (by decide)
      · exact hU_mem 1 (by decide)
      · exact hU_mem 2 (by decide)
      · exact hlt
    have hcard_le := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ π'.injective, hS4_card, hU_card] at hcard_le
    omega
  apply s.not_isSimpleWalk_of_monotoneBimodal (by omega) π' 3 (by omega) (by omega) ℓ
  · intro k hk; exact hℓ_pos (π' k) (hU_mem k hk)
  · intro k hk; exact hℓ_neg (π' k) (hD_mem k hk)
  · change det2 (s.steps (π' 6)) (s.steps (π' 0)) *
      det2 (s.steps (π' 2)) (s.steps (π' 3)) < 0
    rw [hπ', hπ', hπ', hπ', zero_add, add_comm (6 : Fin 7) start,
      add_comm (2 : Fin 7) start, add_comm (3 : Fin 7) start]
    exact hturn

/-- Reflection on `Plane`: `(x, y) ↦ (x, -y)`. -/
private def reflectYSeven : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Reflection permutation `i ↦ 4 - i` on `Fin 7` (swaps `0 ↔ 4`, `1 ↔ 3`, fixes `2`). -/
private def reflectSeven : Equiv.Perm (Fin 7) where
  toFun i := 4 - i
  invFun i := 4 - i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- By reflection symmetry (`reflectYSeven` + `reflectSeven`), any alternating `7`-step list can
be replaced by one with identical `treatProb` satisfying `det2 s_0 s_2 ≤ det2 s_2 s_4`. -/
private lemma exists_reflect_isAlternatingSeven {s : StepList 7} (h : s.IsAlternatingSeven) :
    ∃ s' : StepList 7, s'.treatProb = s.treatProb ∧ s'.IsAlternatingSeven ∧
      det2 (s'.steps 0) (s'.steps 2) ≤ det2 (s'.steps 2) (s'.steps 4) := by
  by_cases hle : det2 (s.steps 0) (s.steps 2) ≤ det2 (s.steps 2) (s.steps 4)
  · exact ⟨s, rfl, h, hle⟩
  · let s' : StepList 7 := (s.relabel reflectSeven).mapLinear reflectYSeven
    have hdet : ∀ a b : Fin 7,
        det2 (s'.steps a) (s'.steps b) = det2 (s.steps (4 - b)) (s.steps (4 - a)) := by
      intro a b
      change det2 (reflectYSeven (s.steps (4 - a))) (reflectYSeven (s.steps (4 - b))) = _
      simp only [reflectYSeven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, det2]
      ring
    refine ⟨s', ?_, ?_, ?_⟩
    · rw [StepList.treatProb_mapLinear, StepList.treatProb_relabel]
    · intro i
      rw [hdet, hdet, hdet]
      have h1 : (4 - i) - (4 - (i + 1)) = 1 := by abel
      have h2 : (4 - i) - (4 - (i + 2)) = 2 := by abel
      have h3 : (4 - i) - (4 - (i + 3)) = 3 := by abel
      refine ⟨det2_pos_of_isAlternatingSeven h _ _ (Or.inl (by rw [h1]; rfl)),
        det2_pos_of_isAlternatingSeven h _ _ (Or.inr (Or.inl (by rw [h2]; rfl))),
        det2_pos_of_isAlternatingSeven h _ _ (Or.inr (Or.inr (by rw [h3]; rfl)))⟩
    · rw [hdet, hdet]
      have h40 : (4 : Fin 7) - 0 = 4 := by decide
      have h42 : (4 : Fin 7) - 2 = 2 := by decide
      have h44 : (4 : Fin 7) - 4 = 0 := by decide
      rw [h40, h42, h44]
      linarith

/-- Explicit zero-sum pairwise-noncollinear perturbation direction for `n = 7`. -/
private def perturbDirSeven : Fin 7 → Plane :=
  ![(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (-6, -15)]

private lemma sum_perturbDirSeven : ∑ i : Fin 7, perturbDirSeven i = 0 := by
  rw [Fin.sum_univ_seven]
  ext <;> norm_num [perturbDirSeven]

private lemma det2_perturbDirSeven_ne {i j : Fin 7} (hij : i ≠ j) :
    det2 (perturbDirSeven i) (perturbDirSeven j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [perturbDirSeven, det2]

/-- General-position perturbation for `n = 7`: within any `δ > 0`, there is an admissible `s'`
with `s.treatProb ≤ s'.treatProb` and `det2 (s'.steps i) (s'.steps j) ≠ 0` for all `i ≠ j`. -/
private lemma exists_perturb_no_collinear_seven (s : StepList 7) :
    ∃ s' : StepList 7, s.treatProb ≤ s'.treatProb ∧
      ∀ i j : Fin 7, i ≠ j → det2 (s'.steps i) (s'.steps j) ≠ 0 := by
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  -- Each condition `s_i + t p_i = 0` or `det2 (s_i + t p_i) (s_j + t p_j) = 0` has finitely many
  -- real roots `t`.
  let badZero (i : Fin 7) : Set ℝ := {t : ℝ | s.steps i + t • perturbDirSeven i = 0}
  have hbadZero_fin : ∀ i : Fin 7, (badZero i).Finite := by
    intro i
    have hp1 : (perturbDirSeven i).1 ≠ 0 := by fin_cases i <;> norm_num [perturbDirSeven]
    refine (Set.finite_singleton (-(s.steps i).1 / (perturbDirSeven i).1)).subset fun t ht => ?_
    have hx := congrArg Prod.fst ht
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx
    rw [Set.mem_singleton_iff]
    field_simp [hp1]
    linarith
  let badDet (p : Fin 7 × Fin 7) : Set ℝ :=
    if p.1 = p.2 then ∅
    else {t : ℝ | det2 (s.steps p.1 + t • perturbDirSeven p.1)
      (s.steps p.2 + t • perturbDirSeven p.2) = 0}
  have hbadDet_fin : ∀ p : Fin 7 × Fin 7, (badDet p).Finite := by
    intro ⟨i, j⟩
    dsimp only [badDet]
    split_ifs with hij
    · exact Set.finite_empty
    · let c2 : ℝ := det2 (perturbDirSeven i) (perturbDirSeven j)
      let c1 : ℝ := det2 (s.steps i) (perturbDirSeven j) + det2 (perturbDirSeven i) (s.steps j)
      let c0 : ℝ := det2 (s.steps i) (s.steps j)
      have hc2 : c2 ≠ 0 := det2_perturbDirSeven_ne hij
      -- A quadratic `c2 * t^2 + c1 * t + c0 = 0` with `c2 ≠ 0` has at most 2 roots.
      let disc : ℝ := c1 ^ 2 - 4 * c2 * c0
      let roots : Set ℝ :=
        {(-c1 + Real.sqrt disc) / (2 * c2), (-c1 - Real.sqrt disc) / (2 * c2)}
      refine (Set.toFinite roots).subset fun t ht => ?_
      have hquad : c2 * t ^ 2 + c1 * t + c0 = 0 := by
        change det2 (s.steps i + t • perturbDirSeven i) (s.steps j + t • perturbDirSeven j) = 0
          at ht
        rw [← ht]
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          c2, c1, c0]
        ring
      have hsq : (2 * c2 * t + c1) ^ 2 = disc := by
        dsimp only [disc]; linear_combination 4 * c2 * hquad
      have hdisc_nonneg : 0 ≤ disc := hsq ▸ sq_nonneg _
      have habs : 2 * c2 * t + c1 = Real.sqrt disc ∨ 2 * c2 * t + c1 = -Real.sqrt disc := by
        have h1 : (2 * c2 * t + c1) ^ 2 = (Real.sqrt disc) ^ 2 := by
          rw [hsq, Real.sq_sqrt hdisc_nonneg]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
      rcases habs with hpos | hneg
      · left; field_simp [hc2]; linarith
      · right; rw [Set.mem_singleton_iff]; field_simp [hc2]; linarith
  let badAll : Set ℝ := (⋃ i : Fin 7, badZero i) ∪ (⋃ p : Fin 7 × Fin 7, badDet p)
  have hbadAll_fin : badAll.Finite :=
    (Set.finite_iUnion hbadZero_fin).union (Set.finite_iUnion hbadDet_fin)
  have hIoo_inf : (Set.Ioo (0 : ℝ) (δ / 16)).Infinite :=
    Set.Ioo_infinite (div_pos hδ (by norm_num))
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hIoo_inf.sdiff hbadAll_fin).nonempty
  have ht_nz : ∀ i : Fin 7, s.steps i + t • perturbDirSeven i ≠ 0 := fun i hi =>
    ht_good (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have ht_det : ∀ i j : Fin 7, i ≠ j →
      det2 (s.steps i + t • perturbDirSeven i) (s.steps j + t • perturbDirSeven j) ≠ 0 := by
    intro i j hij h0
    apply ht_good
    right
    refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
    dsimp only [badDet]
    simp only [hij, ↓reduceIte]
    exact h0
  let s' : StepList 7 :=
    { steps := fun i => s.steps i + t • perturbDirSeven i
      nonzero := ht_nz
      sum_eq_zero := by
        rw [Finset.sum_add_distrib, s.sum_eq_zero, zero_add, ← Finset.smul_sum,
          sum_perturbDirSeven, smul_zero] }
  refine ⟨s', hclose s' fun i => ?_, ht_det⟩
  have hb1 : |(perturbDirSeven i).1| ≤ 6 := by fin_cases i <;> norm_num [perturbDirSeven]
  have hb2 : |(perturbDirSeven i).2| ≤ 15 := by fin_cases i <;> norm_num [perturbDirSeven]
  constructor
  · change |(s.steps i).1 + t * (perturbDirSeven i).1 - (s.steps i).1| < δ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_Ioo.1]
    nlinarith [ht_Ioo.1, ht_Ioo.2, hb1, hb2]
  · change |(s.steps i).2 + t * (perturbDirSeven i).2 - (s.steps i).2| < δ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_Ioo.1]
    nlinarith [ht_Ioo.1, ht_Ioo.2, hb1, hb2]


/-! ### Kernel-verified finite certificate (`≤ 120 / 360`) -/

private def pairs15 : List (Nat × Nat) :=
  [1, 2, 3, 4, 5, 6].flatMap fun a =>
    ([1, 2, 3, 4, 5, 6].filter fun b => a < b).map fun b => (a, b)

private def perms4 (xs : List Nat) : List (List Nat) :=
  match xs with
  | [a, b, c, d] =>
    [ [a, b, c, d], [a, b, d, c], [a, c, b, d], [a, c, d, b], [a, d, b, c], [a, d, c, b],
      [b, a, c, d], [b, a, d, c], [b, c, a, d], [b, c, d, a], [b, d, a, c], [b, d, c, a],
      [c, a, b, d], [c, a, d, b], [c, b, a, d], [c, b, d, a], [c, d, a, b], [c, d, b, a],
      [d, a, b, c], [d, a, c, b], [d, b, a, c], [d, b, c, a], [d, c, a, b], [d, c, b, a] ]
  | _ => []

private def blockCycles (ab : Nat × Nat) : List (List Nat) :=
  let rem := [1, 2, 3, 4, 5, 6].filter fun x => x != ab.1 && x != ab.2
  (perms4 rem).map fun mid => 0 :: ab.1 :: mid ++ [ab.2]

private def detPos7 (a b : Nat) : Bool :=
  let d := (b + 7 - a) % 7
  d == 1 || d == 2 || d == 3

private def isInBlock (i x : Nat) : Bool :=
  let d := (x + 7 - i) % 7
  d == 0 || d == 1 || d == 2

private def hasLemma1At (c : List Nat) (i start : Nat) : Bool :=
  let u1 := c.getD (start % 7) 0
  let u2 := c.getD ((start + 1) % 7) 0
  let u3 := c.getD ((start + 2) % 7) 0
  let d1 := c.getD ((start + 3) % 7) 0
  let d4 := c.getD ((start + 6) % 7) 0
  isInBlock i u1 && isInBlock i u2 && isInBlock i u3 &&
    (detPos7 d4 u1 != detPos7 u3 d1)

private def isLemma1Elim (c : List Nat) : Bool :=
  [0, 1, 2, 3, 4, 5, 6].any fun i =>
    [0, 1, 2, 3, 4, 5, 6].any fun start =>
      hasLemma1At c i start

private def survBlocks : List (List (List Nat)) :=
  pairs15.map fun ab => (blockCycles ab).filter fun c => !isLemma1Elim c

private def survBlocksVal : List (List (List Nat)) := [
  [[0,1,3,4,5,6,2], [0,1,3,5,4,6,2], [0,1,4,3,5,6,2], [0,1,4,5,3,6,2], [0,1,5,3,6,4,2],
   [0,1,5,4,6,3,2], [0,1,5,6,3,4,2], [0,1,5,6,4,3,2], [0,1,6,3,4,5,2], [0,1,6,3,5,4,2],
   [0,1,6,4,3,5,2], [0,1,6,4,5,3,2], [0,1,6,5,3,4,2], [0,1,6,5,4,3,2]],
  [[0,1,2,6,4,5,3], [0,1,2,6,5,4,3], [0,1,4,2,5,6,3], [0,1,4,2,6,5,3], [0,1,4,5,2,6,3],
   [0,1,4,5,6,2,3], [0,1,4,6,2,5,3], [0,1,5,2,4,6,3], [0,1,5,2,6,4,3], [0,1,5,4,2,6,3],
   [0,1,5,6,4,2,3], [0,1,6,4,2,5,3], [0,1,6,4,5,2,3], [0,1,6,5,2,4,3], [0,1,6,5,4,2,3]],
  [[0,1,2,3,5,6,4], [0,1,2,3,6,5,4], [0,1,2,5,3,6,4], [0,1,2,5,6,3,4], [0,1,3,2,5,6,4],
   [0,1,3,5,2,6,4], [0,1,3,5,6,2,4], [0,1,3,6,2,5,4], [0,1,3,6,5,2,4], [0,1,5,2,3,6,4],
   [0,1,5,2,6,3,4], [0,1,5,3,2,6,4], [0,1,5,3,6,2,4], [0,1,5,6,2,3,4], [0,1,6,2,3,5,4],
   [0,1,6,2,5,3,4]],
  [[0,1,2,3,4,6,5], [0,1,2,3,6,4,5], [0,1,2,4,3,6,5], [0,1,2,4,6,3,5], [0,1,3,2,4,6,5],
   [0,1,3,4,6,2,5], [0,1,3,6,2,4,5], [0,1,3,6,4,2,5], [0,1,4,2,3,6,5], [0,1,4,2,6,3,5],
   [0,1,4,3,6,2,5], [0,1,4,6,2,3,5], [0,1,4,6,3,2,5], [0,1,6,2,3,4,5], [0,1,6,2,4,3,5]],
  [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [0,1,2,4,3,5,6], [0,1,2,4,5,3,6], [0,1,2,5,3,4,6],
   [0,1,2,5,4,3,6], [0,1,3,2,4,5,6], [0,1,3,2,5,4,6], [0,1,3,4,2,5,6], [0,1,3,5,2,4,6],
   [0,1,4,2,3,5,6], [0,1,4,2,5,3,6], [0,1,4,3,2,5,6], [0,1,4,5,2,3,6], [0,1,5,3,4,2,6],
   [0,1,5,4,3,2,6]],
  [[0,2,1,5,4,6,3], [0,2,1,5,6,4,3], [0,2,1,6,4,5,3], [0,2,1,6,5,4,3], [0,2,4,1,5,6,3],
   [0,2,4,1,6,5,3], [0,2,4,5,1,6,3], [0,2,4,5,6,1,3], [0,2,4,6,1,5,3], [0,2,4,6,5,1,3],
   [0,2,5,1,4,6,3], [0,2,5,1,6,4,3], [0,2,5,4,1,6,3], [0,2,5,4,6,1,3], [0,2,5,6,1,4,3],
   [0,2,6,1,5,4,3], [0,2,6,4,1,5,3], [0,2,6,5,1,4,3], [0,2,6,5,4,1,3]],
  [[0,2,1,3,5,6,4], [0,2,1,3,6,5,4], [0,2,3,5,1,6,4], [0,2,3,5,6,1,4], [0,2,3,6,1,5,4],
   [0,2,3,6,5,1,4], [0,2,5,1,3,6,4], [0,2,5,1,6,3,4], [0,2,5,3,1,6,4], [0,2,5,3,6,1,4],
   [0,2,5,6,1,3,4], [0,2,5,6,3,1,4], [0,2,6,1,3,5,4], [0,2,6,3,1,5,4], [0,2,6,3,5,1,4],
   [0,2,6,5,1,3,4], [0,2,6,5,3,1,4]],
  [[0,2,1,3,4,6,5], [0,2,1,3,6,4,5], [0,2,1,4,3,6,5], [0,2,1,4,6,3,5], [0,2,3,1,4,6,5],
   [0,2,3,4,6,1,5], [0,2,3,6,1,4,5], [0,2,3,6,4,1,5], [0,2,4,1,3,6,5], [0,2,4,1,6,3,5],
   [0,2,4,3,6,1,5], [0,2,4,6,1,3,5], [0,2,4,6,3,1,5], [0,2,6,1,3,4,5], [0,2,6,1,4,3,5],
   [0,2,6,3,1,4,5], [0,2,6,3,4,1,5], [0,2,6,4,1,3,5], [0,2,6,4,3,1,5]],
  [[0,2,1,3,4,5,6], [0,2,1,3,5,4,6], [0,2,1,4,3,5,6], [0,2,1,4,5,3,6], [0,2,3,1,4,5,6],
   [0,2,3,4,5,1,6], [0,2,3,5,1,4,6], [0,2,4,1,3,5,6], [0,2,4,1,5,3,6], [0,2,4,3,5,1,6],
   [0,2,4,5,1,3,6], [0,2,5,1,3,4,6], [0,2,5,1,4,3,6], [0,2,5,3,1,4,6], [0,2,5,4,1,3,6]],
  [[0,3,1,2,5,6,4], [0,3,1,5,2,6,4], [0,3,1,5,6,2,4], [0,3,1,6,2,5,4], [0,3,1,6,5,2,4],
   [0,3,2,5,1,6,4], [0,3,2,5,6,1,4], [0,3,2,6,1,5,4], [0,3,2,6,5,1,4], [0,3,5,1,2,6,4],
   [0,3,5,1,6,2,4], [0,3,5,2,1,6,4], [0,3,5,2,6,1,4], [0,3,5,6,1,2,4], [0,3,5,6,2,1,4],
   [0,3,6,1,2,5,4], [0,3,6,1,5,2,4], [0,3,6,2,1,5,4], [0,3,6,2,5,1,4], [0,3,6,5,1,2,4],
   [0,3,6,5,2,1,4]],
  [[0,3,1,2,4,6,5], [0,3,1,4,6,2,5], [0,3,1,6,2,4,5], [0,3,1,6,4,2,5], [0,3,2,1,4,6,5],
   [0,3,2,4,6,1,5], [0,3,2,6,1,4,5], [0,3,2,6,4,1,5], [0,3,4,1,6,2,5], [0,3,4,6,1,2,5],
   [0,3,4,6,2,1,5], [0,3,6,1,2,4,5], [0,3,6,1,4,2,5], [0,3,6,2,1,4,5], [0,3,6,2,4,1,5],
   [0,3,6,4,1,2,5], [0,3,6,4,2,1,5]],
  [[0,3,1,2,4,5,6], [0,3,1,2,5,4,6], [0,3,1,4,2,5,6], [0,3,1,4,5,2,6], [0,3,1,5,2,4,6],
   [0,3,1,5,4,2,6], [0,3,2,1,4,5,6], [0,3,2,4,5,1,6], [0,3,2,5,1,4,6], [0,3,4,1,2,5,6],
   [0,3,4,1,5,2,6], [0,3,4,2,5,1,6], [0,3,4,5,1,2,6], [0,3,5,1,2,4,6], [0,3,5,1,4,2,6],
   [0,3,5,2,1,4,6]],
  [[0,4,1,2,6,3,5], [0,4,1,3,2,6,5], [0,4,1,3,6,2,5], [0,4,1,6,2,3,5], [0,4,1,6,3,2,5],
   [0,4,2,1,6,3,5], [0,4,2,3,1,6,5], [0,4,2,6,1,3,5], [0,4,2,6,3,1,5], [0,4,3,1,2,6,5],
   [0,4,3,1,6,2,5], [0,4,3,2,1,6,5], [0,4,3,2,6,1,5], [0,4,3,6,1,2,5], [0,4,3,6,2,1,5],
   [0,4,6,1,2,3,5], [0,4,6,1,3,2,5], [0,4,6,2,1,3,5], [0,4,6,3,2,1,5]],
  [[0,4,1,2,5,3,6], [0,4,1,3,5,2,6], [0,4,1,5,2,3,6], [0,4,1,5,3,2,6], [0,4,2,1,5,3,6],
   [0,4,2,3,1,5,6], [0,4,2,5,1,3,6], [0,4,2,5,3,1,6], [0,4,3,1,5,2,6], [0,4,3,2,1,5,6],
   [0,4,3,5,2,1,6], [0,4,5,1,2,3,6], [0,4,5,2,3,1,6], [0,4,5,3,1,2,6], [0,4,5,3,2,1,6]],
  [[0,5,1,2,3,4,6], [0,5,1,2,4,3,6], [0,5,1,3,2,4,6], [0,5,1,4,2,3,6], [0,5,2,3,4,1,6],
   [0,5,2,4,3,1,6], [0,5,3,1,4,2,6], [0,5,3,2,4,1,6], [0,5,3,4,1,2,6], [0,5,3,4,2,1,6],
   [0,5,4,1,3,2,6], [0,5,4,2,3,1,6], [0,5,4,3,1,2,6], [0,5,4,3,2,1,6]]
]

private def isBadMidIn (c : List Nat) (x mid y : Nat) : Bool :=
  [0, 1, 2, 3, 4, 5, 6].any fun j =>
    let t0 := c.getD (j % 7) 0
    let t1 := c.getD ((j + 1) % 7) 0
    let t2 := c.getD ((j + 2) % 7) 0
    t1 == mid && ((t0 == x && t2 == y) || (t0 == y && t2 == x))

private lemma isBadMidIn_comm (c : List Nat) (x mid y : Nat) :
    isBadMidIn c x mid y = isBadMidIn c y mid x := by
  dsimp only [isBadMidIn]
  congr 1; funext j; simp [Bool.or_comm]

private def blkMask (p : List Nat → Bool) (blk : List (List Nat)) : Nat :=
  blk.foldl (fun st cyc => 2 * st + if p cyc then 1 else 0) 0

private def maskOfBlocksVal (p : List Nat → Bool) : Nat :=
  survBlocksVal.foldl (fun acc blk => acc * (2 ^ blk.length) + blkMask p blk) 0

private def tripleNat (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (0, 2, 4)
  | 1 => (5, 0, 2)
  | 2 => (2, 4, 6)
  | 3 => (5, 6, 2)
  | 4 => (3, 4, 0)
  | 5 => (2, 3, 6)
  | 6 => (6, 0, 3)
  | 7 => (3, 5, 0)
  | 8 => (1, 2, 5)
  | 9 => (1, 3, 5)
  | 10 => (4, 5, 1)
  | 11 => (6, 1, 3)
  | 12 => (0, 1, 4)
  | 13 => (4, 6, 1)
  | _ => (0, 0, 0)

private def tripleKeepVal (i m : Nat) : Nat :=
  let (a, b, c) := tripleNat i
  match m with
  | 0 => maskOfBlocksVal fun cyc => !isBadMidIn cyc b a c
  | 1 => maskOfBlocksVal fun cyc => !isBadMidIn cyc a b c
  | _ => maskOfBlocksVal fun cyc => !isBadMidIn cyc a c b

private def tripleMask (i m : Nat) : Nat :=
  match i, m with
  | 0, 0 => 0xfffffffffffffffffffffffe0000ffffffffffffffffffffffffffffffffff
  | 0, 1 => 0xf5b7ffffffffffffffff03ffffffff07ffc3ffffffffffffffffffffffffff
  | 0, 2 => 0xffffffffebbffffffffffffffffffffffffff5f6dbfffffffff87ffe1fffff
  | 1, 0 => 0xffffffffffffd6bfffffffffffffffffffffffffff5e6dffffd7db7ffffcff
  | 1, 1 => 0xffffffffffffffffffffffffffff00001fffffffffffffffffffffffffffff
  | 1, 2 => 0xff5ffffffffffffffffffc1ff81ffffffffc3fffffffffffffffffffffffff
  | 2, 0 => 0xffffbeffefbfedefffdffffffffffffffffff7f7ffbffbfbfdfe7fffffff7f
  | 2, 1 => 0xf7fffb3fffff37fffbfff3ffffffffe7fffffffffed7fef7fbfffffffff7ff
  | 2, 2 => 0xbffdf5ffdf7fdf7ffffffff7ffffffff9fffefefff7dbfffffffffbfffffff
  | 3, 0 => 0xffff7fef3bfffffff77fffdfff9fffffffffdd7ffdffffdfbfffffffffffff
  | 3, 1 => 0x5ffeafffefdffffffffffff9fffcfffffffff7df7fffffffffbfbfffffffff
  | 3, 2 => 0xffffd5ffd6f7deffffffffffffffffffffffebfdf77effefdfdfdff7efffff
  | 4, 0 => 0xfffefdeffffffffffffafecbfffffffffffffffffffe3fff87ffffffffffff
  | 4, 1 => 0xffffffff7ed7fffffffffffffdbdffffffffffffffffffffffff81ffe3ffff
  | 4, 2 => 0xffffffffffffffffffffffffffffffffffffc00001ffffffffffffffffffff
  | 5, 0 => 0xffffefffff4fff5fffefffffffffffffffffff9ffff9ffffffaff7fdfffff7
  | 5, 1 => 0xfbfffffdfdfdfbbfffbfffffe7fffcfffffffffffffffffffff7ffdbfdfbff
  | 5, 2 => 0xefffdefff6bfecfffffffffffff3fffe7fffffffe7fff3ffff5f7dffffffff
  | 6, 0 => 0xfffffffffffffffebebffffffffffffffdeabfffffffffffffffffeabdebff
  | 6, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffff
  | 6, 2 => 0xffff5afffffffffffff75d7fffffffffffffffff81ffc0ffffffffffffffff
  | 7, 0 => 0xfffdb7bffffffffffffdb7f7ffffffffffffffe07ffffffff8ffffffffffff
  | 7, 1 => 0xffffffffffff7d6fffffffffffffefadbfffffffffffffffff6afebfffff0f
  | 7, 2 => 0xfffffffffffffffffffffffffffffffffffffffffe0000ffffffffffffffff
  | 8, 0 => 0xfffffffffffffffffff3ffffffffffffffffffefebffbefff3fffddef5cfff
  | 8, 1 => 0xfffffffe7fffffff3fffffffffffffffffffdffbbdff7dbfbefffbeffbffff
  | 8, 2 => 0xfffff9fffcfffffffffffcfff9fffffffffceeffd7fffff74ffffffbafffff
  | 9, 0 => 0xfffffffffffffffffffffbfffbf5fff7dff9e7fffffffff3ffff7fff2ff7ff
  | 9, 1 => 0xbfffffffcffffffffbfffffefeeeffefb7df7ffffffffffffffeffb7df7f7f
  | 9, 2 => 0xf7ffffffff3fffffffdff7f7bffbffffffa7ffe7fffffffff9fffffcffffff
  | 10, 0 => 0xefffcfffffffffffffbfff7dfffffdfefcffbffffffbf7edfffffffffffff7
  | 10, 1 => 0xfbfffeffffffffffffe7dfefeff7ffffff7bffbfeffffffaf7fffffffdffff
  | 10, 2 => 0xffffffffffffffffffff7df3f7fbfeff7faeffdff7fdfbff5dfffff9fffbff
  | 11, 0 => 0xff3fffffffffffffffffdf7fed7ffd9fffffffff9fffcffffff3fbffffffff
  | 11, 1 => 0xffffffffffffffffffffefbffeafffebfffff9ffff9ffffffffcdf7fdefefb
  | 11, 2 => 0xfffffffff3ffe7ffffffffff7bd7bf76fffbbfffffffffffffdf7fffbfffff
  | 12, 0 => 0xfffffff80007ffffffffffffffffffffffffffffffffffffffffffffffffff
  | 12, 1 => 0xcfff07fffffff83ffc3fffffffffffffffffffffffffffffffffffffffffff
  | 12, 2 => 0xffffffffffffffffffffffffd75affffffffff5d75ffffffff07ffe1ffffff
  | 13, 0 => 0xfffff7ffffffff3ffffffdf7ffffe6ffbfbf7fffff6dfdff7effffffffffff
  | 13, 1 => 0xffcfff9ffffffffffffdf6bfbefffbeffffffefbffd77ffffffffe7fffffff
  | 13, 2 => 0xffffffffffffffffffffbf5fdf7ffdbdffffff7dfffaefffffe7fffffffdbf
  | _, _ => 0

private def forbMask (i m : Nat) : Nat :=
  match i, m with
  | 0, 0 => 0x2000
  | 0, 1 => 0x90
  | 0, 2 => 0x1000000000
  | 1, 0 => 0x2000000
  | 1, 1 => 0x400000
  | 1, 2 => 0x200
  | 2, 0 => 0x400
  | 2, 1 => 0x10000000000
  | 2, 2 => 0x8000
  | 3, 0 => 0x2000000
  | 3, 1 => 0x8000
  | 3, 2 => 0x0
  | 4, 0 => 0x880000
  | 4, 1 => 0x1000000000
  | 4, 2 => 0x0
  | 5, 0 => 0x0
  | 5, 1 => 0x200040000
  | 5, 2 => 0x0
  | 6, 0 => 0x800000000
  | 6, 1 => 0x200000
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x10000000
  | 7, 2 => 0x0
  | 8, 0 => 0xa0000000
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | 9, 0 => 0x80000000
  | 9, 1 => 0x400000000
  | 9, 2 => 0x0
  | 10, 0 => 0x22000000000
  | 10, 1 => 0x0
  | 10, 2 => 0x0
  | 11, 0 => 0x0
  | 11, 1 => 0x10000000000
  | 11, 2 => 0x0
  | 12, 0 => 0x0
  | 12, 1 => 0x8000000000
  | 12, 2 => 0x0
  | 13, 0 => 0x0
  | 13, 1 => 0x0
  | 13, 2 => 0x0
  | _, _ => 0

private def pop248 (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& 0x55555555555555555555555555555555555555555555555555555555555555)
  let m2 := 0x33333333333333333333333333333333333333333333333333333333333333
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x + (x >>> 4)) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  ((x * 0x1010101010101010101010101010101010101010101010101010101010101) >>> 240) &&& 0xff

private def allMask248 : Nat :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def checkDFS : Nat → Nat → Nat → Bool
  | 0, m, _ => pop248 m ≤ 120
  | fuel + 1, m, forb =>
    if pop248 m ≤ 120 then true
    else
      let i := 14 - (fuel + 1)
      let b0 := ((forb >>> (3 * i)) &&& 1) == 0
      let b1 := ((forb >>> (3 * i + 1)) &&& 1) == 0
      let b2 := ((forb >>> (3 * i + 2)) &&& 1) == 0
      (!b0 || checkDFS fuel (m &&& tripleMask i 0) (forb ||| forbMask i 0)) &&
      (!b1 || checkDFS fuel (m &&& tripleMask i 1) (forb ||| forbMask i 1)) &&
      (!b2 || checkDFS fuel (m &&& tripleMask i 2) (forb ||| forbMask i 2))

private theorem survBlocks_eq : survBlocks = survBlocksVal := by decide

private theorem survBlocksVal_len_sum : (survBlocksVal.map List.length).sum = 248 := by decide

private theorem masks_match :
    (List.range 14).all (fun i =>
      (List.range 3).all (fun m => tripleMask i m == tripleKeepVal i m)) = true := by
  decide

private theorem cert_ok : checkDFS 14 allMask248 4 = true := by decide

/-! ### Soundness of `pop248` -/

private def repByte (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => repByte b n * 256 + b

private def popByte (b : Nat) : Nat :=
  let b := b - ((b >>> 1) &&& 0x55)
  let b := (b &&& 0x33) + ((b >>> 2) &&& 0x33)
  (b + (b >>> 4)) &&& 0x0f

private def bitCount (k x : Nat) : Nat :=
  ∑ j ∈ Finset.range k, if x.testBit j then 1 else 0

private lemma popByte_check_all :
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let b := hi * 16 + lo
        (popByte b == bitCount 8 b) && (popByte b ≤ 8))) = true := by
  decide

private lemma popByte_eq (b : Fin 256) : popByte b.val = bitCount 8 b.val := by
  have h := popByte_check_all
  rw [List.all_eq_true] at h
  have h1 := h (b.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, beq_iff_eq, show b.val / 16 * 16 + b.val % 16 = b.val by omega] at h2
  exact h2.1

private lemma popByte_le (b : Fin 256) : popByte b.val ≤ 8 := by
  have h := popByte_check_all
  rw [List.all_eq_true] at h
  have h1 := h (b.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show b.val / 16 * 16 + b.val % 16 = b.val by omega] at h2
  exact of_decide_eq_true h2.2

private def swar1 (n x : Nat) : Nat := x - ((x >>> 1) &&& repByte 0x55 n)
private def swar2 (n x : Nat) : Nat :=
  (x &&& repByte 0x33 n) + ((x >>> 2) &&& repByte 0x33 n)
private def swar3 (n x : Nat) : Nat := (x + (x >>> 4)) &&& repByte 0x0f n

private lemma testBit_mul_256_add (q r j : Nat) (hr : r < 256) :
    (q * 256 + r).testBit j = if j < 8 then r.testBit j else q.testBit (j - 8) := by
  have h256 : (256 : Nat) = 2 ^ 8 := by norm_num
  rw [h256, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr j]

private lemma land_mul_256_add (q1 r1 q2 r2 : Nat) (hr1 : r1 < 256) (hr2 : r2 < 256) :
    (q1 * 256 + r1) &&& (q2 * 256 + r2) = (q1 &&& q2) * 256 + (r1 &&& r2) := by
  have hr12 : (r1 &&& r2) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_mul_256_add _ _ j hr1, testBit_mul_256_add _ _ j hr2,
    testBit_mul_256_add _ _ j hr12]
  split_ifs <;> rw [Nat.testBit_and]

private lemma swar1_step (n q r : Nat) (hr : r < 256) :
    swar1 (n + 1) (q * 256 + r) = swar1 n q * 256 + (r - ((r >>> 1) &&& 0x55)) := by
  have hland : ((q * 256 + r) >>> 1) &&& (repByte 0x55 n * 256 + 0x55) =
      ((q >>> 1) &&& repByte 0x55 n) * 256 + ((r >>> 1) &&& 0x55) := by
    have hlt : ((r >>> 1) &&& 0x55) < 256 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_mul_256_add _ _ (1 + j) hr,
      testBit_mul_256_add _ _ j (by norm_num : (0x55 : Nat) < 256),
      testBit_mul_256_add _ _ j hlt]
    split_ifs with h1 h2
    · rw [Nat.testBit_and, Nat.testBit_shiftRight]
    · omega
    · have hj7 : j = 7 := by omega
      subst hj7
      simp [Nat.testBit_and, show (0x55 : Nat).testBit 7 = false by decide]
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, show 1 + j - 8 = 1 + (j - 8) by omega]
  have hle_q : ((q >>> 1) &&& repByte 0x55 n) ≤ q :=
    le_trans Nat.and_le_left (Nat.shiftRight_le q 1)
  have hle_r : ((r >>> 1) &&& 0x55) ≤ r :=
    le_trans Nat.and_le_left (Nat.shiftRight_le r 1)
  dsimp only [swar1, repByte]
  rw [hland]
  omega

private lemma swar2_step (n q r : Nat) (hr : r < 256) :
    swar2 (n + 1) (q * 256 + r) =
      swar2 n q * 256 + ((r &&& 0x33) + ((r >>> 2) &&& 0x33)) := by
  have h1 : (q * 256 + r) &&& (repByte 0x33 n * 256 + 0x33) =
      (q &&& repByte 0x33 n) * 256 + (r &&& 0x33) :=
    land_mul_256_add q r (repByte 0x33 n) 0x33 hr (by norm_num)
  have h2 : ((q * 256 + r) >>> 2) &&& (repByte 0x33 n * 256 + 0x33) =
      ((q >>> 2) &&& repByte 0x33 n) * 256 + ((r >>> 2) &&& 0x33) := by
    have hlt : ((r >>> 2) &&& 0x33) < 256 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_mul_256_add _ _ (2 + j) hr,
      testBit_mul_256_add _ _ j (by norm_num : (0x33 : Nat) < 256),
      testBit_mul_256_add _ _ j hlt]
    split_ifs with h1' h2'
    · rw [Nat.testBit_and, Nat.testBit_shiftRight]
    · omega
    · have hj : j = 6 ∨ j = 7 := by omega
      rcases hj with rfl | rfl <;>
        simp [Nat.testBit_and, show (0x33 : Nat).testBit 6 = false by decide,
          show (0x33 : Nat).testBit 7 = false by decide]
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, show 2 + j - 8 = 2 + (j - 8) by omega]
  dsimp only [swar2, repByte]
  rw [h1, h2]
  ring

private lemma swar2_byte_check_all :
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let r := hi * 16 + lo
        let a := r - ((r >>> 1) &&& 0x55)
        let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
        (b ≤ 0x44) && (b % 16 ≤ 4))) = true := by
  decide

private lemma swar2_byte_le (r : Fin 256) :
    let a := r.val - ((r.val >>> 1) &&& 0x55)
    let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
    b ≤ 0x44 ∧ b % 16 ≤ 4 := by
  have h := swar2_byte_check_all
  rw [List.all_eq_true] at h
  have h1 := h (r.val / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (r.val % 16) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show r.val / 16 * 16 + r.val % 16 = r.val by omega] at h2
  exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩

private lemma swar2_mod16_le (n x : Nat) :
    swar2 n (swar1 n x) % 16 ≤ 4 := by
  cases n with
  | zero => simp [swar2, repByte]
  | succ m =>
    have hdiv : x = (x / 256) * 256 + x % 256 := by omega
    have hr : x % 256 < 256 := Nat.mod_lt x (by norm_num)
    rw [hdiv, swar1_step m (x / 256) (x % 256) hr]
    have ha : x % 256 - (((x % 256) >>> 1) &&& 0x55) < 256 := by omega
    rw [swar2_step m _ _ ha]
    have hmod : ∀ A B : Nat, (A * 256 + B) % 16 = B % 16 := fun A B => by omega
    rw [hmod]
    exact (swar2_byte_le ⟨x % 256, hr⟩).2

private lemma swar3_step (n q r : Nat) (hq : q % 16 ≤ 4) (hr : r ≤ 0x44) :
    swar3 (n + 1) (q * 256 + r) = swar3 n q * 256 + ((r + (r >>> 4)) &&& 0x0f) := by
  have hsr : (q * 256 + r) >>> 4 = (q >>> 4) * 256 + ((q % 16) * 16 + (r >>> 4)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have hlow_lt : (q % 16) * 16 + (r + (r >>> 4)) < 256 := by
    have : r >>> 4 ≤ 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
    omega
  have hsum : (q * 256 + r) + ((q * 256 + r) >>> 4) =
      (q + (q >>> 4)) * 256 + ((q % 16) * 16 + (r + (r >>> 4))) := by
    rw [hsr]; ring
  have h15 : (0x0f : Nat) = 2 ^ 4 - 1 := by norm_num
  have hlow_and : ((q % 16) * 16 + (r + (r >>> 4))) &&& 0x0f = (r + (r >>> 4)) &&& 0x0f := by
    rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  dsimp only [swar3, repByte]
  rw [hsum, land_mul_256_add _ _ _ _ hlow_lt (by norm_num), hlow_and]

private lemma swar3_eq_sum : ∀ (n x : Nat), x < 256 ^ n →
    swar3 n (swar2 n (swar1 n x)) =
      ∑ k ∈ Finset.range n, popByte ((x / 256 ^ k) % 256) * 256 ^ k
  | 0, x, hx => by
    have hx0 : x = 0 := by rw [pow_zero] at hx; omega
    subst hx0; rfl
  | n + 1, x, hx => by
    have hdiv : x = (x / 256) * 256 + x % 256 := by omega
    have hr : x % 256 < 256 := Nat.mod_lt x (by norm_num)
    have hq_lt : x / 256 < 256 ^ n := by
      rw [pow_succ'] at hx; exact Nat.div_lt_of_lt_mul hx
    have ha_lt : x % 256 - (((x % 256) >>> 1) &&& 0x55) < 256 := by omega
    have hb_le := (swar2_byte_le ⟨x % 256, hr⟩).1
    have hq_mod := swar2_mod16_le n (x / 256)
    conv_lhs => rw [hdiv]
    rw [swar1_step n (x / 256) (x % 256) hr, swar2_step n _ _ ha_lt,
      swar3_step n _ _ hq_mod hb_le, swar3_eq_sum n (x / 256) hq_lt]
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, Nat.div_one, mul_one]
    dsimp only [popByte]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 256 (256 ^ k), mul_assoc]

private lemma repByte_one_eq_sum : ∀ n : Nat,
    repByte 1 n = ∑ j ∈ Finset.range n, 256 ^ j
  | 0 => rfl
  | n + 1 => by
    rw [repByte, repByte_one_eq_sum n, Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, pow_succ]

private lemma geom_sum_256_lt : ∀ m : Nat, 255 * (∑ j ∈ Finset.range m, 256 ^ j) < 256 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have ih := geom_sum_256_lt m
    omega

private lemma mul_repByte_one_byte30 (c : Nat → Nat) (hc : ∀ k < 31, c k ≤ 8) :
    (((∑ k ∈ Finset.range 31, c k * 256 ^ k) * repByte 1 31) >>> 240) &&& 0xff =
      ∑ k ∈ Finset.range 31, c k := by
  have h240 : (2 ^ 240 : Nat) = 256 ^ 30 := by norm_num
  have hff : (0xff : Nat) = 2 ^ 8 - 1 := by norm_num
  rw [Nat.shiftRight_eq_div_pow, h240, hff, Nat.and_two_pow_sub_one_eq_mod,
    repByte_one_eq_sum 31]
  let P := (Finset.range 31) ×ˢ (Finset.range 31)
  have hexp : (∑ k ∈ Finset.range 31, c k * 256 ^ k) * (∑ j ∈ Finset.range 31, 256 ^ j) =
      ∑ p ∈ P, c p.1 * 256 ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_add, mul_assoc]
  rw [hexp]
  let P_lo := P.filter fun p => p.1 + p.2 < 30
  let P_mid := P.filter fun p => p.1 + p.2 = 30
  let P_hi := P.filter fun p => 31 ≤ p.1 + p.2
  have hpart : ∑ p ∈ P, c p.1 * 256 ^ (p.1 + p.2) =
      (∑ p ∈ P_lo, c p.1 * 256 ^ (p.1 + p.2)) +
      (∑ p ∈ P_mid, c p.1 * 256 ^ (p.1 + p.2)) +
      (∑ p ∈ P_hi, c p.1 * 256 ^ (p.1 + p.2)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun p => p.1 + p.2 < 30)
      (fun p => c p.1 * 256 ^ (p.1 + p.2))
    have h2 := Finset.sum_filter_add_sum_filter_not (P.filter fun p => ¬ p.1 + p.2 < 30)
      (fun p => p.1 + p.2 = 30) (fun p => c p.1 * 256 ^ (p.1 + p.2))
    have hmid_eq :
        (P.filter fun p => ¬ p.1 + p.2 < 30).filter (fun p => p.1 + p.2 = 30) = P_mid := by
      ext p; simp [P_mid]; omega
    have hhi_eq :
        (P.filter fun p => ¬ p.1 + p.2 < 30).filter (fun p => ¬ p.1 + p.2 = 30) = P_hi := by
      ext p; simp only [P_hi, Finset.mem_filter]; constructor <;> intro hp <;> refine ⟨?_, by omega⟩
      · exact hp.1.1
      · exact ⟨hp.1, by omega⟩
    rw [hmid_eq, hhi_eq] at h2
    dsimp only [P_lo] at *
    omega
  rw [hpart]
  have hmid_val : ∑ p ∈ P_mid, c p.1 * 256 ^ (p.1 + p.2) =
      (∑ k ∈ Finset.range 31, c k) * 256 ^ 30 := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext heq (by omega)
    · intro k hk
      have hk31 : k < 31 := Finset.mem_range.mp hk
      refine ⟨(k, 30 - k), ?_, rfl⟩
      simp [P_mid, P]; omega
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  have hhi_dvd : 256 ^ 31 ∣ ∑ p ∈ P_hi, c p.1 * 256 ^ (p.1 + p.2) := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : 31 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    exact dvd_mul_of_dvd_right (pow_dvd_pow 256 hge) _
  obtain ⟨Q, hQ⟩ := hhi_dvd
  have hlo_lt : ∑ p ∈ P_lo, c p.1 * 256 ^ (p.1 + p.2) < 256 ^ 30 := by
    have hgrp : ∑ p ∈ P_lo, c p.1 * 256 ^ (p.1 + p.2) =
        ∑ m ∈ Finset.range 30,
          ∑ p ∈ P_lo.filter (fun p => p.1 + p.2 = m), c p.1 * 256 ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
        (t := Finset.range 30) (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hgrp]
    have hle_m : ∀ m ∈ Finset.range 30,
        (∑ p ∈ P_lo.filter (fun p => p.1 + p.2 = m), c p.1 * 256 ^ m) ≤ 255 * 256 ^ m := by
      intro m _
      have hcard : (P_lo.filter fun p => p.1 + p.2 = m).card ≤ 31 := by
        have hsub : (P_lo.filter fun p => p.1 + p.2 = m).image Prod.fst ⊆ Finset.range 31 := by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hinj :
            Set.InjOn Prod.fst (P_lo.filter fun p => p.1 + p.2 = m : Set (Nat × Nat)) := by
          intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (by omega)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
        exact hle
      have hle1 : ∑ p ∈ P_lo.filter (fun p => p.1 + p.2 = m), c p.1 * 256 ^ m ≤
          ∑ _p ∈ P_lo.filter (fun p => p.1 + p.2 = m), 8 * 256 ^ m := by
        refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (hc p.1 ?_)
        exact Finset.mem_range.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      rw [Finset.sum_const, smul_eq_mul] at hle1
      have h31 : (P_lo.filter fun p => p.1 + p.2 = m).card * (8 * 256 ^ m) ≤ 255 * 256 ^ m := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      exact le_trans hle1 h31
    have hsum_le : ∑ m ∈ Finset.range 30,
        (∑ p ∈ P_lo.filter (fun p => p.1 + p.2 = m), c p.1 * 256 ^ m) ≤
        255 * (∑ m ∈ Finset.range 30, 256 ^ m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hle_m
    exact lt_of_le_of_lt hsum_le (geom_sum_256_lt 30)
  have hsum_lt : ∑ k ∈ Finset.range 31, c k < 256 := by
    have hle : ∑ k ∈ Finset.range 31, c k ≤ ∑ _k ∈ Finset.range 31, 8 :=
      Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    omega
  rw [hmid_val, hQ]
  have hpos : 0 < 256 ^ 30 := by positivity
  have hrew : (∑ p ∈ P_lo, c p.1 * 256 ^ (p.1 + p.2)) +
      (∑ k ∈ Finset.range 31, c k) * 256 ^ 30 + 256 ^ 31 * Q =
      (∑ p ∈ P_lo, c p.1 * 256 ^ (p.1 + p.2)) +
      ((∑ k ∈ Finset.range 31, c k) + 256 * Q) * 256 ^ 30 := by
    rw [pow_succ']; ring
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]

private lemma bitCount_eq_sum_bytes : ∀ (n x : Nat),
    bitCount (8 * n) x = ∑ k ∈ Finset.range n, bitCount 8 ((x / 256 ^ k) % 256)
  | 0, x => by simp [bitCount]
  | n + 1, x => by
    have h1 : 8 * (n + 1) = 8 * n + 8 := by omega
    rw [h1, bitCount, Finset.sum_range_add]
    conv_rhs => rw [Finset.sum_range_succ]
    have ih := bitCount_eq_sum_bytes n x
    dsimp only [bitCount] at ih ⊢
    rw [ih]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj8 : j < 8 := Finset.mem_range.mp hj
    have htb : ((x / 256 ^ n) % 256).testBit j = x.testBit (8 * n + j) := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]
      simp only [hj8, decide_true, Bool.true_and]
      rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [htb]

private lemma pop248_eq_card (x : Nat) (hx : x < 2 ^ 248) :
    pop248 x = (Finset.univ.filter fun j : Fin 248 => x.testBit j.val).card := by
  have hx256 : x < 256 ^ 31 := by
    rwa [show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num]
  have hpop_eq :
      pop248 x = ((swar3 31 (swar2 31 (swar1 31 x)) * repByte 1 31) >>> 240) &&& 0xff := by
    have hm1 : repByte 0x55 31 =
        0x55555555555555555555555555555555555555555555555555555555555555 := by decide
    have hm2 : repByte 0x33 31 =
        0x33333333333333333333333333333333333333333333333333333333333333 := by decide
    have hm4 : repByte 0x0f 31 =
        0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f := by decide
    have hm8 : repByte 0x01 31 =
        0x1010101010101010101010101010101010101010101010101010101010101 := by decide
    dsimp only [pop248, swar1, swar2, swar3]
    rw [hm1, hm2, hm4, hm8]
  rw [hpop_eq, swar3_eq_sum 31 x hx256]
  rw [mul_repByte_one_byte30 _ fun k _ =>
    popByte_le ⟨(x / 256 ^ k) % 256, Nat.mod_lt _ (by norm_num)⟩]
  have hsum_eq : ∑ k ∈ Finset.range 31, popByte ((x / 256 ^ k) % 256) =
      ∑ k ∈ Finset.range 31, bitCount 8 ((x / 256 ^ k) % 256) :=
    Finset.sum_congr rfl fun k _ =>
      popByte_eq ⟨(x / 256 ^ k) % 256, Nat.mod_lt _ (by norm_num)⟩
  rw [hsum_eq, ← bitCount_eq_sum_bytes 31 x]
  dsimp only [bitCount]
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j => if x.testBit j then 1 else 0) 248]

/-! ### Soundness of `maskOfBlocksVal`, `tripleMask`, `forbMask`, and `checkDFS` -/

private def listMask (p : List Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | x :: xs => listMask p xs + (if p x then 1 else 0) * 2 ^ xs.length

private lemma listMask_lt (p : List Nat → Bool) :
    ∀ l : List (List Nat), listMask p l < 2 ^ l.length
  | [] => by simp [listMask]
  | x :: xs => by
    have ih := listMask_lt p xs
    simp only [listMask, List.length_cons, pow_succ']
    split_ifs <;> omega

private lemma listMask_append (p : List Nat → Bool) :
    ∀ l1 l2 : List (List Nat),
      listMask p (l1 ++ l2) = listMask p l1 * 2 ^ l2.length + listMask p l2
  | [], l2 => by simp [listMask]
  | x :: xs, l2 => by
    simp only [List.cons_append, listMask, List.length_append, pow_add]
    rw [listMask_append p xs l2]
    ring

private lemma blkMask_eq_listMask_aux (p : List Nat → Bool) :
    ∀ (l : List (List Nat)) (acc : Nat),
      l.foldl (fun st cyc => 2 * st + if p cyc then 1 else 0) acc =
        acc * 2 ^ l.length + listMask p l
  | [], acc => by simp [listMask]
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.length_cons, listMask, pow_succ']
    rw [blkMask_eq_listMask_aux p xs]
    ring

private lemma blkMask_eq_listMask (p : List Nat → Bool) (blk : List (List Nat)) :
    blkMask p blk = listMask p blk := by
  dsimp only [blkMask]
  rw [blkMask_eq_listMask_aux p blk 0, zero_mul, zero_add]

private lemma maskOfBlocksVal_eq_listMask_aux (p : List Nat → Bool) :
    ∀ (blks : List (List (List Nat))) (acc : Nat),
      blks.foldl (fun a blk => a * (2 ^ blk.length) + blkMask p blk) acc =
        acc * 2 ^ blks.flatten.length + listMask p blks.flatten
  | [], acc => by simp [listMask]
  | blk :: blks, acc => by
    simp only [List.foldl_cons, List.flatten_cons, List.length_append, pow_add]
    rw [maskOfBlocksVal_eq_listMask_aux p blks, blkMask_eq_listMask, listMask_append]
    ring

private lemma maskOfBlocksVal_eq_listMask (p : List Nat → Bool) :
    maskOfBlocksVal p = listMask p survBlocksVal.flatten := by
  dsimp only [maskOfBlocksVal]
  rw [maskOfBlocksVal_eq_listMask_aux p survBlocksVal 0, zero_mul, zero_add]

private lemma testBit_listMask (p : List Nat → Bool) :
    ∀ (l : List (List Nat)) (j : Nat) (hj : j < l.length),
      (listMask p l).testBit j = p (l[l.length - 1 - j]'(by omega))
  | [], _, hj => by simp at hj
  | x :: xs, j, hj => by
    simp only [List.length_cons] at hj ⊢
    simp only [listMask]
    have hlt := listMask_lt p xs
    by_cases hjs : j < xs.length
    · rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt j]
      simp only [hjs, ↓reduceIte]
      rw [testBit_listMask p xs j hjs]
      have hidx : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · have hjeq : j = xs.length := by omega
      subst hjeq
      rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt xs.length]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel]
      split_ifs with hp <;> simp [hp]

private lemma survFlat_length : survBlocksVal.flatten.length = 248 := by
  rw [List.length_flatten, survBlocksVal_len_sum]

private lemma tripleMask_eq_tripleKeepVal (i m : Nat) (hi : i < 14) (hm : m < 3) :
    tripleMask i m = tripleKeepVal i m := by
  have h := masks_match
  rw [List.all_eq_true] at h
  have hi' := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hi'
  exact beq_iff_eq.mp (hi' m (List.mem_range.mpr hm))

/-- The `14` origin-enclosing triples of `IsAlternatingSeven` in DFS order. -/
private def tripleSeven (i : Fin 14) : Fin 7 × Fin 7 × Fin 7 :=
  let (a, b, c) := tripleNat i.val
  (⟨a % 7, Nat.mod_lt _ (by omega)⟩,
   ⟨b % 7, Nat.mod_lt _ (by omega)⟩,
   ⟨c % 7, Nat.mod_lt _ (by omega)⟩)

private lemma tripleSeven_pos {s : StepList 7} (h : s.IsAlternatingSeven) (i : Fin 14) :
    let (a, b, c) := tripleSeven i
    0 < det2 (s.steps a) (s.steps b) ∧
    0 < det2 (s.steps b) (s.steps c) ∧
    0 < det2 (s.steps c) (s.steps a) := by
  fin_cases i <;>
    exact ⟨det2_pos_of_isAlternatingSeven h _ _ (by decide),
      det2_pos_of_isAlternatingSeven h _ _ (by decide),
      det2_pos_of_isAlternatingSeven h _ _ (by decide)⟩

/-- For each of the `14` origin-enclosing triples `(a, b, c)`, choose `m ∈ {0, 1, 2}` indicating
which pairwise determinant `(b, c)`, `(c, a)`, or `(a, b)` attains the maximum. -/
private noncomputable def tripleChoice (s : StepList 7) (i : Fin 14) : Fin 3 :=
  let (a, b, c) := tripleSeven i
  let d0 := det2 (s.steps b) (s.steps c)
  let d1 := det2 (s.steps c) (s.steps a)
  let d2 := det2 (s.steps a) (s.steps b)
  if d1 ≤ d0 ∧ d2 ≤ d0 then 0
  else if d0 ≤ d1 ∧ d2 ≤ d1 then 1
  else 2

private lemma tripleChoice_spec (s : StepList 7) (i : Fin 14) :
    let (a, b, c) := tripleSeven i
    let d0 := det2 (s.steps b) (s.steps c)
    let d1 := det2 (s.steps c) (s.steps a)
    let d2 := det2 (s.steps a) (s.steps b)
    (tripleChoice s i = 0 → d1 ≤ d0 ∧ d2 ≤ d0) ∧
    (tripleChoice s i = 1 → d0 ≤ d1 ∧ d2 ≤ d1) ∧
    (tripleChoice s i = 2 → d0 ≤ d2 ∧ d1 ≤ d2) := by
  dsimp only [tripleChoice]
  split_ifs with h0 h1
  · exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    push Not at h0 h1
    rcases le_total
      (det2 (s.steps (tripleSeven i).2.1) (s.steps (tripleSeven i).2.2))
      (det2 (s.steps (tripleSeven i).2.2) (s.steps (tripleSeven i).1)) with hle | hle
    · have := h1 hle; constructor <;> linarith
    · have := h0 hle; constructor <;> linarith

private lemma tripleChoice_zero_ne_two {s : StepList 7}
    (hle : det2 (s.steps 0) (s.steps 2) ≤ det2 (s.steps 2) (s.steps 4)) :
    tripleChoice s 0 ≠ 2 := by
  dsimp only [tripleChoice, tripleSeven, tripleNat]
  change (if det2 (s.steps 4) (s.steps 0) ≤ det2 (s.steps 2) (s.steps 4) ∧
      det2 (s.steps 0) (s.steps 2) ≤ det2 (s.steps 2) (s.steps 4) then (0 : Fin 3)
    else if det2 (s.steps 2) (s.steps 4) ≤ det2 (s.steps 4) (s.steps 0) ∧
      det2 (s.steps 0) (s.steps 2) ≤ det2 (s.steps 4) (s.steps 0) then 1
    else 2) ≠ 2
  split_ifs with h0 h1
  · decide
  · decide
  · exfalso
    push Not at h0 h1
    rcases le_total (det2 (s.steps 4) (s.steps 0)) (det2 (s.steps 2) (s.steps 4)) with hle' | hle'
    · linarith [h0 hle']
    · linarith [h1 hle']

/-- Soundness of `isBadMidIn`: if a walk `π` contains `(x, mid, y)` or `(y, mid, x)` cyclically
for the bad middle of `tripleSeven i`, then `¬ s.IsSimpleWalk π`. -/
private lemma not_isSimpleWalk_of_isBadMidIn {s : StepList 7} (h : s.IsAlternatingSeven)
    (π : Equiv.Perm (Fin 7)) (i : Fin 14) :
    let (a, b, c) := tripleSeven i
    let cyc : List Nat := (List.finRange 7).map fun k => (π k).val
    (tripleChoice s i = 0 → isBadMidIn cyc b.val a.val c.val = true → ¬ s.IsSimpleWalk π) ∧
    (tripleChoice s i = 1 → isBadMidIn cyc a.val b.val c.val = true → ¬ s.IsSimpleWalk π) ∧
    (tripleChoice s i = 2 → isBadMidIn cyc a.val c.val b.val = true → ¬ s.IsSimpleWalk π) := by
  have hpos := tripleSeven_pos h i
  have hsp := tripleChoice_spec s i
  set a := (tripleSeven i).1
  set b := (tripleSeven i).2.1
  set c := (tripleSeven i).2.2
  have hcore : ∀ (x mid y : Fin 7),
      0 < det2 (s.steps x) (s.steps y) →
      0 < det2 (s.steps y) (s.steps mid) →
      0 < det2 (s.steps mid) (s.steps x) →
      det2 (s.steps y) (s.steps mid) ≤ det2 (s.steps x) (s.steps y) →
      det2 (s.steps mid) (s.steps x) ≤ det2 (s.steps x) (s.steps y) →
      isBadMidIn ((List.finRange 7).map fun k => (π k).val)
        x.val mid.val y.val = true →
      ¬ s.IsSimpleWalk π := by
    intro x mid y hxy hym hmx hle1 hle2 hbad
    dsimp only [isBadMidIn] at hbad
    rw [List.any_eq_true] at hbad
    obtain ⟨j, hj_mem, hcond⟩ := hbad
    have hj7 : j < 7 := by simp at hj_mem; omega
    let jF : Fin 7 := ⟨j, hj7⟩
    have hget : ∀ t : Nat,
        ((List.finRange 7).map fun k => (π k).val).getD (t % 7) 0 =
          (π ⟨t % 7, Nat.mod_lt _ (by omega)⟩).val := by
      intro t
      have hget' : ∀ k : Fin 7,
          ((List.finRange 7).map fun j => (π j).val).getD k.val 0 = (π k).val := fun k => by
        fin_cases k <;> rfl
      exact hget' ⟨t % 7, Nat.mod_lt _ (by omega)⟩
    rw [hget j, hget (j + 1), hget (j + 2)] at hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    let g : Equiv.Perm (Fin 7) := dihedralHom 6 (.r jF)
    have hg : g ∈ dihedralSubgroup 7 := by rw [← range_dihedralHom 6]; exact ⟨.r jF, rfl⟩
    rw [← s.isSimpleWalk_comp_dihedral π hg]
    let π' : Equiv.Perm (Fin 7) := π * g
    have hπ0 : π' ⟨0, by omega⟩ = π ⟨j % 7, Nat.mod_lt _ (by omega)⟩ := by
      change π ((0 : Fin 7) + jF) = _
      rw [zero_add]; congr 1; apply Fin.ext; simp [jF, Nat.mod_eq_of_lt hj7]
    have hπ1 : π' ⟨1, by omega⟩ = π ⟨(j + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
      change π ((1 : Fin 7) + jF) = _
      congr 1; apply Fin.ext; simp [jF, Fin.val_add, add_comm]
    have hπ2 : π' ⟨2, by omega⟩ = π ⟨(j + 2) % 7, Nat.mod_lt _ (by omega)⟩ := by
      change π ((2 : Fin 7) + jF) = _
      congr 1; apply Fin.ext; simp [jF, Fin.val_add, add_comm]
    have hmid_eq : π' ⟨1, by omega⟩ = mid := Fin.ext (by rw [hπ1]; exact hcond.1)
    apply s.not_isSimpleWalk_of_isBadTripleOrder (by omega) π' 0 (by omega)
    rcases hcond.2 with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · have hx_eq : π' ⟨0, by omega⟩ = x := Fin.ext (by rw [hπ0]; exact h0)
      have hy_eq : π' ⟨2, by omega⟩ = y := Fin.ext (by rw [hπ2]; exact h2)
      rw [hx_eq, hmid_eq, hy_eq]
      exact Or.inr (Or.inr (Or.inl ⟨hxy, hym, hmx, hle1, hle2⟩))
    · have hy_eq : π' ⟨0, by omega⟩ = y := Fin.ext (by rw [hπ0]; exact h0)
      have hx_eq : π' ⟨2, by omega⟩ = x := Fin.ext (by rw [hπ2]; exact h2)
      rw [hy_eq, hmid_eq, hx_eq]
      exact Or.inr (Or.inr (Or.inr ⟨hxy, hym, hmx, hle1, hle2⟩))
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · exact hcore b a c hpos.2.1 hpos.2.2 hpos.1 (hsp.1 hm).1 (hsp.1 hm).2
  · intro hb
    rw [isBadMidIn_comm] at hb
    exact hcore c b a hpos.2.2 hpos.1 hpos.2.1 (hsp.2.1 hm).2 (hsp.2.1 hm).1 hb
  · exact hcore a c b hpos.1 hpos.2.1 hpos.2.2 (hsp.2.2 hm).1 (hsp.2.2 hm).2

/-- The four cyclic orbits of `4`-vector Grassmann-Plücker inequalities refuting `forbMask`. -/
private lemma gp_orbit_ineqs {s : StepList 7} (h : s.IsAlternatingSeven) (k : Fin 7) :
    (det2 (s.steps k) (s.steps (k + 3)) * det2 (s.steps (k + 1)) (s.steps (k + 4)) <
      det2 (s.steps k) (s.steps (k + 1)) * det2 (s.steps (k + 3)) (s.steps (k + 4))) ∧
    (det2 (s.steps k) (s.steps (k + 2)) * det2 (s.steps (k + 1)) (s.steps (k + 4)) <
      det2 (s.steps k) (s.steps (k + 1)) * det2 (s.steps (k + 2)) (s.steps (k + 4))) ∧
    (det2 (s.steps (k + 4)) (s.steps k) * det2 (s.steps (k + 6)) (s.steps (k + 1)) <
      det2 (s.steps k) (s.steps (k + 1)) * det2 (s.steps (k + 4)) (s.steps (k + 6))) ∧
    (det2 (s.steps (k + 4)) (s.steps k) * det2 (s.steps (k + 6)) (s.steps (k + 2)) <
      det2 (s.steps k) (s.steps (k + 2)) * det2 (s.steps (k + 4)) (s.steps (k + 6))) := by
  have hpos : ∀ a b : Fin 7, ((b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 3) →
      0 < det2 (s.steps a) (s.steps b) := det2_pos_of_isAlternatingSeven h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hg := det2_grassmann (s.steps k) (s.steps (k + 1)) (s.steps (k + 3)) (s.steps (k + 4))
    have h1 : 0 < det2 (s.steps (k + 4)) (s.steps k) :=
      hpos _ _ (by simp [show k - (k + 4) = 3 by abel])
    have h2 : 0 < det2 (s.steps (k + 1)) (s.steps (k + 3)) :=
      hpos _ _ (by simp [show (k + 3) - (k + 1) = 2 by abel])
    rw [det2_swap (s.steps (k + 4)) (s.steps k)] at hg
    nlinarith [mul_pos h1 h2]
  · have hg := det2_grassmann (s.steps k) (s.steps (k + 1)) (s.steps (k + 2)) (s.steps (k + 4))
    have h1 : 0 < det2 (s.steps (k + 4)) (s.steps k) :=
      hpos _ _ (by simp [show k - (k + 4) = 3 by abel])
    have h2 : 0 < det2 (s.steps (k + 1)) (s.steps (k + 2)) :=
      hpos _ _ (by simp [show (k + 2) - (k + 1) = 1 by abel])
    rw [det2_swap (s.steps (k + 4)) (s.steps k)] at hg
    nlinarith [mul_pos h1 h2]
  · have hg := det2_grassmann (s.steps k) (s.steps (k + 1)) (s.steps (k + 4)) (s.steps (k + 6))
    have h1 : 0 < det2 (s.steps (k + 6)) (s.steps k) :=
      hpos _ _ (by simp [show k - (k + 6) = 1 by abel])
    have h2 : 0 < det2 (s.steps (k + 1)) (s.steps (k + 4)) :=
      hpos _ _ (by simp [show (k + 4) - (k + 1) = 3 by abel])
    rw [det2_swap (s.steps (k + 4)) (s.steps k), det2_swap (s.steps (k + 6)) (s.steps (k + 1)),
      det2_swap (s.steps (k + 6)) (s.steps k)] at hg
    nlinarith [mul_pos h1 h2]
  · have hg := det2_grassmann (s.steps k) (s.steps (k + 2)) (s.steps (k + 4)) (s.steps (k + 6))
    have h1 : 0 < det2 (s.steps (k + 6)) (s.steps k) :=
      hpos _ _ (by simp [show k - (k + 6) = 1 by abel])
    have h2 : 0 < det2 (s.steps (k + 2)) (s.steps (k + 4)) :=
      hpos _ _ (by simp [show (k + 4) - (k + 2) = 2 by abel])
    rw [det2_swap (s.steps (k + 4)) (s.steps k), det2_swap (s.steps (k + 6)) (s.steps (k + 2)),
      det2_swap (s.steps (k + 6)) (s.steps k)] at hg
    nlinarith [mul_pos h1 h2]

/-- Purely combinatorial certificate checking that every set bit `(j, m2)` of `forbMask i m1`
matches one of the `4` Grassmann-Plücker cyclic orbits. -/
private def isGPForbPair (i m1 j m2 : Nat) : Bool :=
  let (a1, b1, c1) := tripleNat i
  let (a2, b2, c2) := tripleNat j
  [0, 1, 2, 3, 4, 5, 6].any fun k =>
    let k1 := (k + 1) % 7; let k2 := (k + 2) % 7; let k3 := (k + 3) % 7
    let k4 := (k + 4) % 7; let k6 := (k + 6) % 7
    let o0 := ((a1, b1, c1, m1) == (k, k1, k4, 0) && (a2, b2, c2, m2) == (k3, k4, k, 1)) ||
              ((a2, b2, c2, m2) == (k, k1, k4, 0) && (a1, b1, c1, m1) == (k3, k4, k, 1))
    let o1 := ((a1, b1, c1, m1) == (k, k1, k4, 0) && (a2, b2, c2, m2) == (k, k2, k4, 2)) ||
              ((a2, b2, c2, m2) == (k, k1, k4, 0) && (a1, b1, c1, m1) == (k, k2, k4, 2))
    let o2 := ((a1, b1, c1, m1) == (k, k1, k4, 1) && (a2, b2, c2, m2) == (k4, k6, k1, 0)) ||
              ((a2, b2, c2, m2) == (k, k1, k4, 1) && (a1, b1, c1, m1) == (k4, k6, k1, 0))
    let o3 := ((a1, b1, c1, m1) == (k, k2, k4, 1) && (a2, b2, c2, m2) == (k2, k4, k6, 1)) ||
              ((a2, b2, c2, m2) == (k, k2, k4, 1) && (a1, b1, c1, m1) == (k2, k4, k6, 1))
    o0 || o1 || o2 || o3

private theorem forbMask_sound_dec :
    (List.range 14).all (fun i =>
      (List.range 3).all (fun m1 =>
        (List.range 14).all (fun j =>
          (List.range 3).all (fun m2 =>
            ((forbMask i m1 >>> (3 * j + m2)) &&& 1 == 0) ||
              isGPForbPair i m1 j m2)))) = true :=
  by decide

private lemma tripleSeven_eq_of_tripleNat {i : Fin 14} {x y z : Fin 7}
    (h : tripleNat i.val = (x.val, y.val, z.val)) :
    tripleSeven i = (x, y, z) := by
  dsimp only [tripleSeven]
  rw [h]
  ext <;> simp [Nat.mod_eq_of_lt]

private lemma not_forbMask_bit {s : StepList 7} (h : s.IsAlternatingSeven)
    (i j : Fin 14) :
    ((forbMask i.val (tripleChoice s i).val >>>
      (3 * j.val + (tripleChoice s j).val)) &&& 1) = 0 := by
  by_contra hne
  have hdec := forbMask_sound_dec
  rw [List.all_eq_true] at hdec
  have h1 := hdec i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at h1
  have h2 := h1 (tripleChoice s i).val (List.mem_range.mpr (tripleChoice s i).isLt)
  rw [List.all_eq_true] at h2
  have h3 := h2 j.val (List.mem_range.mpr j.isLt)
  rw [List.all_eq_true] at h3
  have h4 := h3 (tripleChoice s j).val (List.mem_range.mpr (tripleChoice s j).isLt)
  rw [Bool.or_eq_true, beq_iff_eq] at h4
  have hgp : isGPForbPair i.val (tripleChoice s i).val j.val (tripleChoice s j).val = true :=
    h4.resolve_left hne
  dsimp only [isGPForbPair] at hgp
  rw [List.any_eq_true] at hgp
  obtain ⟨k, hk_mem, hk_cond⟩ := hgp
  have hk7 : k < 7 := by simp at hk_mem; omega
  let kF : Fin 7 := ⟨k, hk7⟩
  have horb := gp_orbit_ineqs h kF
  have hsp_i := tripleChoice_spec s i
  have hsp_j := tripleChoice_spec s j
  have hpos_i := tripleSeven_pos h i
  have hpos_j := tripleSeven_pos h j
  have hmul : ∀ {x1 y1 x2 y2 : ℝ}, 0 < x1 → 0 < x2 → x1 ≤ y1 → x2 ≤ y2 → x1 * x2 ≤ y1 * y2 :=
    fun hx1 hx2 h1 h2 => mul_le_mul h1 h2 hx2.le (le_trans hx1.le h1)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hk_cond
  have hfin_eq : ∀ {t : Fin 14} {a b c : Fin 7},
      (tripleNat t.val).1 = a.val → (tripleNat t.val).2.1 = b.val → (tripleNat t.val).2.2 = c.val →
      tripleSeven t = (a, b, c) := fun {t a b c} h1 h2 h3 =>
    tripleSeven_eq_of_tripleNat (Prod.ext h1 (Prod.ext h2 h3))
  rcases hk_cond with (((⟨⟨ha1, hb1, hc1, hm1⟩, ⟨ha2, hb2, hc2, hm2⟩⟩ |
      ⟨⟨ha2, hb2, hc2, hm2⟩, ⟨ha1, hb1, hc1, hm1⟩⟩) |
    (⟨⟨ha1, hb1, hc1, hm1⟩, ⟨ha2, hb2, hc2, hm2⟩⟩ |
      ⟨⟨ha2, hb2, hc2, hm2⟩, ⟨ha1, hb1, hc1, hm1⟩⟩)) |
    (⟨⟨ha1, hb1, hc1, hm1⟩, ⟨ha2, hb2, hc2, hm2⟩⟩ |
      ⟨⟨ha2, hb2, hc2, hm2⟩, ⟨ha1, hb1, hc1, hm1⟩⟩)) |
    (⟨⟨ha1, hb1, hc1, hm1⟩, ⟨ha2, hb2, hc2, hm2⟩⟩ |
      ⟨⟨ha2, hb2, hc2, hm2⟩, ⟨ha1, hb1, hc1, hm1⟩⟩)
  · have hti : tripleSeven i = (kF, kF + 1, kF + 4) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF + 3, kF + 4, kF) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_i.1 (Fin.ext hm1)).2
    have h2 := (hsp_j.2.1 (Fin.ext hm2)).2
    linarith [hmul hpos_i.1 hpos_j.1 h1 h2, horb.1]
  · have hti : tripleSeven i = (kF + 3, kF + 4, kF) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF, kF + 1, kF + 4) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_j.1 (Fin.ext hm2)).2
    have h2 := (hsp_i.2.1 (Fin.ext hm1)).2
    linarith [hmul hpos_j.1 hpos_i.1 h1 h2, horb.1]
  · have hti : tripleSeven i = (kF, kF + 1, kF + 4) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF, kF + 2, kF + 4) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_i.1 (Fin.ext hm1)).2
    have h2 := (hsp_j.2.2 (Fin.ext hm2)).1
    linarith [hmul hpos_i.1 hpos_j.2.1 h1 h2, horb.2.1]
  · have hti : tripleSeven i = (kF, kF + 2, kF + 4) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF, kF + 1, kF + 4) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_j.1 (Fin.ext hm2)).2
    have h2 := (hsp_i.2.2 (Fin.ext hm1)).1
    linarith [hmul hpos_j.1 hpos_i.2.1 h1 h2, horb.2.1]
  · have hti : tripleSeven i = (kF, kF + 1, kF + 4) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF + 4, kF + 6, kF + 1) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_i.2.1 (Fin.ext hm1)).2
    have h2 := (hsp_j.1 (Fin.ext hm2)).2
    linarith [hmul hpos_i.1 hpos_j.1 h1 h2, horb.2.2.1]
  · have hti : tripleSeven i = (kF + 4, kF + 6, kF + 1) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF, kF + 1, kF + 4) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_j.2.1 (Fin.ext hm2)).2
    have h2 := (hsp_i.1 (Fin.ext hm1)).2
    linarith [hmul hpos_j.1 hpos_i.1 h1 h2, horb.2.2.1]
  · have hti : tripleSeven i = (kF, kF + 2, kF + 4) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF + 2, kF + 4, kF + 6) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_i.2.1 (Fin.ext hm1)).2
    have h2 := (hsp_j.2.1 (Fin.ext hm2)).1
    linarith [hmul hpos_i.1 hpos_j.2.1 h1 h2, horb.2.2.2]
  · have hti : tripleSeven i = (kF + 2, kF + 4, kF + 6) := hfin_eq ha1 hb1 hc1
    have htj : tripleSeven j = (kF, kF + 2, kF + 4) := hfin_eq ha2 hb2 hc2
    rw [hti] at hsp_i hpos_i; rw [htj] at hsp_j hpos_j
    have h1 := (hsp_j.2.1 (Fin.ext hm2)).2
    have h2 := (hsp_i.2.1 (Fin.ext hm1)).1
    linarith [hmul hpos_j.1 hpos_i.2.1 h1 h2, horb.2.2.2]

/-- Canonical list representation of a permutation `π : Equiv.Perm (Fin 7)`. -/
private def cycleOfPerm (π : Equiv.Perm (Fin 7)) : List Nat :=
  (List.finRange 7).map fun k => (π k).val

private lemma isLemma1Elim_sound {s : StepList 7} (h : s.IsAlternatingSeven)
    (π : Equiv.Perm (Fin 7)) (helim : isLemma1Elim (cycleOfPerm π) = true) :
    ¬ s.IsSimpleWalk π := by
  dsimp only [isLemma1Elim] at helim
  rw [List.any_eq_true] at helim
  obtain ⟨i, hi_mem, hi_cond⟩ := helim
  rw [List.any_eq_true] at hi_cond
  obtain ⟨st, hst_mem, hst_cond⟩ := hi_cond
  have hi7 : i < 7 := by simp at hi_mem; omega
  have hst7 : st < 7 := by simp at hst_mem; omega
  let iF : Fin 7 := ⟨i, hi7⟩
  let stF : Fin 7 := ⟨st, hst7⟩
  have hget : ∀ t : Nat,
      (cycleOfPerm π).getD (t % 7) 0 = (π ⟨t % 7, Nat.mod_lt _ (by omega)⟩).val := by
    intro t
    have hget' : ∀ k : Fin 7, (cycleOfPerm π).getD k.val 0 = (π k).val := fun k => by
      fin_cases k <;> rfl
    exact hget' ⟨t % 7, Nat.mod_lt _ (by omega)⟩
  dsimp only [hasLemma1At] at hst_cond
  rw [hget st, hget (st + 1), hget (st + 2), hget (st + 3), hget (st + 6)] at hst_cond
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hst_cond
  rcases hst_cond with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hsign⟩
  have hmod_sub : ∀ (x : Fin 7), ((x.val + 7 - i) % 7) = (x - iF).val := by
    intro x; simp [Fin.val_sub, iF]; omega
  have hst_add : ∀ d : Fin 7, (⟨(st + d.val) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF + d :=
    fun d => Fin.ext rfl
  have hst0 : (⟨st % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF :=
    Fin.ext (Nat.mod_eq_of_lt hst7)
  have hblk : ∀ (x : Fin 7), isInBlock i x.val = true →
      (x - iF).val = 0 ∨ (x - iF).val = 1 ∨ (x - iF).val = 2 := by
    intro x hx
    dsimp only [isInBlock] at hx
    rw [hmod_sub x] at hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    tauto
  have hst1 : (⟨(st + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF + 1 := hst_add 1
  have hst2 : (⟨(st + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF + 2 := hst_add 2
  have hst3 : (⟨(st + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF + 3 := hst_add 3
  have hst6 : (⟨(st + 6) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = stF + 6 := hst_add 6
  have hu0 := hblk _ (by rwa [hst0] at hb0)
  have hu1 := hblk _ (by rwa [hst1] at hb1)
  have hu2 := hblk _ (by rwa [hst2] at hb2)
  rw [hst0, hst2, hst3, hst6] at hsign
  have hturn : det2 (s.steps (π (stF + 6))) (s.steps (π stF)) *
      det2 (s.steps (π (stF + 2))) (s.steps (π (stF + 3))) < 0 := by
    have hne1 : π (stF + 6) ≠ π stF := fun heq => by
      have := π.injective heq
      have : (6 : Fin 7) = 0 := by simpa using congrArg (· - stF) this
      exact absurd this (by decide)
    have hne2 : π (stF + 2) ≠ π (stF + 3) := fun heq => by
      have := π.injective heq
      have : (2 : Fin 7) = 3 := by simpa using congrArg (· - stF) this
      exact absurd this (by decide)
    have hdet_iff : ∀ a b : Fin 7, a ≠ b →
        (detPos7 a.val b.val = true → 0 < det2 (s.steps a) (s.steps b)) ∧
        (detPos7 a.val b.val = false → det2 (s.steps a) (s.steps b) < 0) := by
      intro a b hab
      have hd_eq : (b.val + 7 - a.val) % 7 = (b - a).val := by simp [Fin.val_sub]; omega
      have hd_ne0 : (b - a).val ≠ 0 := fun h0 => hab (sub_eq_zero.mp (Fin.ext h0)).symm
      have hd_lt : (b - a).val < 7 := (b - a).isLt
      constructor
      · intro ht
        dsimp only [detPos7] at ht
        rw [hd_eq] at ht
        apply det2_pos_of_isAlternatingSeven h a b
        simp only [Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · intro hf
        dsimp only [detPos7] at hf
        rw [hd_eq] at hf
        apply det2_neg_of_isAlternatingSeven h a b
        have hnot : ¬ ((b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 3) := by
          intro h123
          have : ((b - a).val == 1 || (b - a).val == 2 || (b - a).val == 3) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]
            rcases h123 with h1 | h2 | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
          rw [this] at hf; exact Bool.noConfusion hf
        omega
    have hA := hdet_iff _ _ hne1
    have hB := hdet_iff _ _ hne2
    cases h1 : detPos7 (π (stF + 6)).val (π stF).val <;>
      cases h2 : detPos7 (π (stF + 2)).val (π (stF + 3)).val
    · rw [h1, h2] at hsign; exact absurd rfl hsign
    · exact mul_neg_of_neg_of_pos (hA.2 h1) (hB.1 h2)
    · exact mul_neg_of_pos_of_neg (hA.1 h1) (hB.2 h2)
    · rw [h1, h2] at hsign; exact absurd rfl hsign
  exact not_isSimpleWalk_of_isAlternatingSeven_lemma1 h π iF stF hu0 hu1 hu2 hturn

/-- Soundness of `checkDFS`: if `checkDFS` returns `true`, then at most `120` indices in
`survBlocksVal.flatten` correspond to simple walks of `s`. -/
private lemma checkDFS_sound {s : StepList 7} (h : s.IsAlternatingSeven)
    (P : Fin 248 → Prop) [DecidablePred P]
    (hP_triple : ∀ (i : Fin 14) (idx : Fin 248),
      P idx → (tripleMask i.val (tripleChoice s i).val).testBit idx.val = true) :
    ∀ (fuel : Nat) (_hfuel : fuel ≤ 14) (m forb : Nat),
      checkDFS fuel m forb = true →
      m < 2 ^ 248 →
      (∀ idx : Fin 248, P idx → m.testBit idx.val = true) →
      (∀ j : Fin 14, 14 - fuel ≤ j.val →
        ((forb >>> (3 * j.val + (tripleChoice s j).val)) &&& 1) = 0) →
      (Finset.univ.filter P).card ≤ 120
  | 0, _, m, _, hok, hm_lt, hPm, _ => by
    dsimp only [checkDFS] at hok
    have hle : pop248 m ≤ 120 := of_decide_eq_true hok
    rw [pop248_eq_card m hm_lt] at hle
    exact le_trans (Finset.card_le_card fun idx hidx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hPm idx (Finset.mem_filter.mp hidx).2⟩) hle
  | fuel + 1, _hfuel, m, forb, hok, hm_lt, hPm, hforb => by
    dsimp only [checkDFS] at hok
    by_cases hpop : pop248 m ≤ 120
    · rw [pop248_eq_card m hm_lt] at hpop
      exact le_trans (Finset.card_le_card fun idx hidx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hPm idx (Finset.mem_filter.mp hidx).2⟩) hpop
    · simp only [hpop, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      let i : Fin 14 := ⟨14 - (fuel + 1), by omega⟩
      have hbi : ((forb >>> (3 * i.val + (tripleChoice s i).val)) &&& 1) = 0 :=
        hforb i le_rfl
      have hm_and_lt : (m &&& tripleMask i.val (tripleChoice s i).val) < 2 ^ 248 :=
        Nat.lt_of_le_of_lt Nat.and_le_left hm_lt
      have hPm' : ∀ idx : Fin 248, P idx →
          (m &&& tripleMask i.val (tripleChoice s i).val).testBit idx.val = true := by
        intro idx hidx
        rw [Nat.testBit_and, hPm idx hidx, hP_triple i idx hidx]
        rfl
      have hforb' : ∀ j : Fin 14, 14 - fuel ≤ j.val →
          (((forb ||| forbMask i.val (tripleChoice s i).val) >>>
            (3 * j.val + (tripleChoice s j).val)) &&& 1) = 0 := by
        intro j hj
        have h1 : ((forb >>> (3 * j.val + (tripleChoice s j).val)) &&& 1) = 0 :=
          hforb j (by omega)
        have h2 : ((forbMask i.val (tripleChoice s i).val >>>
            (3 * j.val + (tripleChoice s j).val)) &&& 1) = 0 :=
          not_forbMask_bit h i j
        have hbit : ∀ a b k : Nat, ((a >>> k) &&& 1) = 0 → ((b >>> k) &&& 1) = 0 →
            (((a ||| b) >>> k) &&& 1) = 0 := by
          intro a b k ha hb
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.zero_testBit]
          cases t with
          | zero =>
            have ha0 : a.testBit k = false := by
              have := congrArg (fun x => x.testBit 0) ha
              simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
            have hb0 : b.testBit k = false := by
              have := congrArg (fun x => x.testBit 0) hb
              simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this
            simp [ha0, hb0]
          | succ t => simp [Nat.testBit_succ]
        exact hbit forb (forbMask i.val (tripleChoice s i).val) _ h1 h2
      have hsub : checkDFS fuel (m &&& tripleMask i.val (tripleChoice s i).val)
          (forb ||| forbMask i.val (tripleChoice s i).val) = true := by
        rcases hok with ⟨⟨h0, h1⟩, h2⟩
        match hc : tripleChoice s i with
        | 0 =>
          rw [hc] at hbi
          simp only [Fin.val_zero, add_zero, i] at hbi ⊢
          exact h0.resolve_left (by rw [hbi]; decide)
        | 1 =>
          rw [hc] at hbi
          simp only [Fin.val_one, i] at hbi ⊢
          exact h1.resolve_left (by rw [hbi]; decide)
        | 2 =>
          rw [hc] at hbi
          simp only [Fin.val_two, i] at hbi ⊢
          exact h2.resolve_left (by rw [hbi]; decide)
      exact checkDFS_sound h P hP_triple fuel (by omega)
        (m &&& tripleMask i.val (tripleChoice s i).val)
        (forb ||| forbMask i.val (tripleChoice s i).val) hsub hm_and_lt hPm' hforb'

/-- Every canonical permutation `π : Equiv.Perm (Fin 7)` (`π 0 = 0`, `π 1 < π 6`) appears in
`pairs15.flatMap blockCycles`. -/
private lemma cycleOfPerm_mem_allBlocks (π : Equiv.Perm (Fin 7))
    (h0 : π 0 = 0) (h16 : (π 1).val < (π 6).val) :
    cycleOfPerm π ∈ (pairs15.map blockCycles).flatten := by
  have hmem_p : ((π 1).val, (π 6).val) ∈ pairs15 := by
    have h1ne0 : (π 1).val ≠ 0 := fun hz =>
      absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
    have h6ne0 : (π 6).val ≠ 0 := fun hz =>
      absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
    have h1lt : (π 1).val < 7 := (π 1).isLt
    have h6lt : (π 6).val < 7 := (π 6).isLt
    dsimp only [pairs15]
    rw [List.mem_flatMap]
    refine ⟨(π 1).val, by simp; omega, ?_⟩
    rw [List.mem_map]
    refine ⟨(π 6).val, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨by simp; omega, by simpa using h16⟩
  rw [List.mem_flatten]
  refine ⟨blockCycles ((π 1).val, (π 6).val), List.mem_map.mpr ⟨_, hmem_p, rfl⟩, ?_⟩
  dsimp only [blockCycles]
  rw [List.mem_map]
  refine ⟨[(π 2).val, (π 3).val, (π 4).val, (π 5).val], ?_, ?_⟩
  · let rem := [1, 2, 3, 4, 5, 6].filter fun x => x != (π 1).val && x != (π 6).val
    have hrem_len : rem.length = 4 := by
      have h1ne0 : (π 1).val ≠ 0 := fun hz =>
        absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
      have h6ne0 : (π 6).val ≠ 0 := fun hz =>
        absurd (π.injective ((Fin.ext hz).trans h0.symm)) (by decide)
      have h1lt : (π 1).val < 7 := (π 1).isLt
      have h6lt : (π 6).val < 7 := (π 6).isLt
      have hdec : ∀ a b : Fin 7, a.val ≠ 0 → b.val ≠ 0 → a.val < b.val →
          ([1, 2, 3, 4, 5, 6].filter fun x => x != a.val && x != b.val).length = 4 := by decide
      exact hdec (π 1) (π 6) h1ne0 h6ne0 h16
    match hrem_eq : rem with
    | [a, b, c, d] =>
      have hmem_rem : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → k ≠ 6 → (π k).val ∈ [a, b, c, d] := by
        intro k hk0 hk1 hk6
        rw [← hrem_eq]
        dsimp only [rem]
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · have hne0 : (π k).val ≠ 0 := fun hz => hk0 (π.injective ((Fin.ext hz).trans h0.symm))
          have hlt : (π k).val < 7 := (π k).isLt
          simp; omega
        · have hne1 : (π k).val ≠ (π 1).val := fun h => hk1 (π.injective (Fin.ext h))
          have hne6 : (π k).val ≠ (π 6).val := fun h => hk6 (π.injective (Fin.ext h))
          simp [hne1, hne6]
      have h2 := hmem_rem 2 (by decide) (by decide) (by decide)
      have h3 := hmem_rem 3 (by decide) (by decide) (by decide)
      have h4 := hmem_rem 4 (by decide) (by decide) (by decide)
      have h5 := hmem_rem 5 (by decide) (by decide) (by decide)
      have h23 : (π 2).val ≠ (π 3).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      have h24 : (π 2).val ≠ (π 4).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      have h25 : (π 2).val ≠ (π 5).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      have h34 : (π 3).val ≠ (π 4).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      have h35 : (π 3).val ≠ (π 5).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      have h45 : (π 4).val ≠ (π 5).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 h3 h4 h5
      change [(π 2).val, (π 3).val, (π 4).val, (π 5).val] ∈ perms4 rem
      rw [hrem_eq]
      dsimp only [perms4]
      rcases h2 with h2 | h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 | h3 <;>
        rcases h4 with h4 | h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 | h5 <;>
        (try exact absurd (h2.trans h3.symm) h23) <;>
        (try exact absurd (h2.trans h4.symm) h24) <;>
        (try exact absurd (h2.trans h5.symm) h25) <;>
        (try exact absurd (h3.trans h4.symm) h34) <;>
        (try exact absurd (h3.trans h5.symm) h35) <;>
        (try exact absurd (h4.trans h5.symm) h45) <;>
        simp [h2, h3, h4, h5]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hrem_len
  · change [0, (π 1).val, (π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val] =
      [(π 0).val, (π 1).val, (π 2).val, (π 3).val, (π 4).val, (π 5).val, (π 6).val]
    simp [h0]

/-- Main bound on alternating `7`-step lists: at most `120` of the `360` unoriented cyclic
orderings are simple, so `s.treatProb ≤ 1 / 3`. -/
private lemma treatProb_le_one_third_of_isAlternatingSeven {s : StepList 7}
    (h : s.IsAlternatingSeven) : s.treatProb ≤ 1 / 3 := by
  classical
  obtain ⟨s', hs'_prob, hs'_alt, hs'_le⟩ := exists_reflect_isAlternatingSeven h
  rw [← hs'_prob]
  let _ : Fintype (StepList.CyclicOrdering 7) := Fintype.ofFinite _
  rw [s'.treatProb_eq_cyclicOrdering_ratio]
  have hcard_all : Nat.card (StepList.CyclicOrdering 7) = 360 := by
    have hc := StepList.card_cyclicOrdering (n := 7) (by omega)
    have hfac : Nat.factorial (7 - 1) = 720 := by decide
    omega
  have hex_canon : ∀ q : StepList.CyclicOrdering 7,
      ∃ π : Equiv.Perm (Fin 7), QuotientGroup.mk π = q ∧ π 0 = 0 ∧ (π 1).val < (π 6).val := by
    intro q
    obtain ⟨π₀, rfl⟩ := QuotientGroup.mk_surjective q
    let g1 : Equiv.Perm (Fin 7) := dihedralHom 6 (.r (π₀⁻¹ 0))
    have hg1 : g1 ∈ dihedralSubgroup 7 := by rw [← range_dihedralHom 6]; exact ⟨.r (π₀⁻¹ 0), rfl⟩
    let π₁ : Equiv.Perm (Fin 7) := π₀ * g1
    have hπ₁_mk : (QuotientGroup.mk π₁ : StepList.CyclicOrdering 7) = QuotientGroup.mk π₀ :=
      QuotientGroup.eq.mpr (by simpa [π₁] using (dihedralSubgroup 7).inv_mem hg1)
    have hπ₁_0 : π₁ 0 = 0 := by change π₀ ((0 : Fin 7) + π₀⁻¹ 0) = 0; simp
    have hne16 : (π₁ 1).val ≠ (π₁ 6).val := fun heq =>
      absurd (π₁.injective (Fin.ext heq)) (by decide)
    rcases lt_or_gt_of_ne hne16 with hlt | hgt
    · exact ⟨π₁, hπ₁_mk, hπ₁_0, hlt⟩
    · let g2 : Equiv.Perm (Fin 7) := dihedralHom 6 (.sr 6)
      have hg2 : g2 ∈ dihedralSubgroup 7 := by rw [← range_dihedralHom 6]; exact ⟨.sr 6, rfl⟩
      let π₂ : Equiv.Perm (Fin 7) := π₁ * g2
      have hπ₂_mk : (QuotientGroup.mk π₂ : StepList.CyclicOrdering 7) = QuotientGroup.mk π₀ := by
        rw [← hπ₁_mk]
        exact QuotientGroup.eq.mpr (by simpa [π₂] using (dihedralSubgroup 7).inv_mem hg2)
      have hg2_0 : g2 0 = 0 := by decide
      have hg2_1 : g2 1 = 6 := by decide
      have hg2_6 : g2 6 = 1 := by decide
      refine ⟨π₂, hπ₂_mk, ?_, ?_⟩
      · change π₁ (g2 0) = 0; rw [hg2_0, hπ₁_0]
      · change (π₁ (g2 1)).val < (π₁ (g2 6)).val; rw [hg2_1, hg2_6]; exact hgt
  let L : List (List Nat) := survBlocksVal.flatten
  have hL_len : L.length = 248 := survFlat_length
  let P : Fin 248 → Prop := fun idx =>
    ∃ π : Equiv.Perm (Fin 7), s'.IsSimpleWalk π ∧
      cycleOfPerm π = L[247 - idx.val]'(by omega)
  have hP_triple : ∀ (i : Fin 14) (idx : Fin 248),
      P idx → (tripleMask i.val (tripleChoice s' i).val).testBit idx.val = true := by
    intro i idx ⟨π, hsimp, hcyc⟩
    rw [tripleMask_eq_tripleKeepVal i.val (tripleChoice s' i).val i.isLt (tripleChoice s' i).isLt]
    dsimp only [tripleKeepVal]
    have hnot := not_isSimpleWalk_of_isBadMidIn hs'_alt π i
    have htr : tripleNat i.val =
        ((tripleSeven i).1.val, (tripleSeven i).2.1.val, (tripleSeven i).2.2.val) := by
      fin_cases i <;> decide
    rw [htr]
    match hm : tripleChoice s' i with
    | 0 =>
      change (maskOfBlocksVal fun cyc =>
        !isBadMidIn cyc (tripleSeven i).2.1.val (tripleSeven i).1.val
          (tripleSeven i).2.2.val).testBit idx.val = true
      rw [maskOfBlocksVal_eq_listMask, testBit_listMask _ L idx.val (by omega)]
      simp only [hL_len, show 248 - 1 - idx.val = 247 - idx.val by omega, ← hcyc]
      have hf : isBadMidIn (cycleOfPerm π) (tripleSeven i).2.1.val (tripleSeven i).1.val
          (tripleSeven i).2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht => hnot.1 hm ht hsimp
      simp [hf]
    | 1 =>
      change (maskOfBlocksVal fun cyc =>
        !isBadMidIn cyc (tripleSeven i).1.val (tripleSeven i).2.1.val
          (tripleSeven i).2.2.val).testBit idx.val = true
      rw [maskOfBlocksVal_eq_listMask, testBit_listMask _ L idx.val (by omega)]
      simp only [hL_len, show 248 - 1 - idx.val = 247 - idx.val by omega, ← hcyc]
      have hf : isBadMidIn (cycleOfPerm π) (tripleSeven i).1.val (tripleSeven i).2.1.val
          (tripleSeven i).2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht => hnot.2.1 hm ht hsimp
      simp [hf]
    | 2 =>
      change (maskOfBlocksVal fun cyc =>
        !isBadMidIn cyc (tripleSeven i).1.val (tripleSeven i).2.2.val
          (tripleSeven i).2.1.val).testBit idx.val = true
      rw [maskOfBlocksVal_eq_listMask, testBit_listMask _ L idx.val (by omega)]
      simp only [hL_len, show 248 - 1 - idx.val = 247 - idx.val by omega, ← hcyc]
      have hf : isBadMidIn (cycleOfPerm π) (tripleSeven i).1.val (tripleSeven i).2.2.val
          (tripleSeven i).2.1.val = false :=
        Bool.eq_false_iff.mpr fun ht => hnot.2.2 hm ht hsimp
      simp [hf]
  have hP_card_le : (Finset.univ.filter P).card ≤ 120 := by
    apply checkDFS_sound hs'_alt P hP_triple 14 le_rfl allMask248 4 cert_ok
    · decide
    · intro idx _
      have hall : allMask248 = 2 ^ 248 - 1 := by decide
      rw [hall, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true idx.isLt
    · intro j _
      by_cases hj0 : j = 0
      · subst hj0
        have hne2 : tripleChoice s' 0 ≠ 2 := tripleChoice_zero_ne_two hs'_le
        match hc : tripleChoice s' 0 with
        | 0 => decide
        | 1 => decide
        | 2 => exact absurd hc hne2
      · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj0 (Fin.ext h0)
        have hge3 : 3 ≤ 3 * j.val + (tripleChoice s' j).val := by omega
        have hsr : 4 >>> (3 * j.val + (tripleChoice s' j).val) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3)
            (Nat.pow_le_pow_right (by omega) hge3))
        rw [hsr]; rfl
  have hmap_ex : ∀ q : StepList.CyclicOrdering 7, s'.IsSimpleCyclicOrdering q →
      ∃ idx : Fin 248, P idx ∧ ∃ π : Equiv.Perm (Fin 7),
        QuotientGroup.mk π = q ∧ cycleOfPerm π = L[247 - idx.val]'(by omega) := by
    intro q hq
    obtain ⟨π, hmk, h0, h16⟩ := hex_canon q
    have hsimp : s'.IsSimpleWalk π := by rwa [← s'.isSimpleCyclicOrdering_mk, hmk]
    have hnot_l1 : isLemma1Elim (cycleOfPerm π) = false :=
      Bool.eq_false_iff.mpr fun ht => isLemma1Elim_sound hs'_alt π ht hsimp
    have hmem_all := cycleOfPerm_mem_allBlocks π h0 h16
    have hmem_L : cycleOfPerm π ∈ L := by
      dsimp only [L]
      rw [← survBlocks_eq]
      rw [List.mem_flatten] at hmem_all ⊢
      obtain ⟨blk, hblk, hcyc⟩ := hmem_all
      rw [List.mem_map] at hblk
      obtain ⟨ab, hab, rfl⟩ := hblk
      refine ⟨(blockCycles ab).filter fun c => !isLemma1Elim c,
        List.mem_map.mpr ⟨ab, hab, rfl⟩, ?_⟩
      rw [List.mem_filter]
      exact ⟨hcyc, by simp [hnot_l1]⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_L
    let idx : Fin 248 := ⟨247 - k, by omega⟩
    have h247 : 247 - idx.val = k := by dsimp only [idx]; omega
    refine ⟨idx, ⟨π, hsimp, by simp [h247, hk_eq]⟩, π, hmk, by simp [h247, hk_eq]⟩
  let S_simp : Finset (StepList.CyclicOrdering 7) := Finset.univ.filter s'.IsSimpleCyclicOrdering
  have hcard_le : S_simp.card ≤ (Finset.univ.filter P).card := by
    choose f hfP hfwit using fun q : {q // q ∈ S_simp} =>
      hmap_ex q.val (Finset.mem_filter.mp q.property).2
    have hfinj : Function.Injective f := by
      intro q1 q2 heq
      obtain ⟨π1, hmk1, hcyc1⟩ := hfwit q1
      obtain ⟨π2, hmk2, hcyc2⟩ := hfwit q2
      have hcyceq : cycleOfPerm π1 = cycleOfPerm π2 := by rw [hcyc1, heq, ← hcyc2]
      have hπeq : π1 = π2 := by
        ext k
        have hget := congrArg (fun l => l.getD k.val 0) hcyceq
        fin_cases k <;> simpa [cycleOfPerm] using hget
      exact Subtype.ext (hmk1.symm.trans (hπeq ▸ hmk2))
    let g : {q // q ∈ S_simp} → {idx : Fin 248 // idx ∈ Finset.univ.filter P} :=
      fun q => ⟨f q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfP q⟩⟩
    have hginj : Function.Injective g := fun a b h => hfinj (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective g hginj
    simpa [Fintype.card_subtype] using hle
  have hnat_le : Nat.card {q : StepList.CyclicOrdering 7 // s'.IsSimpleCyclicOrdering q} ≤ 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact le_trans hcard_le hP_card_le
  have hreal_le :
      (Nat.card {q : StepList.CyclicOrdering 7 // s'.IsSimpleCyclicOrdering q} : ℝ) ≤ 120 := by
    exact_mod_cast hnat_le
  rw [hcard_all]
  push_cast
  linarith

/-! ### Confirmation of `MainConjecture` for `n = 7` and updated band reductions -/

/-- Confirmation of `MainConjecture` for `n = 7` (upper bound): every admissible `7`-step list
has treat probability at most `1 / 3`. -/
theorem treatProb_seven_le (s : StepList 7) : s.treatProb ≤ 1 / 3 := by
  by_cases hd2 : s.HasClosedDepthTwo
  · have h := s.treatProb_le_of_closedDepthTwo (by omega) hd2
    norm_num at h
    exact h
  · obtain ⟨s', hs'_le, hnd⟩ := exists_perturb_no_collinear_seven s
    refine le_trans hs'_le ?_
    by_cases hd2' : s'.HasClosedDepthTwo
    · have h := s'.treatProb_le_of_closedDepthTwo (by omega) hd2'
      norm_num at h
      exact h
    · obtain ⟨σ, hσ⟩ := exists_relabel_isAlternatingSeven s' hd2' hnd
      rw [← s'.treatProb_relabel σ]
      exact treatProb_le_one_third_of_isAlternatingSeven hσ

/-- Confirmation of `MainConjecture` for `n = 7`: the maximum treat probability is `1 / 3`. -/
theorem maxTreatProb_seven : maxTreatProb 7 = 1 / 3 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 7) (by omega)).1
    exact hs ▸ treatProb_seven_le s
  · have h := two_div_sub_one_le_maxTreatProb (n := 7) (by omega)
    norm_num at h
    exact h

/-- Combining `maxTreatProb_three` through `maxTreatProb_seven` and the Closed Tukey-Depth-2
Upper Bound (`StepList.treatProb_le_of_closedDepthTwo`), `MainConjecture` reduces to step lists
with `n ≥ 8` and Tukey depth `≥ 3` (`¬ s.HasClosedDepthTwo`). -/
theorem mainConjecture_iff_ge_eight_and_not_hasClosedDepthTwo :
    MainConjecture ↔
      ∀ (n : ℕ), 8 ≤ n → ∀ (s : StepList n), ¬ s.HasClosedDepthTwo →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hns
    exact h n (by omega) s hns
  · intro h n hn s hns
    by_cases h8 : 8 ≤ n
    · exact h n h8 s hns
    · have h7 : n = 7 := by omega
      subst h7
      norm_num
      exact treatProb_seven_le s

/-- **Intermediate-Depth Band Reduction of `MainConjecture`**: combining the confirmed small cases
`n ≤ 7`, the Closed Tukey-Depth-2 Upper Bound, and `StepList.treatProb_le_two_div_of_highDepth`,
`MainConjecture` reduces to step lists with `n ≥ 8` whose Tukey depth lies strictly between `2` and
`⌊4 √(n log n)⌋`. -/
theorem mainConjecture_iff_intermediate_depth :
    MainConjecture ↔
      ∀ (n : ℕ), 8 ≤ n → ∀ (s : StepList n),
        ¬ s.HasClosedDepthTwo →
        s.HasClosedDepth ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_eight_and_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hnd2 _
    exact h n hn s hnd2
  · intro h n hn s hnd2
    set k : ℕ := ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    by_cases hk : s.HasClosedDepth k
    · exact h n hn s hnd2 hk
    · have hlt : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hC : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact hlt.le
      exact s.treatProb_le_two_div_of_highDepth (by omega) (Nat.succ_pos k) (by simpa using hk) hC

end Rwd
