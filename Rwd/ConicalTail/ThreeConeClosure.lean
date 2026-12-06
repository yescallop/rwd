/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthTwo
public import Rwd.RangeRetaining

/-!
# Three-Cone Closure Theorem (Arbitrary Angular Spread)

Generalizes the constant-`nC` and `nB * nC` product closure of `Rwd.ThreeRayRangeRetaining` from
exact three-ray step lists to **arbitrary three-cone step lists** `s : StepList n` partitioned
into three nonempty angular cones `A ∪ B ∪ C = Finset.univ` with pairwise positive determinants:
- `∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b)`,
- `∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c)`,
- `∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a)`.

Main results:
1. **`threeCone_hasClosedDepth`**: Selecting the extreme boundary step `b* ∈ B` maximizing the
   cone slope `det2 b₀ b / det2 b c₀`, the linear functional `ℓ(v) = det2 (s.steps b*) v` is
   strictly positive on `C` and non-positive on `A ∪ B`, yielding `s.HasClosedDepth C.card`.
2. **`threeCone_strictEnclosingTripleCount_ge`**:
   `A.card * B.card * C.card ≤ s.strictEnclosingTripleCount`.
3. **`treatProb_le_two_div_of_threeCone_le_two`**: confirms `MainConjecture` for all `n ≥ 3`
   and `C.card ≤ 2`.
4. **`treatProb_le_two_div_of_threeCone_prod`**: confirms `MainConjecture` for all `n ≥ 24`,
   `3 ≤ C.card ≤ B.card ≤ A.card`, and
   `60 * n * log (12 * C.card * (3 + log (C.card * (C.card - 1)))) ≤ B.card * C.card`.
5. **`treatProb_le_two_div_of_threeCone_balanced_const`**: explicit numeric confirmation for all
   balanced 3-cone lists (`A.card ≤ 2 * B.card`, `n ≥ 24`) with `6000 ≤ C.card` (completely
   independent of `n` and allowing arbitrary angular spread inside each cone).
-/

@[expose] public section

namespace Rwd

namespace ThreeConeClosure

open StepList

/-- Pairwise disjointness of three cones with cyclically positive determinants. -/
private lemma threeCone_disjoint {n : ℕ} (s : StepList n) (A B C : Finset (Fin n))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a)) :
    Disjoint A B ∧ Disjoint B C ∧ Disjoint C A := by
  refine ⟨Finset.disjoint_left.mpr fun x hxA hxB => ?_,
    Finset.disjoint_left.mpr fun x hxB hxC => ?_,
    Finset.disjoint_left.mpr fun x hxC hxA => ?_⟩
  · have := hAB x hxA x hxB; simp only [det2] at this; linarith
  · have := hBC x hxB x hxC; simp only [det2] at this; linarith
  · have := hCA x hxC x hxA; simp only [det2] at this; linarith

/-- Linear functional `v ↦ det2 u v`. -/
private def det2Linear (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := det2 u v
  map_add' v w := by simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply]; ring

/-- 2D Cramer/Plücker identity:
`det2 b₀ c₀ * det2 b₁ b₂ = det2 b₁ c₀ * det2 b₀ b₂ - det2 b₀ b₁ * det2 b₂ c₀`. -/
private lemma det2_plucker (b₀ c₀ b₁ b₂ : Plane) :
    det2 b₀ c₀ * det2 b₁ b₂ = det2 b₁ c₀ * det2 b₀ b₂ - det2 b₀ b₁ * det2 b₂ c₀ := by
  simp only [det2]; ring

/-- **Three-Cone Closed Tukey Depth Upper Bound**:
Every 3-cone partition `A ∪ B ∪ C = Finset.univ` with nonempty `B, C` and positive `A → B` and
`B → C` determinants satisfies `s.HasClosedDepth C.card`. -/
theorem threeCone_hasClosedDepth {n : ℕ} (s : StepList n) (A B C : Finset (Fin n))
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c)) :
    s.HasClosedDepth C.card := by
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨c₀, hc₀⟩ := hCne
  have hD : 0 < det2 (s.steps b₀) (s.steps c₀) := hBC b₀ hb₀ c₀ hc₀
  let slope : Fin n → ℝ := fun b =>
    det2 (s.steps b₀) (s.steps b) / det2 (s.steps b) (s.steps c₀)
  obtain ⟨bstar, hbstarB, hbstar_max⟩ := Finset.exists_max_image B slope ⟨b₀, hb₀⟩
  refine ⟨C, det2Linear (s.steps bstar), le_rfl, ⟨c₀, hc₀, hBC bstar hbstarB c₀ hc₀⟩, ?_⟩
  intro j hjC
  have hj_mem : j ∈ A ∪ B ∪ C := hcover.symm ▸ Finset.mem_univ j
  rcases Finset.mem_union.mp hj_mem with hjAB | hjC'
  · rcases Finset.mem_union.mp hjAB with hjA | hjB
    · have hpos := hAB j hjA bstar hbstarB
      change det2 (s.steps bstar) (s.steps j) ≤ 0
      have hskew : det2 (s.steps bstar) (s.steps j) = -det2 (s.steps j) (s.steps bstar) := by
        simp only [det2]; ring
      linarith
    · change det2 (s.steps bstar) (s.steps j) ≤ 0
      have h1 : 0 < det2 (s.steps bstar) (s.steps c₀) := hBC bstar hbstarB c₀ hc₀
      have h2 : 0 < det2 (s.steps j) (s.steps c₀) := hBC j hjB c₀ hc₀
      have hle : slope j ≤ slope bstar := hbstar_max j hjB
      dsimp only [slope] at hle
      rw [div_le_div_iff₀ h2 h1] at hle
      have hpl := det2_plucker (s.steps b₀) (s.steps c₀) (s.steps bstar) (s.steps j)
      nlinarith
  · exact absurd hjC' hjC

/-- **Three-Cone Strict Origin-Enclosing Triple Lower Bound**:
Every triple `{a, b, c}` with `a ∈ A, b ∈ B, c ∈ C` strictly encloses the origin, so
`A.card * B.card * C.card ≤ s.strictEnclosingTripleCount`. -/
theorem threeCone_strictEnclosingTripleCount_ge {n : ℕ} (s : StepList n) (A B C : Finset (Fin n))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a)) :
    A.card * B.card * C.card ≤ s.strictEnclosingTripleCount := by
  classical
  obtain ⟨hdAB, hdBC, hdCA⟩ := threeCone_disjoint s A B C hAB hBC hCA
  have hprod : (A ×ˢ (B ×ˢ C)).card = A.card * B.card * C.card := by
    rw [Finset.card_product, Finset.card_product, mul_assoc]
  rw [← hprod]
  unfold StepList.strictEnclosingTripleCount
  let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun t => {t.1, t.2.1, t.2.2}
  have hinj : Set.InjOn f ↑(A ×ˢ (B ×ˢ C)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at ht₁ ht₂
    have hmem1 : t₁.1 ∈ f t₂ := heq ▸ Finset.mem_insert_self t₁.1 _
    have hmem2 : t₁.2.1 ∈ f t₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hmem3 : t₁.2.2 ∈ f t₂ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h1 : t₁.1 = t₂.1 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h | h
      · exact h
      · exact absurd (h ▸ ht₁.1) (Finset.disjoint_right.mp hdAB ht₂.2.1)
      · exact absurd (h ▸ ht₁.1) (Finset.disjoint_left.mp hdCA ht₂.2.2)
    have h2 : t₁.2.1 = t₂.2.1 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h | h
      · exact absurd (h ▸ ht₁.2.1) (Finset.disjoint_left.mp hdAB ht₂.1)
      · exact h
      · exact absurd (h ▸ ht₁.2.1) (Finset.disjoint_right.mp hdBC ht₂.2.2)
    have h3 : t₁.2.2 = t₂.2.2 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem3
      rcases hmem3 with h | h | h
      · exact absurd (h ▸ ht₁.2.2) (Finset.disjoint_right.mp hdCA ht₂.1)
      · exact absurd (h ▸ ht₁.2.2) (Finset.disjoint_left.mp hdBC ht₂.2.1)
      · exact h
    exact Prod.ext h1 (Prod.ext h2 h3)
  let T : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter s.IsStrictEnclosingTriple
  have hmaps : ∀ t ∈ A ×ˢ (B ×ˢ C), f t ∈ T := by
    intro t ht
    simp only [Finset.mem_product] at ht
    obtain ⟨hA, hB, hC⟩ := ht
    have hab : t.1 ≠ t.2.1 := fun h => Finset.disjoint_left.mp hdAB hA (h ▸ hB)
    have hac : t.1 ≠ t.2.2 := fun h => Finset.disjoint_left.mp hdCA hC (h ▸ hA)
    have hbc : t.2.1 ≠ t.2.2 := fun h => Finset.disjoint_left.mp hdBC hB (h ▸ hC)
    have hcard3 : (f t).card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩,
      hcard3, t.1, by simp [f], t.2.1, by simp [f], t.2.2, by simp [f],
      hAB t.1 hA t.2.1 hB, hBC t.2.1 hB t.2.2 hC, hCA t.2.2 hC t.1 hA⟩
  have hsub : (A ×ˢ (B ×ˢ C)).image f ⊆ T := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hmaps t ht
  calc (A ×ˢ (B ×ˢ C)).card = ((A ×ˢ (B ×ˢ C)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- **Three-Cone Depth-2 Closure (`|C| ≤ 2`)**:
Every 3-cone `StepList n` (`n ≥ 3`) with `1 ≤ |C| ≤ 2` satisfies `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_threeCone_le_two {n : ℕ} (hn : 3 ≤ n)
    (s : StepList n) (A B C : Finset (Fin n))
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hBne : B.Nonempty) (hCne : C.Nonempty) (hC2 : C.card ≤ 2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hd : s.HasClosedDepth 2 :=
    (threeCone_hasClosedDepth s A B C hcover hBne hCne hAB hBC).mono hC2
  exact s.treatProb_le_of_closedDepthTwo hn (s.hasClosedDepth_two_iff.mp hd)

/-- **Three-Cone `|B| * |C|` Product Closure (Arbitrary Angular Spread)**:
For every 3-cone `StepList n` with `24 ≤ n`, `3 ≤ |C| ≤ |B| ≤ |A|`, and
`60 * n * log (12 * |C| * (3 + log (|C| * (|C| - 1)))) ≤ |B| * |C|`:
$$s.\mathrm{treatProb} \le \frac{2}{n - 1}.$$ -/
theorem treatProb_le_two_div_of_threeCone_prod {n : ℕ} (hn : 24 ≤ n)
    (s : StepList n) (A B C : Finset (Fin n))
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a))
    (hnC : 3 ≤ C.card) (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hprod : 60 * (n : ℝ) *
        Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
      (B.card : ℝ) * (C.card : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  obtain ⟨hdAB, hdBC, hdCA⟩ := threeCone_disjoint s A B C hAB hBC hCA
  have hdAB_C : Disjoint (A ∪ B) C :=
    Finset.disjoint_union_left.mpr ⟨hdCA.symm, hdBC⟩
  have hn_eq : A.card + B.card + C.card = n := by
    rw [← Finset.card_union_of_disjoint hdAB, ← Finset.card_union_of_disjoint hdAB_C, hcover,
      Finset.card_univ, Fintype.card_fin]
  have hdepth : s.HasClosedDepth C.card :=
    threeCone_hasClosedDepth s A B C hcover
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hAB hBC
  have hBge : ((A.card * B.card * C.card : ℕ) : ℝ) ≤ (s.strictEnclosingTripleCount : ℝ) := by
    exact_mod_cast threeCone_strictEnclosingTripleCount_ge s A B C hAB hBC hCA
  have hnA3 : (n : ℝ) ≤ 3 * (A.card : ℝ) := by
    have : n ≤ 3 * A.card := by omega
    exact_mod_cast this
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_le : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  have hBcond :
      20 * Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
        (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    rw [le_div_iff₀ (mul_pos hn1_pos hn2_pos)]
    have h1 : 20 * Real.log (12 * ((C.card : ℝ) *
        (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) *
        (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
        (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) / 3 := by
      have hlog_nn :
          0 ≤ Real.log (12 * ((C.card : ℝ) *
            (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) := by
        have hnC_R : (3 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hnC
        have hinner : 0 ≤ Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)) :=
          Real.log_nonneg (by nlinarith)
        exact Real.log_nonneg (by nlinarith)
      have hmul :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hlog_nn)
      nlinarith
    have h2 : (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) / 3 ≤
        ((A.card * B.card * C.card : ℕ) : ℝ) := by
      push_cast
      have hBC_nn : 0 ≤ (B.card : ℝ) * (C.card : ℝ) := by positivity
      nlinarith
    exact h1.trans (h2.trans hBge)
  exact s.treatProb_le_two_div_of_strictEnclosingTriples hn hnC hdepth hBcond

/-- Elementary bound `Real.log 2 ≤ 3 / 4`. -/
private lemma log_two_le_three_fourths' : Real.log 2 ≤ 3 / 4 := by
  have h1 : (23 / 20 : ℝ) ≤ Real.exp (3 / 20 : ℝ) := by
    have := Real.add_one_le_exp (3 / 20 : ℝ)
    linarith
  have h2 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
    calc (2 : ℝ) ≤ (23 / 20 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp (3 / 20 : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      _ = Real.exp ((5 : ℕ) * (3 / 20 : ℝ)) := (Real.exp_natCast_mul 5 (3 / 20 : ℝ)).symm
      _ = Real.exp (3 / 4 : ℝ) := by norm_num
  calc Real.log 2 ≤ Real.log (Real.exp (3 / 4 : ℝ)) := Real.log_le_log (by norm_num) h2
    _ = 3 / 4 := Real.log_exp _

/-- Elementary bound `Real.log (12 * x * (3 + Real.log (x * (x - 1)))) ≤ 9 / 2 + 2 * Real.log x`
for all `x ≥ 3`. -/
private lemma log_twelve_F_le' {x : ℝ} (hx : 3 ≤ x) :
    Real.log (12 * (x * (3 + Real.log (x * (x - 1))))) ≤ 9 / 2 + 2 * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hinner_le : Real.log (x * (x - 1)) ≤ 2 * x := by
    have h1 : Real.log (x * (x - 1)) = Real.log x + Real.log (x - 1) :=
      Real.log_mul hx_pos.ne' (by linarith)
    have h2 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have h3 : Real.log (x - 1) ≤ (x - 1) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have harg_le : 12 * (x * (3 + Real.log (x * (x - 1)))) ≤ 36 * x ^ 2 := by
    nlinarith
  have harg_pos : 0 < 12 * (x * (3 + Real.log (x * (x - 1)))) := by
    have : 0 ≤ Real.log (x * (x - 1)) := Real.log_nonneg (by nlinarith)
    positivity
  have hlog36 : Real.log 36 ≤ 9 / 2 := by
    have h1 : Real.log 36 ≤ Real.log ((2 : ℝ) ^ 6) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [log_two_le_three_fourths']
  calc Real.log (12 * (x * (3 + Real.log (x * (x - 1)))))
      ≤ Real.log (36 * x ^ 2) := Real.log_le_log harg_pos harg_le
    _ = Real.log 36 + Real.log (x ^ 2) := Real.log_mul (by norm_num) (by positivity)
    _ = Real.log 36 + 2 * Real.log x := by rw [Real.log_pow]; norm_num
    _ ≤ 9 / 2 + 2 * Real.log x := by linarith

/-- **Balanced Three-Cone Constant-`6000` Closure (Arbitrary Angular Spread)**:
For every 3-cone `StepList n` (`n ≥ 24`) with `6000 ≤ |C| ≤ |B| ≤ |A| ≤ 2 * |B|`,
$$s.\mathrm{treatProb} \le \frac{2}{n - 1}.$$ -/
theorem treatProb_le_two_div_of_threeCone_balanced_const {n : ℕ} (hn : 24 ≤ n)
    (s : StepList n) (A B C : Finset (Fin n))
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a))
    (hnC : 6000 ≤ C.card) (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hbal : A.card ≤ 2 * B.card) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  obtain ⟨hdAB, hdBC, hdCA⟩ := threeCone_disjoint s A B C hAB hBC hCA
  have hdAB_C : Disjoint (A ∪ B) C :=
    Finset.disjoint_union_left.mpr ⟨hdCA.symm, hdBC⟩
  have hn_eq : A.card + B.card + C.card = n := by
    rw [← Finset.card_union_of_disjoint hdAB, ← Finset.card_union_of_disjoint hdAB_C, hcover,
      Finset.card_univ, Fintype.card_fin]
  have hn_le_4nB : (n : ℝ) ≤ 4 * (B.card : ℝ) := by
    have : n ≤ 4 * B.card := by omega
    exact_mod_cast this
  have hnC_R : (6000 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hnC
  have hlogF :
      Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
        9 / 2 + 2 * Real.log (C.card : ℝ) := log_twelve_F_le' (by linarith)
  have hlog_nC : Real.log (C.card : ℝ) ≤ 35 / 4 + (C.card : ℝ) / 8192 := by
    have h1 : Real.log ((C.card : ℝ) / (2 : ℝ) ^ 13) ≤ (C.card : ℝ) / (2 : ℝ) ^ 13 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have h2 : (2 : ℝ) ^ 13 = 8192 := by norm_num
    rw [h2] at h1
    linarith [log_two_le_three_fourths']
  have h240 :
      240 * Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
        (C.card : ℝ) := by
    linarith
  have hprod : 60 * (n : ℝ) *
      Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
      (B.card : ℝ) * (C.card : ℝ) := by
    have hlog_nn :
        0 ≤ Real.log (12 * ((C.card : ℝ) *
          (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) := by
      have hinner : 0 ≤ Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)) :=
        Real.log_nonneg (by nlinarith)
      exact Real.log_nonneg (by nlinarith)
    calc 60 * (n : ℝ) * Real.log (12 * ((C.card : ℝ) *
            (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)))))
        ≤ 60 * (4 * (B.card : ℝ)) *
            Real.log (12 * ((C.card : ℝ) *
              (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) := by
          have := mul_le_mul_of_nonneg_right hn_le_4nB
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60) hlog_nn)
          nlinarith
      _ = (B.card : ℝ) *
            (240 * Real.log (12 * ((C.card : ℝ) *
              (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)))))) := by
          ring
      _ ≤ (B.card : ℝ) * (C.card : ℝ) := mul_le_mul_of_nonneg_left h240 (Nat.cast_nonneg _)
  exact treatProb_le_two_div_of_threeCone_prod hn s A B C hcover hAB hBC hCA
    (by omega) hCB hBA hprod

end ThreeConeClosure

end Rwd
