/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ThreeRay.DominantPair
public import Rwd.Symmetries

/-!
# General-Ray `GL₂(ℝ)` Wrapper for the Dominant-Pair Three-Ray Theorem

Lifts `Rwd.DominantPairThreeRay.treatProb_le_norm` from normalized coordinates
`(1, 0), (0, 1), (-1, -1)` to **any** zero-sum planar step list `s : StepList (nB + nC + nA)`
supported on **any** three rays `(uA, uB, uC)` with `det2 uB uC ≠ 0` in **any** index order `e`:

* `Rwd.threeRay_dominantPair_treatProb_le`: If rays `A` and `B` have dominant steps `i₀, j₀` whose
  normalized residual masses are at most `min_r (γ r / ∑ γ)`, then
  `s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

private lemma stepList_ext_dp {n : ℕ} {s₁ s₂ : StepList n}
    (h : ∀ i, s₁.steps i = s₂.steps i) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext i; exact h i

private lemma stepList_treatProb_eq_of_steps_equiv_dp {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (s₁ : StepList n₁) (s₂ : StepList n₂)
    (heq : ∀ i : Fin n₁, s₁.steps i = s₂.steps (finCongr h i)) :
    s₁.treatProb = s₂.treatProb := by
  subst h
  have : s₁ = s₂ := stepList_ext_dp fun i => by simpa using heq i
  rw [this]

/-- Linear equivalence sending two linearly independent vectors `v₁, v₂ : Plane` to
`(1, 0)` and `(0, 1)` respectively. -/
private noncomputable def basisToAxesLinear {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  let d := det2 v₁ v₂
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p =>
        ((v₂.2 * p.1 - v₂.1 * p.2) / d,
         (-v₁.2 * p.1 + v₁.1 * p.2) / d)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => q.1 • v₁ + q.2 • v₂
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring }
  have hd : d ≠ 0 := hdet
  LinearEquiv.ofLinearMap f g
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd] <;> simp only [d, det2] <;> ring)
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd] <;> simp only [d, det2] <;> ring)

private lemma basisToAxesLinear_v1 {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    basisToAxesLinear hdet v₁ = (1, 0) := by
  ext <;> simp only [basisToAxesLinear, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk] <;> field_simp [hdet] <;> simp only [det2] <;> ring

private lemma basisToAxesLinear_v2 {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    basisToAxesLinear hdet v₂ = (0, 1) := by
  ext <;> simp only [basisToAxesLinear, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk] <;> field_simp [hdet] <;> simp only [det2] <;> ring

/-- **General-Ray Dominant-Pair Three-Ray Exact `2 / (n - 1)` Theorem**:
For ANY zero-sum planar step list `s : StepList (nB + nC + nA)` supported on ANY three rays
`uA, uB, uC` (`det2 uB uC ≠ 0`) with `nA, nB, nC ≥ 1` positive steps in ANY index order `e`,
if rays `A` and `B` contain dominant steps `i₀ : Fin nA`, `j₀ : Fin nB` whose normalized
residual masses are at most the normalized minimum step of ray `C`:
  `(∑ i, α i - α i₀) / (∑ i, α i) ≤ γ r / (∑ r', γ r')`  and
  `(∑ j, β j - β j₀) / (∑ j, β j) ≤ γ r / (∑ r', γ r')`  for all `r : Fin nC`,
then `s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)`. -/
theorem threeRay_dominantPair_treatProb_le {nA nB nC : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (α : Fin nA → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ r, 0 < γ r)
    (hsteps : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA)
    (i₀ : Fin nA) (j₀ : Fin nB)
    (hdomA : ∀ r : Fin nC, (∑ i, α i - α i₀) / (∑ i, α i) ≤ γ r / (∑ r', γ r'))
    (hdomB : ∀ r : Fin nC, (∑ j, β j - β j₀) / (∑ j, β j) ≤ γ r / (∑ r', γ r')) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  -- Ray totals `SA, SB, SC > 0`
  set SA : ℝ := ∑ i : Fin nA, α i
  set SB : ℝ := ∑ j : Fin nB, β j
  set SC : ℝ := ∑ r : Fin nC, γ r
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hnA⟩, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hβ j) ⟨⟨0, hnB⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun r _ => hγ r) ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
  -- Zero-sum gives `SA • uA + SB • uB + SC • uC = 0`
  have hsum_rays : SA • uA + SB • uB + SC • uC = (0 : Plane) := by
    have hs1_zero : ∑ i : Fin (nB + nC + nA), s1.steps i = (0 : Plane) := s1.sum_eq_zero
    have hsplit : ∑ i : Fin (nB + nC + nA), s1.steps i = SB • uB + SC • uC + SA • uA := by
      let fB : Fin nB ↪ Fin (nB + nC + nA) :=
        ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let fC : Fin nC ↪ Fin (nB + nC + nA) :=
        ⟨fun r => ⟨nB + r.val, by omega⟩,
          fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      let fA : Fin nA ↪ Fin (nB + nC + nA) :=
        ⟨fun i => ⟨nB + nC + i.val, by omega⟩,
          fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      let SBset := Finset.univ.map fB
      let SCset := Finset.univ.map fC
      let SAset := Finset.univ.map fA
      have hdisjBC : Disjoint SBset SCset := Finset.disjoint_left.mpr fun x hxB hxC => by
        rcases Finset.mem_map.mp hxB with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp hxC with ⟨r, _, hr⟩
        have := congrArg Fin.val hr
        change nB + r.val = j.val at this; omega
      have hdisjBCA : Disjoint (SBset ∪ SCset) SAset :=
        Finset.disjoint_left.mpr fun x hxBC hxA => by
        rcases Finset.mem_map.mp hxA with ⟨i, _, rfl⟩
        rcases Finset.mem_union.mp hxBC with hxB | hxC
        · rcases Finset.mem_map.mp hxB with ⟨j, _, hj⟩
          have := congrArg Fin.val hj
          change j.val = nB + nC + i.val at this; omega
        · rcases Finset.mem_map.mp hxC with ⟨r, _, hr⟩
          have := congrArg Fin.val hr
          change nB + r.val = nB + nC + i.val at this; omega
      have huniv : (Finset.univ : Finset (Fin (nB + nC + nA))) = (SBset ∪ SCset) ∪ SAset := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, true_iff, SBset, SCset, SAset,
          Finset.mem_map]
        by_cases h1 : x.val < nB
        · left; left; exact ⟨⟨x.val, h1⟩, trivial, Fin.ext rfl⟩
        · by_cases h2 : x.val < nB + nC
          · left; right; exact ⟨⟨x.val - nB, by omega⟩, trivial,
              Fin.ext (by change nB + (x.val - nB) = x.val; omega)⟩
          · right; exact ⟨⟨x.val - (nB + nC), by omega⟩, trivial,
              Fin.ext (by change nB + nC + (x.val - (nB + nC)) = x.val; omega)⟩
      rw [huniv, Finset.sum_union hdisjBCA, Finset.sum_union hdisjBC]
      have hsumB : ∑ x ∈ SBset, s1.steps x = SB • uB := by
        rw [Finset.sum_map, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change s.steps (e ⟨j.val, by omega⟩) = _
        rw [hsteps]; simp [j.isLt]
      have hsumC : ∑ x ∈ SCset, s1.steps x = SC • uC := by
        rw [Finset.sum_map, Finset.sum_smul]
        refine Finset.sum_congr rfl fun r _ => ?_
        change s.steps (e ⟨nB + r.val, by omega⟩) = _
        rw [hsteps]
        have h1 : ¬ nB + r.val < nB := by omega
        have h2 : nB + r.val < nB + nC := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      have hsumA : ∑ x ∈ SAset, s1.steps x = SA • uA := by
        rw [Finset.sum_map, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change s.steps (e ⟨nB + nC + i.val, by omega⟩) = _
        rw [hsteps]
        have h1 : ¬ nB + nC + i.val < nB := by omega
        have h2 : ¬ nB + nC + i.val < nB + nC := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      rw [hsumB, hsumC, hsumA]
    rw [hsplit] at hs1_zero
    ext <;> [have := congrArg Prod.fst hs1_zero; have := congrArg Prod.snd hs1_zero] <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at this ⊢ <;> linarith
  -- `det2 (SA • uA) (SB • uB) = SB * SC * det2 uB uC ≠ 0`
  have hdetAB : det2 (SA • uA) (SB • uB) ≠ 0 := by
    have hSAuA : SA • uA = -(SB • uB) - (SC • uC) := by
      ext <;> [have := congrArg Prod.fst hsum_rays; have := congrArg Prod.snd hsum_rays] <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
          Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at this ⊢ <;> linarith
    have hdet_eq : det2 (SA • uA) (SB • uB) = SB * SC * det2 uB uC := by
      rw [hSAuA]; simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet
  -- Map `SA • uA ↦ (1, 0)`, `SB • uB ↦ (0, 1)`, hence `SC • uC ↦ (-1, -1)`
  let L : Plane ≃ₗ[ℝ] Plane := basisToAxesLinear hdetAB
  have hLA : L (SA • uA) = (1, 0) := basisToAxesLinear_v1 hdetAB
  have hLB : L (SB • uB) = (0, 1) := basisToAxesLinear_v2 hdetAB
  have hLC : L (SC • uC) = (-1, -1) := by
    have h0 : L (SA • uA + SB • uB + SC • uC) = (0 : Plane) := by rw [hsum_rays, map_zero]
    rw [map_add, map_add, hLA, hLB] at h0
    ext <;> [have := congrArg Prod.fst h0; have := congrArg Prod.snd h0] <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at this ⊢ <;> linarith
  -- Swap dominant steps `i₀` and `j₀` to index `0` in `Fin nA` and `Fin nB`
  let σA : Equiv.Perm (Fin nA) := Equiv.swap ⟨0, hnA⟩ i₀
  let σB : Equiv.Perm (Fin nB) := Equiv.swap ⟨0, hnB⟩ j₀
  let a : Fin nA → ℝ := fun i => α (σA i) / SA
  let b : Fin nB → ℝ := fun j => β (σB j) / SB
  let c : Fin nC → ℝ := fun r => γ r / SC
  have ha : ∀ i, 0 < a i := fun i => div_pos (hα _) hSA
  have hb : ∀ j, 0 < b j := fun j => div_pos (hβ _) hSB
  have hc : ∀ r, 0 < c r := fun r => div_pos (hγ _) hSC
  have ha_sum : ∑ i : Fin nA, a i = 1 := by
    simp only [a, div_eq_mul_inv, ← Finset.sum_mul, Equiv.sum_comp σA α]
    exact mul_inv_cancel₀ (ne_of_gt hSA)
  have hb_sum : ∑ j : Fin nB, b j = 1 := by
    simp only [b, div_eq_mul_inv, ← Finset.sum_mul, Equiv.sum_comp σB β]
    exact mul_inv_cancel₀ (ne_of_gt hSB)
  have hc_sum : ∑ r : Fin nC, c r = 1 := by
    simp only [c, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hSC)
  have hdomA' : ∀ r : Fin nC, 1 - a ⟨0, hnA⟩ ≤ c r := fun r => by
    have h1 : 1 - a ⟨0, hnA⟩ = (SA - α i₀) / SA := by
      simp only [a, σA, Equiv.swap_apply_left]
      field_simp [ne_of_gt hSA]
    rw [h1]; exact hdomA r
  have hdomB' : ∀ r : Fin nC, 1 - b ⟨0, hnB⟩ ≤ c r := fun r => by
    have h1 : 1 - b ⟨0, hnB⟩ = (SB - β j₀) / SB := by
      simp only [b, σB, Equiv.swap_apply_left]
      field_simp [ne_of_gt hSB]
    rw [h1]; exact hdomB r
  -- Relabel `s1.mapLinear L` (indexed `B, C, A`) to match `normStepList` (indexed `A, B, C`)
  let sNorm := DominantPairThreeRay.normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let toNorm : Fin (nA + nB + nC) ≃ Fin (nB + nC + nA) :=
    { toFun := fun i =>
        if h1 : i.val < nA then ⟨nB + nC + (σA ⟨i.val, h1⟩).val, by omega⟩
        else if h2 : i.val < nA + nB then ⟨(σB ⟨i.val - nA, by omega⟩).val, by omega⟩
        else ⟨nB + (i.val - (nA + nB)), by omega⟩
      invFun := fun i =>
        if h1 : i.val < nB then ⟨nA + (σB.symm ⟨i.val, h1⟩).val, by omega⟩
        else if h2 : i.val < nB + nC then ⟨nA + nB + (i.val - nB), by omega⟩
        else ⟨(σA.symm ⟨i.val - (nB + nC), by omega⟩).val, by omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        by_cases h1 : i.val < nA
        · have hn1 : ¬ nB + nC + (σA ⟨i.val, h1⟩).val < nB := by omega
          have hn2 : ¬ nB + nC + (σA ⟨i.val, h1⟩).val < nB + nC := by omega
          simp only [h1, hn1, hn2, ↓reduceDIte]
          have heq : (⟨nB + nC + (σA ⟨i.val, h1⟩).val - (nB + nC), by omega⟩ : Fin nA) =
              σA ⟨i.val, h1⟩ := Fin.ext (by dsimp; omega)
          rw [heq, σA.symm_apply_apply]
        · by_cases h2 : i.val < nA + nB
          · have hlt : (σB ⟨i.val - nA, by omega⟩).val < nB := (σB _).isLt
            simp only [h1, h2, hlt, ↓reduceDIte]
            have heq : (⟨(σB ⟨i.val - nA, by omega⟩).val, hlt⟩ : Fin nB) =
                σB ⟨i.val - nA, by omega⟩ := Fin.ext rfl
            rw [heq, σB.symm_apply_apply]; dsimp; omega
          · have hn1 : ¬ nB + (i.val - (nA + nB)) < nB := by omega
            have hlt : nB + (i.val - (nA + nB)) < nB + nC := by omega
            simp only [h1, h2, hn1, hlt, ↓reduceDIte]; omega
      right_inv := fun i => by
        apply Fin.ext; dsimp only
        by_cases h1 : i.val < nB
        · have hn1 : ¬ nA + (σB.symm ⟨i.val, h1⟩).val < nA := by omega
          have hlt : nA + (σB.symm ⟨i.val, h1⟩).val < nA + nB := by omega
          simp only [h1, hn1, hlt, ↓reduceDIte]
          have heq : (⟨nA + (σB.symm ⟨i.val, h1⟩).val - nA, by omega⟩ : Fin nB) =
              σB.symm ⟨i.val, h1⟩ := Fin.ext (by dsimp; omega)
          rw [heq, σB.apply_symm_apply]
        · by_cases h2 : i.val < nB + nC
          · have hn1 : ¬ nA + nB + (i.val - nB) < nA := by omega
            have hn2 : ¬ nA + nB + (i.val - nB) < nA + nB := by omega
            simp only [h1, h2, hn1, hn2, ↓reduceDIte]; omega
          · have hlt : (σA.symm ⟨i.val - (nB + nC), by omega⟩).val < nA := (σA.symm _).isLt
            simp only [h1, h2, hlt, ↓reduceDIte]
            have heq : (⟨(σA.symm ⟨i.val - (nB + nC), by omega⟩).val, hlt⟩ : Fin nA) =
                σA.symm ⟨i.val - (nB + nC), by omega⟩ := Fin.ext rfl
            rw [heq, σA.apply_symm_apply]; dsimp; omega }
  let permN : Equiv.Perm (Fin (nB + nC + nA)) :=
    (finCongr (by omega : nB + nC + nA = nA + nB + nC)).trans toNorm
  have hsteps_eq : ∀ i : Fin (nB + nC + nA),
      ((s1.mapLinear L).relabel permN).steps i =
      sNorm.steps (finCongr (by omega : nB + nC + nA = nA + nB + nC) i) := by
    intro i
    change L (s.steps (e (toNorm ⟨i.val, by omega⟩))) =
      sNorm.steps ⟨i.val, by omega⟩
    dsimp only [toNorm, Equiv.coe_fn_mk, sNorm, DominantPairThreeRay.normStepList]
    by_cases h1 : i.val < nA
    · simp only [h1, ↓reduceDIte]
      rw [hsteps]
      have hn1 : ¬ nB + nC + (σA ⟨i.val, h1⟩).val < nB := by omega
      have hn2 : ¬ nB + nC + (σA ⟨i.val, h1⟩).val < nB + nC := by omega
      simp only [hn1, hn2, ↓reduceDIte]
      have hidx : (⟨nB + nC + (σA ⟨i.val, h1⟩).val - (nB + nC), by omega⟩ : Fin nA) =
          σA ⟨i.val, h1⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hsc : α (σA ⟨i.val, h1⟩) • uA = a ⟨i.val, h1⟩ • (SA • uA) := by
        rw [smul_smul]; simp [a, div_mul_cancel₀ _ (ne_of_gt hSA)]
      rw [hsc, map_smul, hLA]; ext <;> simp
    · by_cases h2 : i.val < nA + nB
      · simp only [h1, h2, ↓reduceDIte]
        rw [hsteps]
        have hlt : (σB ⟨i.val - nA, by omega⟩).val < nB := (σB _).isLt
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨(σB ⟨i.val - nA, by omega⟩).val, hlt⟩ : Fin nB) =
            σB ⟨i.val - nA, by omega⟩ := Fin.ext rfl
        rw [hidx]
        have hsc : β (σB ⟨i.val - nA, by omega⟩) • uB = b ⟨i.val - nA, by omega⟩ • (SB • uB) := by
          rw [smul_smul]; simp [b, div_mul_cancel₀ _ (ne_of_gt hSB)]
        rw [hsc, map_smul, hLB]; ext <;> simp
      · simp only [h1, h2, ↓reduceDIte]
        rw [hsteps]
        have hn1 : ¬ nB + (i.val - (nA + nB)) < nB := by omega
        have hlt : nB + (i.val - (nA + nB)) < nB + nC := by omega
        simp only [hn1, hlt, ↓reduceDIte]
        have hidx : (⟨nB + (i.val - (nA + nB)) - nB, by omega⟩ : Fin nC) =
            ⟨i.val - (nA + nB), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        have hsc : γ ⟨i.val - (nA + nB), by omega⟩ • uC =
            c ⟨i.val - (nA + nB), by omega⟩ • (SC • uC) := by
          rw [smul_smul]; simp [c, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [hsc, map_smul, hLC]; ext <;> simp
  have hprob_eq : s.treatProb = sNorm.treatProb := by
    calc s.treatProb = s1.treatProb := hprob1
      _ = (s1.mapLinear L).treatProb := (s1.treatProb_mapLinear L).symm
      _ = ((s1.mapLinear L).relabel permN).treatProb :=
          ((s1.mapLinear L).treatProb_relabel permN).symm
      _ = sNorm.treatProb :=
          stepList_treatProb_eq_of_steps_equiv_dp (by omega) _ _ hsteps_eq
  rw [hprob_eq]
  have hres := DominantPairThreeRay.treatProb_le_norm hnA hnB hnC a b c ha hb hc
    ha_sum hb_sum hc_sum hdomA' hdomB'
  have heqR : (((nA + nB + nC : ℕ) : ℝ) - 1) = ((nB + nC + nA : ℝ) - 1) := by push_cast; ring
  rwa [heqR] at hres

end Rwd
