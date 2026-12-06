/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Rwd.ThreeRay.DominantPair
public import Rwd.ThreeRay.MultiTinyCComb

/-!
# Multi-Tiny-`C` Generalized Dominant-Pair Three-Ray Exact `2 / (n - 1)` Theorem

Strictly generalizes `Rwd.DominantPairThreeRay.treatProb_le_norm` to arbitrary three-ray zero-sum
step lists `s = (A, B, C)` where `C = C_big ⊔ C_small` (`|C_big| = K ≥ 1`, `|C_small| = t ≥ 0`):
* `(1 - a 0) + (1 - b 0) ≤ 1` (automatic when `K ≥ 2`),
* `max (1 - a 0) (1 - b 0) ≤ c r` for all `r ∈ C_big`,
* `∑_{r ∈ C_small} c r < min(a_min, b_min)`.

Then `s.treatProb ≤ 2 / (n - 1)` exact, for all `nA, nB ≥ 1`, `K ≥ 1`, `t ≥ 0`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRayMultiTinyC

open scoped BigOperators
open ThreeRayMultiTinyCComb

/-! ### Section 1: Pure Combinatorial Counting Bounds -/

section Combinatorics

/-- Proof-irrelevant congruence for `Finset.orderEmbOfFin`. -/
lemma orderEmbOfFin_congr {m k : ℕ} {S₁ S₂ : Finset (Fin m)} (h₁ : S₁.card = k)
    (h₂ : S₂.card = k) (heq : S₁ = S₂) (i : Fin k) :
    S₁.orderEmbOfFin h₁ i = S₂.orderEmbOfFin h₂ i := by
  subst heq; rfl

/-- Cardinality of the image of `e : Fin k ↪ Fin m` under `σ.symm`. -/
lemma card_image_symm_emb {m k : ℕ} (σ : Equiv.Perm (Fin m)) (e : Fin k ↪ Fin m) :
    (Finset.univ.image (fun i : Fin k => σ.symm (e i))).card = k := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (σ.symm.injective h)),
    Finset.card_univ, Fintype.card_fin]

/-- Relative ordering `relPermOfValues σ e : Equiv.Perm (Fin k)` induced by a permutation
`σ : Equiv.Perm (Fin m)` on the `k`-element subset of values `Set.range e`, recording the order
in which `e 0, ..., e (k - 1)` appear in `σ`. -/
noncomputable def relPermOfValues {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (e : Fin k ↪ Fin m) : Equiv.Perm (Fin k) :=
  let posSet : Finset (Fin m) := Finset.univ.image (fun i : Fin k => σ.symm (e i))
  have hcard : posSet.card = k := card_image_symm_emb σ e
  let f : Fin k → Fin k := fun j =>
    Classical.choose (Finset.mem_image.mp (posSet.orderEmbOfFin_mem hcard j))
  have hf_spec : ∀ j : Fin k, σ.symm (e (f j)) = posSet.orderEmbOfFin hcard j := fun j =>
    (Classical.choose_spec (Finset.mem_image.mp (posSet.orderEmbOfFin_mem hcard j))).2
  Equiv.ofBijective f <| (Finite.injective_iff_bijective).mp fun j₁ j₂ h => by
    have h1 : posSet.orderEmbOfFin hcard j₁ = posSet.orderEmbOfFin hcard j₂ := by
      rw [← hf_spec j₁, ← hf_spec j₂, h]
    exact (posSet.orderEmbOfFin hcard).injective h1

lemma relPermOfValues_pos {m k : ℕ} (σ : Equiv.Perm (Fin m)) (e : Fin k ↪ Fin m) (j : Fin k) :
    σ.symm (e (relPermOfValues σ e j)) =
      (Finset.univ.image (fun i : Fin k => σ.symm (e i))).orderEmbOfFin
        (card_image_symm_emb σ e) j := by
  dsimp [relPermOfValues]
  exact (Classical.choose_spec (Finset.mem_image.mp
    ((Finset.univ.image (fun i : Fin k => σ.symm (e i))).orderEmbOfFin_mem
      (card_image_symm_emb σ e) j))).2

lemma relPermOfValues_strictMono {m k : ℕ} (σ : Equiv.Perm (Fin m)) (e : Fin k ↪ Fin m) :
    StrictMono (fun j : Fin k => σ.symm (e (relPermOfValues σ e j))) := by
  intro j₁ j₂ hlt
  dsimp only
  rw [relPermOfValues_pos, relPermOfValues_pos]
  exact (Finset.orderEmbOfFin _ _).strictMono hlt

lemma eq_of_relPermOfValues_eq {m k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin m)} (e : Fin k ↪ Fin m)
    (hrel : relPermOfValues σ₁ e = relPermOfValues σ₂ e)
    (hset : Finset.univ.image (fun i : Fin k => σ₁.symm (e i)) =
            Finset.univ.image (fun i : Fin k => σ₂.symm (e i)))
    (i : Fin k) :
    σ₁.symm (e i) = σ₂.symm (e i) := by
  let j := (relPermOfValues σ₁ e).symm i
  have h1 : σ₁.symm (e (relPermOfValues σ₁ e j)) = σ₂.symm (e (relPermOfValues σ₂ e j)) := by
    rw [relPermOfValues_pos, relPermOfValues_pos]
    exact orderEmbOfFin_congr _ _ hset j
  rw [← hrel] at h1
  simpa [j] using h1

/-- **Arc-1 Forbidden-Slot Predicate**: `0 .. a - 1` represent `S_AB`-elements and `a .. a + b - 1`
represent `C_small`-elements in `Arc_1`. For each relative ordering `τ` of `S_AB`, `forb τ` is a
forbidden slot in `{0, ..., a}` that must contain no `C_small`-element. -/
def Arc1Valid {a b : ℕ} (forb : Equiv.Perm (Fin a) → Fin (a + 1))
    (σ : Equiv.Perm (Fin (a + b))) : Prop :=
  let eA : Fin a ↪ Fin (a + b) := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h =>
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  let τ := relPermOfValues σ eA
  let j₀ := (forb τ).val
  if ha : a = 0 then b = 0
  else
    (j₀ = 0 → (σ ⟨0, by omega⟩).val < a) ∧
    (j₀ = a → (σ ⟨a + b - 1, by omega⟩).val < a) ∧
    (∀ h1 : 1 ≤ j₀, ∀ h2 : j₀ < a,
      (σ.symm (eA (τ ⟨j₀, h2⟩))).val = (σ.symm (eA (τ ⟨j₀ - 1, by omega⟩))).val + 1)

open Classical in
/-- **Arc-1 Forbidden-Slot Bound**: The number of `σ : Equiv.Perm (Fin (a + b))` satisfying
`Arc1Valid forb` is at most `arc1Count a b`. -/
theorem card_arc1Valid_le {a b : ℕ} (forb : Equiv.Perm (Fin a) → Fin (a + 1)) :
    (Finset.univ.filter (Arc1Valid (b := b) forb)).card ≤ arc1Count a b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      exact (Finset.card_filter_le _ _).trans (by simp [arc1Count])
    · have hemp : Finset.univ.filter (Arc1Valid (a := 0) (b := b) forb) = ∅ := by
        ext σ; simp [Arc1Valid, hb]
      rw [hemp]; simp [arc1Count, hb]
  · have ha1 : 1 ≤ a := by omega
    let eA : Fin a ↪ Fin (a + b) := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h =>
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eB : Fin b ↪ Fin (a + b) := ⟨fun i => ⟨a + i.val, by omega⟩, fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let posA (σ : Equiv.Perm (Fin (a + b))) (i : Fin a) : Fin (a + b) :=
      σ.symm (eA (relPermOfValues σ eA i))
    have hposA_mono : ∀ σ, StrictMono (posA σ) := fun σ => relPermOfValues_strictMono σ eA
    let delIdx (σ : Equiv.Perm (Fin (a + b))) : Fin a :=
      let j₀ := (forb (relPermOfValues σ eA)).val
      if h : j₀ < a then ⟨j₀, h⟩ else ⟨a - 1, by omega⟩
    let cFun (σ : Equiv.Perm (Fin (a + b))) (k : Fin (a - 1)) : Fin (a + b - 1) :=
      let i : Fin a := if k.val < (delIdx σ).val then ⟨k.val, by omega⟩
                       else ⟨k.val + 1, by omega⟩
      let d := (posA σ (delIdx σ)).val
      let p := (posA σ i).val
      if hp : p < d then ⟨p, by have := (posA σ (delIdx σ)).isLt; omega⟩
      else ⟨p - 1, by
        have hne : i ≠ delIdx σ := by
          intro hi; have hv := congrArg Fin.val hi; dsimp only [i] at hv
          split_ifs at hv <;> dsimp only at hv <;> omega
        have hpne : p ≠ d := fun heq => hne ((hposA_mono σ).injective (Fin.ext heq))
        have hlt := (posA σ i).isLt
        omega⟩
    have hcFun_mono : ∀ σ, StrictMono (cFun σ) := by
      intro σ k₁ k₂ hk
      let i₁ : Fin a :=
        if k₁.val < (delIdx σ).val then ⟨k₁.val, by omega⟩ else ⟨k₁.val + 1, by omega⟩
      let i₂ : Fin a :=
        if k₂.val < (delIdx σ).val then ⟨k₂.val, by omega⟩ else ⟨k₂.val + 1, by omega⟩
      have hlt_i : i₁ < i₂ := by
        dsimp only [i₁, i₂]; split_ifs <;> simp only [Fin.lt_def] <;> omega
      have hp_lt : (posA σ i₁).val < (posA σ i₂).val := hposA_mono σ hlt_i
      have hne2 : i₂ ≠ delIdx σ := by
        intro hi; have hv := congrArg Fin.val hi; dsimp only [i₂] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hpne2 : (posA σ i₂).val ≠ (posA σ (delIdx σ)).val :=
        fun heq => hne2 ((hposA_mono σ).injective (Fin.ext heq))
      have hval1 : (cFun σ k₁).val =
          if (posA σ i₁).val < (posA σ (delIdx σ)).val then (posA σ i₁).val
          else (posA σ i₁).val - 1 := by
        change (if hp : (posA σ i₁).val < (posA σ (delIdx σ)).val then
          (⟨(posA σ i₁).val, _⟩ : Fin (a + b - 1)) else ⟨(posA σ i₁).val - 1, _⟩).val = _
        split_ifs <;> rfl
      have hval2 : (cFun σ k₂).val =
          if (posA σ i₂).val < (posA σ (delIdx σ)).val then (posA σ i₂).val
          else (posA σ i₂).val - 1 := by
        change (if hp : (posA σ i₂).val < (posA σ (delIdx σ)).val then
          (⟨(posA σ i₂).val, _⟩ : Fin (a + b - 1)) else ⟨(posA σ i₂).val - 1, _⟩).val = _
        split_ifs <;> rfl
      change (cFun σ k₁).val < (cFun σ k₂).val
      rw [hval1, hval2]
      have hne1 : i₁ ≠ delIdx σ := by
        intro hi; have hv := congrArg Fin.val hi; dsimp only [i₁] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hpne1 : (posA σ i₁).val ≠ (posA σ (delIdx σ)).val :=
        fun heq => hne1 ((hposA_mono σ).injective (Fin.ext heq))
      have haux : ∀ x y z : ℕ, x < y → x ≠ z → y ≠ z →
          (if x < z then x else x - 1) < (if y < z then y else y - 1) := by
        intro x y z hxy hxz hyz; split_ifs <;> omega
      exact haux _ _ _ hp_lt hpne1 hpne2
    let collapse' (σ : Equiv.Perm (Fin (a + b))) : Finset (Fin (a + b - 1)) :=
      Finset.univ.image (cFun σ)
    have hcollapse'_card : ∀ σ, (collapse' σ).card = a - 1 := fun σ => by
      dsimp only [collapse']
      rw [Finset.card_image_of_injective _ (hcFun_mono σ).injective, Finset.card_univ,
        Fintype.card_fin]
    have hposA_0 : ∀ σ, Arc1Valid (b := b) forb σ →
        (forb (relPermOfValues σ eA)).val = 0 → (posA σ ⟨0, ha1⟩).val = 0 := by
      intro σ hval hj0
      have h0 : (σ ⟨0, by omega⟩).val < a := by
        simp only [Arc1Valid, ha, ↓reduceDIte] at hval
        exact hval.1 hj0
      let k : Fin a := ⟨(σ ⟨0, by omega⟩).val, h0⟩
      let j := (relPermOfValues σ eA).symm k
      have hj : posA σ j = ⟨0, by omega⟩ := by
        dsimp only [posA, j]; rw [Equiv.apply_symm_apply]
        apply σ.injective; ext; rw [Equiv.apply_symm_apply]; rfl
      have hmono : (posA σ ⟨0, ha1⟩).val ≤ (posA σ j).val :=
        (hposA_mono σ).monotone (Fin.le_def.mpr (Nat.zero_le j.val))
      rw [hj] at hmono
      change (posA σ ⟨0, ha1⟩).val ≤ 0 at hmono
      omega
    have hposA_last : ∀ σ, Arc1Valid (b := b) forb σ →
        (forb (relPermOfValues σ eA)).val = a →
        (posA σ ⟨a - 1, by omega⟩).val = a + b - 1 := by
      intro σ hval hja
      have hlast : (σ ⟨a + b - 1, by omega⟩).val < a := by
        simp only [Arc1Valid, ha, ↓reduceDIte] at hval
        exact hval.2.1 hja
      let k : Fin a := ⟨(σ ⟨a + b - 1, by omega⟩).val, hlast⟩
      let j := (relPermOfValues σ eA).symm k
      have hj : posA σ j = ⟨a + b - 1, by omega⟩ := by
        dsimp only [posA, j]; rw [Equiv.apply_symm_apply]
        apply σ.injective; ext; rw [Equiv.apply_symm_apply]; rfl
      have hmono : (posA σ j).val ≤ (posA σ ⟨a - 1, by omega⟩).val :=
        (hposA_mono σ).monotone (show j ≤ ⟨a - 1, by omega⟩ from
          Fin.le_def.mpr (by have := j.isLt; dsimp only; omega))
      rw [hj] at hmono
      have hlt := (posA σ ⟨a - 1, by omega⟩).isLt
      change a + b - 1 ≤ (posA σ ⟨a - 1, by omega⟩).val at hmono
      omega
    let target : Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin b) × Finset (Fin (a + b - 1))) :=
      Finset.univ ×ˢ (Finset.univ ×ˢ Finset.powersetCard (a - 1) Finset.univ)
    have hinj : Set.InjOn
        (fun σ => (relPermOfValues σ eA, relPermOfValues σ eB, collapse' σ))
        (Finset.univ.filter (Arc1Valid (b := b) forb) : Set (Equiv.Perm (Fin (a + b)))) := by
      intro σ₁ h₁ σ₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hτ : relPermOfValues σ₁ eA = relPermOfValues σ₂ eA := congrArg Prod.fst heq
      have hρ : relPermOfValues σ₁ eB = relPermOfValues σ₂ eB := congrArg (Prod.fst ∘ Prod.snd) heq
      have hcol : collapse' σ₁ = collapse' σ₂ := congrArg (Prod.snd ∘ Prod.snd) heq
      have hdelIdx : delIdx σ₁ = delIdx σ₂ := by simp [delIdx, hτ]
      have hcFun_eq : ∀ k : Fin (a - 1), cFun σ₁ k = cFun σ₂ k := by
        have h1' : cFun σ₁ = (collapse' σ₁).orderEmbOfFin (hcollapse'_card σ₁) :=
          Finset.orderEmbOfFin_unique (hcollapse'_card σ₁)
            (fun i => Finset.mem_image_of_mem (cFun σ₁) (Finset.mem_univ i)) (hcFun_mono σ₁)
        have h2' : cFun σ₂ = (collapse' σ₂).orderEmbOfFin (hcollapse'_card σ₂) :=
          Finset.orderEmbOfFin_unique (hcollapse'_card σ₂)
            (fun i => Finset.mem_image_of_mem (cFun σ₂) (Finset.mem_univ i)) (hcFun_mono σ₂)
        intro k
        rw [congrFun h1' k, congrFun h2' k]
        exact orderEmbOfFin_congr _ _ hcol k
      have hposA_del : (posA σ₁ (delIdx σ₁)).val = (posA σ₂ (delIdx σ₂)).val := by
        set j₀ := (forb (relPermOfValues σ₁ eA)).val with hj₀_def
        have hj₀₂ : (forb (relPermOfValues σ₂ eA)).val = j₀ := by rw [← hτ]
        by_cases h0 : j₀ = 0
        · have hd1 : delIdx σ₁ = ⟨0, ha1⟩ := by
            ext; dsimp only [delIdx]; split_ifs <;> dsimp only <;> omega
          have hd2 : delIdx σ₂ = ⟨0, ha1⟩ := by
            ext; dsimp only [delIdx]; split_ifs <;> dsimp only <;> omega
          rw [hd1, hd2, hposA_0 σ₁ h₁.2 h0, hposA_0 σ₂ h₂.2 (by rw [hj₀₂, h0])]
        · by_cases hja : j₀ = a
          · have hd1 : delIdx σ₁ = ⟨a - 1, by omega⟩ := by ext; simp [delIdx, ← hj₀_def, hja]
            have hd2 : delIdx σ₂ = ⟨a - 1, by omega⟩ := by ext; simp [delIdx, hj₀₂, hja]
            rw [hd1, hd2, hposA_last σ₁ h₁.2 hja, hposA_last σ₂ h₂.2 (by rw [hj₀₂, hja])]
          · have hlt : j₀ < a := by
              have := (forb (relPermOfValues σ₁ eA)).isLt; omega
            have hge : 1 ≤ j₀ := by omega
            have hd1 : delIdx σ₁ = ⟨j₀, hlt⟩ := by ext; simp [delIdx, ← hj₀_def, hlt]
            have hd2 : delIdx σ₂ = ⟨j₀, hlt⟩ := by ext; simp [delIdx, hj₀₂, hlt]
            have hstep1 : (posA σ₁ ⟨j₀, hlt⟩).val = (posA σ₁ ⟨j₀ - 1, by omega⟩).val + 1 := by
              have hv := h₁.2; simp only [Arc1Valid, ha, ↓reduceDIte] at hv
              exact hv.2.2 hge hlt
            have hstep2 : (posA σ₂ ⟨j₀, hlt⟩).val = (posA σ₂ ⟨j₀ - 1, by omega⟩).val + 1 := by
              have hv := h₂.2; simp only [Arc1Valid, ha, ↓reduceDIte] at hv
              have h1' : 1 ≤ (forb (relPermOfValues σ₂ eA)).val := by omega
              have h2' : (forb (relPermOfValues σ₂ eA)).val < a := by omega
              have hstep' := hv.2.2 h1' h2'
              have hfin1 : (⟨(forb (relPermOfValues σ₂ eA)).val, h2'⟩ : Fin a) = ⟨j₀, hlt⟩ :=
                Fin.ext hj₀₂
              have hfin2 : (⟨(forb (relPermOfValues σ₂ eA)).val - 1, by omega⟩ : Fin a) =
                  ⟨j₀ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              change (posA σ₂ ⟨(forb (relPermOfValues σ₂ eA)).val, h2'⟩).val =
                (posA σ₂ ⟨(forb (relPermOfValues σ₂ eA)).val - 1, by omega⟩).val + 1 at hstep'
              rw [hfin1, hfin2] at hstep'
              exact hstep'
            have hk := congrArg Fin.val (hcFun_eq ⟨j₀ - 1, by omega⟩)
            dsimp only [cFun] at hk
            have hklt1 : j₀ - 1 < (delIdx σ₁).val := by rw [hd1]; dsimp; omega
            have hklt2 : j₀ - 1 < (delIdx σ₂).val := by rw [hd2]; dsimp; omega
            simp only [hklt1, hklt2, ↓reduceIte] at hk
            have hp1 : (posA σ₁ ⟨j₀ - 1, by omega⟩).val < (posA σ₁ (delIdx σ₁)).val :=
              hposA_mono σ₁ (by rw [hd1]; exact Fin.mk_lt_mk.mpr (by omega))
            have hp2 : (posA σ₂ ⟨j₀ - 1, by omega⟩).val < (posA σ₂ (delIdx σ₂)).val :=
              hposA_mono σ₂ (by rw [hd2]; exact Fin.mk_lt_mk.mpr (by omega))
            simp only [hp1, hp2, ↓reduceDIte] at hk
            rw [hd1, hd2, hstep1, hstep2, hk]
      have hposA_eq : ∀ i : Fin a, posA σ₁ i = posA σ₂ i := by
        intro i
        by_cases hi : i = delIdx σ₁
        · subst hi; exact Fin.ext (by rw [hposA_del, hdelIdx])
        · by_cases hilt : i.val < (delIdx σ₁).val
          · have hk := congrArg Fin.val (hcFun_eq ⟨i.val, by omega⟩)
            dsimp only [cFun] at hk
            have hilt2 : i.val < (delIdx σ₂).val := by rw [← hdelIdx]; exact hilt
            simp only [hilt, hilt2, ↓reduceIte, Fin.eta] at hk
            have hp1 : (posA σ₁ i).val < (posA σ₁ (delIdx σ₁)).val := hposA_mono σ₁ hilt
            have hp2 : (posA σ₂ i).val < (posA σ₂ (delIdx σ₂)).val := hposA_mono σ₂ hilt2
            simp only [hp1, hp2, ↓reduceDIte] at hk
            exact Fin.ext hk
          · have hgt : (delIdx σ₁).val < i.val := by
              have : i.val ≠ (delIdx σ₁).val := fun h => hi (Fin.ext h)
              omega
            have hk := congrArg Fin.val (hcFun_eq ⟨i.val - 1, by omega⟩)
            dsimp only [cFun] at hk
            have hnot1 : ¬ (i.val - 1 < (delIdx σ₁).val) := by omega
            have hnot2 : ¬ (i.val - 1 < (delIdx σ₂).val) := by rw [← hdelIdx]; omega
            simp only [hnot1, hnot2, ↓reduceIte] at hk
            have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin a) = i := by ext; dsimp only; omega
            simp only [hidx] at hk
            have hp1 : ¬ (posA σ₁ i).val < (posA σ₁ (delIdx σ₁)).val :=
              not_lt.mpr (le_of_lt (hposA_mono σ₁ hgt))
            have hp2 : ¬ (posA σ₂ i).val < (posA σ₂ (delIdx σ₂)).val :=
              not_lt.mpr (le_of_lt (hposA_mono σ₂ (by rw [← hdelIdx]; exact hgt)))
            simp only [hp1, hp2, ↓reduceDIte] at hk
            have hpos1 : 1 ≤ (posA σ₁ i).val := by have := hposA_mono σ₁ hgt; omega
            have hpos2 : 1 ≤ (posA σ₂ i).val := by
              have hgt2 : delIdx σ₂ < i := Fin.lt_def.mpr (by rw [← hdelIdx]; exact hgt)
              have := hposA_mono σ₂ hgt2; omega
            exact Fin.ext (by omega)
      have hsymmA : ∀ k : Fin a, σ₁.symm (eA k) = σ₂.symm (eA k) := by
        intro k
        let i := (relPermOfValues σ₁ eA).symm k
        have h1 := hposA_eq i
        dsimp only [posA] at h1
        rw [← hτ] at h1
        simpa [i] using h1
      have hposB_set :
          Finset.univ.image (fun j : Fin b => σ₁.symm (eB j)) =
          Finset.univ.image (fun j : Fin b => σ₂.symm (eB j)) := by
        ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hiff : ∀ σ : Equiv.Perm (Fin (a + b)),
            (∃ j : Fin b, σ.symm (eB j) = p) ↔ ¬ ∃ k : Fin a, σ.symm (eA k) = p := by
          intro σ
          constructor
          · rintro ⟨j, rfl⟩ ⟨k, hk⟩
            have h := congrArg Fin.val (σ.symm.injective hk)
            change k.val = a + j.val at h; omega
          · intro hno
            by_cases hlt : (σ p).val < a
            · exfalso; refine hno ⟨⟨(σ p).val, hlt⟩, ?_⟩
              apply σ.injective; ext; rw [Equiv.apply_symm_apply]; rfl
            · refine ⟨⟨(σ p).val - a, by omega⟩, ?_⟩
              apply σ.injective; ext; rw [Equiv.apply_symm_apply]
              change a + ((σ p).val - a) = (σ p).val; omega
        rw [hiff σ₁, hiff σ₂]
        simp_rw [hsymmA]
      have hsymmB : ∀ j : Fin b, σ₁.symm (eB j) = σ₂.symm (eB j) :=
        eq_of_relPermOfValues_eq eB hρ hposB_set
      apply Equiv.symm_bijective.injective
      ext x
      by_cases hx : x.val < a
      · exact congrArg Fin.val (hsymmA ⟨x.val, hx⟩)
      · have h := congrArg Fin.val (hsymmB ⟨x.val - a, by omega⟩)
        have hx' : eB ⟨x.val - a, by omega⟩ = x := by
          ext; change a + (x.val - a) = x.val; omega
        rw [hx'] at h; exact h
    have hmaps : Set.MapsTo
        (fun σ => (relPermOfValues σ eA, relPermOfValues σ eB, collapse' σ))
        (Finset.univ.filter (Arc1Valid (b := b) forb) : Set (Equiv.Perm (Fin (a + b))))
        (target : Set _) := by
      intro σ _
      simp only [Finset.mem_coe, target, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ, hcollapse'_card]
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
    have htarget : target.card = arc1Count a b := by
      simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Finset.card_powersetCard, arc1Count, ha, ↓reduceIte]
      have hcomb : Nat.choose (a + b - 1) (a - 1) * (a - 1).factorial * b.factorial =
          (a + b - 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + b - 1 by omega)
        have hsub : a + b - 1 - (a - 1) = b := by omega
        rw [hsub] at h; linarith
      have hafac : a * (a - 1).factorial = a.factorial := Nat.mul_factorial_pred ha
      calc a.factorial * (b.factorial * (a + b - 1).choose (a - 1))
          = (a * (a - 1).factorial) * (b.factorial * (a + b - 1).choose (a - 1)) := by rw [hafac]
        _ = a * ((a + b - 1).choose (a - 1) * (a - 1).factorial * b.factorial) := by ring
        _ = a * (a + b - 1).factorial := by rw [hcomb]
    exact hcard.trans_eq htarget

/-- **Arc-2 Double-Ballot Event** on `ρ : Equiv.Perm (Fin (r + K))` (`1 ≤ K`), where `0 .. r - 1`
are `S_AB`-elements with real weights `w : Fin r → ℝ` and `r .. r + K - 1` are `C_big`-elements.
Requires every non-empty suffix before the first `C_big` to have `w < 0` and every non-empty
prefix after the last `C_big` to have `w > 0`. -/
def Arc2CoreValid {r K : ℕ} (hK : 1 ≤ K) (w : Fin r → ℝ) (ρ : Equiv.Perm (Fin (r + K))) : Prop :=
  let cPos : Finset ℕ :=
    (Finset.univ : Finset (Fin K)).image (fun k => (ρ.symm ⟨r + k.val, by omega⟩).val)
  have hne : cPos.Nonempty := ⟨(ρ.symm ⟨r, by omega⟩).val,
    Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, by simp⟩⟩
  let cFirst := cPos.min' hne
  let cLast := cPos.max' hne
  (∀ t : ℕ, t < cFirst →
    ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) => t ≤ i.val ∧ i.val < cFirst),
      (if h : (ρ i).val < r then w ⟨(ρ i).val, h⟩ else 0) < 0) ∧
  (∀ t : ℕ, cLast < t → t < r + K →
    0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) => cLast < i.val ∧ i.val ≤ t),
      (if h : (ρ i).val < r then w ⟨(ρ i).val, h⟩ else 0))

open Classical in
/-- Number of permutations of `Fin (u + K)` that start and end with elements `≥ u` (`C_big`) is
at most `spanCount u K`. -/
lemma card_spanPerms_le (u K : ℕ) (hK : 1 ≤ K) :
    (Finset.univ.filter (fun μ : Equiv.Perm (Fin (u + K)) =>
      u ≤ (μ ⟨0, by omega⟩).val ∧ u ≤ (μ ⟨u + K - 1, by omega⟩).val)).card ≤
      spanCount u K := by
  by_cases hK1 : K = 1
  · subst hK1
    by_cases hu : u = 0
    · subst hu; simp [spanCount]
    · have hemp : Finset.univ.filter (fun μ : Equiv.Perm (Fin (u + 1)) =>
          u ≤ (μ ⟨0, by omega⟩).val ∧ u ≤ (μ ⟨u + 1 - 1, by omega⟩).val) = ∅ := by
        ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h0 h1
        have heq0 : μ ⟨0, by omega⟩ = ⟨u, by omega⟩ := by
          have hlt := (μ ⟨0, by omega⟩).isLt
          exact Fin.ext (by dsimp only; omega)
        have h1' : u ≤ (μ ⟨u, by omega⟩).val := by
          have : (⟨u + 1 - 1, by omega⟩ : Fin (u + 1)) = ⟨u, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [← this]
        have heq1 : μ ⟨u, by omega⟩ = ⟨u, by omega⟩ := by
          have hlt := (μ ⟨u, by omega⟩).isLt
          exact Fin.ext (by dsimp only; omega)
        have hinj := congrArg Fin.val (μ.injective (heq0.trans heq1.symm))
        change 0 = u at hinj; omega
      rw [hemp]; simp [spanCount, hu]
  · have hK2 : 2 ≤ K := by omega
    let S := Finset.univ.filter (fun μ : Equiv.Perm (Fin (u + K)) =>
      u ≤ (μ ⟨0, by omega⟩).val ∧ u ≤ (μ ⟨u + K - 1, by omega⟩).val)
    let pairs : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hpairs : pairs.card = K * (K - 1) := by
      have hdiag : (Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2)).card = K := by
        have : Finset.univ.filter (fun p : Fin K × Fin K => p.1 = p.2) =
            Finset.univ.image (fun x : Fin K => (x, x)) := by
          ext ⟨x, y⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K × Fin K))) (p := fun p => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hsub : K * K - K = K * (K - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hcard_eq : pairs.card = K * K - K := by
        change (Finset.univ.filter (fun p : Fin K × Fin K => ¬ p.1 = p.2)).card = K * K - K
        omega
      rw [hcard_eq, hsub]
    have hfiber : ∀ p ∈ pairs,
        (S.filter (fun μ => μ ⟨0, by omega⟩ = ⟨u + p.1.val, by omega⟩ ∧
                            μ ⟨u + K - 1, by omega⟩ = ⟨u + p.2.val, by omega⟩)).card ≤
          (u + K - 2).factorial := by
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      let a₁ : Fin (u + K) := ⟨u + p.1.val, by omega⟩
      let a₂ : Fin (u + K) := ⟨u + p.2.val, by omega⟩
      let rem : Finset (Fin (u + K)) := (Finset.univ.erase a₁).erase a₂
      have hrem_card : rem.card = u + K - 2 := by
        have ha2_mem : a₂ ∈ Finset.univ.erase a₁ := by
          rw [Finset.mem_erase]
          refine ⟨fun h => hpne (Fin.ext (by
            have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega)),
            Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem ha2_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      let eRem : Fin (u + K - 2) ↪ Fin (u + K) := (rem.orderEmbOfFin hrem_card).toEmbedding
      let F := S.filter (fun μ => μ ⟨0, by omega⟩ = a₁ ∧ μ ⟨u + K - 1, by omega⟩ = a₂)
      have hinj : Set.InjOn (fun μ => relPermOfValues μ eRem) (F : Set _) := by
        intro μ₁ h₁ μ₂ h₂ hrel
        rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have hpos_set : ∀ μ ∈ F,
            Finset.univ.image (fun i : Fin (u + K - 2) => μ.symm (eRem i)) =
            Finset.univ.filter (fun x : Fin (u + K) => 1 ≤ x.val ∧ x.val < u + K - 1) := by
          intro μ hμ
          have hμ' := (Finset.mem_filter.mp hμ).2
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨i, rfl⟩
            have hmem : eRem i ∈ rem := rem.orderEmbOfFin_mem hrem_card i
            have hne2 : eRem i ≠ a₂ := (Finset.mem_erase.mp hmem).1
            have hne1 : eRem i ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
            have hx0 : μ.symm (eRem i) ≠ ⟨0, by omega⟩ := fun h =>
              hne1 (by rw [← hμ'.1, ← h, Equiv.apply_symm_apply])
            have hxlast : μ.symm (eRem i) ≠ ⟨u + K - 1, by omega⟩ := fun h =>
              hne2 (by rw [← hμ'.2, ← h, Equiv.apply_symm_apply])
            have hlt := (μ.symm (eRem i)).isLt
            have h1 : (μ.symm (eRem i)).val ≠ 0 := fun h => hx0 (Fin.ext h)
            have h2 : (μ.symm (eRem i)).val ≠ u + K - 1 := fun h => hxlast (Fin.ext h)
            omega
          · rintro ⟨h1, h2⟩
            have hmem : μ x ∈ rem := by
              rw [Finset.mem_erase, Finset.mem_erase]
              refine ⟨fun h => ?_, fun h => ?_, Finset.mem_univ _⟩
              · have := congrArg Fin.val (μ.injective (h.trans hμ'.2.symm)); dsimp at this; omega
              · have := congrArg Fin.val (μ.injective (h.trans hμ'.1.symm)); dsimp at this; omega
            let i := (rem.orderIsoOfFin hrem_card).symm ⟨μ x, hmem⟩
            refine ⟨i, ?_⟩
            have he : eRem i = μ x := by
              change ((rem.orderIsoOfFin hrem_card) i).val = μ x
              simp [i]
            rw [he, Equiv.symm_apply_apply]
        have hsymm_rem : ∀ i : Fin (u + K - 2), μ₁.symm (eRem i) = μ₂.symm (eRem i) :=
          eq_of_relPermOfValues_eq eRem hrel
            ((hpos_set μ₁ (Finset.mem_filter.mpr h₁)).trans
              (hpos_set μ₂ (Finset.mem_filter.mpr h₂)).symm)
        apply Equiv.symm_bijective.injective
        ext y
        by_cases hy1 : y = a₁
        · subst hy1
          have h1' : μ₁.symm a₁ = ⟨0, by omega⟩ := by rw [← h₁.2.1, Equiv.symm_apply_apply]
          have h2' : μ₂.symm a₁ = ⟨0, by omega⟩ := by rw [← h₂.2.1, Equiv.symm_apply_apply]
          rw [h1', h2']
        · by_cases hy2 : y = a₂
          · subst hy2
            have h1' : μ₁.symm a₂ = ⟨u + K - 1, by omega⟩ := by
              rw [← h₁.2.2, Equiv.symm_apply_apply]
            have h2' : μ₂.symm a₂ = ⟨u + K - 1, by omega⟩ := by
              rw [← h₂.2.2, Equiv.symm_apply_apply]
            rw [h1', h2']
          · have hmem : y ∈ rem := by
              rw [Finset.mem_erase, Finset.mem_erase]
              exact ⟨hy2, hy1, Finset.mem_univ _⟩
            let i := (rem.orderIsoOfFin hrem_card).symm ⟨y, hmem⟩
            have he : eRem i = y := by
              change ((rem.orderIsoOfFin hrem_card) i).val = y; simp [i]
            rw [← he]; exact congrArg Fin.val (hsymm_rem i)
      calc F.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin (u + K - 2)))).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
        _ = (u + K - 2).factorial := by simp [Fintype.card_perm]
    have hpart : S = pairs.biUnion (fun p =>
        S.filter (fun μ => μ ⟨0, by omega⟩ = ⟨u + p.1.val, by omega⟩ ∧
                           μ ⟨u + K - 1, by omega⟩ = ⟨u + p.2.val, by omega⟩)) := by
      ext μ
      simp only [Finset.mem_biUnion, Finset.mem_filter, pairs, Finset.mem_univ, true_and]
      constructor
      · intro hμ
        have hμ' := (Finset.mem_filter.mp hμ).2
        let c₁ : Fin K := ⟨(μ ⟨0, by omega⟩).val - u, by have := (μ ⟨0, by omega⟩).isLt; omega⟩
        let c₂ : Fin K := ⟨(μ ⟨u + K - 1, by omega⟩).val - u, by
          have := (μ ⟨u + K - 1, by omega⟩).isLt; omega⟩
        refine ⟨(c₁, c₂), ?_, hμ, ?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val heq
          change (μ ⟨0, by omega⟩).val - u = (μ ⟨u + K - 1, by omega⟩).val - u at hv
          have hμeq : μ ⟨0, by omega⟩ = μ ⟨u + K - 1, by omega⟩ := Fin.ext (by omega)
          have hinj := congrArg Fin.val (μ.injective hμeq)
          change 0 = u + K - 1 at hinj; omega
        · ext; change (μ ⟨0, by omega⟩).val = u + ((μ ⟨0, by omega⟩).val - u); omega
        · ext; change (μ ⟨u + K - 1, by omega⟩).val = u + ((μ ⟨u + K - 1, by omega⟩).val - u); omega
      · rintro ⟨_, _, hμ, _, _⟩; exact hμ
    have hle1 : S.card ≤ ∑ p ∈ pairs,
        (S.filter (fun μ => μ ⟨0, by omega⟩ = ⟨u + p.1.val, by omega⟩ ∧
                            μ ⟨u + K - 1, by omega⟩ = ⟨u + p.2.val, by omega⟩)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion_le
    have hle2 : ∑ p ∈ pairs,
        (S.filter (fun μ => μ ⟨0, by omega⟩ = ⟨u + p.1.val, by omega⟩ ∧
                            μ ⟨u + K - 1, by omega⟩ = ⟨u + p.2.val, by omega⟩)).card ≤
        pairs.card * (u + K - 2).factorial := by
      calc _ ≤ ∑ _p ∈ pairs, (u + K - 2).factorial := Finset.sum_le_sum hfiber
        _ = pairs.card * (u + K - 2).factorial := by simp
    have hspan : pairs.card * (u + K - 2).factorial = spanCount u K := by
      rw [hpairs]; simp [spanCount, hK1]
    exact hle1.trans (hle2.trans_eq hspan)

open Classical in
/-- **Arc-2 Core Double-Ballot Bound**: The number of `ρ : Equiv.Perm (Fin (r + K))` satisfying
`Arc2CoreValid hK w ρ` is at most `K * (r + K - 1)!`. -/
theorem card_arc2CoreValid_le {r K : ℕ} (hK : 1 ≤ K) (w : Fin r → ℝ) :
    (Finset.univ.filter (Arc2CoreValid hK w)).card ≤ K * (r + K - 1).factorial := by
  let S := Finset.univ.filter (Arc2CoreValid hK w)
  let cPos (ρ : Equiv.Perm (Fin (r + K))) : Finset ℕ :=
    (Finset.univ : Finset (Fin K)).image (fun k => (ρ.symm ⟨r + k.val, by omega⟩).val)
  have hcPos_ne : ∀ ρ, (cPos ρ).Nonempty := fun ρ =>
    ⟨(ρ.symm ⟨r, by omega⟩).val, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, by simp⟩⟩
  let cFirst (ρ : Equiv.Perm (Fin (r + K))) : ℕ := (cPos ρ).min' (hcPos_ne ρ)
  let cLast (ρ : Equiv.Perm (Fin (r + K))) : ℕ := (cPos ρ).max' (hcPos_ne ρ)
  have hcFirst_lt : ∀ ρ, cFirst ρ < r + K := fun ρ => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (cPos ρ) (hcPos_ne ρ))
    change (cPos ρ).min' (hcPos_ne ρ) < r + K
    rw [← hk]; exact (ρ.symm _).isLt
  have hcLast_lt : ∀ ρ, cLast ρ < r + K := fun ρ => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem (cPos ρ) (hcPos_ne ρ))
    change (cPos ρ).max' (hcPos_ne ρ) < r + K
    rw [← hk]; exact (ρ.symm _).isLt
  let inSet (ρ : Equiv.Perm (Fin (r + K))) : Finset (Fin r) :=
    Finset.univ.filter (fun i : Fin r =>
      cFirst ρ < (ρ.symm ⟨i.val, by omega⟩).val ∧ (ρ.symm ⟨i.val, by omega⟩).val < cLast ρ)
  have hfiber : ∀ A : Finset (Fin r),
      (S.filter (fun ρ => inSet ρ = A)).card ≤ (r - A.card).factorial * spanCount A.card K := by
    intro A
    set u := A.card with hu_def
    have hu_le : u ≤ r := by simpa [hu_def] using A.card_le_univ
    let outA : Finset (Fin r) := Finset.univ \ A
    have hout_card : outA.card = r - u := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let eOutFn (i : Fin (r - u)) : Fin (r + K) := ⟨(outA.orderEmbOfFin hout_card i).val, by omega⟩
    let eOut : Fin (r - u) ↪ Fin (r + K) :=
      ⟨eOutFn, fun i j h => (outA.orderEmbOfFin hout_card).injective
        (Fin.ext (by simpa [eOutFn] using congrArg Fin.val h))⟩
    let eInFn (i : Fin (u + K)) : Fin (r + K) :=
      if hi : i.val < u then ⟨(A.orderEmbOfFin hu_def.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨r + (i.val - u), by omega⟩
    let eIn : Fin (u + K) ↪ Fin (r + K) :=
      ⟨eInFn, fun i j h => by
        have hv : (eInFn i).val = (eInFn j).val := congrArg Fin.val h
        dsimp only [eInFn] at hv
        split_ifs at hv with hi hj hj
        · have h1 : (A.orderEmbOfFin hu_def.symm ⟨i.val, hi⟩).val =
              (A.orderEmbOfFin hu_def.symm ⟨j.val, hj⟩).val := hv
          have := congrArg Fin.val ((A.orderEmbOfFin hu_def.symm).injective (Fin.ext h1))
          ext; simpa using this
        · have h1 := (A.orderEmbOfFin hu_def.symm ⟨i.val, hi⟩).isLt
          change (A.orderEmbOfFin hu_def.symm ⟨i.val, hi⟩).val = r + (j.val - u) at hv; omega
        · have h1 := (A.orderEmbOfFin hu_def.symm ⟨j.val, hj⟩).isLt
          change r + (i.val - u) = (A.orderEmbOfFin hu_def.symm ⟨j.val, hj⟩).val at hv; omega
        · change r + (i.val - u) = r + (j.val - u) at hv; ext; omega⟩
    let F := S.filter (fun ρ => inSet ρ = A)
    let spanSet := Finset.univ.filter (fun μ : Equiv.Perm (Fin (u + K)) =>
      u ≤ (μ ⟨0, by omega⟩).val ∧ u ≤ (μ ⟨u + K - 1, by omega⟩).val)
    -- Common characterization of `eIn` positions for any `ρ ∈ F`:
    have hspan_pos : ∀ ρ ∈ F,
        Finset.univ.image (fun i : Fin (u + K) => ρ.symm (eIn i)) =
        Finset.univ.filter (fun x : Fin (r + K) => cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ) := by
      intro ρ hρ
      have hρA := (Finset.mem_filter.mp hρ).2
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        change cFirst ρ ≤ (ρ.symm (eInFn i)).val ∧ (ρ.symm (eInFn i)).val ≤ cLast ρ
        dsimp only [eInFn]
        split_ifs with hi
        · have hmemA : A.orderEmbOfFin hu_def.symm ⟨i.val, hi⟩ ∈ inSet ρ := by
            rw [hρA]; exact A.orderEmbOfFin_mem hu_def.symm ⟨i.val, hi⟩
          have hlt := (Finset.mem_filter.mp hmemA).2
          exact ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
        · have hmemC : (ρ.symm ⟨r + (i.val - u), by omega⟩).val ∈ cPos ρ :=
            Finset.mem_image.mpr ⟨⟨i.val - u, by omega⟩, Finset.mem_univ _, rfl⟩
          exact ⟨Finset.min'_le _ _ hmemC, Finset.le_max' _ _ hmemC⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : (ρ x).val < r
        · have hne1 : x.val ≠ cFirst ρ := by
            intro heq'
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (cPos ρ) (hcPos_ne ρ))
            have := congrArg Fin.val (congrArg ρ (Fin.ext (hk.trans heq'.symm)))
            simp at this; omega
          have hne2 : x.val ≠ cLast ρ := by
            intro heq'
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem (cPos ρ) (hcPos_ne ρ))
            have := congrArg Fin.val (congrArg ρ (Fin.ext (hk.trans heq'.symm)))
            simp at this; omega
          have hmemA : (⟨(ρ x).val, hx⟩ : Fin r) ∈ A := by
            rw [← hρA]; simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hrx : ρ.symm ⟨(ρ x).val, by omega⟩ = x := by apply ρ.injective; simp
            rw [hrx]; omega
          let j := (A.orderIsoOfFin hu_def.symm).symm ⟨⟨(ρ x).val, hx⟩, hmemA⟩
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          change ρ.symm (eInFn ⟨j.val, by omega⟩) = x
          dsimp only [eInFn]; simp only [j.isLt, ↓reduceDIte]
          have hj : (A.orderEmbOfFin hu_def.symm j).val = (ρ x).val := by
            change ((A.orderIsoOfFin hu_def.symm) j).val.val = (ρ x).val; simp [j]
          apply ρ.injective; ext; rw [Equiv.apply_symm_apply]; exact hj
        · refine ⟨⟨u + ((ρ x).val - r), by have := (ρ x).isLt; omega⟩, ?_⟩
          change ρ.symm (eInFn ⟨u + ((ρ x).val - r), _⟩) = x
          dsimp only [eInFn]
          have hnot : ¬ (u + ((ρ x).val - r) < u) := by omega
          simp only [hnot, ↓reduceDIte]
          apply ρ.injective; ext; rw [Equiv.apply_symm_apply]
          change r + (u + ((ρ x).val - r) - u) = (ρ x).val; omega
    have hmaps : Set.MapsTo (fun ρ => (relPermOfValues ρ eOut, relPermOfValues ρ eIn))
        (F : Set _)
        ((Finset.univ ×ˢ spanSet : Finset (Equiv.Perm (Fin (r - u)) × Equiv.Perm (Fin (u + K)))) :
          Set _) := by
      intro ρ hρ
      rw [Finset.mem_coe] at hρ ⊢
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      let imgIn := Finset.univ.image (fun i : Fin (u + K) => ρ.symm (eIn i))
      have hpos_in : imgIn =
          Finset.univ.filter (fun x : Fin (r + K) => cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ) :=
        hspan_pos ρ hρ
      have hcard_in : imgIn.card = u + K := card_image_symm_emb ρ eIn
      have hmin_eq : (ρ.symm (eIn (relPermOfValues ρ eIn ⟨0, by omega⟩))).val = cFirst ρ := by
        rw [relPermOfValues_pos]
        change (imgIn.orderEmbOfFin hcard_in ⟨0, by omega⟩).val = cFirst ρ
        have hmem0 : (⟨cFirst ρ, hcFirst_lt ρ⟩ : Fin (r + K)) ∈ imgIn := by
          rw [hpos_in]; simp [cFirst, cLast, Finset.min'_le_max']
        have hle1 : cFirst ρ ≤ (imgIn.orderEmbOfFin hcard_in ⟨0, by omega⟩).val := by
          have hmem : imgIn.orderEmbOfFin hcard_in ⟨0, by omega⟩ ∈
              Finset.univ.filter (fun x : Fin (r + K) => cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ) :=
            hpos_in ▸ imgIn.orderEmbOfFin_mem hcard_in ⟨0, by omega⟩
          exact (Finset.mem_filter.mp hmem).2.1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem0
        let j := (relPermOfValues ρ eIn).symm i
        have hle2 : (imgIn.orderEmbOfFin hcard_in ⟨0, by omega⟩).val ≤ cFirst ρ := by
          have hm := (imgIn.orderEmbOfFin hcard_in).monotone
            (show (⟨0, by omega⟩ : Fin (u + K)) ≤ j from Fin.le_def.mpr (Nat.zero_le j.val))
          have hj : imgIn.orderEmbOfFin hcard_in j = ⟨cFirst ρ, hcFirst_lt ρ⟩ := by
            change (Finset.univ.image (fun i : Fin (u + K) => ρ.symm (eIn i))).orderEmbOfFin
              (card_image_symm_emb ρ eIn) j = _
            rw [← relPermOfValues_pos]; simpa [j] using hi
          rw [hj] at hm; exact hm
        omega
      have hmax_eq : (ρ.symm (eIn (relPermOfValues ρ eIn ⟨u + K - 1, by omega⟩))).val =
          cLast ρ := by
        rw [relPermOfValues_pos]
        change (imgIn.orderEmbOfFin hcard_in ⟨u + K - 1, by omega⟩).val = cLast ρ
        have hmemL : (⟨cLast ρ, hcLast_lt ρ⟩ : Fin (r + K)) ∈ imgIn := by
          rw [hpos_in]; simp [cFirst, cLast, Finset.min'_le_max']
        have hle1 : (imgIn.orderEmbOfFin hcard_in ⟨u + K - 1, by omega⟩).val ≤ cLast ρ := by
          have hmem : imgIn.orderEmbOfFin hcard_in ⟨u + K - 1, by omega⟩ ∈
              Finset.univ.filter (fun x : Fin (r + K) => cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ) :=
            hpos_in ▸ imgIn.orderEmbOfFin_mem hcard_in ⟨u + K - 1, by omega⟩
          exact (Finset.mem_filter.mp hmem).2.2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmemL
        let j := (relPermOfValues ρ eIn).symm i
        have hle2 : cLast ρ ≤ (imgIn.orderEmbOfFin hcard_in ⟨u + K - 1, by omega⟩).val := by
          have hm := (imgIn.orderEmbOfFin hcard_in).monotone
            (show j ≤ ⟨u + K - 1, by omega⟩ from
              Fin.le_def.mpr (by have := j.isLt; dsimp only; omega))
          have hj : imgIn.orderEmbOfFin hcard_in j = ⟨cLast ρ, hcLast_lt ρ⟩ := by
            change (Finset.univ.image (fun i : Fin (u + K) => ρ.symm (eIn i))).orderEmbOfFin
              (card_image_symm_emb ρ eIn) j = _
            rw [← relPermOfValues_pos]; simpa [j] using hi
          rw [hj] at hm; exact hm
        omega
      constructor
      · by_contra hlt
        have hlt' : (relPermOfValues ρ eIn ⟨0, by omega⟩).val < u := by
          change ¬ u ≤ (relPermOfValues ρ eIn ⟨0, by omega⟩).val at hlt; omega
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (cPos ρ) (hcPos_ne ρ))
        have heq := congrArg Fin.val (ρ.symm.injective (Fin.ext (hmin_eq.trans hk.symm)))
        change (eInFn (relPermOfValues ρ eIn ⟨0, by omega⟩)).val = r + k.val at heq
        dsimp only [eInFn] at heq; simp only [hlt', ↓reduceDIte] at heq
        have := (A.orderEmbOfFin hu_def.symm
          ⟨(relPermOfValues ρ eIn ⟨0, by omega⟩).val, hlt'⟩).isLt
        omega
      · by_contra hlt
        have hlt' : (relPermOfValues ρ eIn ⟨u + K - 1, by omega⟩).val < u := by
          change ¬ u ≤ (relPermOfValues ρ eIn ⟨u + K - 1, by omega⟩).val at hlt; omega
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem (cPos ρ) (hcPos_ne ρ))
        have heq := congrArg Fin.val (ρ.symm.injective (Fin.ext (hmax_eq.trans hk.symm)))
        change (eInFn (relPermOfValues ρ eIn ⟨u + K - 1, by omega⟩)).val = r + k.val at heq
        dsimp only [eInFn] at heq; simp only [hlt', ↓reduceDIte] at heq
        have := (A.orderEmbOfFin hu_def.symm
          ⟨(relPermOfValues ρ eIn ⟨u + K - 1, by omega⟩).val, hlt'⟩).isLt
        omega
    have hinj : Set.InjOn
        (fun ρ => (relPermOfValues ρ eOut, relPermOfValues ρ eIn)) (F : Set _) := by
      intro ρ₁ h₁ ρ₂ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      have hτ : relPermOfValues ρ₁ eOut = relPermOfValues ρ₂ eOut := congrArg Prod.fst heq
      have hμ : relPermOfValues ρ₁ eIn = relPermOfValues ρ₂ eIn := congrArg Prod.snd heq
      have hspan_len : ∀ ρ ∈ F, cLast ρ + 1 = cFirst ρ + (u + K) := by
        intro ρ hρ
        have h1 : (Finset.univ.image (fun i : Fin (u + K) => ρ.symm (eIn i))).card = u + K :=
          card_image_symm_emb ρ eIn
        rw [hspan_pos ρ hρ] at h1
        have hle : cFirst ρ ≤ cLast ρ := Finset.min'_le_max' _ _
        have hltL : cLast ρ < r + K := hcLast_lt ρ
        have hcard_Icc : (Finset.univ.filter (fun x : Fin (r + K) =>
            cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ)).card = cLast ρ + 1 - cFirst ρ := by
          have : (Finset.univ.filter (fun x : Fin (r + K) =>
              cFirst ρ ≤ x.val ∧ x.val ≤ cLast ρ)).image Fin.val =
              Finset.Icc (cFirst ρ) (cLast ρ) := by
            ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Icc]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · rintro ⟨hm1, hm2⟩; exact ⟨⟨m, by omega⟩, ⟨hm1, hm2⟩, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Icc]
        rw [hcard_Icc] at h1; omega
      have hout_pos : ∀ ρ ∈ F,
          Finset.univ.image (fun i : Fin (r - u) => ρ.symm (eOut i)) =
          Finset.univ.filter (fun x : Fin (r + K) => x.val < cFirst ρ ∨ cLast ρ < x.val) := by
        intro ρ hρ
        have hρA := (Finset.mem_filter.mp hρ).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          have hmemOut := outA.orderEmbOfFin_mem hout_card i
          have hnotA : outA.orderEmbOfFin hout_card i ∉ inSet ρ := by
            rw [hρA]; exact (Finset.mem_sdiff.mp hmemOut).2
          have hne1 : (ρ.symm (eOut i)).val ≠ cFirst ρ := by
            intro heq'
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (cPos ρ) (hcPos_ne ρ))
            have h := congrArg Fin.val (ρ.symm.injective (Fin.ext (heq'.trans hk.symm)))
            change (outA.orderEmbOfFin hout_card i).val = r + k.val at h
            have := (outA.orderEmbOfFin hout_card i).isLt; omega
          have hne2 : (ρ.symm (eOut i)).val ≠ cLast ρ := by
            intro heq'
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem (cPos ρ) (hcPos_ne ρ))
            have h := congrArg Fin.val (ρ.symm.injective (Fin.ext (heq'.trans hk.symm)))
            change (outA.orderEmbOfFin hout_card i).val = r + k.val at h
            have := (outA.orderEmbOfFin hout_card i).isLt; omega
          simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotA
          change (ρ.symm (eOutFn i)).val < cFirst ρ ∨ cLast ρ < (ρ.symm (eOutFn i)).val
          have heq_pos : (ρ.symm (eOutFn i)).val =
              (ρ.symm ⟨(outA.orderEmbOfFin hout_card i).val, by omega⟩).val := rfl
          have heq_pos' : (ρ.symm (eOut i)).val = (ρ.symm (eOutFn i)).val := rfl
          omega
        · intro hx
          have hlt_r : (ρ x).val < r := by
            by_contra hge
            have hmemC : x.val ∈ cPos ρ := by
              refine Finset.mem_image.mpr ⟨⟨(ρ x).val - r, by have := (ρ x).isLt; omega⟩,
                Finset.mem_univ _, ?_⟩
              have : (⟨r + ((ρ x).val - r), by have := (ρ x).isLt; omega⟩ : Fin (r + K)) = ρ x := by
                ext; dsimp; omega
              rw [this, Equiv.symm_apply_apply]
            have hle1 : cFirst ρ ≤ x.val := Finset.min'_le _ _ hmemC
            have hle2 : x.val ≤ cLast ρ := Finset.le_max' _ _ hmemC
            omega
          have hmemOut : (⟨(ρ x).val, hlt_r⟩ : Fin r) ∈ outA := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hρA]; simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hrx : ρ.symm ⟨(ρ x).val, by omega⟩ = x := by apply ρ.injective; simp
            rw [hrx]; omega
          let i := (outA.orderIsoOfFin hout_card).symm ⟨⟨(ρ x).val, hlt_r⟩, hmemOut⟩
          refine ⟨i, ?_⟩
          have hi : (outA.orderEmbOfFin hout_card i).val = (ρ x).val := by
            change ((outA.orderIsoOfFin hout_card) i).val.val = (ρ x).val; simp [i]
          apply ρ.injective; ext; rw [Equiv.apply_symm_apply]; exact hi
      let τ := relPermOfValues ρ₁ eOut
      let wOut : Fin (r - u) → ℝ := fun j => w (outA.orderEmbOfFin hout_card (τ j))
      have hposOut_eq : ∀ ρ ∈ F, relPermOfValues ρ eOut = τ → ∀ j : Fin (r - u),
          (ρ.symm (eOut (τ j))).val =
            if j.val < cFirst ρ then j.val else j.val + (u + K) := by
        intro ρ hρ hτρ j
        have hlen := hspan_len ρ hρ
        have hset := hout_pos ρ hρ
        have hcard_out := card_image_symm_emb ρ eOut
        let g : Fin (r - u) → Fin (r + K) := fun k =>
          if k.val < cFirst ρ then ⟨k.val, by omega⟩ else ⟨k.val + (u + K), by omega⟩
        have hg_mono : StrictMono g := fun k₁ k₂ hk => by
          change (g k₁).val < (g k₂).val; dsimp only [g]
          split_ifs <;> dsimp only <;> omega
        have hg_mem : ∀ k : Fin (r - u),
            g k ∈ Finset.univ.image (fun i : Fin (r - u) => ρ.symm (eOut i)) := by
          intro k; rw [hset, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [g]; split_ifs with hk
          · left; exact hk
          · right; dsimp only; omega
        have heq_emb : g =
            (Finset.univ.image (fun i : Fin (r - u) => ρ.symm (eOut i))).orderEmbOfFin
            hcard_out := Finset.orderEmbOfFin_unique hcard_out hg_mem hg_mono
        have hpos := relPermOfValues_pos ρ eOut j
        rw [hτρ] at hpos
        rw [hpos, ← congrFun heq_emb j]
        dsimp only [g]; split_ifs <;> rfl
      have hcFirst_le : ∀ ρ ∈ F, cFirst ρ ≤ r - u := fun ρ hρ => by
        have hlen := hspan_len ρ hρ
        have hltL : cLast ρ < r + K := hcLast_lt ρ
        omega
      have hballot : ∀ ρ ∈ F, relPermOfValues ρ eOut = τ →
          (∀ t : ℕ, t < cFirst ρ →
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r - u) => t ≤ j.val ∧ j.val < cFirst ρ),
              wOut j < 0) ∧
          (∀ t : ℕ, cFirst ρ < t → t ≤ r - u →
            0 < ∑ j ∈ Finset.univ.filter (fun j : Fin (r - u) => cFirst ρ ≤ j.val ∧ j.val < t),
              wOut j) := by
        intro ρ hρ hτρ
        have hvalid := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have hlen := hspan_len ρ hρ
        have hle := hcFirst_le ρ hρ
        constructor
        · intro t ht
          have h1 := hvalid.1 t ht
          have hsum_eq :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (r - u) => t ≤ j.val ∧ j.val < cFirst ρ),
                wOut j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) => t ≤ i.val ∧ i.val < cFirst ρ),
                (if h : (ρ i).val < r then w ⟨(ρ i).val, h⟩ else 0) := by
            refine Finset.sum_nbij (fun j => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j₁ _ j₂ _ h; ext; simpa using congrArg Fin.val h
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val, by omega⟩,
                Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), Fin.ext rfl⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hpos := hposOut_eq ρ hρ hτρ j
              simp only [hj.2, ↓reduceIte] at hpos
              have hρi : ρ ⟨j.val, by omega⟩ = eOut (τ j) := by
                have : (⟨j.val, by omega⟩ : Fin (r + K)) = ρ.symm (eOut (τ j)) := Fin.ext hpos.symm
                rw [this, Equiv.apply_symm_apply]
              rw [hρi]
              have hlt : (eOut (τ j)).val < r := (outA.orderEmbOfFin hout_card (τ j)).isLt
              rw [dite_eq_left hlt]; rfl
          rw [hsum_eq]; exact h1
        · intro t ht1 ht2
          have h2 := hvalid.2 (cLast ρ + (t - cFirst ρ))
            (by change cLast ρ < _; omega) (by omega)
          have hsum_eq :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (r - u) => cFirst ρ ≤ j.val ∧ j.val < t),
                wOut j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) =>
                  cLast ρ < i.val ∧ i.val ≤ cLast ρ + (t - cFirst ρ)),
                (if h : (ρ i).val < r then w ⟨(ρ i).val, h⟩ else 0) := by
            refine Finset.sum_nbij (fun j => ⟨j.val + (u + K), by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
            · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨⟨i.val - (u + K), by omega⟩,
                Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by change cFirst ρ ≤ i.val - (u + K) ∧ i.val - (u + K) < t; omega⟩),
                Fin.ext (by dsimp only; omega)⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hpos := hposOut_eq ρ hρ hτρ j
              have hnot : ¬ (j.val < cFirst ρ) := by omega
              simp only [hnot, ↓reduceIte] at hpos
              have hρi : ρ ⟨j.val + (u + K), by omega⟩ = eOut (τ j) := by
                have : (⟨j.val + (u + K), by omega⟩ : Fin (r + K)) = ρ.symm (eOut (τ j)) :=
                  Fin.ext hpos.symm
                rw [this, Equiv.apply_symm_apply]
              rw [hρi]
              have hlt : (eOut (τ j)).val < r := (outA.orderEmbOfFin hout_card (τ j)).isLt
              rw [dite_eq_left hlt]; rfl
          rw [hsum_eq]; exact h2
      have hb1 := hballot ρ₁ h₁ rfl
      have hb2 := hballot ρ₂ h₂ hτ.symm
      have hcFirst_eq : cFirst ρ₁ = cFirst ρ₂ :=
        doubleBallot_split_unique wOut (hcFirst_le ρ₁ h₁) (hcFirst_le ρ₂ h₂)
          hb1.1 hb1.2 hb2.1 hb2.2
      have hcLast_eq : cLast ρ₁ = cLast ρ₂ := by
        have h1' := hspan_len ρ₁ h₁
        have h2' := hspan_len ρ₂ h₂
        omega
      have hsymm_out : ∀ i : Fin (r - u), ρ₁.symm (eOut i) = ρ₂.symm (eOut i) := by
        intro i
        let j := τ.symm i
        have h1' := hposOut_eq ρ₁ h₁ rfl j
        have h2' := hposOut_eq ρ₂ h₂ hτ.symm j
        have hi : τ j = i := Equiv.apply_symm_apply τ i
        rw [hi] at h1' h2'
        exact Fin.ext (by rw [h1', h2', hcFirst_eq])
      have hsymm_in : ∀ i : Fin (u + K), ρ₁.symm (eIn i) = ρ₂.symm (eIn i) :=
        eq_of_relPermOfValues_eq eIn hμ
          (by rw [hspan_pos ρ₁ h₁, hspan_pos ρ₂ h₂, hcFirst_eq, hcLast_eq])
      apply Equiv.symm_bijective.injective
      ext y
      by_cases hy : y.val < r
      · by_cases hmem : (⟨y.val, hy⟩ : Fin r) ∈ A
        · let j := (A.orderIsoOfFin hu_def.symm).symm ⟨⟨y.val, hy⟩, hmem⟩
          have he : eIn ⟨j.val, by omega⟩ = y := by
            ext; change (eInFn ⟨j.val, by omega⟩).val = y.val
            dsimp only [eInFn]; simp only [j.isLt, ↓reduceDIte]
            change ((A.orderIsoOfFin hu_def.symm) j).val.val = y.val; simp [j]
          rw [← he]; exact congrArg Fin.val (hsymm_in ⟨j.val, by omega⟩)
        · have hmemO : (⟨y.val, hy⟩ : Fin r) ∈ outA :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩
          let j := (outA.orderIsoOfFin hout_card).symm ⟨⟨y.val, hy⟩, hmemO⟩
          have he : eOut j = y := by
            ext; change ((outA.orderIsoOfFin hout_card) j).val.val = y.val; simp [j]
          rw [← he]; exact congrArg Fin.val (hsymm_out j)
      · have he : eIn ⟨u + (y.val - r), by omega⟩ = y := by
          ext; change (eInFn ⟨u + (y.val - r), by omega⟩).val = y.val
          dsimp only [eInFn]
          have hnot : ¬ (u + (y.val - r) < u) := by omega
          simp only [hnot, ↓reduceDIte]; omega
        rw [← he]; exact congrArg Fin.val (hsymm_in ⟨u + (y.val - r), by omega⟩)
    calc F.card
        ≤ (Finset.univ ×ˢ spanSet).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (r - u).factorial * spanSet.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (r - u).factorial * spanCount u K :=
          Nat.mul_le_mul_left _ (card_spanPerms_le u K hK)
  have hpart : S = (Finset.univ : Finset (Finset (Fin r))).biUnion
      (fun A => S.filter (fun ρ => inSet ρ = A)) := by
    ext ρ; simp
  have hle_biUnion : S.card ≤ ∑ A : Finset (Fin r), (S.filter (fun ρ => inSet ρ = A)).card := by
    calc S.card = ((Finset.univ : Finset (Finset (Fin r))).biUnion
            (fun A => S.filter (fun ρ => inSet ρ = A))).card := by rw [← hpart]
      _ ≤ _ := Finset.card_biUnion_le
  calc S.card
      ≤ ∑ A : Finset (Fin r), (S.filter (fun ρ => inSet ρ = A)).card := hle_biUnion
    _ ≤ ∑ A : Finset (Fin r), (r - A.card).factorial * spanCount A.card K :=
        Finset.sum_le_sum fun A _ => hfiber A
    _ = ∑ u ∈ Finset.range (r + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin r)).powersetCard u,
            (r - A.card).factorial * spanCount A.card K := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨A.card, Nat.lt_succ_of_le (by simpa using A.card_le_univ), rfl⟩
        · intro u₁ _ u₂ _ hne
          change Disjoint ((Finset.univ : Finset (Fin r)).powersetCard u₁)
            ((Finset.univ : Finset (Fin r)).powersetCard u₂)
          rw [Finset.disjoint_left]
          intro A h1 h2
          rw [Finset.mem_powersetCard] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    _ = ∑ u ∈ Finset.range (r + 1), Nat.choose r u * (r - u).factorial * spanCount u K := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hconst : ∀ A ∈ (Finset.univ : Finset (Fin r)).powersetCard u,
            (r - A.card).factorial * spanCount A.card K =
              (r - u).factorial * spanCount u K := by
          intro A hA; rw [(Finset.mem_powersetCard.mp hA).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    _ = K * (r + K - 1).factorial := sum_hockey_stick_span r K hK

open Classical in
/-- **Arc-2 Full Bound (including interleaved `C_small`)**: The number of
`σ : Equiv.Perm (Fin (r + K + s))` whose relative ordering of `Fin (r + K)` satisfies
`Arc2CoreValid hK w` is at most `arc2Count r K s`. -/
theorem card_arc2FullValid_le {r K s : ℕ} (hK : 1 ≤ K) (w : Fin r → ℝ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + K + s)) =>
      Arc2CoreValid hK w (relPermOfValues σ
        ⟨fun i => ⟨i.val, by omega⟩,
          fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩))).card ≤
      arc2Count r K s := by
  let eCore : Fin (r + K) ↪ Fin (r + K + s) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eSmall : Fin s ↪ Fin (r + K + s) :=
    ⟨fun i => ⟨r + K + i.val, by omega⟩,
      fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + K + s)) =>
    Arc2CoreValid hK w (relPermOfValues σ eCore))
  let target : Finset (Equiv.Perm (Fin (r + K)) × (Fin s ↪ Fin (r + K + s))) :=
    (Finset.univ.filter (Arc2CoreValid hK w)) ×ˢ Finset.univ
  let Φ (σ : Equiv.Perm (Fin (r + K + s))) :
      Equiv.Perm (Fin (r + K)) × (Fin s ↪ Fin (r + K + s)) :=
    (relPermOfValues σ eCore, ⟨fun j => σ.symm (eSmall j), σ.symm.injective.comp eSmall.injective⟩)
  have hmaps : Set.MapsTo Φ (S : Set _) (target : Set _) := by
    intro σ hσ
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn Φ (S : Set _) := by
    intro σ₁ _ σ₂ _ heq
    have hcore : relPermOfValues σ₁ eCore = relPermOfValues σ₂ eCore := congrArg Prod.fst heq
    have hsmall : ∀ j : Fin s, σ₁.symm (eSmall j) = σ₂.symm (eSmall j) := fun j =>
      congrArg (fun f => f j) (congrArg Prod.snd heq)
    have hpos_core :
        Finset.univ.image (fun i : Fin (r + K) => σ₁.symm (eCore i)) =
        Finset.univ.image (fun i : Fin (r + K) => σ₂.symm (eCore i)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hiff : ∀ σ : Equiv.Perm (Fin (r + K + s)),
          (∃ i : Fin (r + K), σ.symm (eCore i) = p) ↔ ¬ ∃ j : Fin s, σ.symm (eSmall j) = p := by
        intro σ
        constructor
        · rintro ⟨i, rfl⟩ ⟨j, hj⟩
          have h := congrArg Fin.val (σ.symm.injective hj)
          change r + K + j.val = i.val at h; omega
        · intro hno
          by_cases hlt : (σ p).val < r + K
          · refine ⟨⟨(σ p).val, hlt⟩, ?_⟩
            apply σ.injective; ext; rw [Equiv.apply_symm_apply]; rfl
          · exfalso; refine hno ⟨⟨(σ p).val - (r + K), by omega⟩, ?_⟩
            apply σ.injective; ext; rw [Equiv.apply_symm_apply]
            change r + K + ((σ p).val - (r + K)) = (σ p).val; omega
      rw [hiff σ₁, hiff σ₂]
      simp_rw [hsmall]
    have hsymm_core : ∀ i : Fin (r + K), σ₁.symm (eCore i) = σ₂.symm (eCore i) :=
      eq_of_relPermOfValues_eq eCore hcore hpos_core
    apply Equiv.symm_bijective.injective
    ext x
    by_cases hx : x.val < r + K
    · exact congrArg Fin.val (hsymm_core ⟨x.val, hx⟩)
    · have h := congrArg Fin.val (hsmall ⟨x.val - (r + K), by omega⟩)
      have hx' : eSmall ⟨x.val - (r + K), by omega⟩ = x := by
        ext; change r + K + (x.val - (r + K)) = x.val; omega
      rw [hx'] at h; exact h
  calc S.card
      ≤ target.card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = (Finset.univ.filter (Arc2CoreValid hK w)).card *
          Fintype.card (Fin s ↪ Fin (r + K + s)) := by
        simp [target]
    _ ≤ (K * (r + K - 1).factorial) * Nat.descFactorial (r + K + s) s := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (card_arc2CoreValid_le hK w)
    _ = arc2Count r K s := rfl

end Combinatorics


/-! ### Section 2: Geometric Lemmas on Normalized Multi-Tiny-`C` Three-Ray Step Lists -/

section Geometry

open DominantPairThreeRay

variable {nA nB K t : ℕ}
variable {a : Fin nA → ℝ} {b : Fin nB → ℝ} {c : Fin (K + t) → ℝ}
variable {ha : ∀ i, 0 < a i} {hb : ∀ j, 0 < b j} {hc : ∀ r, 0 < c r}
variable {ha_sum : ∑ i, a i = 1} {hb_sum : ∑ j, b j = 1} {hc_sum : ∑ r, c r = 1}

/-- Reusable contradiction helper: if two edges `p, q : Fin N` (`3 ≤ N`) share a point at
parameters `u₁, u₂ ∈ [0, 1]` with distinct curve times in `[0, N)`, then `¬ s.IsSimpleWalk π`. -/
lemma not_simple_of_edge_meet {N : ℕ} (hN : 3 ≤ N) (s : StepList N) (π : Equiv.Perm (Fin N))
    (p q : Fin N) (u₁ u₂ : ℝ) (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht₁ : (p.val : ℝ) + u₁ < (N : ℝ)) (ht₂ : (q.val : ℝ) + u₂ < (N : ℝ))
    (hne : (p.val : ℝ) + u₁ ≠ (q.val : ℝ) + u₂)
    (hmeet : s.waypoint π p.val + u₁ • s.steps (π p) =
             s.waypoint π q.val + u₂ • s.steps (π q)) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  have hinj := (s.isSimpleWalk_iff_injOn_Ico (by omega) π).mp hsimp
  have h1 : (p.val : ℝ) + u₁ ∈ Set.Icc (p.val : ℝ) ((p.val : ℝ) + 1) :=
    ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have h2 : (q.val : ℝ) + u₂ ∈ Set.Icc (q.val : ℝ) ((q.val : ℝ) + 1) :=
    ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have hw1 : s.walk π ((p.val : ℝ) + u₁) = s.waypoint π p.val + u₁ • s.steps (π p) := by
    rw [s.walk_eq_on_Icc π p h1]; simp
  have hw2 : s.walk π ((q.val : ℝ) + u₂) = s.waypoint π q.val + u₂ • s.steps (π q) := by
    rw [s.walk_eq_on_Icc π q h2]; simp
  have hm1 : (p.val : ℝ) + u₁ ∈ Set.Ico (0 : ℝ) (N : ℝ) :=
    ⟨by have : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _; linarith [hu₁.1], ht₁⟩
  have hm2 : (q.val : ℝ) + u₂ ∈ Set.Ico (0 : ℝ) (N : ℝ) :=
    ⟨by have : (0 : ℝ) ≤ (q.val : ℝ) := Nat.cast_nonneg _; linarith [hu₂.1], ht₂⟩
  exact hne (hinj hm1 hm2 (hw1.trans (hmeet.trans hw2.symm)))

/-- Waypoint difference `waypoint π q - waypoint π p` equals the sum of steps on `[p, q)`. -/
lemma waypoint_sub_eq_sum {N : ℕ} (s : StepList N) (π : Equiv.Perm (Fin N))
    {p q : ℕ} (hpq : p ≤ q) :
    s.waypoint π q - s.waypoint π p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => p ≤ i.val ∧ i.val < q), s.steps (π i) := by
  unfold StepList.waypoint
  have hunion : (Finset.univ.filter fun i : Fin N => i.val < q) =
      (Finset.univ.filter fun i : Fin N => i.val < p) ∪
      (Finset.univ.filter fun i : Fin N => p ≤ i.val ∧ i.val < q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => i.val < p)
      (Finset.univ.filter fun i : Fin N => p ≤ i.val ∧ i.val < q) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Waypoint at `N` is `(0, 0)`. -/
lemma waypoint_end_eq_zero {N : ℕ} (s : StepList N) (π : Equiv.Perm (Fin N)) :
    s.waypoint π N = 0 := by
  unfold StepList.waypoint
  have hall : (Finset.univ.filter fun i : Fin N => i.val < N) = Finset.univ := by
    ext i; simp
  rw [hall, Equiv.sum_comp π s.steps, s.sum_eq_zero]

/-- For `normStepList`, the `z = x - y` increment of step `j` is `+a j` for `A`-steps,
`-b (j - nA)` for `B`-steps, and `0` for `C`-steps! -/
lemma normStepList_z_step (j : Fin (nA + nB + (K + t))) :
    let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
    (s.steps j).1 - (s.steps j).2 =
      if h1 : j.val < nA then a ⟨j.val, h1⟩
      else if h2 : j.val < nA + nB then -b ⟨j.val - nA, by omega⟩
      else 0 := by
  dsimp only [normStepList]
  split_ifs <;> ring

/-- Bound on the sum of `C_small`-step lengths over any subset `I` of indices. -/
lemma sum_Csmall_le (hK : 1 ≤ K) (hc : ∀ r : Fin (K + t), 0 < c r)
    (I : Finset (Fin (nA + nB + (K + t)))) :
    ∑ j ∈ I.filter (fun j => nA + nB + K ≤ j.val),
        c ⟨j.val - (nA + nB), by have := j.isLt; omega⟩ ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r := by
  let f : Fin (nA + nB + (K + t)) → Fin (K + t) :=
    fun j => ⟨j.val - (nA + nB), by have := j.isLt; omega⟩
  have h1 : ∑ j ∈ I.filter (fun j => nA + nB + K ≤ j.val), c (f j) =
      ∑ r ∈ (I.filter (fun j => nA + nB + K ≤ j.val)).image f, c r := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hv := congrArg Fin.val hxy; dsimp only [f] at hv
    exact Fin.ext (by omega)
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => (hc r).le)
  intro r hr
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
  have hj' := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f]; omega⟩

/-- **Lemma 1.1 (`C_big` Separation)**: If `π 0 = 0` (`A₀` at position `0`) and `B₀` lies
strictly between two `C_big`-steps in `π`, then `B₀` intersects `A₀`, so `¬ s.IsSimpleWalk π`. -/
theorem not_simple_of_B0_between_Cbig (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (hdomA : ∀ r : Fin (K + t), r.val < K → 1 - a ⟨0, by omega⟩ ≤ c r)
    (hdomB : ∀ r : Fin (K + t), r.val < K → 1 - b ⟨0, by omega⟩ ≤ c r)
    (π : Equiv.Perm (Fin (nA + nB + (K + t)))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (p₁ p₂ : Fin (nA + nB + (K + t)))
    (hC1 : nA + nB ≤ (π p₁).val ∧ (π p₁).val < nA + nB + K)
    (hC2 : nA + nB ≤ (π p₂).val ∧ (π p₂).val < nA + nB + K)
    (hord1 : p₁.val < (π.symm ⟨nA, by omega⟩).val)
    (hord2 : (π.symm ⟨nA, by omega⟩).val < p₂.val) :
    ¬ (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π := by
  let N := nA + nB + (K + t)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  set pB : Fin N := π.symm ⟨nA, by omega⟩
  have hpB_step : s.steps (π pB) = (0, b ⟨0, by omega⟩) := by
    have : π pB = ⟨nA, by omega⟩ := π.apply_symm_apply _
    rw [this]; simp only [s, normStepList, show ¬ nA < nA by omega,
      show nA < nA + nB by omega, ↓reduceDIte]
    congr 2; exact Fin.ext (by simp)
  have hp0_step : s.steps (π ⟨0, by omega⟩) = (a ⟨0, by omega⟩, 0) := by
    rw [hπ0]; simp [s, normStepList, show (0 : ℕ) < nA by omega]
  have hp1_pos : 1 ≤ p₁.val := by
    by_contra h0
    have hp1_eq : p₁ = ⟨0, by omega⟩ := Fin.ext (by change p₁.val = 0; omega)
    rw [hp1_eq, hπ0] at hC1; dsimp at hC1; omega
  -- Split steps before `pB` (`1 .. pB - 1`) and after `pB` (`pB + 1 .. N - 1`):
  let I₁ : Finset (Fin N) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < pB.val
  let S₁ : Finset (Fin N) := I₁.image π
  let SC₁ : Finset (Fin N) := S₁.filter fun j => nA + nB ≤ j.val
  let SAB₁ : Finset (Fin N) := S₁.filter fun j => j.val < nA + nB
  let I₂ : Finset (Fin N) := Finset.univ.filter fun i => pB.val < i.val
  let S₂ : Finset (Fin N) := I₂.image π
  let SC₂ : Finset (Fin N) := S₂.filter fun j => nA + nB ≤ j.val
  let SAB₂ : Finset (Fin N) := S₂.filter fun j => j.val < nA + nB
  have hwp1 : s.waypoint π pB.val =
      (a ⟨0, by omega⟩, 0) + (∑ j ∈ SAB₁, s.steps j) + (∑ j ∈ SC₁, s.steps j) := by
    unfold StepList.waypoint
    have hflt : (Finset.univ.filter fun i : Fin N => i.val < pB.val) =
        insert ⟨0, by omega⟩ I₁ := by
      ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · intro h; by_cases h0 : i.val = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h⟩
      · rintro (h0 | ⟨_, hlt⟩)
        · have : i.val = 0 := h0; omega
        · exact hlt
    have hnot : (⟨0, by omega⟩ : Fin N) ∉ I₁ := by simp [I₁]
    rw [hflt, Finset.sum_insert hnot, hp0_step,
      ← Finset.sum_image (f := s.steps) (g := π) (fun _ _ _ _ h => π.injective h)]
    have hpart : S₁ = SAB₁ ∪ SC₁ := by
      ext j; simp only [SAB₁, SC₁, Finset.mem_union, Finset.mem_filter]
      by_cases h : j.val < nA + nB <;> simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
    have hdisj : Disjoint SAB₁ SC₁ := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [SAB₁, SC₁, Finset.mem_filter] at h1 h2; omega
    change (a ⟨0, by omega⟩, 0) + (∑ x ∈ S₁, s.steps x) = _
    rw [hpart, Finset.sum_union hdisj, ← add_assoc]
  have hwp2 : -(s.waypoint π pB.val + (0, b ⟨0, by omega⟩)) =
      (∑ j ∈ SAB₂, s.steps j) + (∑ j ∈ SC₂, s.steps j) := by
    have hend := waypoint_end_eq_zero s π
    have hsub := waypoint_sub_eq_sum s π (show pB.val ≤ N by omega)
    rw [hend, zero_sub] at hsub
    have hflt : (Finset.univ.filter fun i : Fin N => pB.val ≤ i.val ∧ i.val < N) =
        insert pB I₂ := by
      ext i; simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i.isLt, and_true]; omega
    have hnot : pB ∉ I₂ := by simp [I₂]
    rw [hflt, Finset.sum_insert hnot, hpB_step] at hsub
    have hS2 : ∑ i ∈ I₂, s.steps (π i) = (∑ j ∈ SAB₂, s.steps j) + (∑ j ∈ SC₂, s.steps j) := by
      rw [← Finset.sum_image (f := s.steps) (g := π) (fun _ _ _ _ h => π.injective h)]
      have hpart : S₂ = SAB₂ ∪ SC₂ := by
        ext j; simp only [SAB₂, SC₂, Finset.mem_union, Finset.mem_filter]
        by_cases h : j.val < nA + nB <;> simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
      have hdisj : Disjoint SAB₂ SC₂ := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [SAB₂, SC₂, Finset.mem_filter] at h1 h2; omega
      change ∑ x ∈ S₂, s.steps x = _
      rw [hpart, Finset.sum_union hdisj]
    rw [← hS2]; ext <;> [have := congrArg Prod.fst hsub; have := congrArg Prod.snd hsub] <;>
      simp only [Prod.fst_neg, Prod.fst_add, Prod.snd_neg, Prod.snd_add] at this ⊢ <;> linarith
  -- Bound `SAB₁` and `SAB₂` sums via `sum_x_nonA0_nonC_le` and `sum_y_nonB0_nonC_le`:
  have hAB1_x : ∑ j ∈ SAB₁, (s.steps j).1 ≤ 1 - a ⟨0, by omega⟩ :=
    (sum_x_nonA0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnA SAB₁
      (fun j hj h0 => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
        have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
        have := (Finset.mem_filter.mp hi).2.1; rw [hi0] at this; dsimp at this; omega)
      (fun j hj => (Finset.mem_filter.mp hj).2)).2
  have hAB1_y : ∑ j ∈ SAB₁, (s.steps j).2 ≤ 1 - b ⟨0, by omega⟩ :=
    (sum_y_nonB0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnB SAB₁
      (fun j hj hB => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
        have hiB : i = pB := by
          apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext hB
        have := (Finset.mem_filter.mp hi).2.2; rw [hiB] at this; omega)
      (fun j hj => (Finset.mem_filter.mp hj).2)).2
  have hAB2_x : ∑ j ∈ SAB₂, (s.steps j).1 ≤ 1 - a ⟨0, by omega⟩ :=
    (sum_x_nonA0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnA SAB₂
      (fun j hj h0 => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
        have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
        have := (Finset.mem_filter.mp hi).2; rw [hi0] at this; dsimp at this; omega)
      (fun j hj => (Finset.mem_filter.mp hj).2)).2
  have hAB2_y : ∑ j ∈ SAB₂, (s.steps j).2 ≤ 1 - b ⟨0, by omega⟩ :=
    (sum_y_nonB0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnB SAB₂
      (fun j hj hB => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
        have hiB : i = pB := by
          apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext hB
        have := (Finset.mem_filter.mp hi).2; rw [hiB] at this; omega)
      (fun j hj => (Finset.mem_filter.mp hj).2)).2
  -- Bound `SC₁` and `SC₂` from below by `c (π p₁)` and `c (π p₂)`:
  have hSC1_xy : (∑ j ∈ SC₁, (s.steps j).1) = (∑ j ∈ SC₁, (s.steps j).2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
      ↓reduceDIte]
  have hSC2_xy : (∑ j ∈ SC₂, (s.steps j).1) = (∑ j ∈ SC₂, (s.steps j).2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
      ↓reduceDIte]
  have hSC1_le : ∑ j ∈ SC₁, (s.steps j).1 ≤ -c ⟨(π p₁).val - (nA + nB), by omega⟩ := by
    have hmem : π p₁ ∈ SC₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_pos, hord1⟩),
        hC1.1⟩
    have hle : ∑ j ∈ SC₁, (s.steps j).1 ≤ (s.steps (π p₁)).1 := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ j ∈ SC₁.erase (π p₁), (s.steps j).1 ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hj' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
          ↓reduceDIte]
        linarith [hc ⟨j.val - (nA + nB), by omega⟩]
      linarith
    have hstep1 : (s.steps (π p₁)).1 = -c ⟨(π p₁).val - (nA + nB), by omega⟩ := by
      simp only [s, normStepList, show ¬ (π p₁).val < nA by omega,
        show ¬ (π p₁).val < nA + nB by omega, ↓reduceDIte]
    linarith
  have hSC2_le : ∑ j ∈ SC₂, (s.steps j).1 ≤ -c ⟨(π p₂).val - (nA + nB), by omega⟩ := by
    have hmem : π p₂ ∈ SC₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord2⟩), hC2.1⟩
    have hle : ∑ j ∈ SC₂, (s.steps j).1 ≤ (s.steps (π p₂)).1 := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ j ∈ SC₂.erase (π p₂), (s.steps j).1 ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hj' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
          ↓reduceDIte]
        linarith [hc ⟨j.val - (nA + nB), by omega⟩]
      linarith
    have hstep2 : (s.steps (π p₂)).1 = -c ⟨(π p₂).val - (nA + nB), by omega⟩ := by
      simp only [s, normStepList, show ¬ (π p₂).val < nA by omega,
        show ¬ (π p₂).val < nA + nB by omega, ↓reduceDIte]
    linarith
  have hdomA1 := hdomA ⟨(π p₁).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hdomB1 := hdomB ⟨(π p₁).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hdomA2 := hdomA ⟨(π p₂).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hdomB2 := hdomB ⟨(π p₂).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hwp_x_le : (s.waypoint π pB.val).1 ≤ a ⟨0, by omega⟩ := by
    have := congrArg Prod.fst hwp1; simp only [Prod.fst_add, Prod.fst_sum] at this; linarith
  have hwp_y_le : (s.waypoint π pB.val).2 ≤ 0 := by
    have := congrArg Prod.snd hwp1; simp only [Prod.snd_add, Prod.snd_sum, zero_add] at this
    linarith
  have hwp_x_ge : 0 ≤ (s.waypoint π pB.val).1 := by
    have := congrArg Prod.fst hwp2
    simp only [Prod.fst_neg, Prod.fst_add, Prod.fst_sum, add_zero] at this; linarith
  have hwp_y_ge : 0 ≤ (s.waypoint π pB.val).2 + b ⟨0, by omega⟩ := by
    have := congrArg Prod.snd hwp2
    simp only [Prod.snd_neg, Prod.snd_add, Prod.snd_sum] at this; linarith
  have ha0 : 0 < a ⟨0, by omega⟩ := ha _
  have hb0 : 0 < b ⟨0, by omega⟩ := hb _
  let uA : ℝ := (s.waypoint π pB.val).1 / a ⟨0, by omega⟩
  let uB : ℝ := -(s.waypoint π pB.val).2 / b ⟨0, by omega⟩
  refine not_simple_of_edge_meet (by omega) s π ⟨0, by omega⟩ pB uA uB
    ⟨div_nonneg hwp_x_ge ha0.le, (div_le_one ha0).mpr hwp_x_le⟩
    ⟨div_nonneg (by linarith) hb0.le, (div_le_one hb0).mpr (by linarith)⟩
    (by have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
        have hle : uA ≤ 1 := (div_le_one ha0).mpr hwp_x_le
        simp only [Nat.cast_zero, zero_add]; linarith)
    (by have hpB_lt : pB.val + 1 < N := by have := p₂.isLt; omega
        have : (pB.val : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hpB_lt
        have hle : uB ≤ 1 := (div_le_one hb0).mpr (by linarith)
        linarith)
    (by have hpB_ge2 : (2 : ℝ) ≤ (pB.val : ℝ) := by exact_mod_cast (show 2 ≤ pB.val by omega)
        have hle : uA ≤ 1 := (div_le_one ha0).mpr hwp_x_le
        have hge : 0 ≤ uB := div_nonneg (by linarith) hb0.le
        simp only [Nat.cast_zero, zero_add]; linarith)
    (by rw [s.waypoint_zero, hp0_step, hpB_step]; ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add, mul_zero, add_zero, uA]
          exact div_mul_cancel₀ _ ha0.ne'
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add, mul_zero, uB]
          rw [div_mul_cancel₀ _ hb0.ne']; ring)

/-- **Lemma 1.2 (Tiny-Tail Sandwich Exclusion)**: In `normStepList`, if `p < q` with `q < N`
and `p + 1 < q`, where `π p` is an `A`-step, `π q` is a `B`-step, and every step strictly
between `p` and `q` lies in `C_small`, and `∑_{C_small} c < min(a_min, b_min)`,
then `π p` and `π q` intersect, so `¬ s.IsSimpleWalk π`. -/
theorem not_simple_of_A_CsmallRun_B (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (hsmallA : ∀ i : Fin nA,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < a i)
    (hsmallB : ∀ j : Fin nB,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < b j)
    (π : Equiv.Perm (Fin (nA + nB + (K + t))))
    (p q : Fin (nA + nB + (K + t)))
    (hpq : p.val + 1 < q.val)
    (hA : (π p).val < nA)
    (hB : nA ≤ (π q).val ∧ (π q).val < nA + nB)
    (hmid : ∀ k : Fin (nA + nB + (K + t)), p.val < k.val → k.val < q.val →
      nA + nB + K ≤ (π k).val) :
    ¬ (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π := by
  have _ := hnA
  let N := nA + nB + (K + t)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  have hp_step : s.steps (π p) = (a ⟨(π p).val, hA⟩, 0) := by
    simp only [s, normStepList, hA, ↓reduceDIte]
  have hq_step : s.steps (π q) = (0, b ⟨(π q).val - nA, by omega⟩) := by
    simp only [s, normStepList, show ¬ (π q).val < nA by omega, hB.2, ↓reduceDIte]
  -- Compute `waypoint π q - waypoint π (p + 1) = (-δ, -δ)` where `0 < δ ≤ ∑_{C_small} c`!
  let M : Finset (Fin N) := Finset.univ.filter fun k => p.val + 1 ≤ k.val ∧ k.val < q.val
  let δ : ℝ := ∑ k ∈ M, c ⟨(π k).val - (nA + nB), by omega⟩
  have hwp_diff : s.waypoint π q.val - s.waypoint π p.val =
      (a ⟨(π p).val, hA⟩ - δ, -δ) := by
    rw [waypoint_sub_eq_sum s π (by omega)]
    have hflt : (Finset.univ.filter fun k : Fin N => p.val ≤ k.val ∧ k.val < q.val) =
        insert p M := by
      ext k; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : p ∉ M := by simp [M]
    rw [hflt, Finset.sum_insert hnot, hp_step]
    have hM_sum : ∑ k ∈ M, s.steps (π k) = (-δ, -δ) := by
      ext
      · rw [Prod.fst_sum]
        have h1 : ∑ k ∈ M, (s.steps (π k)).1 =
            ∑ k ∈ M, -c ⟨(π k).val - (nA + nB), by omega⟩ := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := (Finset.mem_filter.mp hk).2
          have hbig := hmid k (by omega) hk'.2
          simp only [s, normStepList, show ¬ (π k).val < nA by omega,
            show ¬ (π k).val < nA + nB by omega, ↓reduceDIte]
        rw [h1, Finset.sum_neg_distrib]
      · rw [Prod.snd_sum]
        have h1 : ∑ k ∈ M, (s.steps (π k)).2 =
            ∑ k ∈ M, -c ⟨(π k).val - (nA + nB), by omega⟩ := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := (Finset.mem_filter.mp hk).2
          have hbig := hmid k (by omega) hk'.2
          simp only [s, normStepList, show ¬ (π k).val < nA by omega,
            show ¬ (π k).val < nA + nB by omega, ↓reduceDIte]
        rw [h1, Finset.sum_neg_distrib]
    rw [hM_sum]; ext <;> simp [sub_eq_add_neg]
  have hδ_pos : 0 < δ := by
    have hne : M.Nonempty := ⟨⟨p.val + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
    exact Finset.sum_pos (fun k _ => hc _) hne
  have hδ_le : δ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r := by
    have h1 : δ = ∑ j ∈ (M.image π).filter (fun j => nA + nB + K ≤ j.val),
        c ⟨j.val - (nA + nB), by omega⟩ := by
      have hflt : (M.image π).filter (fun j => nA + nB + K ≤ j.val) = M.image π := by
        refine Finset.filter_true_of_mem fun j hj => ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        have hk' := (Finset.mem_filter.mp hk).2
        exact hmid k (by omega) hk'.2
      rw [hflt, Finset.sum_image (fun _ _ _ _ h => π.injective h)]
    rw [h1]
    exact sum_Csmall_le hK hc (M.image π)
  have hδ_lt_a : δ < a ⟨(π p).val, hA⟩ := lt_of_le_of_lt hδ_le (hsmallA _)
  have hδ_lt_b : δ < b ⟨(π q).val - nA, by omega⟩ := lt_of_le_of_lt hδ_le (hsmallB _)
  have ha_pos : 0 < a ⟨(π p).val, hA⟩ := ha _
  have hb_pos : 0 < b ⟨(π q).val - nA, by omega⟩ := hb _
  -- Intersection at `u₁ = (a_p - δ) / a_p ∈ (0, 1)` and `u₂ = δ / b_q ∈ (0, 1)`!
  let u₁ : ℝ := (a ⟨(π p).val, hA⟩ - δ) / a ⟨(π p).val, hA⟩
  let u₂ : ℝ := δ / b ⟨(π q).val - nA, by omega⟩
  have hu₁_pos : 0 < u₁ := div_pos (by linarith) ha_pos
  have hu₁_lt1 : u₁ < 1 := (div_lt_one ha_pos).mpr (by linarith)
  have hu₂_pos : 0 < u₂ := div_pos hδ_pos hb_pos
  have hu₂_lt1 : u₂ < 1 := (div_lt_one hb_pos).mpr hδ_lt_b
  refine not_simple_of_edge_meet (by omega) s π p q u₁ u₂
    ⟨hu₁_pos.le, hu₁_lt1.le⟩ ⟨hu₂_pos.le, hu₂_lt1.le⟩
    (by have : (p.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show p.val + 1 ≤ N by omega)
        linarith)
    (by have : (q.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show q.val + 1 ≤ N by omega)
        linarith)
    (by have : (p.val : ℝ) + 1 < (q.val : ℝ) := by exact_mod_cast hpq
        linarith)
    (by rw [hp_step, hq_step]
        have hx := congrArg Prod.fst hwp_diff
        have hy := congrArg Prod.snd hwp_diff
        simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, u₁]
          rw [div_mul_cancel₀ _ ha_pos.ne']; linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, u₂]
          rw [div_mul_cancel₀ _ hb_pos.ne']; linarith)

/-- **Lemma 1.3(1) (`U₀` Suffix Ballot Condition)**: In `E₁` (`π 0 = 0` and `pB < cFirst`),
every non-empty suffix of `[pB + 1, cFirst)` has strictly negative `z = x - y` sum
(ignoring `C_small`-steps, which have `Δz = 0`). -/
theorem u0_suffix_neg_of_simple (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (hsum_res : (1 - a ⟨0, by omega⟩) + (1 - b ⟨0, by omega⟩) ≤ 1)
    (hdomA : ∀ r : Fin (K + t), r.val < K → 1 - a ⟨0, by omega⟩ ≤ c r)
    (hsmallA : ∀ i : Fin nA,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < a i)
    (π : Equiv.Perm (Fin (nA + nB + (K + t)))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (cFirst : Fin (nA + nB + (K + t)))
    (hcFirst_big : nA + nB ≤ (π cFirst).val ∧ (π cFirst).val < nA + nB + K)
    (hcFirst_min : ∀ k : Fin (nA + nB + (K + t)),
      (π.symm ⟨nA, by omega⟩).val < k.val → k.val < cFirst.val →
      (π k).val < nA + nB ∨ nA + nB + K ≤ (π k).val)
    (hpB_lt : (π.symm ⟨nA, by omega⟩).val < cFirst.val)
    (m : ℕ) (hm1 : (π.symm ⟨nA, by omega⟩).val < m) (hm2 : m < cFirst.val)
    (hhasAB : ∃ k : Fin (nA + nB + (K + t)), m ≤ k.val ∧ k.val < cFirst.val ∧
      (π k).val < nA + nB) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (nA + nB + (K + t)) => m ≤ k.val ∧ k.val < cFirst.val),
      (((normStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps (π k)).1 -
       ((normStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps (π k)).2) < 0 := by
  let N := nA + nB + (K + t)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  set pB : Fin N := π.symm ⟨nA, by omega⟩
  have hpB_pos : 1 ≤ pB.val := by
    by_contra h0
    have hpB0 : pB = ⟨0, by omega⟩ := Fin.ext (by change pB.val = 0; omega)
    have h1 := π.apply_symm_apply ⟨nA, by omega⟩
    change π pB = ⟨nA, by omega⟩ at h1
    rw [hpB0, hπ0] at h1
    have := congrArg Fin.val h1; dsimp at this; omega
  by_contra hge
  push Not at hge
  -- Take the LARGEST `m₀ ∈ [pB + 1, cFirst)` with an `S_AB`-step in `[m₀, cFirst)` and `z-sum ≥ 0`.
  let badSet : Finset ℕ := (Finset.Ico (pB.val + 1) cFirst.val).filter fun m' =>
    (∃ k : Fin N, m' ≤ k.val ∧ k.val < cFirst.val ∧ (π k).val < nA + nB) ∧
    0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => m' ≤ k.val ∧ k.val < cFirst.val),
      ((s.steps (π k)).1 - (s.steps (π k)).2)
  have hbad_ne : badSet.Nonempty := ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, hm2⟩, hhasAB, hge⟩⟩
  let m₀ := badSet.max' hbad_ne
  have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem badSet hbad_ne)
  have hm₀_Ico := Finset.mem_Ico.mp hm₀_mem.1
  have hm₀_ge : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => m₀ ≤ k.val ∧ k.val < cFirst.val),
      ((s.steps (π k)).1 - (s.steps (π k)).2) := hm₀_mem.2.2
  -- Step `m₀` MUST be an `A`-step!
  have hm₀_A : (π ⟨m₀, by omega⟩).val < nA := by
    by_contra hnotA
    have hstep_le : (s.steps (π ⟨m₀, by omega⟩)).1 - (s.steps (π ⟨m₀, by omega⟩)).2 ≤ 0 := by
      rw [normStepList_z_step]; simp only [hnotA, ↓reduceDIte]
      split_ifs with h2
      · linarith [hb ⟨(π ⟨m₀, by omega⟩).val - nA, by omega⟩]
      · exact le_rfl
    have hnext_ge : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
        m₀ + 1 ≤ k.val ∧ k.val < cFirst.val), ((s.steps (π k)).1 - (s.steps (π k)).2) := by
      have hflt : (Finset.univ.filter fun k : Fin N => m₀ ≤ k.val ∧ k.val < cFirst.val) =
          insert ⟨m₀, by omega⟩
            (Finset.univ.filter fun k : Fin N => m₀ + 1 ≤ k.val ∧ k.val < cFirst.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m₀, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun k : Fin N => m₀ + 1 ≤ k.val ∧ k.val < cFirst.val) := by simp
      rw [hflt, Finset.sum_insert hnot] at hm₀_ge; linarith
    -- Must have an `S_AB`-step in `[m₀ + 1, cFirst)`!
    have hhasNext : ∃ k : Fin N, m₀ + 1 ≤ k.val ∧ k.val < cFirst.val ∧ (π k).val < nA + nB := by
      by_contra hno; push Not at hno
      -- Then every step in `[m₀ + 1, cFirst)` is `C` (hence `Δz = 0`), so step `m₀` must be `S_AB`,
      -- hence a `B`-step (with `Δz = -b < 0`), contradicting `hm₀_ge ≥ 0`!
      obtain ⟨k, hk1, hk2, hkAB⟩ := hm₀_mem.2.1
      have hkeq : k = ⟨m₀, by omega⟩ := by
        by_contra hkne
        have := hno k (by have : k.val ≠ m₀ := fun h => hkne (Fin.ext h); omega) hk2
        omega
      rw [hkeq] at hkAB
      have hBstep : (s.steps (π ⟨m₀, by omega⟩)).1 - (s.steps (π ⟨m₀, by omega⟩)).2 < 0 := by
        rw [normStepList_z_step]; simp only [hnotA, hkAB, ↓reduceDIte]
        linarith [hb ⟨(π ⟨m₀, by omega⟩).val - nA, by omega⟩]
      have hrest0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
          m₀ + 1 ≤ k.val ∧ k.val < cFirst.val), ((s.steps (π k)).1 - (s.steps (π k)).2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        have hgeAB := hno j hj'.1 hj'.2
        rw [normStepList_z_step]; simp only [show ¬ (π j).val < nA by omega,
          show ¬ (π j).val < nA + nB by omega, ↓reduceDIte]
      have hflt : (Finset.univ.filter fun k : Fin N => m₀ ≤ k.val ∧ k.val < cFirst.val) =
          insert ⟨m₀, by omega⟩
            (Finset.univ.filter fun k : Fin N => m₀ + 1 ≤ k.val ∧ k.val < cFirst.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m₀, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun k : Fin N => m₀ + 1 ≤ k.val ∧ k.val < cFirst.val) := by simp
      rw [hflt, Finset.sum_insert hnot, hrest0, add_zero] at hm₀_ge; linarith
    have hm1_lt : m₀ + 1 < cFirst.val := by
      obtain ⟨k, hk1, hk2, _⟩ := hhasNext; omega
    have hmem1 : m₀ + 1 ∈ badSet := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, hm1_lt⟩, hhasNext, hnext_ge⟩
    have := Finset.le_max' badSet (m₀ + 1) hmem1; omega
  -- Helper: `x(Q) - x(P_k)` for any `k ∈ [pB + 1, m₀]` satisfies `0 < x(Q) - x(P_k) ≤ c_first`!
  let Q := s.waypoint π cFirst.val
  let zVal (k : ℕ) : ℝ := (s.waypoint π k).1 - (s.waypoint π k).2
  have hcFirst_step : s.steps (π cFirst) =
      (-c ⟨(π cFirst).val - (nA + nB), by omega⟩, -c ⟨(π cFirst).val - (nA + nB), by omega⟩) := by
    simp only [s, normStepList, show ¬ (π cFirst).val < nA by omega,
      show ¬ (π cFirst).val < nA + nB by omega, ↓reduceDIte]
  have hcFirst_val : 1 - a ⟨0, by omega⟩ ≤ c ⟨(π cFirst).val - (nA + nB), by omega⟩ :=
    hdomA ⟨(π cFirst).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hcFirst_pos : 0 < c ⟨(π cFirst).val - (nA + nB), by omega⟩ := hc _
  have hdx_bounds : ∀ k : ℕ, pB.val + 1 ≤ k → k ≤ m₀ →
      0 < Q.1 - (s.waypoint π k).1 ∧
      Q.1 - (s.waypoint π k).1 ≤ c ⟨(π cFirst).val - (nA + nB), by omega⟩ := by
    intro k hk1 hk2
    have hdiff := congrArg Prod.fst (waypoint_sub_eq_sum s π (show k ≤ cFirst.val by omega))
    simp only [Prod.fst_sub, Prod.fst_sum] at hdiff
    let I : Finset (Fin N) := Finset.univ.filter fun j => k ≤ j.val ∧ j.val < cFirst.val
    let S := I.image π
    let SAB := S.filter fun j => j.val < nA + nB
    let SC := S.filter fun j => nA + nB ≤ j.val
    have hsplit : ∑ j ∈ I, (s.steps (π j)).1 =
        (∑ j ∈ SAB, (s.steps j).1) + (∑ j ∈ SC, (s.steps j).1) := by
      rw [← Finset.sum_image (f := fun j => (s.steps j).1) (g := π)
        (fun _ _ _ _ h => π.injective h)]
      have hpart : S = SAB ∪ SC := by
        ext j; simp only [SAB, SC, Finset.mem_union, Finset.mem_filter]
        by_cases h : j.val < nA + nB <;> simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
      have hdisj : Disjoint SAB SC := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [SAB, SC, Finset.mem_filter] at h1 h2; omega
      change ∑ x ∈ S, _ = _
      rw [hpart, Finset.sum_union hdisj]
    -- Upper bound: `∑_{SAB} x ≤ 1 - a 0 ≤ cFirst` and `∑_{SC} x ≤ 0`.
    have hAB_le : ∑ j ∈ SAB, (s.steps j).1 ≤ 1 - a ⟨0, by omega⟩ :=
      (sum_x_nonA0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnA SAB
        (fun j hj h0 => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
          have := (Finset.mem_filter.mp hi).2.1; rw [hi0] at this; dsimp at this; omega)
        (fun j hj => (Finset.mem_filter.mp hj).2)).2
    have hSC_nonpos : ∑ j ∈ SC, (s.steps j).1 ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
        ↓reduceDIte]
      linarith [hc ⟨j.val - (nA + nB), by omega⟩]
    -- Lower bound: `π m₀ ∈ SAB` gives `∑_{SAB} x ≥ a (π m₀)`, and `SC ⊆ C_small`.
    have hAB_ge : a ⟨(π ⟨m₀, by omega⟩).val, hm₀_A⟩ ≤ ∑ j ∈ SAB, (s.steps j).1 := by
      have hmem : π ⟨m₀, by omega⟩ ∈ SAB := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, hm₀_Ico.2⟩),
          by omega⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hstep : (s.steps (π ⟨m₀, by omega⟩)).1 = a ⟨(π ⟨m₀, by omega⟩).val, hm₀_A⟩ := by
        simp only [s, normStepList, hm₀_A, ↓reduceDIte]
      have hrest : 0 ≤ ∑ j ∈ SAB.erase (π ⟨m₀, by omega⟩), (s.steps j).1 := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hj' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        simp only [s, normStepList, hj', ↓reduceDIte]
        split_ifs with h1
        · exact (ha _).le
        · exact le_rfl
      linarith
    have hSC_ge : -(∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r) ≤
        ∑ j ∈ SC, (s.steps j).1 := by
      have hSC_small : SC = S.filter (fun j => nA + nB + K ≤ j.val) := by
        ext j; simp only [SC, Finset.mem_filter]
        constructor
        · rintro ⟨hjS, hjC⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjS
          have hi' := (Finset.mem_filter.mp hi).2
          have := hcFirst_min i (by omega) hi'.2
          exact ⟨hjS, by omega⟩
        · rintro ⟨hjS, hjC⟩; exact ⟨hjS, by omega⟩
      have heq : ∑ j ∈ SC, (s.steps j).1 =
          -(∑ j ∈ S.filter (fun j => nA + nB + K ≤ j.val), c ⟨j.val - (nA + nB), by omega⟩) := by
        rw [hSC_small, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
          ↓reduceDIte]
      rw [heq]; linarith [sum_Csmall_le hK hc S]
    have hsm := hsmallA ⟨(π ⟨m₀, by omega⟩).val, hm₀_A⟩
    constructor <;> linarith
  -- Now split on Case A (`zVal (pB + 1) ≤ zVal cFirst`) vs Case B (`zVal cFirst < zVal (pB + 1)`)!
  by_cases hcase : zVal (pB.val + 1) ≤ zVal cFirst.val
  · -- **Case A**: `C_first` crosses vertical edge `B₀` (position `pB`) at `x = x(P_{pB+1})`!
    have hdx := hdx_bounds (pB.val + 1) le_rfl (by omega)
    have hpB_step : s.steps (π pB) = (0, b ⟨0, by omega⟩) := by
      have : π pB = ⟨nA, by omega⟩ := π.apply_symm_apply _
      rw [this]; simp only [s, normStepList, show ¬ nA < nA by omega,
        show nA < nA + nB by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by simp)
    have hwp_pB1 : s.waypoint π (pB.val + 1) = s.waypoint π pB.val + (0, b ⟨0, by omega⟩) := by
      have h := waypoint_sub_eq_sum s π (show pB.val ≤ pB.val + 1 by omega)
      have hflt : (Finset.univ.filter fun i : Fin N => pB.val ≤ i.val ∧ i.val < pB.val + 1) =
          {pB} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_singleton, hpB_step] at h
      ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢ <;> linarith
    -- Check `zVal cFirst - zVal (pB + 1) ≤ Δ_A ≤ b 0`:
    have hz_upper : zVal cFirst.val - zVal (pB.val + 1) ≤ 1 - a ⟨0, by omega⟩ := by
      have hsub := waypoint_sub_eq_sum s π (show pB.val + 1 ≤ cFirst.val by omega)
      have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum] at hx hy
      have h1 : zVal cFirst.val - zVal (pB.val + 1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => pB.val + 1 ≤ j.val ∧ j.val < cFirst.val),
            ((s.steps (π j)).1 - (s.steps (π j)).2) := by
        rw [Finset.sum_sub_distrib]; dsimp only [zVal]; linarith
      rw [h1]
      let I : Finset (Fin N) :=
        Finset.univ.filter fun j => pB.val + 1 ≤ j.val ∧ j.val < cFirst.val
      let SAB := (I.image π).filter fun j => j.val < nA + nB
      have hle_x : ∑ j ∈ I, ((s.steps (π j)).1 - (s.steps (π j)).2) ≤
          ∑ j ∈ SAB, (s.steps j).1 := by
        rw [← Finset.sum_image (f := fun j => (s.steps j).1 - (s.steps j).2) (g := π)
          (fun _ _ _ _ h => π.injective h)]
        have hpart : I.image π = SAB ∪ (I.image π).filter (fun j => nA + nB ≤ j.val) := by
          ext j; simp only [SAB, Finset.mem_union, Finset.mem_filter]
          by_cases h : j.val < nA + nB <;>
            simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
        have hdisj : Disjoint SAB ((I.image π).filter fun j => nA + nB ≤ j.val) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [SAB, Finset.mem_filter] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hC0 : ∑ j ∈ (I.image π).filter (fun j => nA + nB ≤ j.val),
            ((s.steps j).1 - (s.steps j).2) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          rw [normStepList_z_step]; simp only [show ¬ j.val < nA by omega,
            show ¬ j.val < nA + nB by omega, ↓reduceDIte]
        rw [hC0, add_zero]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [s, normStepList, hj', ↓reduceDIte]
        split_ifs with h1
        · linarith
        · linarith [hb ⟨j.val - nA, by omega⟩]
      have hAB_le : ∑ j ∈ SAB, (s.steps j).1 ≤ 1 - a ⟨0, by omega⟩ :=
        (sum_x_nonA0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnA SAB
          (fun j hj h0 => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
            have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
            have := (Finset.mem_filter.mp hi).2.1; rw [hi0] at this; dsimp at this; omega)
          (fun j hj => (Finset.mem_filter.mp hj).2)).2
      linarith
    have hb0_pos : 0 < b ⟨0, by omega⟩ := hb _
    let uC : ℝ := (Q.1 - (s.waypoint π (pB.val + 1)).1) / c ⟨(π cFirst).val - (nA + nB), by omega⟩
    let uB : ℝ := 1 - (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩
    exact not_simple_of_edge_meet (by omega) s π pB cFirst uB uC
      ⟨by have : (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ ≤ 1 :=
            (div_le_one hb0_pos).mpr (by linarith)
          linarith,
       by have : 0 ≤ (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ :=
            div_nonneg (by linarith) hb0_pos.le
          linarith⟩
      ⟨(div_pos hdx.1 hcFirst_pos).le, (div_le_one hcFirst_pos).mpr hdx.2⟩
      (by have : (pB.val : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show pB.val + 1 < N by omega)
          have : 0 ≤ (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ :=
            div_nonneg (by linarith) hb0_pos.le
          linarith)
      (by have hlt : uC ≤ 1 := (div_le_one hcFirst_pos).mpr hdx.2
          have hcf : (cFirst.val : ℝ) + 1 ≤ (N : ℝ) := by
            exact_mod_cast (show cFirst.val + 1 ≤ N by omega)
          by_cases huC1 : uC = 1
          · have hcf_end : cFirst.val + 1 = N ∨ cFirst.val + 1 < N := by omega
            rcases hcf_end with hN1 | hltN
            · exfalso
              have hq1 : Q + s.steps (π cFirst) = 0 := by
                have h := waypoint_sub_eq_sum s π (show cFirst.val ≤ N by omega)
                rw [waypoint_end_eq_zero, zero_sub] at h
                have hflt : (Finset.univ.filter fun i : Fin N =>
                    cFirst.val ≤ i.val ∧ i.val < N) = {cFirst} := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff, i.isLt, and_true]; omega
                rw [hflt, Finset.sum_singleton] at h
                ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
                  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
                    Prod.fst_zero, Prod.snd_zero] at this ⊢ <;> linarith
              have huB_Icc : uB ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by have : (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ ≤ 1 :=
                      (div_le_one hb0_pos).mpr (by linarith); linarith,
                 by have : 0 ≤ (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ :=
                      div_nonneg (by linarith) hb0_pos.le; linarith⟩
              have hmeet0 : s.waypoint π 0 + (0 : ℝ) • s.steps (π ⟨0, by omega⟩) =
                  s.waypoint π pB.val + uB • s.steps (π pB) := by
                rw [s.waypoint_zero, zero_smul, add_zero, hpB_step]
                have h1 : Q.1 - (s.waypoint π (pB.val + 1)).1 =
                    c ⟨(π cFirst).val - (nA + nB), by omega⟩ := by
                  dsimp only [uC] at huC1; exact (div_eq_one_iff_eq hcFirst_pos.ne').mp huC1
                have hq1x := congrArg Prod.fst hq1; have hq1y := congrArg Prod.snd hq1
                have hpB1x := congrArg Prod.fst hwp_pB1; have hpB1y := congrArg Prod.snd hwp_pB1
                simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
                  hcFirst_step] at hq1x hq1y hpB1x hpB1y
                ext
                · simp only [Prod.fst_zero, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
                    add_zero]; linarith
                · simp only [Prod.snd_zero, Prod.snd_add, Prod.smul_snd, smul_eq_mul, uB]
                  rw [sub_mul, one_mul, div_mul_cancel₀ _ hb0_pos.ne']
                  dsimp only [zVal] at *; linarith
              exact not_simple_of_edge_meet (by omega) s π ⟨0, by omega⟩ pB 0 uB
                ⟨le_rfl, zero_le_one⟩ huB_Icc
                (by simp only [Nat.cast_zero, add_zero]; exact_mod_cast (show 0 < N by omega))
                (by have : (pB.val : ℝ) + 1 < (N : ℝ) := by
                      exact_mod_cast (show pB.val + 1 < N by omega)
                    linarith [huB_Icc.2])
                (by have : (1 : ℝ) ≤ (pB.val : ℝ) := by exact_mod_cast hpB_pos
                    simp only [Nat.cast_zero, add_zero]; linarith [huB_Icc.1])
                hmeet0 hsimp
            · have : (cFirst.val : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hltN
              linarith
          · have : uC < 1 := lt_of_le_of_ne hlt huC1; linarith)
      (by have hpB_lt2 : (pB.val : ℝ) + 1 < (cFirst.val : ℝ) := by
            exact_mod_cast (show pB.val + 1 < cFirst.val by omega)
          have huB_le : uB ≤ 1 := by
            have : 0 ≤ (zVal cFirst.val - zVal (pB.val + 1)) / b ⟨0, by omega⟩ :=
              div_nonneg (by linarith) hb0_pos.le
            linarith
          have huC_nn : 0 ≤ uC := (div_pos hdx.1 hcFirst_pos).le
          linarith)
      (by rw [hpB_step, hcFirst_step]
          have hpB1x := congrArg Prod.fst hwp_pB1; have hpB1y := congrArg Prod.snd hwp_pB1
          simp only [Prod.fst_add, Prod.snd_add, add_zero] at hpB1x hpB1y
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, mul_neg, uC]
            rw [div_mul_cancel₀ _ hcFirst_pos.ne']; linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_neg, uB, uC]
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hb0_pos.ne', div_mul_cancel₀ _ hcFirst_pos.ne']
            dsimp only [zVal]; linarith) hsimp
  · -- **Case B**: `zVal cFirst < zVal (pB + 1)`, while `zVal m₀ ≤ zVal cFirst`!
    push Not at hcase
    have hzm₀ : zVal m₀ ≤ zVal cFirst.val := by
      have hsub := waypoint_sub_eq_sum s π (show m₀ ≤ cFirst.val by omega)
      have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum] at hx hy
      have : zVal cFirst.val - zVal m₀ =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => m₀ ≤ k.val ∧ k.val < cFirst.val),
            ((s.steps (π k)).1 - (s.steps (π k)).2) := by
        rw [Finset.sum_sub_distrib]; dsimp only [zVal]; linarith
      linarith
    -- Let `k₀` be the LARGEST `k ∈ [pB + 1, m₀)` with `zVal cFirst < zVal k`!
    let highSet : Finset ℕ := (Finset.Ico (pB.val + 1) m₀).filter fun k => zVal cFirst.val < zVal k
    have hhigh_ne : highSet.Nonempty := ⟨pB.val + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by
        by_contra hle; have heq : m₀ = pB.val + 1 := by omega
        rw [heq] at hzm₀; linarith⟩, hcase⟩⟩
    let k₀ := highSet.max' hhigh_ne
    have hk₀_mem := Finset.mem_filter.mp (Finset.max'_mem highSet hhigh_ne)
    have hk₀_Ico := Finset.mem_Ico.mp hk₀_mem.1
    have hk₀_gt : zVal cFirst.val < zVal k₀ := hk₀_mem.2
    have hk₀_next_le : zVal (k₀ + 1) ≤ zVal cFirst.val := by
      by_cases hlast : k₀ + 1 = m₀
      · rw [hlast]; exact hzm₀
      · by_contra hgt; push Not at hgt
        have hmem1 : k₀ + 1 ∈ highSet := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hgt⟩
        have := Finset.le_max' highSet (k₀ + 1) hmem1; omega
    -- Step `k₀` decreases `z`, so it MUST be a `B`-step!
    have hwp_k₀1 : s.waypoint π (k₀ + 1) = s.waypoint π k₀ + s.steps (π ⟨k₀, by omega⟩) := by
      have h := waypoint_sub_eq_sum s π (show k₀ ≤ k₀ + 1 by omega)
      have hflt : (Finset.univ.filter fun i : Fin N => k₀ ≤ i.val ∧ i.val < k₀ + 1) =
          {⟨k₀, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_singleton] at h
      ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢ <;> linarith
    have hstep_z_neg : (s.steps (π ⟨k₀, by omega⟩)).1 - (s.steps (π ⟨k₀, by omega⟩)).2 < 0 := by
      have hx := congrArg Prod.fst hwp_k₀1; have hy := congrArg Prod.snd hwp_k₀1
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      dsimp only [zVal] at hk₀_gt hk₀_next_le; linarith
    have hk₀_B : nA ≤ (π ⟨k₀, by omega⟩).val ∧ (π ⟨k₀, by omega⟩).val < nA + nB := by
      rw [normStepList_z_step] at hstep_z_neg
      split_ifs at hstep_z_neg with h1 h2
      · linarith [ha ⟨(π ⟨k₀, by omega⟩).val, h1⟩]
      · exact ⟨by omega, h2⟩
      · linarith
    have hk₀_step : s.steps (π ⟨k₀, by omega⟩) =
        (0, b ⟨(π ⟨k₀, by omega⟩).val - nA, by omega⟩) := by
      simp only [s, normStepList, show ¬ (π ⟨k₀, by omega⟩).val < nA by omega, hk₀_B.2, ↓reduceDIte]
    have hbk_pos : 0 < b ⟨(π ⟨k₀, by omega⟩).val - nA, by omega⟩ := hb _
    have hdx := hdx_bounds k₀ hk₀_Ico.1 (le_of_lt hk₀_Ico.2)
    -- Edge `k₀` (vertical `B`-step) intersects edge `cFirst` (`C_big`) at `x = x(P_{k₀})`!
    let uB : ℝ := (zVal k₀ - zVal cFirst.val) / b ⟨(π ⟨k₀, by omega⟩).val - nA, by omega⟩
    let uC : ℝ := (Q.1 - (s.waypoint π k₀).1) / c ⟨(π cFirst).val - (nA + nB), by omega⟩
    have huB_Icc : uB ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(div_pos (by linarith) hbk_pos).le, (div_le_one hbk_pos).mpr ?_⟩
      have hx := congrArg Prod.fst hwp_k₀1; have hy := congrArg Prod.snd hwp_k₀1
      simp only [Prod.fst_add, Prod.snd_add, hk₀_step, add_zero] at hx hy
      dsimp only [zVal] at hk₀_next_le ⊢; linarith
    have huC_Icc : uC ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hdx.1 hcFirst_pos).le, (div_le_one hcFirst_pos).mpr hdx.2⟩
    refine not_simple_of_edge_meet (by omega) s π ⟨k₀, by omega⟩ cFirst uB uC huB_Icc huC_Icc
      (by have : (k₀ : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show k₀ + 1 < N by omega)
          linarith [huB_Icc.2])
      (by have hcf : (cFirst.val : ℝ) + 1 ≤ (N : ℝ) := by
            exact_mod_cast (show cFirst.val + 1 ≤ N by omega)
          by_cases huC1 : uC = 1
          · rcases (show cFirst.val + 1 = N ∨ cFirst.val + 1 < N by omega) with hN1 | hltN
            · exfalso
              have hq1 : Q + s.steps (π cFirst) = 0 := by
                have h := waypoint_sub_eq_sum s π (show cFirst.val ≤ N by omega)
                rw [waypoint_end_eq_zero, zero_sub] at h
                have hflt : (Finset.univ.filter fun i : Fin N =>
                    cFirst.val ≤ i.val ∧ i.val < N) = {cFirst} := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff, i.isLt, and_true]; omega
                rw [hflt, Finset.sum_singleton] at h
                ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
                  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
                    Prod.fst_zero, Prod.snd_zero] at this ⊢ <;> linarith
              have hmeet0 : s.waypoint π 0 + (0 : ℝ) • s.steps (π ⟨0, by omega⟩) =
                  s.waypoint π k₀ + uB • s.steps (π ⟨k₀, by omega⟩) := by
                rw [s.waypoint_zero, zero_smul, add_zero, hk₀_step]
                have h1 : Q.1 - (s.waypoint π k₀).1 =
                    c ⟨(π cFirst).val - (nA + nB), by omega⟩ := by
                  dsimp only [uC] at huC1; exact (div_eq_one_iff_eq hcFirst_pos.ne').mp huC1
                have hq1x := congrArg Prod.fst hq1; have hq1y := congrArg Prod.snd hq1
                simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
                  hcFirst_step] at hq1x hq1y
                ext
                · simp only [Prod.fst_zero, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
                    add_zero]; linarith
                · simp only [Prod.snd_zero, Prod.snd_add, Prod.smul_snd, smul_eq_mul, uB]
                  rw [div_mul_cancel₀ _ hbk_pos.ne']
                  dsimp only [zVal]; linarith
              exact not_simple_of_edge_meet (by omega) s π ⟨0, by omega⟩ ⟨k₀, by omega⟩ 0 uB
                ⟨le_rfl, zero_le_one⟩ huB_Icc
                (by simp only [Nat.cast_zero, add_zero]; exact_mod_cast (show 0 < N by omega))
                (by have : (k₀ : ℝ) + 1 < (N : ℝ) := by
                      exact_mod_cast (show k₀ + 1 < N by omega)
                    linarith [huB_Icc.2])
                (by have : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show 2 ≤ k₀ by omega)
                    simp only [Nat.cast_zero, add_zero]; linarith [huB_Icc.1])
                hmeet0 hsimp
            · have : (cFirst.val : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hltN
              linarith
          · have : uC < 1 := lt_of_le_of_ne huC_Icc.2 huC1; linarith)
      (by have : (k₀ : ℝ) + 1 < (cFirst.val : ℝ) := by
            exact_mod_cast (show k₀ + 1 < cFirst.val by omega)
          linarith [huB_Icc.2, huC_Icc.1])
      (by rw [hk₀_step, hcFirst_step]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, mul_neg, uC]
            rw [div_mul_cancel₀ _ hcFirst_pos.ne']; linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_neg, uB, uC]
            rw [div_mul_cancel₀ _ hbk_pos.ne', div_mul_cancel₀ _ hcFirst_pos.ne']
            dsimp only [zVal]; linarith) hsimp

/-- **Lemma 1.3(2) (`U₁` Prefix Ballot Condition)**: In `E₁` (`π 0 = 0` and `pB < cLast`),
every non-empty prefix of `[cLast + 1, N)` has strictly positive `z = x - y` sum. -/
theorem u1_prefix_pos_of_simple (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (hsum_res : (1 - a ⟨0, by omega⟩) + (1 - b ⟨0, by omega⟩) ≤ 1)
    (hdomB : ∀ r : Fin (K + t), r.val < K → 1 - b ⟨0, by omega⟩ ≤ c r)
    (hsmallB : ∀ j : Fin nB,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < b j)
    (π : Equiv.Perm (Fin (nA + nB + (K + t)))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (cLast : Fin (nA + nB + (K + t)))
    (hcLast_big : nA + nB ≤ (π cLast).val ∧ (π cLast).val < nA + nB + K)
    (hcLast_max : ∀ k : Fin (nA + nB + (K + t)),
      cLast.val < k.val → (π k).val < nA + nB ∨ nA + nB + K ≤ (π k).val)
    (hpB_lt : (π.symm ⟨nA, by omega⟩).val < cLast.val)
    (m : ℕ) (hm1 : cLast.val < m) (hm2 : m < nA + nB + (K + t))
    (hhasAB : ∃ k : Fin (nA + nB + (K + t)), cLast.val < k.val ∧ k.val ≤ m ∧
      (π k).val < nA + nB) :
    0 < ∑ k ∈ Finset.univ.filter (fun k : Fin (nA + nB + (K + t)) =>
        cLast.val < k.val ∧ k.val ≤ m),
      (((normStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps (π k)).1 -
       ((normStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps (π k)).2) := by
  let N := nA + nB + (K + t)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  set pB : Fin N := π.symm ⟨nA, by omega⟩
  have hpB_pos : 1 ≤ pB.val := by
    by_contra h0
    have hpB0 : pB = ⟨0, by omega⟩ := Fin.ext (by change pB.val = 0; omega)
    have h1 := π.apply_symm_apply ⟨nA, by omega⟩
    change π pB = ⟨nA, by omega⟩ at h1
    rw [hpB0, hπ0] at h1
    have := congrArg Fin.val h1; dsimp at this; omega
  have hcLast_ge2 : 2 ≤ cLast.val := by omega
  by_contra hle
  push Not at hle
  -- Take the SMALLEST `m₀ ∈ (cLast, N)` that has an `S_AB`-step in `(cLast, m₀]` and `z-sum ≤ 0`!
  let badSet : Finset ℕ := (Finset.Ico (cLast.val + 1) N).filter fun m' =>
    (∃ k : Fin N, cLast.val < k.val ∧ k.val ≤ m' ∧ (π k).val < nA + nB) ∧
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m'),
      ((s.steps (π k)).1 - (s.steps (π k)).2) ≤ 0
  have hbad_ne : badSet.Nonempty := ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, hm2⟩, hhasAB, hle⟩⟩
  let m₀ := badSet.min' hbad_ne
  have hm₀_mem := Finset.mem_filter.mp (Finset.min'_mem badSet hbad_ne)
  have hm₀_Ico := Finset.mem_Ico.mp hm₀_mem.1
  have hm₀_le : ∑ k ∈ Finset.univ.filter (fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀),
      ((s.steps (π k)).1 - (s.steps (π k)).2) ≤ 0 := hm₀_mem.2.2
  -- Step `m₀` MUST be a `B`-step!
  have hm₀_B : nA ≤ (π ⟨m₀, by omega⟩).val ∧ (π ⟨m₀, by omega⟩).val < nA + nB := by
    by_contra hnotB
    have hstep_ge : 0 ≤ (s.steps (π ⟨m₀, by omega⟩)).1 - (s.steps (π ⟨m₀, by omega⟩)).2 := by
      rw [normStepList_z_step]; split_ifs with h1 h2
      · exact (ha _).le
      · exfalso; exact hnotB ⟨by omega, h2⟩
      · exact le_rfl
    have hprev_le : ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
        cLast.val < k.val ∧ k.val < m₀), ((s.steps (π k)).1 - (s.steps (π k)).2) ≤ 0 := by
      have hflt : (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀) =
          insert ⟨m₀, by omega⟩
            (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val < m₀) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m₀, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun k : Fin N => cLast.val < k.val ∧ k.val < m₀) := by simp
      rw [hflt, Finset.sum_insert hnot] at hm₀_le; linarith
    have hhasPrev : ∃ k : Fin N, cLast.val < k.val ∧ k.val < m₀ ∧ (π k).val < nA + nB := by
      by_contra hno; push Not at hno
      obtain ⟨k, hk1, hk2, hkAB⟩ := hm₀_mem.2.1
      have hkeq : k = ⟨m₀, by omega⟩ := by
        by_contra hkne
        have := hno k hk1 (by have : k.val ≠ m₀ := fun h => hkne (Fin.ext h); omega)
        omega
      rw [hkeq] at hkAB
      have hAstep : 0 < (s.steps (π ⟨m₀, by omega⟩)).1 - (s.steps (π ⟨m₀, by omega⟩)).2 := by
        have hltA : (π ⟨m₀, by omega⟩).val < nA := by omega
        rw [normStepList_z_step]; simp only [hltA, ↓reduceDIte]; exact ha _
      have hrest0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
          cLast.val < k.val ∧ k.val < m₀), ((s.steps (π k)).1 - (s.steps (π k)).2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        have hgeAB := hno j hj'.1 hj'.2
        rw [normStepList_z_step]; simp only [show ¬ (π j).val < nA by omega,
          show ¬ (π j).val < nA + nB by omega, ↓reduceDIte]
      have hflt : (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀) =
          insert ⟨m₀, by omega⟩
            (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val < m₀) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m₀, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun k : Fin N => cLast.val < k.val ∧ k.val < m₀) := by simp
      rw [hflt, Finset.sum_insert hnot, hrest0, add_zero] at hm₀_le; linarith
    have hm1_gt : cLast.val + 1 ≤ m₀ - 1 := by
      obtain ⟨k, hk1, hk2, _⟩ := hhasPrev; omega
    have hmem1 : m₀ - 1 ∈ badSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1_gt, by omega⟩, ?_, ?_⟩
      · obtain ⟨k, hk1, hk2, hkAB⟩ := hhasPrev; exact ⟨k, hk1, by omega, hkAB⟩
      · have heq : (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀ - 1) =
            (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val < m₀) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]; exact hprev_le
    have := Finset.min'_le badSet (m₀ - 1) hmem1; omega
  -- Helper: `y(P_k) - y(R)` (`R = waypoint π (cLast + 1)`) satisfies `0 < y(P_k) - y(R) ≤ cLast`.
  let R := s.waypoint π (cLast.val + 1)
  let zVal (k : ℕ) : ℝ := (s.waypoint π k).1 - (s.waypoint π k).2
  have hcLast_step : s.steps (π cLast) =
      (-c ⟨(π cLast).val - (nA + nB), by omega⟩, -c ⟨(π cLast).val - (nA + nB), by omega⟩) := by
    simp only [s, normStepList, show ¬ (π cLast).val < nA by omega,
      show ¬ (π cLast).val < nA + nB by omega, ↓reduceDIte]
  have hcLast_val : 1 - b ⟨0, by omega⟩ ≤ c ⟨(π cLast).val - (nA + nB), by omega⟩ :=
    hdomB ⟨(π cLast).val - (nA + nB), by omega⟩ (by dsimp; omega)
  have hcLast_pos : 0 < c ⟨(π cLast).val - (nA + nB), by omega⟩ := hc _
  have hR_eq : R = s.waypoint π cLast.val + s.steps (π cLast) := by
    have h := waypoint_sub_eq_sum s π (show cLast.val ≤ cLast.val + 1 by omega)
    have hflt : (Finset.univ.filter fun i : Fin N => cLast.val ≤ i.val ∧ i.val < cLast.val + 1) =
        {cLast} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton] at h
    ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢ <;> linarith
  have hdy_bounds : ∀ k : ℕ, m₀ + 1 ≤ k → k ≤ N →
      0 < (s.waypoint π k).2 - R.2 ∧
      (s.waypoint π k).2 - R.2 ≤ c ⟨(π cLast).val - (nA + nB), by omega⟩ := by
    intro k hk1 hk2
    have hdiff := congrArg Prod.snd (waypoint_sub_eq_sum s π (show cLast.val + 1 ≤ k by omega))
    simp only [Prod.snd_sub, Prod.snd_sum] at hdiff
    let I : Finset (Fin N) := Finset.univ.filter fun j => cLast.val + 1 ≤ j.val ∧ j.val < k
    let S := I.image π
    let SAB := S.filter fun j => j.val < nA + nB
    let SC := S.filter fun j => nA + nB ≤ j.val
    have hsplit : ∑ j ∈ I, (s.steps (π j)).2 =
        (∑ j ∈ SAB, (s.steps j).2) + (∑ j ∈ SC, (s.steps j).2) := by
      rw [← Finset.sum_image (f := fun j => (s.steps j).2) (g := π)
        (fun _ _ _ _ h => π.injective h)]
      have hpart : S = SAB ∪ SC := by
        ext j; simp only [SAB, SC, Finset.mem_union, Finset.mem_filter]
        by_cases h : j.val < nA + nB <;> simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
      have hdisj : Disjoint SAB SC := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [SAB, SC, Finset.mem_filter] at h1 h2; omega
      change ∑ x ∈ S, _ = _
      rw [hpart, Finset.sum_union hdisj]
    have hAB_le : ∑ j ∈ SAB, (s.steps j).2 ≤ 1 - b ⟨0, by omega⟩ :=
      (sum_y_nonB0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnB SAB
        (fun j hj hB => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          have hiB : i = pB := by
            apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext hB
          have := (Finset.mem_filter.mp hi).2.1; rw [hiB] at this; omega)
        (fun j hj => (Finset.mem_filter.mp hj).2)).2
    have hSC_nonpos : ∑ j ∈ SC, (s.steps j).2 ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
        ↓reduceDIte]
      linarith [hc ⟨j.val - (nA + nB), by omega⟩]
    have hAB_ge : b ⟨(π ⟨m₀, by omega⟩).val - nA, by omega⟩ ≤ ∑ j ∈ SAB, (s.steps j).2 := by
      have hmem : π ⟨m₀, by omega⟩ ∈ SAB := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem π (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hm₀_Ico.1, by dsimp only; omega⟩),
          hm₀_B.2⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hstep : (s.steps (π ⟨m₀, by omega⟩)).2 =
          b ⟨(π ⟨m₀, by omega⟩).val - nA, by omega⟩ := by
        simp only [s, normStepList, show ¬ (π ⟨m₀, by omega⟩).val < nA by omega,
          hm₀_B.2, ↓reduceDIte]
      have hrest : 0 ≤ ∑ j ∈ SAB.erase (π ⟨m₀, by omega⟩), (s.steps j).2 := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hj' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        simp only [s, normStepList, hj', ↓reduceDIte]
        split_ifs with h1
        · exact le_rfl
        · exact (hb _).le
      linarith
    have hSC_ge : -(∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r) ≤
        ∑ j ∈ SC, (s.steps j).2 := by
      have hSC_small : SC = S.filter (fun j => nA + nB + K ≤ j.val) := by
        ext j; simp only [SC, Finset.mem_filter]
        constructor
        · rintro ⟨hjS, hjC⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjS
          have hi' := (Finset.mem_filter.mp hi).2
          have := hcLast_max i (by omega)
          exact ⟨hjS, by omega⟩
        · rintro ⟨hjS, hjC⟩; exact ⟨hjS, by omega⟩
      have heq : ∑ j ∈ SC, (s.steps j).2 =
          -(∑ j ∈ S.filter (fun j => nA + nB + K ≤ j.val), c ⟨j.val - (nA + nB), by omega⟩) := by
        rw [hSC_small, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [s, normStepList, show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
          ↓reduceDIte]
      rw [heq]; linarith [sum_Csmall_le hK hc S]
    have hsm := hsmallB ⟨(π ⟨m₀, by omega⟩).val - nA, by omega⟩
    constructor <;> linarith
  -- Split on Case A (`0 ≤ zVal (cLast + 1)`) vs Case B (`zVal (cLast + 1) < 0`)!
  by_cases hcase : 0 ≤ zVal (cLast.val + 1)
  · -- **Case A**: `C_last` crosses horizontal edge `A₀` (position `0`) at `y = 0`!
    have hdy := hdy_bounds N (by omega) le_rfl
    rw [waypoint_end_eq_zero] at hdy
    simp only [Prod.snd_zero, zero_sub] at hdy
    have hp0_step : s.steps (π ⟨0, by omega⟩) = (a ⟨0, by omega⟩, 0) := by
      rw [hπ0]; simp [s, normStepList, show (0 : ℕ) < nA by omega]
    -- Check `zVal (cLast + 1) ≤ Δ_B ≤ a 0`:
    have hz_upper : zVal (cLast.val + 1) ≤ 1 - b ⟨0, by omega⟩ := by
      have hsub := waypoint_sub_eq_sum s π (show cLast.val + 1 ≤ N by omega)
      rw [waypoint_end_eq_zero, zero_sub] at hsub
      have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum] at hx hy
      have h1 : zVal (cLast.val + 1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => cLast.val + 1 ≤ j.val ∧ j.val < N),
            ((s.steps (π j)).2 - (s.steps (π j)).1) := by
        rw [Finset.sum_sub_distrib]; dsimp only [zVal]; linarith
      rw [h1]
      let I : Finset (Fin N) :=
        Finset.univ.filter fun j => cLast.val + 1 ≤ j.val ∧ j.val < N
      let SAB := (I.image π).filter fun j => j.val < nA + nB
      have hle_y : ∑ j ∈ I, ((s.steps (π j)).2 - (s.steps (π j)).1) ≤
          ∑ j ∈ SAB, (s.steps j).2 := by
        rw [← Finset.sum_image (f := fun j => (s.steps j).2 - (s.steps j).1) (g := π)
          (fun _ _ _ _ h => π.injective h)]
        have hpart : I.image π = SAB ∪ (I.image π).filter (fun j => nA + nB ≤ j.val) := by
          ext j; simp only [SAB, Finset.mem_union, Finset.mem_filter]
          by_cases h : j.val < nA + nB <;>
            simp [h, show nA + nB ≤ j.val ↔ ¬ j.val < nA + nB by omega]
        have hdisj : Disjoint SAB ((I.image π).filter fun j => nA + nB ≤ j.val) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [SAB, Finset.mem_filter] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hC0 : ∑ j ∈ (I.image π).filter (fun j => nA + nB ≤ j.val),
            ((s.steps j).2 - (s.steps j).1) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have := normStepList_z_step (a := a) (b := b) (c := c) (ha := ha) (hb := hb) (hc := hc)
            (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum) j
          simp only [show ¬ j.val < nA by omega, show ¬ j.val < nA + nB by omega,
            ↓reduceDIte] at this
          linarith
        rw [hC0, add_zero]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [s, normStepList, hj', ↓reduceDIte]
        split_ifs with h1
        · linarith [ha ⟨j.val, h1⟩]
        · linarith
      have hAB_le : ∑ j ∈ SAB, (s.steps j).2 ≤ 1 - b ⟨0, by omega⟩ :=
        (sum_y_nonB0_nonC_le a b c ha hb hc ha_sum hb_sum hc_sum hnB SAB
          (fun j hj hB => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
            have hiB : i = pB := by
              apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext hB
            have := (Finset.mem_filter.mp hi).2.1; rw [hiB] at this; omega)
          (fun j hj => (Finset.mem_filter.mp hj).2)).2
      linarith
    have ha0_pos : 0 < a ⟨0, by omega⟩ := ha _
    let uA : ℝ := zVal (cLast.val + 1) / a ⟨0, by omega⟩
    let uC : ℝ := 1 + R.2 / c ⟨(π cLast).val - (nA + nB), by omega⟩
    have huA_Icc : uA ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hcase ha0_pos.le, (div_le_one ha0_pos).mpr (by linarith)⟩
    have huC_Icc : uC ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : -R.2 / c ⟨(π cLast).val - (nA + nB), by omega⟩ ≤ 1 :=
        (div_le_one hcLast_pos).mpr hdy.2
      have h2 : 0 < -R.2 / c ⟨(π cLast).val - (nA + nB), by omega⟩ := div_pos hdy.1 hcLast_pos
      refine ⟨by dsimp only [uC]; rw [neg_div] at h1; linarith,
              by dsimp only [uC]; rw [neg_div] at h2; linarith⟩
    refine not_simple_of_edge_meet (by omega) s π ⟨0, by omega⟩ cLast uA uC huA_Icc huC_Icc
      (by have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
          simp only [Nat.cast_zero, zero_add]; linarith [huA_Icc.2])
      (by have : (cLast.val : ℝ) + 1 < (N : ℝ) := by
            exact_mod_cast (show cLast.val + 1 < N by omega)
          linarith [huC_Icc.2])
      (by have : (2 : ℝ) ≤ (cLast.val : ℝ) := by exact_mod_cast hcLast_ge2
          simp only [Nat.cast_zero, zero_add]; linarith [huA_Icc.2, huC_Icc.1])
      (by rw [s.waypoint_zero, hp0_step, hcLast_step]
          have hRx := congrArg Prod.fst hR_eq; have hRy := congrArg Prod.snd hR_eq
          simp only [Prod.fst_add, Prod.snd_add, hcLast_step] at hRx hRy
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add, mul_neg, uA, uC]
            rw [div_mul_cancel₀ _ ha0_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ hcLast_pos.ne']
            dsimp only [zVal]; linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add, mul_zero, mul_neg, uC]
            rw [add_mul, one_mul, div_mul_cancel₀ _ hcLast_pos.ne']; linarith) hsimp
  · -- **Case B**: `zVal (cLast + 1) < 0`, `zVal (m₀ + 1) ≤ zVal (cLast + 1)`, `zVal N = 0`.
    push Not at hcase
    have hzm₀ : zVal (m₀ + 1) ≤ zVal (cLast.val + 1) := by
      have hsub := waypoint_sub_eq_sum s π (show cLast.val + 1 ≤ m₀ + 1 by omega)
      have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum] at hx hy
      have hflt : (Finset.univ.filter fun k : Fin N => cLast.val + 1 ≤ k.val ∧ k.val < m₀ + 1) =
          (Finset.univ.filter fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hflt] at hx hy
      have : zVal (m₀ + 1) - zVal (cLast.val + 1) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => cLast.val < k.val ∧ k.val ≤ m₀),
            ((s.steps (π k)).1 - (s.steps (π k)).2) := by
        rw [Finset.sum_sub_distrib]; dsimp only [zVal]; linarith
      linarith
    have hzN : zVal N = 0 := by dsimp only [zVal]; rw [waypoint_end_eq_zero]; simp
    -- Let `k₀` be the SMALLEST `k ∈ [m₀ + 1, N)` with `zVal (cLast + 1) < zVal (k + 1)`!
    let crossSet : Finset ℕ := (Finset.Ico (m₀ + 1) N).filter fun k =>
      zVal (cLast.val + 1) < zVal (k + 1)
    have hcross_ne : crossSet.Nonempty := by
      have hltN : m₀ + 1 < N := by
        by_contra hge
        have heq : m₀ + 1 = N := by omega
        rw [heq, hzN] at hzm₀; linarith
      exact ⟨N - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
          rw [show N - 1 + 1 = N by omega, hzN]; exact hcase⟩⟩
    let k₀ := crossSet.min' hcross_ne
    have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem crossSet hcross_ne)
    have hk₀_Ico := Finset.mem_Ico.mp hk₀_mem.1
    have hk₀_next_gt : zVal (cLast.val + 1) < zVal (k₀ + 1) := hk₀_mem.2
    have hk₀_le : zVal k₀ ≤ zVal (cLast.val + 1) := by
      by_cases hfirst : k₀ = m₀ + 1
      · rw [hfirst]; exact hzm₀
      · by_contra hgt; push Not at hgt
        have hmem1 : k₀ - 1 ∈ crossSet := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
            rw [show k₀ - 1 + 1 = k₀ by omega]; exact hgt⟩
        have := Finset.min'_le crossSet (k₀ - 1) hmem1; omega
    -- Step `k₀` increases `z`, so it MUST be an `A`-step!
    have hwp_k₀1 : s.waypoint π (k₀ + 1) = s.waypoint π k₀ + s.steps (π ⟨k₀, by omega⟩) := by
      have h := waypoint_sub_eq_sum s π (show k₀ ≤ k₀ + 1 by omega)
      have hflt : (Finset.univ.filter fun i : Fin N => k₀ ≤ i.val ∧ i.val < k₀ + 1) =
          {⟨k₀, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_singleton] at h
      ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢ <;> linarith
    have hstep_z_pos : 0 < (s.steps (π ⟨k₀, by omega⟩)).1 - (s.steps (π ⟨k₀, by omega⟩)).2 := by
      have hx := congrArg Prod.fst hwp_k₀1; have hy := congrArg Prod.snd hwp_k₀1
      simp only [Prod.fst_add, Prod.snd_add] at hx hy
      dsimp only [zVal] at hk₀_le hk₀_next_gt; linarith
    have hk₀_A : (π ⟨k₀, by omega⟩).val < nA := by
      rw [normStepList_z_step] at hstep_z_pos
      split_ifs at hstep_z_pos with h1 h2
      · exact h1
      · linarith [hb ⟨(π ⟨k₀, by omega⟩).val - nA, by omega⟩]
      · linarith
    have hk₀_step : s.steps (π ⟨k₀, by omega⟩) = (a ⟨(π ⟨k₀, by omega⟩).val, hk₀_A⟩, 0) := by
      simp only [s, normStepList, hk₀_A, ↓reduceDIte]
    have hak_pos : 0 < a ⟨(π ⟨k₀, by omega⟩).val, hk₀_A⟩ := ha _
    have hdy := hdy_bounds k₀ hk₀_Ico.1 (le_of_lt hk₀_Ico.2)
    -- Edge `k₀` (horizontal `A`-step) intersects edge `cLast` (`C_big`) at `y = y(P_{k₀})`!
    let uA : ℝ := (zVal (cLast.val + 1) - zVal k₀) / a ⟨(π ⟨k₀, by omega⟩).val, hk₀_A⟩
    let uC : ℝ := 1 - ((s.waypoint π k₀).2 - R.2) / c ⟨(π cLast).val - (nA + nB), by omega⟩
    have huA_Icc : uA ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) hak_pos.le, (div_le_one hak_pos).mpr ?_⟩
      have hx := congrArg Prod.fst hwp_k₀1; have hy := congrArg Prod.snd hwp_k₀1
      simp only [Prod.fst_add, Prod.snd_add, hk₀_step, add_zero] at hx hy
      dsimp only [zVal] at hk₀_next_gt ⊢; linarith
    have huA_lt1 : uA < 1 := by
      refine (div_lt_one hak_pos).mpr ?_
      have hx := congrArg Prod.fst hwp_k₀1; have hy := congrArg Prod.snd hwp_k₀1
      simp only [Prod.fst_add, Prod.snd_add, hk₀_step, add_zero] at hx hy
      dsimp only [zVal] at hk₀_next_gt ⊢; linarith
    have huC_Icc : uC ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : ((s.waypoint π k₀).2 - R.2) / c ⟨(π cLast).val - (nA + nB), by omega⟩ ≤ 1 :=
        (div_le_one hcLast_pos).mpr hdy.2
      have h2 : 0 < ((s.waypoint π k₀).2 - R.2) / c ⟨(π cLast).val - (nA + nB), by omega⟩ :=
        div_pos hdy.1 hcLast_pos
      exact ⟨by dsimp only [uC]; linarith, by dsimp only [uC]; linarith⟩
    refine not_simple_of_edge_meet (by omega) s π cLast ⟨k₀, by omega⟩ uC uA huC_Icc huA_Icc
      (by have : (cLast.val : ℝ) + 1 < (N : ℝ) := by
            exact_mod_cast (show cLast.val + 1 < N by omega)
          linarith [huC_Icc.2])
      (by have : (k₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ N by omega)
          linarith)
      (by have : (cLast.val : ℝ) + 1 < (k₀ : ℝ) := by
            exact_mod_cast (show cLast.val + 1 < k₀ by omega)
          linarith [huC_Icc.2, huA_Icc.1])
      (by rw [hk₀_step, hcLast_step]
          have hRx := congrArg Prod.fst hR_eq; have hRy := congrArg Prod.snd hR_eq
          simp only [Prod.fst_add, Prod.snd_add, hcLast_step] at hRx hRy
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_neg, uA, uC]
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hcLast_pos.ne', div_mul_cancel₀ _ hak_pos.ne']
            dsimp only [zVal]; linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, mul_neg, uC]
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hcLast_pos.ne']; linarith) hsimp

end Geometry


/-! ### Section 3: Assembly of the Normalized Multi-Tiny-`C` Exact `2 / (n - 1)` Theorem -/

section Assembly

open DominantPairThreeRay

private def firstABSlotExt {a : ℕ} (isA : Fin a → Bool) (k : ℕ) : Bool :=
  if h0 : k = 0 then true
  else if h : k ≤ a then isA ⟨k - 1, by omega⟩
  else false

private def firstABSlotSet {a : ℕ} (isA : Fin a → Bool) : Finset ℕ :=
  (Finset.range (a + 1)).filter fun j =>
    firstABSlotExt isA j = true ∧ firstABSlotExt isA (j + 1) = false

private lemma firstABSlotSet_nonempty {a : ℕ} (isA : Fin a → Bool) :
    (firstABSlotSet isA).Nonempty := by
  let F := (Finset.range (a + 2)).filter fun m => firstABSlotExt isA m = false
  have hFne : F.Nonempty := ⟨a + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by dsimp only [firstABSlotExt]; simp⟩⟩
  let m := F.min' hFne
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem F hFne)
  have hm_lt := Finset.mem_range.mp hm_mem.1
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hfalse : firstABSlotExt isA m = false := hm_mem.2
    rw [hm0] at hfalse
    simp [firstABSlotExt] at hfalse
  have hprev : firstABSlotExt isA (m - 1) = true := by
    by_contra hnt
    have hff : firstABSlotExt isA (m - 1) = false := by
      cases h : firstABSlotExt isA (m - 1) <;> simp_all
    have hmem : m - 1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hff⟩
    have := Finset.min'_le F (m - 1) hmem; omega
  exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev, by
    rw [show m - 1 + 1 = m by omega]; exact hm_mem.2⟩⟩

/-- For a Boolean sequence `isA : Fin a → Bool`, the canonical first `A → B` transition slot in
`(true, isA 0, ..., isA (a - 1), false)` as an element of `Fin (a + 1)`. -/
private def firstABSlot {a : ℕ} (isA : Fin a → Bool) : Fin (a + 1) :=
  ⟨(firstABSlotSet isA).min' (firstABSlotSet_nonempty isA),
    Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.min'_mem (firstABSlotSet isA) (firstABSlotSet_nonempty isA))).1⟩

private lemma firstABSlot_spec {a : ℕ} (isA : Fin a → Bool) :
    let j := (firstABSlot isA).val
    (∀ h : 1 ≤ j, isA ⟨j - 1, by have := (firstABSlot isA).isLt; omega⟩ = true) ∧
    (∀ h : j < a, isA ⟨j, h⟩ = false) := by
  dsimp only [firstABSlot]
  have hmem := Finset.mem_filter.mp
    (Finset.min'_mem (firstABSlotSet isA) (firstABSlotSet_nonempty isA))
  have hlt := Finset.mem_range.mp hmem.1
  constructor
  · intro h1
    have ht := hmem.2.1
    dsimp only [firstABSlotExt] at ht
    have hne0 : (firstABSlotSet isA).min' (firstABSlotSet_nonempty isA) ≠ 0 := by omega
    have hle : (firstABSlotSet isA).min' (firstABSlotSet_nonempty isA) ≤ a := by omega
    simp only [hne0, ↓reduceDIte, hle] at ht
    exact ht
  · intro h2
    have hf := hmem.2.2
    dsimp only [firstABSlotExt] at hf
    have hne0 : (firstABSlotSet isA).min' (firstABSlotSet_nonempty isA) + 1 ≠ 0 := by omega
    have hle : (firstABSlotSet isA).min' (firstABSlotSet_nonempty isA) + 1 ≤ a := by omega
    simp only [hne0, ↓reduceDIte, hle, Nat.add_sub_cancel] at hf
    exact hf

/-- Order-preserving embedding `Fin m ↪ Fin n` for `m ≤ n`. -/
private def finCastLE {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h' => Fin.ext (by simpa using congrArg Fin.val h')⟩

private lemma finCastLE_val {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (finCastLE h i).val = i.val := rfl

private lemma cyclicShift_pow_zero {N : ℕ} (hN : 0 < N) (k : Fin N) :
    ((cyclicShift N) ^ k.val) ⟨0, hN⟩ = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hstep : ∀ d : ℕ, ((cyclicShift (m + 1)) ^ d) ⟨0, hN⟩ =
      ⟨d % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicShift_apply]
      ext
      have h1 : (1 : Fin (m + 1)).val = 1 % (m + 1) := Fin.val_one' (m + 1)
      rw [Fin.val_add, h1]; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  ext; rw [hstep k.val]; exact Nat.mod_eq_of_lt k.isLt

/-- Index of non-dominant `A' ∪ B'` steps in `Fin (nA + nB + (K + t))`. -/
private def sabIdx {nA nB K t : ℕ} (i : Fin ((nA - 1) + (nB - 1))) :
    Fin (nA + nB + (K + t)) :=
  if h : i.val < nA - 1 then ⟨1 + i.val, by omega⟩
  else ⟨nA + 1 + (i.val - (nA - 1)), by omega⟩

private lemma sabIdx_val_lt {nA nB K t : ℕ} (i : Fin ((nA - 1) + (nB - 1))) :
    (sabIdx (K := K) (t := t) i).val < nA + nB := by
  dsimp only [sabIdx]; split_ifs <;> dsimp only <;> omega

private lemma sabIdx_injective {nA nB K t : ℕ} :
    Function.Injective (sabIdx (nA := nA) (nB := nB) (K := K) (t := t)) := by
  intro i j h
  have hv := congrArg Fin.val h; dsimp only [sabIdx] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

/-- Index of `C_small` steps in `Fin (nA + nB + (K + t))`. -/
private def cSmallIdx {nA nB K t : ℕ} (j : Fin t) : Fin (nA + nB + (K + t)) :=
  ⟨nA + nB + K + j.val, by omega⟩

private lemma cSmallIdx_injective {nA nB K t : ℕ} :
    Function.Injective (cSmallIdx (nA := nA) (nB := nB) (K := K) (t := t)) := by
  intro i j h
  have hv := congrArg Fin.val h; dsimp only [cSmallIdx] at hv; ext; omega

/-- Index of `C_big` steps in `Fin (nA + nB + (K + t))`. -/
private def cBigIdx {nA nB K t : ℕ} (k : Fin K) : Fin (nA + nB + (K + t)) :=
  ⟨nA + nB + k.val, by omega⟩

/-- Arc-1 value embedding `Fin (a1 + q) ↪ Fin (nA + nB + (K + t))`. -/
private def arc1Emb {nA nB K t a1 q : ℕ}
    (S₁ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₁ : Finset (Fin t))
    (hS₁ : S₁.card = a1) (hT₁ : T₁.card = q) :
    Fin (a1 + q) ↪ Fin (nA + nB + (K + t)) :=
  let fn (x : Fin (a1 + q)) : Fin (nA + nB + (K + t)) :=
    if hx : x.val < a1 then sabIdx (S₁.orderEmbOfFin hS₁ ⟨x.val, hx⟩)
    else cSmallIdx (T₁.orderEmbOfFin hT₁ ⟨x.val - a1, by omega⟩)
  ⟨fn, fun x y h => by
    have hv : (fn x).val = (fn y).val := congrArg Fin.val h
    dsimp only [fn] at hv
    split_ifs at hv with hx hy hy
    · have h1 := sabIdx_injective (Fin.ext hv)
      have h2 := congrArg Fin.val ((S₁.orderEmbOfFin hS₁).injective h1)
      ext; simpa using h2
    · have := sabIdx_val_lt (K := K) (t := t) (S₁.orderEmbOfFin hS₁ ⟨x.val, hx⟩)
      dsimp only [cSmallIdx] at hv; omega
    · have := sabIdx_val_lt (K := K) (t := t) (S₁.orderEmbOfFin hS₁ ⟨y.val, hy⟩)
      dsimp only [cSmallIdx] at hv; omega
    · have h1 := cSmallIdx_injective (Fin.ext hv)
      have h2 := congrArg Fin.val ((T₁.orderEmbOfFin hT₁).injective h1)
      dsimp only at h2; ext; omega⟩

private lemma arc1Emb_apply {nA nB K t a1 q : ℕ}
    (S₁ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₁ : Finset (Fin t))
    (hS₁ : S₁.card = a1) (hT₁ : T₁.card = q) (x : Fin (a1 + q)) :
    arc1Emb (nA := nA) (nB := nB) (K := K) (t := t) S₁ T₁ hS₁ hT₁ x =
      if hx : x.val < a1 then sabIdx (S₁.orderEmbOfFin hS₁ ⟨x.val, hx⟩)
      else cSmallIdx (T₁.orderEmbOfFin hT₁ ⟨x.val - a1, by omega⟩) := rfl

/-- Arc-2 value embedding `Fin (r + K + s2) ↪ Fin (nA + nB + (K + t))`. -/
private def arc2Emb {nA nB K t r s2 : ℕ}
    (S₂ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₂ : Finset (Fin t))
    (hS₂ : S₂.card = r) (hT₂ : T₂.card = s2) :
    Fin (r + K + s2) ↪ Fin (nA + nB + (K + t)) :=
  let fn (x : Fin (r + K + s2)) : Fin (nA + nB + (K + t)) :=
    if hx1 : x.val < r then sabIdx (S₂.orderEmbOfFin hS₂ ⟨x.val, hx1⟩)
    else if hx2 : x.val < r + K then cBigIdx ⟨x.val - r, by omega⟩
    else cSmallIdx (T₂.orderEmbOfFin hT₂ ⟨x.val - (r + K), by omega⟩)
  ⟨fn, fun x y h => by
    have hv : (fn x).val = (fn y).val := congrArg Fin.val h
    dsimp only [fn] at hv
    split_ifs at hv with hx1 hx2 hy1 hy2 hy1 hy2 hy1 hy2
    · have h1 := sabIdx_injective (Fin.ext hv)
      have h2 := congrArg Fin.val ((S₂.orderEmbOfFin hS₂).injective h1)
      ext; simpa using h2
    · have := sabIdx_val_lt (K := K) (t := t) (S₂.orderEmbOfFin hS₂ ⟨x.val, hx1⟩)
      dsimp only [cBigIdx] at hv; omega
    · have := sabIdx_val_lt (K := K) (t := t) (S₂.orderEmbOfFin hS₂ ⟨x.val, hx1⟩)
      dsimp only [cSmallIdx] at hv; omega
    · have := sabIdx_val_lt (K := K) (t := t) (S₂.orderEmbOfFin hS₂ ⟨y.val, hy1⟩)
      dsimp only [cBigIdx] at hv; omega
    · dsimp only [cBigIdx] at hv; ext; omega
    · dsimp only [cBigIdx, cSmallIdx] at hv; omega
    · have := sabIdx_val_lt (K := K) (t := t) (S₂.orderEmbOfFin hS₂ ⟨y.val, hy1⟩)
      dsimp only [cSmallIdx] at hv; omega
    · dsimp only [cBigIdx, cSmallIdx] at hv; omega
    · have h1 := cSmallIdx_injective (Fin.ext hv)
      have h2 := congrArg Fin.val ((T₂.orderEmbOfFin hT₂).injective h1)
      dsimp only at h2; ext; omega⟩

private lemma arc2Emb_apply {nA nB K t r s2 : ℕ}
    (S₂ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₂ : Finset (Fin t))
    (hS₂ : S₂.card = r) (hT₂ : T₂.card = s2) (x : Fin (r + K + s2)) :
    arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hS₂ hT₂ x =
      if hx1 : x.val < r then sabIdx (S₂.orderEmbOfFin hS₂ ⟨x.val, hx1⟩)
      else if hx2 : x.val < r + K then cBigIdx ⟨x.val - r, by omega⟩
      else cSmallIdx (T₂.orderEmbOfFin hT₂ ⟨x.val - (r + K), by omega⟩) := rfl

/-- Arc-1 validity from Lemma 1.2 (`not_simple_of_A_CsmallRun_B`). -/
private lemma fiber_arc1Valid {nA nB K t a1 q : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin (K + t) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hsmallA : ∀ i : Fin nA,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < a i)
    (hsmallB : ∀ j : Fin nB,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < b j)
    (S₁ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₁ : Finset (Fin t))
    (hS₁ : S₁.card = a1) (hT₁ : T₁.card = q)
    (ha1q : 1 + a1 + q < nA + nB + (K + t))
    (π : Equiv.Perm (Fin (nA + nB + (K + t))))
    (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hπ_pB : π ⟨1 + a1 + q, ha1q⟩ = ⟨nA, by omega⟩)
    (hsimp : (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (hval1_at : ∀ j : Fin (a1 + q),
      π ⟨1 + j.val, by omega⟩ =
        arc1Emb (nA := nA) (nB := nB) (K := K) (t := t) S₁ T₁ hS₁ hT₁
          (relPermOfValues π (arc1Emb S₁ T₁ hS₁ hT₁) j)) :
    let isA1 (i : Fin a1) : Bool := decide ((S₁.orderEmbOfFin hS₁ i).val < nA - 1)
    let forb1 (τ : Equiv.Perm (Fin a1)) : Fin (a1 + 1) := firstABSlot (fun j => isA1 (τ j))
    Arc1Valid (b := q) forb1
      (relPermOfValues π (arc1Emb (nA := nA) (nB := nB) (K := K) (t := t) S₁ T₁ hS₁ hT₁)) := by
  classical
  dsimp only
  let N := nA + nB + (K + t)
  let eArc1 := arc1Emb (nA := nA) (nB := nB) (K := K) (t := t) S₁ T₁ hS₁ hT₁
  let isA1 (i : Fin a1) : Bool := decide ((S₁.orderEmbOfFin hS₁ i).val < nA - 1)
  let forb1 (τ : Equiv.Perm (Fin a1)) : Fin (a1 + 1) := firstABSlot (fun j => isA1 (τ j))
  set σ₁ := relPermOfValues π eArc1
  let eA1 : Fin a1 ↪ Fin (a1 + q) := finCastLE (by omega)
  by_cases ha1 : a1 = 0
  · simp only [Arc1Valid, ha1, ↓reduceDIte]
    by_contra hq0
    exact not_simple_of_A_CsmallRun_B (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
      (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
      hnA hnB hK hsmallA hsmallB π ⟨0, by omega⟩ ⟨1 + a1 + q, ha1q⟩
      (by dsimp; omega) (by rw [hπ0]; dsimp; omega) (by rw [hπ_pB]; dsimp; omega)
      (fun k hk1 hk2 => by
        dsimp only at hk1 hk2
        have hkv := hval1_at ⟨k.val - 1, by omega⟩
        have hk' : (⟨1 + (k.val - 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
        rw [hk'] at hkv; rw [hkv, arc1Emb_apply]
        simp only [ha1, Nat.not_lt_zero, ↓reduceDIte, cSmallIdx]; omega) hsimp
  · simp only [Arc1Valid, ha1, ↓reduceDIte]
    set τ := relPermOfValues σ₁ eA1
    set j₀ := (forb1 τ).val
    have hspec := firstABSlot_spec (fun j => isA1 (τ j))
    have hpos_eA : ∀ j : Fin a1,
        π ⟨1 + (σ₁.symm (eA1 (τ j))).val, by omega⟩ =
          sabIdx (S₁.orderEmbOfFin hS₁ (τ j)) := fun j => by
      rw [hval1_at (σ₁.symm (eA1 (τ j))), σ₁.apply_symm_apply, arc1Emb_apply]
      simp only [eA1, finCastLE_val, (τ j).isLt, ↓reduceDIte]
    have hCsmall_of_ge : ∀ (k : Fin N) (hk1 : 1 ≤ k.val) (hk2 : k.val < 1 + a1 + q),
        a1 ≤ (σ₁ ⟨k.val - 1, by omega⟩).val → nA + nB + K ≤ (π k).val := by
      intro k hk1 hk2 hge
      have hkv := hval1_at ⟨k.val - 1, by omega⟩
      have hk' : (⟨1 + (k.val - 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      rw [hk'] at hkv; rw [hkv, arc1Emb_apply]
      simp only [show ¬ (σ₁ ⟨k.val - 1, by omega⟩).val < a1 by omega,
        ↓reduceDIte, cSmallIdx]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hj0
      change j₀ = 0 at hj0
      by_contra hge; push Not at hge
      have hB0 : isA1 (τ ⟨0, by omega⟩) = false := by
        have := hspec.2 (show j₀ < a1 by omega)
        have hfin : (⟨j₀, by omega⟩ : Fin a1) = ⟨0, by omega⟩ := Fin.ext hj0
        rwa [hfin] at this
      set p0 := (σ₁.symm (eA1 (τ ⟨0, by omega⟩))).val
      have hp0_pos : 1 ≤ p0 := by
        by_contra h0
        have : σ₁.symm (eA1 (τ ⟨0, by omega⟩)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 := σ₁.apply_symm_apply (eA1 (τ ⟨0, by omega⟩))
        rw [this] at h1; rw [h1] at hge; simp only [eA1, finCastLE_val] at hge; omega
      have hB_step : nA ≤ (π ⟨1 + p0, by omega⟩).val ∧ (π ⟨1 + p0, by omega⟩).val < nA + nB := by
        rw [hpos_eA ⟨0, by omega⟩]; simp only [isA1, decide_eq_false_iff_not] at hB0
        dsimp only [sabIdx]; simp only [hB0, ↓reduceDIte]; omega
      exact not_simple_of_A_CsmallRun_B (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
        (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
        hnA hnB hK hsmallA hsmallB π ⟨0, by omega⟩ ⟨1 + p0, by omega⟩
        (by dsimp; omega) (by rw [hπ0]; dsimp; omega) hB_step
        (fun k hk1 hk2 => hCsmall_of_ge k (by dsimp at hk1; omega) (by dsimp at hk2; omega) (by
          by_contra hlt; push Not at hlt
          let i : Fin a1 := ⟨(σ₁ ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩).val, hlt⟩
          have hle : (σ₁.symm (eA1 (τ ⟨0, by omega⟩))).val ≤
              (σ₁.symm (eA1 (τ (τ.symm i)))).val :=
            (relPermOfValues_strictMono σ₁ eA1).monotone (Fin.le_def.mpr (Nat.zero_le _))
          rw [τ.apply_symm_apply] at hle
          have heq : σ₁.symm (eA1 i) = ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩ := by
            apply σ₁.injective; ext; rw [σ₁.apply_symm_apply]; rfl
          rw [heq] at hle; dsimp only at hle hk2; dsimp only [p0] at hk2; omega)) hsimp
    · intro hja
      change j₀ = a1 at hja
      by_contra hge; push Not at hge
      have hA_last : isA1 (τ ⟨a1 - 1, by omega⟩) = true := by
        have := hspec.1 (show 1 ≤ j₀ by omega)
        have hfin : (⟨j₀ - 1, by have := (forb1 τ).isLt; omega⟩ : Fin a1) =
            ⟨a1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin] at this
      set pL := (σ₁.symm (eA1 (τ ⟨a1 - 1, by omega⟩))).val
      have hpL_lt : pL < a1 + q - 1 := by
        by_contra hlast
        have hlt := (σ₁.symm (eA1 (τ ⟨a1 - 1, by omega⟩))).isLt
        have : σ₁.symm (eA1 (τ ⟨a1 - 1, by omega⟩)) = ⟨a1 + q - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h1 := σ₁.apply_symm_apply (eA1 (τ ⟨a1 - 1, by omega⟩))
        rw [this] at h1; rw [h1] at hge; simp only [eA1, finCastLE_val] at hge; omega
      have hA_step : (π ⟨1 + pL, by omega⟩).val < nA := by
        rw [hpos_eA ⟨a1 - 1, by omega⟩]; simp only [isA1, decide_eq_true_eq] at hA_last
        dsimp only [sabIdx]; simp only [hA_last, ↓reduceDIte]; omega
      exact not_simple_of_A_CsmallRun_B (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
        (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
        hnA hnB hK hsmallA hsmallB π ⟨1 + pL, by omega⟩ ⟨1 + a1 + q, ha1q⟩
        (by dsimp; omega) hA_step (by rw [hπ_pB]; dsimp; omega)
        (fun k hk1 hk2 => hCsmall_of_ge k (by dsimp at hk1; omega) (by dsimp at hk2; omega) (by
          by_contra hlt; push Not at hlt
          let i : Fin a1 := ⟨(σ₁ ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩).val, hlt⟩
          have hle : (σ₁.symm (eA1 (τ (τ.symm i)))).val ≤
              (σ₁.symm (eA1 (τ ⟨a1 - 1, by omega⟩))).val :=
            (relPermOfValues_strictMono σ₁ eA1).monotone
              (Fin.le_def.mpr (by have := (τ.symm i).isLt; dsimp; omega))
          rw [τ.apply_symm_apply] at hle
          have heq : σ₁.symm (eA1 i) = ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩ := by
            apply σ₁.injective; ext; rw [σ₁.apply_symm_apply]; rfl
          rw [heq] at hle; dsimp only at hle hk1; dsimp only [pL] at hk1; omega)) hsimp
    · intro h1 h2
      change 1 ≤ j₀ at h1; change j₀ < a1 at h2
      have hA_prev : isA1 (τ ⟨j₀ - 1, by omega⟩) = true := hspec.1 h1
      have hB_curr : isA1 (τ ⟨j₀, h2⟩) = false := hspec.2 h2
      set p1 := (σ₁.symm (eA1 (τ ⟨j₀ - 1, by omega⟩))).val
      set p2 := (σ₁.symm (eA1 (τ ⟨j₀, h2⟩))).val
      have hp1_lt_p2 : p1 < p2 :=
        relPermOfValues_strictMono σ₁ eA1 (Fin.mk_lt_mk.mpr (by omega))
      by_contra hne_adj
      change ¬ p2 = p1 + 1 at hne_adj
      have hA_step : (π ⟨1 + p1, by omega⟩).val < nA := by
        rw [hpos_eA ⟨j₀ - 1, by omega⟩]; simp only [isA1, decide_eq_true_eq] at hA_prev
        dsimp only [sabIdx]; simp only [hA_prev, ↓reduceDIte]; omega
      have hB_step : nA ≤ (π ⟨1 + p2, by omega⟩).val ∧ (π ⟨1 + p2, by omega⟩).val < nA + nB := by
        rw [hpos_eA ⟨j₀, h2⟩]; simp only [isA1, decide_eq_false_iff_not] at hB_curr
        dsimp only [sabIdx]; simp only [hB_curr, ↓reduceDIte]; omega
      exact not_simple_of_A_CsmallRun_B (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
        (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
        hnA hnB hK hsmallA hsmallB π ⟨1 + p1, by omega⟩ ⟨1 + p2, by omega⟩
        (by dsimp; omega) hA_step hB_step
        (fun k hk1 hk2 => hCsmall_of_ge k (by dsimp at hk1; omega) (by dsimp at hk2; omega) (by
          by_contra hlt; push Not at hlt
          let i : Fin a1 := ⟨(σ₁ ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩).val, hlt⟩
          have heq : σ₁.symm (eA1 i) = ⟨k.val - 1, by dsimp at hk1 hk2; omega⟩ := by
            apply σ₁.injective; ext; rw [σ₁.apply_symm_apply]; rfl
          let u := τ.symm i
          have hpos_u : (σ₁.symm (eA1 (τ u))).val = k.val - 1 := by
            rw [τ.apply_symm_apply, heq]
          have hmono := relPermOfValues_strictMono σ₁ eA1
          have hu_gt : j₀ - 1 < u.val := by
            by_contra hle; push Not at hle
            have hle' : (σ₁.symm (eA1 (τ u))).val ≤ p1 :=
              hmono.monotone (show u ≤ ⟨j₀ - 1, by omega⟩ from Fin.le_def.mpr hle)
            rw [hpos_u] at hle'; dsimp only at hk1; omega
          have hu_lt : u.val < j₀ := by
            by_contra hge; push Not at hge
            have hle' : p2 ≤ (σ₁.symm (eA1 (τ u))).val :=
              hmono.monotone (show (⟨j₀, h2⟩ : Fin a1) ≤ u from Fin.le_def.mpr hge)
            rw [hpos_u] at hle'; dsimp only at hk2; omega
          omega)) hsimp

/-- Arc-2 core validity from Lemma 1.3 (`u0_suffix_neg_of_simple` & `u1_prefix_pos_of_simple`). -/
private lemma fiber_arc2Valid {nA nB K t a1 q r s2 : ℕ}
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin (K + t) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hsum_res : (1 - a ⟨0, by omega⟩) + (1 - b ⟨0, by omega⟩) ≤ 1)
    (hdomA : ∀ j : Fin (K + t), j.val < K → 1 - a ⟨0, by omega⟩ ≤ c j)
    (hdomB : ∀ j : Fin (K + t), j.val < K → 1 - b ⟨0, by omega⟩ ≤ c j)
    (hsmallA : ∀ i : Fin nA,
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + t) => K ≤ j.val), c j < a i)
    (hsmallB : ∀ j : Fin nB,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (K + t) => K ≤ k.val), c k < b j)
    (S₂ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₂ : Finset (Fin t))
    (hS₂ : S₂.card = r) (hT₂ : T₂.card = s2)
    (hsumN : 2 + a1 + q + (r + K + s2) = nA + nB + (K + t))
    (π : Equiv.Perm (Fin (nA + nB + (K + t))))
    (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (pF pL : Fin (nA + nB + (K + t)))
    (hpF_mem : nA + nB ≤ (π pF).val ∧ (π pF).val < nA + nB + K)
    (hpL_mem : nA + nB ≤ (π pL).val ∧ (π pL).val < nA + nB + K)
    (hpF_le : ∀ p : Fin (nA + nB + (K + t)),
      nA + nB ≤ (π p).val → (π p).val < nA + nB + K → pF.val ≤ p.val)
    (hpL_ge : ∀ p : Fin (nA + nB + (K + t)),
      nA + nB ≤ (π p).val → (π p).val < nA + nB + K → p.val ≤ pL.val)
    (hord : (π.symm ⟨nA, by omega⟩).val < pF.val)
    (hpB : (π.symm ⟨nA, by omega⟩).val = 1 + a1 + q)
    (hpos2_eq :
      Finset.univ.image (fun x : Fin (r + K + s2) =>
        π.symm (arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hS₂ hT₂ x)) =
      Finset.univ.filter fun pos : Fin (nA + nB + (K + t)) => 1 + a1 + q < pos.val)
    (hval2_at : ∀ j : Fin (r + K + s2),
      π ⟨2 + a1 + q + j.val, by omega⟩ =
        arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hS₂ hT₂
          (relPermOfValues π (arc2Emb S₂ T₂ hS₂ hT₂) j)) :
    let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
    let w₂ (i : Fin r) : ℝ :=
      let idx := sabIdx (K := K) (t := t) (S₂.orderEmbOfFin hS₂ i)
      (s.steps idx).1 - (s.steps idx).2
    let eCore2 : Fin (r + K) ↪ Fin (r + K + s2) := finCastLE (by omega)
    Arc2CoreValid hK w₂
      (relPermOfValues
        (relPermOfValues π (arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hS₂ hT₂))
        eCore2) := by
  classical
  dsimp only
  let N := nA + nB + (K + t)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let eArc2 := arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hS₂ hT₂
  let w₂ (i : Fin r) : ℝ :=
    let idx := sabIdx (K := K) (t := t) (S₂.orderEmbOfFin hS₂ i)
    (s.steps idx).1 - (s.steps idx).2
  let eCore2 : Fin (r + K) ↪ Fin (r + K + s2) := finCastLE (by omega)
  set σ₂ := relPermOfValues π eArc2
  set ρ := relPermOfValues σ₂ eCore2
  let cPos : Finset ℕ := (Finset.univ : Finset (Fin K)).image
    (fun k => (ρ.symm ⟨r + k.val, by omega⟩).val)
  have hcPos_ne : cPos.Nonempty := ⟨(ρ.symm ⟨r, by omega⟩).val,
    Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, by simp⟩⟩
  let cF := cPos.min' hcPos_ne
  let cL := cPos.max' hcPos_ne
  have hcF_lt : cF < r + K := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem cPos hcPos_ne)
    change cPos.min' hcPos_ne < r + K; rw [← hk]; exact (ρ.symm _).isLt
  have hcL_lt : cL < r + K := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem cPos hcPos_ne)
    change cPos.max' hcPos_ne < r + K; rw [← hk]; exact (ρ.symm _).isLt
  let posπ (j : Fin (r + K)) : Fin N :=
    ⟨2 + a1 + q + (σ₂.symm (eCore2 (ρ j))).val, by omega⟩
  have hposπ_mono : StrictMono posπ := fun j₁ j₂ hlt =>
    Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (relPermOfValues_strictMono σ₂ eCore2 hlt) _)
  have hπ_posπ : ∀ j : Fin (r + K), π (posπ j) = eArc2 (eCore2 (ρ j)) := fun j => by
    rw [hval2_at (σ₂.symm (eCore2 (ρ j))), σ₂.apply_symm_apply]
  have hposπ_cF : posπ ⟨cF, hcF_lt⟩ = pF := by
    obtain ⟨kF, _, hkF⟩ := Finset.mem_image.mp (Finset.min'_mem cPos hcPos_ne)
    have hρcF : ρ ⟨cF, hcF_lt⟩ = ⟨r + kF.val, by omega⟩ := by
      have : (⟨cF, hcF_lt⟩ : Fin (r + K)) = ρ.symm ⟨r + kF.val, by omega⟩ := Fin.ext hkF.symm
      rw [this, ρ.apply_symm_apply]
    have hmemF : nA + nB ≤ (π (posπ ⟨cF, hcF_lt⟩)).val ∧
        (π (posπ ⟨cF, hcF_lt⟩)).val < nA + nB + K := by
      rw [hπ_posπ, hρcF]; dsimp only [eArc2]; rw [arc2Emb_apply]
      simp only [eCore2, finCastLE_val, show ¬ r + kF.val < r by omega,
        show r + kF.val < r + K by omega, ↓reduceDIte, cBigIdx]; omega
    have hle1 : pF.val ≤ (posπ ⟨cF, hcF_lt⟩).val := hpF_le _ hmemF.1 hmemF.2
    let k0 : Fin K := ⟨(π pF).val - (nA + nB), by omega⟩
    let j0 := ρ.symm ⟨r + k0.val, by omega⟩
    have hj0_pos : posπ j0 = pF := by
      apply π.injective; rw [hπ_posπ]; simp only [j0, ρ.apply_symm_apply]
      ext; dsimp only [eArc2]; rw [arc2Emb_apply]
      simp only [eCore2, finCastLE_val, show ¬ r + k0.val < r by omega,
        show r + k0.val < r + K by omega, ↓reduceDIte, cBigIdx, k0]; omega
    have hcF_le_j0 : cF ≤ j0.val :=
      Finset.min'_le cPos j0.val (Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, rfl⟩)
    have hle2 : (posπ ⟨cF, hcF_lt⟩).val ≤ pF.val := by
      rw [← hj0_pos]; exact hposπ_mono.monotone (Fin.le_def.mpr hcF_le_j0)
    exact Fin.ext (by omega)
  have hposπ_cL : posπ ⟨cL, hcL_lt⟩ = pL := by
    obtain ⟨kL, _, hkL⟩ := Finset.mem_image.mp (Finset.max'_mem cPos hcPos_ne)
    have hρcL : ρ ⟨cL, hcL_lt⟩ = ⟨r + kL.val, by omega⟩ := by
      have : (⟨cL, hcL_lt⟩ : Fin (r + K)) = ρ.symm ⟨r + kL.val, by omega⟩ := Fin.ext hkL.symm
      rw [this, ρ.apply_symm_apply]
    have hmemL : nA + nB ≤ (π (posπ ⟨cL, hcL_lt⟩)).val ∧
        (π (posπ ⟨cL, hcL_lt⟩)).val < nA + nB + K := by
      rw [hπ_posπ, hρcL]; dsimp only [eArc2]; rw [arc2Emb_apply]
      simp only [eCore2, finCastLE_val, show ¬ r + kL.val < r by omega,
        show r + kL.val < r + K by omega, ↓reduceDIte, cBigIdx]; omega
    have hle1 : (posπ ⟨cL, hcL_lt⟩).val ≤ pL.val := hpL_ge _ hmemL.1 hmemL.2
    let k0 : Fin K := ⟨(π pL).val - (nA + nB), by omega⟩
    let j0 := ρ.symm ⟨r + k0.val, by omega⟩
    have hj0_pos : posπ j0 = pL := by
      apply π.injective; rw [hπ_posπ]; simp only [j0, ρ.apply_symm_apply]
      ext; dsimp only [eArc2]; rw [arc2Emb_apply]
      simp only [eCore2, finCastLE_val, show ¬ r + k0.val < r by omega,
        show r + k0.val < r + K by omega, ↓reduceDIte, cBigIdx, k0]; omega
    have hj0_le_cL : j0.val ≤ cL :=
      Finset.le_max' cPos j0.val (Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, rfl⟩)
    have hle2 : pL.val ≤ (posπ ⟨cL, hcL_lt⟩).val := by
      rw [← hj0_pos]; exact hposπ_mono.monotone (Fin.le_def.mpr hj0_le_cL)
    exact Fin.ext (by omega)
  constructor
  · intro m hm
    change m < cF at hm
    have hm_lt : m < r + K := by omega
    have hpos_m_lt : (posπ ⟨m, hm_lt⟩).val < pF.val := by
      rw [← hposπ_cF]; exact hposπ_mono (Fin.mk_lt_mk.mpr hm)
    have hρ_lt : ∀ j : Fin (r + K), j.val < cF → (ρ j).val < r := by
      intro j hj; by_contra hge; push Not at hge
      have hmem : j.val ∈ cPos := Finset.mem_image.mpr
        ⟨⟨(ρ j).val - r, by have := (ρ j).isLt; omega⟩, Finset.mem_univ _, by
          have : (⟨r + ((ρ j).val - r), by have := (ρ j).isLt; omega⟩ : Fin (r + K)) = ρ j :=
            Fin.ext (by dsimp; omega)
          rw [this, ρ.symm_apply_apply]⟩
      have := Finset.min'_le cPos j.val hmem; omega
    have hu0 := u0_suffix_neg_of_simple (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
      (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
      hnA hnB hK hsum_res hdomA hsmallA π hπ0 hsimp pF hpF_mem
      (fun k _ hk2 => by
        by_contra hnot; push Not at hnot
        have := hpF_le k hnot.1 hnot.2; omega)
      hord (posπ ⟨m, hm_lt⟩).val (by rw [hpB]; dsimp [posπ]; omega) hpos_m_lt
      ⟨posπ ⟨m, hm_lt⟩, le_rfl, hpos_m_lt, by
        rw [hπ_posπ]; have hlt := hρ_lt ⟨m, hm_lt⟩ hm
        dsimp only [eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]; exact sabIdx_val_lt _⟩
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) => m ≤ i.val ∧ i.val < cF),
          (if h : (ρ i).val < r then w₂ ⟨(ρ i).val, h⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
            (posπ ⟨m, hm_lt⟩).val ≤ k.val ∧ k.val < pF.val),
          ((s.steps (π k)).1 - (s.steps (π k)).2) := by
      let K_all := Finset.univ.filter fun k : Fin N =>
        (posπ ⟨m, hm_lt⟩).val ≤ k.val ∧ k.val < pF.val
      let K_AB := K_all.filter fun k => (π k).val < nA + nB
      have hdrop : ∑ k ∈ K_all, ((s.steps (π k)).1 - (s.steps (π k)).2) =
          ∑ k ∈ K_AB, ((s.steps (π k)).1 - (s.steps (π k)).2) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
        have hge : nA + nB ≤ (π k).val := by
          simp only [K_AB, Finset.mem_filter, hk, true_and, not_lt] at hnot; exact hnot
        rw [normStepList_z_step]; simp only [show ¬ (π k).val < nA by omega,
          show ¬ (π k).val < nA + nB by omega, ↓reduceDIte]
      rw [hdrop]
      refine Finset.sum_nbij posπ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt := hρ_lt i hi.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hposπ_mono.monotone (Fin.le_def.mpr hi.1),
          by rw [← hposπ_cF]; exact hposπ_mono (Fin.mk_lt_mk.mpr hi.2)⟩, ?_⟩
        rw [hπ_posπ]; dsimp only [eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]; exact sabIdx_val_lt _
      · intro i₁ _ i₂ _ h; exact hposπ_mono.injective h
      · intro k hk
        simp only [Finset.mem_coe, K_AB, K_all, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk
        have hgt : 1 + a1 + q < k.val := by dsimp [posπ] at hk; omega
        have hmem2 : k ∈ Finset.univ.image (fun x : Fin (r + K + s2) => π.symm (eArc2 x)) := by
          rw [hpos2_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgt⟩
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem2
        have hx_lt : x.val < r := by
          by_contra hge
          have h1 := congrArg π hx; rw [π.apply_symm_apply] at h1
          have hv := congrArg Fin.val h1
          dsimp only [eArc2] at hv; rw [arc2Emb_apply] at hv
          simp only [hge, ↓reduceDIte] at hv
          split_ifs at hv <;> dsimp only [cBigIdx, cSmallIdx] at hv <;> omega
        let i := ρ.symm ⟨x.val, by omega⟩
        have hpos_i : posπ i = k := by
          apply π.injective; rw [hπ_posπ]; simp only [i, ρ.apply_symm_apply]
          have hx' : eCore2 ⟨x.val, by omega⟩ = x := Fin.ext rfl
          rw [hx', ← hx, π.apply_symm_apply]
        refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩),
          hpos_i⟩
        · by_contra hlt; push Not at hlt
          have := hposπ_mono (show i < ⟨m, hm_lt⟩ from Fin.mk_lt_mk.mpr hlt)
          rw [hpos_i] at this; exact absurd this (not_lt.mpr hk.1.1)
        · by_contra hge; push Not at hge
          have := hposπ_mono.monotone (show (⟨cF, hcF_lt⟩ : Fin (r + K)) ≤ i from
            Fin.le_def.mpr hge)
          rw [hposπ_cF, hpos_i] at this; exact absurd hk.1.2 (not_lt.mpr this)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt := hρ_lt i hi.2
        simp only [hlt, ↓reduceDIte, hπ_posπ]
        dsimp only [w₂, eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]
    rw [hsum_eq]; exact hu0
  · intro m hm1 hm2
    change cL < m at hm1
    have hpos_m_gt : pL.val < (posπ ⟨m, hm2⟩).val := by
      rw [← hposπ_cL]; exact hposπ_mono (Fin.mk_lt_mk.mpr hm1)
    have hρ_lt : ∀ j : Fin (r + K), cL < j.val → (ρ j).val < r := by
      intro j hj; by_contra hge; push Not at hge
      have hmem : j.val ∈ cPos := Finset.mem_image.mpr
        ⟨⟨(ρ j).val - r, by have := (ρ j).isLt; omega⟩, Finset.mem_univ _, by
          have : (⟨r + ((ρ j).val - r), by have := (ρ j).isLt; omega⟩ : Fin (r + K)) = ρ j :=
            Fin.ext (by dsimp; omega)
          rw [this, ρ.symm_apply_apply]⟩
      have := Finset.le_max' cPos j.val hmem; omega
    have hpF_le_pL : pF.val ≤ pL.val := hpL_ge pF hpF_mem.1 hpF_mem.2
    have hu1 := u1_prefix_pos_of_simple (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
      (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
      hnA hnB hK hsum_res hdomB hsmallB π hπ0 hsimp pL hpL_mem
      (fun k hk => by
        by_contra hnot; push Not at hnot
        have := hpL_ge k hnot.1 hnot.2; omega)
      (lt_of_lt_of_le hord hpF_le_pL)
      (posπ ⟨m, hm2⟩).val hpos_m_gt (posπ ⟨m, hm2⟩).isLt
      ⟨posπ ⟨m, hm2⟩, hpos_m_gt, le_rfl, by
        rw [hπ_posπ]; have hlt := hρ_lt ⟨m, hm2⟩ hm1
        dsimp only [eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]; exact sabIdx_val_lt _⟩
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + K) => cL < i.val ∧ i.val ≤ m),
          (if h : (ρ i).val < r then w₂ ⟨(ρ i).val, h⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N =>
            pL.val < k.val ∧ k.val ≤ (posπ ⟨m, hm2⟩).val),
          ((s.steps (π k)).1 - (s.steps (π k)).2) := by
      let K_all := Finset.univ.filter fun k : Fin N =>
        pL.val < k.val ∧ k.val ≤ (posπ ⟨m, hm2⟩).val
      let K_AB := K_all.filter fun k => (π k).val < nA + nB
      have hdrop : ∑ k ∈ K_all, ((s.steps (π k)).1 - (s.steps (π k)).2) =
          ∑ k ∈ K_AB, ((s.steps (π k)).1 - (s.steps (π k)).2) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
        have hge : nA + nB ≤ (π k).val := by
          simp only [K_AB, Finset.mem_filter, hk, true_and, not_lt] at hnot; exact hnot
        rw [normStepList_z_step]; simp only [show ¬ (π k).val < nA by omega,
          show ¬ (π k).val < nA + nB by omega, ↓reduceDIte]
      rw [hdrop]
      refine Finset.sum_nbij posπ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt := hρ_lt i hi.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← hposπ_cL]; exact hposπ_mono (Fin.mk_lt_mk.mpr hi.1),
          hposπ_mono.monotone (Fin.le_def.mpr hi.2)⟩, ?_⟩
        rw [hπ_posπ]; dsimp only [eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]; exact sabIdx_val_lt _
      · intro i₁ _ i₂ _ h; exact hposπ_mono.injective h
      · intro k hk
        simp only [Finset.mem_coe, K_AB, K_all, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk
        have hgt : 1 + a1 + q < k.val := by omega
        have hmem2 : k ∈ Finset.univ.image (fun x : Fin (r + K + s2) => π.symm (eArc2 x)) := by
          rw [hpos2_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hgt⟩
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem2
        have hx_lt : x.val < r := by
          by_contra hge
          have h1 := congrArg π hx; rw [π.apply_symm_apply] at h1
          have hv := congrArg Fin.val h1
          dsimp only [eArc2] at hv; rw [arc2Emb_apply] at hv
          simp only [hge, ↓reduceDIte] at hv
          split_ifs at hv <;> dsimp only [cBigIdx, cSmallIdx] at hv <;> omega
        let i := ρ.symm ⟨x.val, by omega⟩
        have hpos_i : posπ i = k := by
          apply π.injective; rw [hπ_posπ]; simp only [i, ρ.apply_symm_apply]
          have hx' : eCore2 ⟨x.val, by omega⟩ = x := Fin.ext rfl
          rw [hx', ← hx, π.apply_symm_apply]
        refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩),
          hpos_i⟩
        · by_contra hle; push Not at hle
          have := hposπ_mono.monotone (show i ≤ ⟨cL, hcL_lt⟩ from Fin.le_def.mpr hle)
          rw [hposπ_cL, hpos_i] at this; exact absurd hk.1.1 (not_lt.mpr this)
        · by_contra hgt'; push Not at hgt'
          have := hposπ_mono (show (⟨m, hm2⟩ : Fin (r + K)) < i from Fin.mk_lt_mk.mpr hgt')
          rw [hpos_i] at this; exact absurd this (not_lt.mpr hk.1.2)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt := hρ_lt i hi.1
        simp only [hlt, ↓reduceDIte, hπ_posπ]
        dsimp only [w₂, eArc2]; rw [arc2Emb_apply]
        simp only [eCore2, finCastLE_val, hlt, ↓reduceDIte]
    rw [hsum_eq]; exact hu1

open scoped Classical in
/-- Fiber cardinality bound for a fixed split `(S₂, T₁)` of `S_AB` and `C_small`. -/
private lemma fiber_card_le {nA nB K t : ℕ} (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin (K + t) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hsum_res : (1 - a ⟨0, by omega⟩) + (1 - b ⟨0, by omega⟩) ≤ 1)
    (hdomA : ∀ j : Fin (K + t), j.val < K → 1 - a ⟨0, by omega⟩ ≤ c j)
    (hdomB : ∀ j : Fin (K + t), j.val < K → 1 - b ⟨0, by omega⟩ ≤ c j)
    (hsmallA : ∀ i : Fin nA,
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + t) => K ≤ j.val), c j < a i)
    (hsmallB : ∀ j : Fin nB,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (K + t) => K ≤ k.val), c k < b j)
    (S₂ : Finset (Fin ((nA - 1) + (nB - 1)))) (T₁ : Finset (Fin t)) :
    let N := nA + nB + (K + t)
    let p := (nA - 1) + (nB - 1)
    let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
    let F := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
      π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π ∧
      (∀ p : Fin N, nA + nB ≤ (π p).val → (π p).val < nA + nB + K →
        (π.symm ⟨nA, by omega⟩).val < p.val) ∧
      (Finset.univ.filter fun i : Fin p =>
        (π.symm ⟨nA, by omega⟩).val < (π.symm (sabIdx i)).val) = S₂ ∧
      (Finset.univ.filter fun j : Fin t =>
        (π.symm (cSmallIdx j)).val < (π.symm ⟨nA, by omega⟩).val) = T₁
    F.card ≤ arc1Count (p - S₂.card) T₁.card * arc2Count S₂.card K (t - T₁.card) := by
  dsimp only
  let N := nA + nB + (K + t)
  let p := (nA - 1) + (nB - 1)
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  set r := S₂.card with hr_def
  set q := T₁.card with hq_def
  have hr_le : r ≤ p := by simpa [hr_def] using S₂.card_le_univ
  have hq_le : q ≤ t := by simpa [hq_def] using T₁.card_le_univ
  let S₁ : Finset (Fin p) := Finset.univ \ S₂
  let T₂ : Finset (Fin t) := Finset.univ \ T₁
  have hS₁_card : S₁.card = p - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hT₂_card : T₂.card = t - q := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let a1 := p - r
  let s2 := t - q
  let F := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π ∧
    (∀ pos : Fin N, nA + nB ≤ (π pos).val → (π pos).val < nA + nB + K →
      (π.symm ⟨nA, by omega⟩).val < pos.val) ∧
    (Finset.univ.filter fun i : Fin p =>
      (π.symm ⟨nA, by omega⟩).val < (π.symm (sabIdx i)).val) = S₂ ∧
    (Finset.univ.filter fun j : Fin t =>
      (π.symm (cSmallIdx j)).val < (π.symm ⟨nA, by omega⟩).val) = T₁
  let eArc1 := arc1Emb (nA := nA) (nB := nB) (K := K) (t := t) S₁ T₁ hS₁_card hq_def.symm
  let eArc2 := arc2Emb (nA := nA) (nB := nB) (K := K) (t := t) S₂ T₂ hr_def.symm hT₂_card
  have hpos1_gen : ∀ π ∈ F,
      Finset.univ.image (fun x : Fin (a1 + q) => π.symm (eArc1 x)) =
      Finset.univ.filter fun pos : Fin N =>
        1 ≤ pos.val ∧ pos.val < (π.symm ⟨nA, by omega⟩).val := by
    intro π hπ
    obtain ⟨hπ0, _, hCgt, hS₂, hT₁⟩ := (Finset.mem_filter.mp hπ).2
    ext pos; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      have hpos_ge1 : 1 ≤ (π.symm (eArc1 x)).val := by
        by_contra h0
        have heq : π.symm (eArc1 x) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 := π.apply_symm_apply (eArc1 x); rw [heq, hπ0] at h1
        have hv := congrArg Fin.val h1.symm
        dsimp only [eArc1] at hv; rw [arc1Emb_apply] at hv
        split_ifs at hv
        · dsimp only [sabIdx] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
        · dsimp only [cSmallIdx] at hv; omega
      refine ⟨hpos_ge1, ?_⟩
      dsimp only [eArc1]; rw [arc1Emb_apply]; split_ifs with hx
      · have hmem : S₁.orderEmbOfFin hS₁_card ⟨x.val, hx⟩ ∉
            Finset.univ.filter (fun i : Fin p =>
              (π.symm ⟨nA, by omega⟩).val < (π.symm (sabIdx i)).val) := by
          rw [hS₂]; exact (Finset.mem_sdiff.mp (S₁.orderEmbOfFin_mem hS₁_card _)).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
        have hne : (π.symm (sabIdx (S₁.orderEmbOfFin hS₁_card ⟨x.val, hx⟩))).val ≠
            (π.symm ⟨nA, by omega⟩).val := fun h => by
          have hv := congrArg Fin.val (π.symm.injective (Fin.ext h))
          dsimp only [sabIdx] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
        omega
      · have hmem : T₁.orderEmbOfFin hq_def.symm ⟨x.val - a1, by omega⟩ ∈
            Finset.univ.filter (fun j : Fin t =>
              (π.symm (cSmallIdx j)).val < (π.symm ⟨nA, by omega⟩).val) := by
          rw [hT₁]; exact T₁.orderEmbOfFin_mem hq_def.symm _
        exact (Finset.mem_filter.mp hmem).2
    · rintro ⟨h1, h2⟩
      have hne0 : (π pos).val ≠ 0 := fun h => by
        have := congrArg Fin.val (π.injective ((Fin.ext h).trans hπ0.symm))
        dsimp at this; omega
      have hneB : (π pos).val ≠ nA := fun h => by
        have heq : pos = π.symm ⟨nA, by omega⟩ := by
          apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext h
        rw [heq] at h2; omega
      have hnotCbig : ¬ (nA + nB ≤ (π pos).val ∧ (π pos).val < nA + nB + K) := fun h => by
        have := hCgt pos h.1 h.2; omega
      by_cases hltAB : (π pos).val < nA + nB
      · let idx : Fin p :=
          if hA : (π pos).val < nA then ⟨(π pos).val - 1, by omega⟩
          else ⟨(nA - 1) + ((π pos).val - (nA + 1)), by omega⟩
        have hsab : sabIdx idx = π pos := by
          ext; dsimp only [sabIdx, idx]
          by_cases hA : (π pos).val < nA
          · simp only [hA, ↓reduceDIte, show (π pos).val - 1 < nA - 1 by omega]; omega
          · simp only [hA, ↓reduceDIte,
              show ¬ (nA - 1) + ((π pos).val - (nA + 1)) < nA - 1 by omega]; omega
        have hmemS₁ : idx ∈ S₁ := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hS₂]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsab,
            Equiv.symm_apply_apply]; omega
        let j := (S₁.orderIsoOfFin hS₁_card).symm ⟨idx, hmemS₁⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        dsimp only [eArc1]; rw [arc1Emb_apply]; simp only [j.isLt, ↓reduceDIte]
        have hj : S₁.orderEmbOfFin hS₁_card j = idx := by
          change ((S₁.orderIsoOfFin hS₁_card) j).val = idx; simp [j]
        rw [hj, hsab, Equiv.symm_apply_apply]
      · let idx : Fin t := ⟨(π pos).val - (nA + nB + K), by have := (π pos).isLt; omega⟩
        have hcs : cSmallIdx idx = π pos := by ext; dsimp only [idx, cSmallIdx]; omega
        have hmemT₁ : idx ∈ T₁ := by
          rw [← hT₁]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcs,
            Equiv.symm_apply_apply]; exact h2
        let j := (T₁.orderIsoOfFin hq_def.symm).symm ⟨idx, hmemT₁⟩
        refine ⟨⟨a1 + j.val, by omega⟩, ?_⟩
        dsimp only [eArc1]; rw [arc1Emb_apply]
        simp only [show ¬ a1 + j.val < p - r by omega, ↓reduceDIte]
        have hj : T₁.orderEmbOfFin hq_def.symm ⟨a1 + j.val - (p - r), by omega⟩ = idx := by
          have hfin : (⟨a1 + j.val - (p - r), by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
          rw [hfin]; change ((T₁.orderIsoOfFin hq_def.symm) j).val = idx; simp [j]
        rw [hj, hcs, Equiv.symm_apply_apply]
  have hpB_eq : ∀ π ∈ F, (π.symm ⟨nA, by omega⟩).val = 1 + a1 + q := by
    intro π hπ
    obtain ⟨hπ0, _, _, _, _⟩ := (Finset.mem_filter.mp hπ).2
    have hcard1 : (Finset.univ.image (fun x : Fin (a1 + q) => π.symm (eArc1 x))).card = a1 + q :=
      card_image_symm_emb π eArc1
    rw [hpos1_gen π hπ] at hcard1
    have hcard_flt : (Finset.univ.filter fun pos : Fin N =>
        1 ≤ pos.val ∧ pos.val < (π.symm ⟨nA, by omega⟩).val).card =
        (π.symm ⟨nA, by omega⟩).val - 1 := by
      have himg : (Finset.univ.filter fun pos : Fin N =>
          1 ≤ pos.val ∧ pos.val < (π.symm ⟨nA, by omega⟩).val).image Fin.val =
          Finset.Ico 1 (π.symm ⟨nA, by omega⟩).val := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · rintro ⟨h1, h2⟩
          exact ⟨⟨m, by have := (π.symm ⟨nA, by omega⟩).isLt; omega⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    have hpB_pos : 1 ≤ (π.symm ⟨nA, by omega⟩).val := by
      by_contra h0
      have heq : π.symm ⟨nA, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h1 := π.apply_symm_apply ⟨nA, by omega⟩; rw [heq, hπ0] at h1
      have := congrArg Fin.val h1; dsimp at this; omega
    rw [hcard_flt] at hcard1; omega
  have hpos1_eq : ∀ π ∈ F,
      Finset.univ.image (fun x : Fin (a1 + q) => π.symm (eArc1 x)) =
      Finset.univ.filter fun pos : Fin N => 1 ≤ pos.val ∧ pos.val < 1 + a1 + q := by
    intro π hπ; rw [hpos1_gen π hπ, hpB_eq π hπ]
  have hpos2_eq : ∀ π ∈ F,
      Finset.univ.image (fun x : Fin (r + K + s2) => π.symm (eArc2 x)) =
      Finset.univ.filter fun pos : Fin N => 1 + a1 + q < pos.val := by
    intro π hπ
    have hpB := hpB_eq π hπ
    obtain ⟨hπ0, _, hCgt, hS₂, hT₁⟩ := (Finset.mem_filter.mp hπ).2
    ext pos; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      rw [← hpB]; dsimp only [eArc2]; rw [arc2Emb_apply]
      split_ifs with hx1 hx2
      · have hmem : S₂.orderEmbOfFin hr_def.symm ⟨x.val, hx1⟩ ∈
            Finset.univ.filter (fun i : Fin p =>
              (π.symm ⟨nA, by omega⟩).val < (π.symm (sabIdx i)).val) := by
          rw [hS₂]; exact S₂.orderEmbOfFin_mem hr_def.symm _
        exact (Finset.mem_filter.mp hmem).2
      · exact hCgt (π.symm (cBigIdx ⟨x.val - r, by omega⟩))
          (by rw [π.apply_symm_apply]; dsimp [cBigIdx]; omega)
          (by rw [π.apply_symm_apply]; dsimp [cBigIdx]; omega)
      · have hmem : T₂.orderEmbOfFin hT₂_card ⟨x.val - (r + K), by omega⟩ ∉
            Finset.univ.filter (fun j : Fin t =>
              (π.symm (cSmallIdx j)).val < (π.symm ⟨nA, by omega⟩).val) := by
          rw [hT₁]; exact (Finset.mem_sdiff.mp (T₂.orderEmbOfFin_mem hT₂_card _)).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
        have hne : (π.symm (cSmallIdx (T₂.orderEmbOfFin hT₂_card
            ⟨x.val - (r + K), by omega⟩))).val ≠ (π.symm ⟨nA, by omega⟩).val := fun h => by
          have hv := congrArg Fin.val (π.symm.injective (Fin.ext h))
          dsimp only [cSmallIdx] at hv; omega
        omega
    · intro hgt
      rw [← hpB] at hgt
      have hne0 : (π pos).val ≠ 0 := fun h => by
        have := congrArg Fin.val (π.injective ((Fin.ext h).trans hπ0.symm))
        dsimp at this; omega
      have hneB : (π pos).val ≠ nA := fun h => by
        have heq : pos = π.symm ⟨nA, by omega⟩ := by
          apply π.injective; rw [π.apply_symm_apply]; exact Fin.ext h
        rw [heq] at hgt; omega
      by_cases hltAB : (π pos).val < nA + nB
      · let idx : Fin p :=
          if hA : (π pos).val < nA then ⟨(π pos).val - 1, by omega⟩
          else ⟨(nA - 1) + ((π pos).val - (nA + 1)), by omega⟩
        have hsab : sabIdx idx = π pos := by
          ext; dsimp only [sabIdx, idx]
          by_cases hA : (π pos).val < nA
          · simp only [hA, ↓reduceDIte, show (π pos).val - 1 < nA - 1 by omega]; omega
          · simp only [hA, ↓reduceDIte,
              show ¬ (nA - 1) + ((π pos).val - (nA + 1)) < nA - 1 by omega]; omega
        have hmemS₂ : idx ∈ S₂ := by
          rw [← hS₂]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsab,
            Equiv.symm_apply_apply]; exact hgt
        let j := (S₂.orderIsoOfFin hr_def.symm).symm ⟨idx, hmemS₂⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        dsimp only [eArc2]; rw [arc2Emb_apply]; simp only [j.isLt, ↓reduceDIte]
        have hj : S₂.orderEmbOfFin hr_def.symm j = idx := by
          change ((S₂.orderIsoOfFin hr_def.symm) j).val = idx; simp [j]
        rw [hj, hsab, Equiv.symm_apply_apply]
      · by_cases hltCbig : (π pos).val < nA + nB + K
        · refine ⟨⟨r + ((π pos).val - (nA + nB)), by omega⟩, ?_⟩
          dsimp only [eArc2]; rw [arc2Emb_apply]
          simp only [show ¬ r + ((π pos).val - (nA + nB)) < r by omega,
            show r + ((π pos).val - (nA + nB)) < r + K by omega, ↓reduceDIte]
          apply π.injective; ext; rw [π.apply_symm_apply]; dsimp only [cBigIdx]; omega
        · let idx : Fin t := ⟨(π pos).val - (nA + nB + K), by have := (π pos).isLt; omega⟩
          have hcs : cSmallIdx idx = π pos := by ext; dsimp only [idx, cSmallIdx]; omega
          have hmemT₂ : idx ∈ T₂ := by
            rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hT₁]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcs,
              Equiv.symm_apply_apply]; omega
          let j := (T₂.orderIsoOfFin hT₂_card).symm ⟨idx, hmemT₂⟩
          refine ⟨⟨r + K + j.val, by omega⟩, ?_⟩
          dsimp only [eArc2]; rw [arc2Emb_apply]
          simp only [show ¬ r + K + j.val < r by omega,
            show ¬ r + K + j.val < r + K by omega, ↓reduceDIte]
          have hj : T₂.orderEmbOfFin hT₂_card ⟨r + K + j.val - (r + K), by omega⟩ = idx := by
            have hfin : (⟨r + K + j.val - (r + K), by omega⟩ : Fin s2) = j :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; change ((T₂.orderIsoOfFin hT₂_card) j).val = idx; simp [j]
          rw [hj, hcs, Equiv.symm_apply_apply]
  have hval1_at : ∀ π ∈ F, ∀ j : Fin (a1 + q),
      π ⟨1 + j.val, by omega⟩ = eArc1 (relPermOfValues π eArc1 j) := by
    intro π hπ j
    have hcard1 := card_image_symm_emb π eArc1
    let g : Fin (a1 + q) → Fin N := fun k => ⟨1 + k.val, by omega⟩
    have hg_mono : StrictMono g := fun _ _ h => Fin.mk_lt_mk.mpr (by omega)
    have hg_mem : ∀ k, g k ∈ Finset.univ.image (fun x : Fin (a1 + q) => π.symm (eArc1 x)) := by
      intro k; rw [hpos1_eq π hπ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [g]; omega⟩
    have heq := Finset.orderEmbOfFin_unique hcard1 hg_mem hg_mono
    have hpos := relPermOfValues_pos π eArc1 j
    rw [← congrFun heq j] at hpos
    have := congrArg π hpos; rw [π.apply_symm_apply] at this; exact this.symm
  have hval2_at : ∀ π ∈ F, ∀ j : Fin (r + K + s2),
      π ⟨2 + a1 + q + j.val, by omega⟩ = eArc2 (relPermOfValues π eArc2 j) := by
    intro π hπ j
    have hcard2 := card_image_symm_emb π eArc2
    let g : Fin (r + K + s2) → Fin N := fun k => ⟨2 + a1 + q + k.val, by omega⟩
    have hg_mono : StrictMono g := fun _ _ h => Fin.mk_lt_mk.mpr (by omega)
    have hg_mem : ∀ k,
        g k ∈ Finset.univ.image (fun x : Fin (r + K + s2) => π.symm (eArc2 x)) := by
      intro k; rw [hpos2_eq π hπ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [g]; omega⟩
    have heq := Finset.orderEmbOfFin_unique hcard2 hg_mem hg_mono
    have hpos := relPermOfValues_pos π eArc2 j
    rw [← congrFun heq j] at hpos
    have := congrArg π hpos; rw [π.apply_symm_apply] at this; exact this.symm
  let isA1 (i : Fin a1) : Bool := decide ((S₁.orderEmbOfFin hS₁_card i).val < nA - 1)
  let forb1 (τ : Equiv.Perm (Fin a1)) : Fin (a1 + 1) := firstABSlot (fun j => isA1 (τ j))
  let w₂ (i : Fin r) : ℝ :=
    let idx := sabIdx (K := K) (t := t) (S₂.orderEmbOfFin hr_def.symm i)
    (s.steps idx).1 - (s.steps idx).2
  let eCore2 : Fin (r + K) ↪ Fin (r + K + s2) := finCastLE (by omega)
  let target1 := Finset.univ.filter (Arc1Valid (b := q) forb1)
  let target2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + K + s2)) =>
    Arc2CoreValid hK w₂ (relPermOfValues σ eCore2))
  let Φ (π : Equiv.Perm (Fin N)) :
      Equiv.Perm (Fin (a1 + q)) × Equiv.Perm (Fin (r + K + s2)) :=
    (relPermOfValues π eArc1, relPermOfValues π eArc2)
  have hinj : Set.InjOn Φ (F : Set _) := by
    intro π₁ h₁ π₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    have h1_eq : relPermOfValues π₁ eArc1 = relPermOfValues π₂ eArc1 := congrArg Prod.fst heq
    have h2_eq : relPermOfValues π₁ eArc2 = relPermOfValues π₂ eArc2 := congrArg Prod.snd heq
    have hπ1_0 := (Finset.mem_filter.mp h₁).2.1
    have hπ2_0 := (Finset.mem_filter.mp h₂).2.1
    have hpB1 := hpB_eq π₁ h₁
    have hpB2 := hpB_eq π₂ h₂
    ext pos
    by_cases h0 : pos.val = 0
    · have : pos = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hπ1_0, hπ2_0]
    · by_cases hlt : pos.val < 1 + a1 + q
      · have hpos : pos = ⟨1 + (pos.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hpos, hval1_at π₁ h₁ ⟨pos.val - 1, by omega⟩, hval1_at π₂ h₂ ⟨pos.val - 1, by omega⟩,
          h1_eq]
      · by_cases hmid : pos.val = 1 + a1 + q
        · have h1B : π₁ pos = ⟨nA, by omega⟩ := by
            have : pos = π₁.symm ⟨nA, by omega⟩ := Fin.ext (by omega)
            rw [this, π₁.apply_symm_apply]
          have h2B : π₂ pos = ⟨nA, by omega⟩ := by
            have : pos = π₂.symm ⟨nA, by omega⟩ := Fin.ext (by omega)
            rw [this, π₂.apply_symm_apply]
          rw [h1B, h2B]
        · have hpos : pos = ⟨2 + a1 + q + (pos.val - (2 + a1 + q)), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hpos, hval2_at π₁ h₁ ⟨pos.val - (2 + a1 + q), by omega⟩,
            hval2_at π₂ h₂ ⟨pos.val - (2 + a1 + q), by omega⟩, h2_eq]
  have hmaps : Set.MapsTo Φ (F : Set _) ((target1 ×ˢ target2 : Finset _) : Set _) := by
    intro π hπ
    rw [Finset.mem_coe] at hπ ⊢
    rw [Finset.mem_product]
    have hpB := hpB_eq π hπ
    obtain ⟨hπ0, hsimp, hCgt, _, _⟩ := (Finset.mem_filter.mp hπ).2
    have ha1q : 1 + a1 + q < N := by omega
    have hπ_pB : π ⟨1 + a1 + q, ha1q⟩ = ⟨nA, by omega⟩ := by
      have : (⟨1 + a1 + q, ha1q⟩ : Fin N) = π.symm ⟨nA, by omega⟩ := Fin.ext hpB.symm
      rw [this, π.apply_symm_apply]
    let CbigPos : Finset (Fin N) :=
      Finset.univ.filter fun pos => nA + nB ≤ (π pos).val ∧ (π pos).val < nA + nB + K
    have hCne : CbigPos.Nonempty :=
      ⟨π.symm ⟨nA + nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [π.apply_symm_apply]; dsimp; omega⟩⟩
    let pF := CbigPos.min' hCne
    let pL := CbigPos.max' hCne
    have hpF_mem := (Finset.mem_filter.mp (Finset.min'_mem CbigPos hCne)).2
    have hpL_mem := (Finset.mem_filter.mp (Finset.max'_mem CbigPos hCne)).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · exact fiber_arc1Valid hnA hnB hK a b c ha hb hc ha_sum hb_sum hc_sum hsmallA hsmallB
        S₁ T₁ hS₁_card hq_def.symm ha1q π hπ0 hπ_pB hsimp (hval1_at π hπ)
    · exact fiber_arc2Valid hnA hnB hK a b c ha hb hc ha_sum hb_sum hc_sum
        hsum_res hdomA hdomB hsmallA hsmallB S₂ T₂ hr_def.symm hT₂_card (by omega)
        π hπ0 hsimp pF pL hpF_mem hpL_mem
        (fun pos h1 h2 =>
          Finset.min'_le CbigPos pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
        (fun pos h1 h2 =>
          Finset.le_max' CbigPos pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
        (hCgt pF hpF_mem.1 hpF_mem.2) hpB (hpos2_eq π hπ) (hval2_at π hπ)
  calc F.card
      ≤ (target1 ×ˢ target2).card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = target1.card * target2.card := Finset.card_product _ _
    _ ≤ arc1Count a1 q * arc2Count r K s2 :=
        Nat.mul_le_mul (card_arc1Valid_le forb1) (card_arc2FullValid_le hK w₂)

/-- **Normalized Multi-Tiny-`C` Generalized Dominant-Pair Three-Ray Theorem**:
For ANY `1 ≤ nA`, `1 ≤ nB`, `1 ≤ K`, `t : ℕ`, and normalized positive weights `a, b, c`
(`∑ a = ∑ b = ∑ c = 1`, `c : Fin (K + t) → ℝ` with `C_big = {r | r < K}` and
`C_small = {r | K ≤ r}`) satisfying:
1. `(1 - a 0) + (1 - b 0) ≤ 1` (automatic when `K ≥ 2`),
2. `1 - a 0 ≤ c r` and `1 - b 0 ≤ c r` for all `r < K`,
3. `∑_{K ≤ r} c r < a i` for all `i` and `∑_{K ≤ r} c r < b j` for all `j`,
we have exact `(normStepList a b c ...).treatProb ≤ 2 / ((nA + nB + (K + t) : ℝ) - 1)`. -/
theorem treatProb_le_norm {nA nB K t : ℕ} (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hK : 1 ≤ K)
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin (K + t) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hsum_res : (1 - a ⟨0, by omega⟩) + (1 - b ⟨0, by omega⟩) ≤ 1)
    (hdomA : ∀ r : Fin (K + t), r.val < K → 1 - a ⟨0, by omega⟩ ≤ c r)
    (hdomB : ∀ r : Fin (K + t), r.val < K → 1 - b ⟨0, by omega⟩ ≤ c r)
    (hsmallA : ∀ i : Fin nA,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < a i)
    (hsmallB : ∀ j : Fin nB,
      ∑ r ∈ Finset.univ.filter (fun r : Fin (K + t) => K ≤ r.val), c r < b j) :
    (normStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / (((nA + nB + (K + t) : ℕ) : ℝ) - 1) := by
  classical
  let N := nA + nB + (K + t)
  have hN3 : 3 ≤ N := by omega
  let s := normStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let CbigPos (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
    Finset.univ.filter fun p => nA + nB ≤ (π p).val ∧ (π p).val < nA + nB + K
  have hCbig_ne : ∀ π : Equiv.Perm (Fin N), (CbigPos π).Nonempty := fun π =>
    ⟨π.symm ⟨nA + nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [π.apply_symm_apply]; dsimp; omega⟩⟩
  let pFirst (π : Equiv.Perm (Fin N)) : Fin N := (CbigPos π).min' (hCbig_ne π)
  let pLast (π : Equiv.Perm (Fin N)) : Fin N := (CbigPos π).max' (hCbig_ne π)
  have hpFirst_mem : ∀ π : Equiv.Perm (Fin N),
      nA + nB ≤ (π (pFirst π)).val ∧ (π (pFirst π)).val < nA + nB + K :=
    fun π => (Finset.mem_filter.mp (Finset.min'_mem (CbigPos π) (hCbig_ne π))).2
  have hpLast_mem : ∀ π : Equiv.Perm (Fin N),
      nA + nB ≤ (π (pLast π)).val ∧ (π (pLast π)).val < nA + nB + K :=
    fun π => (Finset.mem_filter.mp (Finset.max'_mem (CbigPos π) (hCbig_ne π))).2
  have hpFirst_le : ∀ (π : Equiv.Perm (Fin N)) (p : Fin N),
      nA + nB ≤ (π p).val → (π p).val < nA + nB + K → (pFirst π).val ≤ p.val := fun π p h1 h2 =>
    Finset.min'_le (CbigPos π) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have hpLast_ge : ∀ (π : Equiv.Perm (Fin N)) (p : Fin N),
      nA + nB ≤ (π p).val → (π p).val < nA + nB + K → p.val ≤ (pLast π).val := fun π p h1 h2 =>
    Finset.le_max' (CbigPos π) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  let Sroot := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π
  let R1 := Sroot.filter fun π => (π.symm ⟨nA, by omega⟩).val < (pFirst π).val
  let R2 := Sroot.filter fun π => (pLast π).val < (π.symm ⟨nA, by omega⟩).val
  have hSroot_sub : Sroot ⊆ R1 ∪ R2 := by
    intro π hπ
    obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπ).2
    have hne1 : (π.symm ⟨nA, by omega⟩).val ≠ (pFirst π).val := fun h => by
      have heq : π.symm ⟨nA, by omega⟩ = pFirst π := Fin.ext h
      have hC := (hpFirst_mem π).1; rw [← heq, π.apply_symm_apply] at hC; dsimp at hC; omega
    have hne2 : (π.symm ⟨nA, by omega⟩).val ≠ (pLast π).val := fun h => by
      have heq : π.symm ⟨nA, by omega⟩ = pLast π := Fin.ext h
      have hC := (hpLast_mem π).1; rw [← heq, π.apply_symm_apply] at hC; dsimp at hC; omega
    by_cases h1 : (π.symm ⟨nA, by omega⟩).val < (pFirst π).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ, h1⟩)
    · by_cases h2 : (pLast π).val < (π.symm ⟨nA, by omega⟩).val
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hπ, h2⟩)
      · exfalso
        exact not_simple_of_B0_between_Cbig (a := a) (b := b) (c := c) (ha := ha) (hb := hb)
          (hc := hc) (ha_sum := ha_sum) (hb_sum := hb_sum) (hc_sum := hc_sum)
          hnA hnB hK hdomA hdomB π hπ0 (pFirst π) (pLast π)
          (hpFirst_mem π) (hpLast_mem π) (by omega) (by omega) hsimp
  have hR2_eq_R1 : R2.card = R1.card := by
    have hrev_inv : (revFixZero N)⁻¹ = revFixZero N :=
      inv_eq_of_mul_eq_one_right (revFixZero_sq N)
    have hrev_symm : ∀ (π : Equiv.Perm (Fin N)) (x : Fin N),
        π ⟨0, by omega⟩ = ⟨0, by omega⟩ → x.val ≠ 0 →
        ((π * revFixZero N).symm x).val = N - (π.symm x).val := by
      intro π x hπ0 hx0
      have hpos : 1 ≤ (π.symm x).val := by
        by_contra h0
        have heq : π.symm x = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 := π.apply_symm_apply x; rw [heq, hπ0] at h1
        exact hx0 (congrArg Fin.val h1.symm)
      have hsymm : (π * revFixZero N).symm x = revFixZero N (π.symm x) := by
        change (π * revFixZero N)⁻¹ x = _
        rw [mul_inv_rev, hrev_inv, Equiv.Perm.mul_apply]; rfl
      rw [hsymm, revFixZero_val_pos (by omega) _ hpos]
    refine Finset.card_bij (fun π _ => π * revFixZero N) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπS, hord⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
      have hπ'_0 : (π * revFixZero N) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        rw [Equiv.Perm.mul_apply, revFixZero_zero (by omega), hπ0]
      have hπ'_simp : s.IsSimpleWalk (π * revFixZero N) :=
        (s.isSimpleWalk_comp_dihedral π (revFixZero_mem_dihedral N)).mpr hsimp
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'_0, hπ'_simp⟩, ?_⟩
      have hB' := hrev_symm π ⟨nA, by omega⟩ hπ0 (by dsimp; omega)
      set q := pFirst (π * revFixZero N)
      have hqC : nA + nB ≤ ((π * revFixZero N) q).val ∧
          ((π * revFixZero N) q).val < nA + nB + K := hpFirst_mem (π * revFixZero N)
      have hq_pos : 1 ≤ q.val := by
        by_contra h0
        have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hq0, hπ'_0] at hqC; dsimp at hqC; omega
      have hrevq : (revFixZero N q).val = N - q.val := revFixZero_val_pos (by omega) q hq_pos
      have hle_last : (revFixZero N q).val ≤ (pLast π).val :=
        hpLast_ge π (revFixZero N q) hqC.1 hqC.2
      rw [hB']; omega
    · intro π₁ _ π₂ _ heq; exact mul_right_cancel heq
    · intro π hπ
      obtain ⟨hπS, hord⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
      refine ⟨π * revFixZero N, ?_, by rw [mul_assoc, revFixZero_sq, mul_one]⟩
      have hπ'_0 : (π * revFixZero N) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        rw [Equiv.Perm.mul_apply, revFixZero_zero (by omega), hπ0]
      have hπ'_simp : s.IsSimpleWalk (π * revFixZero N) :=
        (s.isSimpleWalk_comp_dihedral π (revFixZero_mem_dihedral N)).mpr hsimp
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'_0, hπ'_simp⟩, ?_⟩
      have hB' := hrev_symm π ⟨nA, by omega⟩ hπ0 (by dsimp; omega)
      set q := pLast (π * revFixZero N)
      have hqC : nA + nB ≤ ((π * revFixZero N) q).val ∧
          ((π * revFixZero N) q).val < nA + nB + K := hpLast_mem (π * revFixZero N)
      have hq_pos : 1 ≤ q.val := by
        by_contra h0
        have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hq0, hπ'_0] at hqC; dsimp at hqC; omega
      have hrevq : (revFixZero N q).val = N - q.val := revFixZero_val_pos (by omega) q hq_pos
      have hge_first : (pFirst π).val ≤ (revFixZero N q).val :=
        hpFirst_le π (revFixZero N q) hqC.1 hqC.2
      rw [hB']; omega
  let p := (nA - 1) + (nB - 1)
  have hpKt : p + K + t = N - 2 := by omega
  let S₂Of (π : Equiv.Perm (Fin N)) : Finset (Fin p) :=
    Finset.univ.filter fun i => (π.symm ⟨nA, by omega⟩).val < (π.symm (sabIdx i)).val
  let T₁Of (π : Equiv.Perm (Fin N)) : Finset (Fin t) :=
    Finset.univ.filter fun j => (π.symm (cSmallIdx j)).val < (π.symm ⟨nA, by omega⟩).val
  have hfiber : ∀ (S₂ : Finset (Fin p)) (T₁ : Finset (Fin t)),
      (R1.filter fun π => S₂Of π = S₂ ∧ T₁Of π = T₁).card ≤
        arc1Count (p - S₂.card) T₁.card * arc2Count S₂.card K (t - T₁.card) := by
    intro S₂ T₁
    have hsub : (R1.filter fun π => S₂Of π = S₂ ∧ T₁Of π = T₁) ⊆
        Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
          π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π ∧
          (∀ pos : Fin N, nA + nB ≤ (π pos).val → (π pos).val < nA + nB + K →
            (π.symm ⟨nA, by omega⟩).val < pos.val) ∧
          S₂Of π = S₂ ∧ T₁Of π = T₁ := by
      intro π hπ
      obtain ⟨hR1, hS₂, hT₁⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hS, hord⟩ := Finset.mem_filter.mp hR1
      obtain ⟨h0, hsimp⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hsimp, ?_, hS₂, hT₁⟩
      intro pos h1 h2; exact lt_of_lt_of_le hord (hpFirst_le π pos h1 h2)
    exact (Finset.card_le_card hsub).trans
      (fiber_card_le hnA hnB hK a b c ha hb hc ha_sum hb_sum hc_sum
        hsum_res hdomA hdomB hsmallA hsmallB S₂ T₁)
  have hR1_le : R1.card ≤ (N - 2).factorial := by
    have hpart : R1 = ((Finset.univ : Finset (Finset (Fin p))) ×ˢ
        (Finset.univ : Finset (Finset (Fin t)))).biUnion
        (fun P => R1.filter fun π => S₂Of π = P.1 ∧ T₁Of π = P.2) := by
      ext π; simp
    have hle1 : R1.card ≤ ∑ P : Finset (Fin p) × Finset (Fin t),
        (R1.filter fun π => S₂Of π = P.1 ∧ T₁Of π = P.2).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion_le
    have hgrp : ∀ {m : ℕ} (f : ℕ → ℕ),
        ∑ S : Finset (Fin m), f S.card = ∑ k ∈ Finset.range (m + 1), Nat.choose m k * f k := by
      intro m f
      have hbi : (Finset.univ : Finset (Finset (Fin m))) =
          (Finset.range (m + 1)).biUnion
            (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) := by
        ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
        exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hc' : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f S.card = f k :=
          fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hc', Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro k₁ _ k₂ _ hne
        change Disjoint ((Finset.univ : Finset (Fin m)).powersetCard k₁)
          ((Finset.univ : Finset (Fin m)).powersetCard k₂)
        rw [Finset.disjoint_left]; intro S h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    calc R1.card
        ≤ ∑ P : Finset (Fin p) × Finset (Fin t),
            (R1.filter fun π => S₂Of π = P.1 ∧ T₁Of π = P.2).card := hle1
      _ ≤ ∑ P : Finset (Fin p) × Finset (Fin t),
            arc1Count (p - P.1.card) P.2.card * arc2Count P.1.card K (t - P.2.card) :=
          Finset.sum_le_sum fun P _ => hfiber P.1 P.2
      _ = ∑ S₂ : Finset (Fin p), ∑ T₁ : Finset (Fin t),
            arc1Count (p - S₂.card) T₁.card * arc2Count S₂.card K (t - T₁.card) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ r ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (t + 1),
            Nat.choose p r * Nat.choose t q * arc1Count (p - r) q * arc2Count r K (t - q) := by
          rw [hgrp (fun r => ∑ T₁ : Finset (Fin t),
            arc1Count (p - r) T₁.card * arc2Count r K (t - T₁.card))]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hgrp (fun q => arc1Count (p - r) q * arc2Count r K (t - q)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = (p + K + t).factorial := sum_multiTinyC_eq_factorial p K t hK
      _ = (N - 2).factorial := by rw [hpKt]
  have hSroot_le : Sroot.card ≤ 2 * (N - 2).factorial := by
    calc Sroot.card ≤ (R1 ∪ R2).card := Finset.card_le_card hSroot_sub
      _ ≤ R1.card + R2.card := Finset.card_union_le R1 R2
      _ = 2 * R1.card := by rw [hR2_eq_R1]; ring
      _ ≤ 2 * (N - 2).factorial := Nat.mul_le_mul_left 2 hR1_le
  have hpow0 : ∀ k : Fin N, ((cyclicShift N) ^ k.val) ⟨0, by omega⟩ = k :=
    fun k => cyclicShift_pow_zero (by omega) k
  let Sall := Finset.univ.filter fun π : Equiv.Perm (Fin N) => s.IsSimpleWalk π
  have hSall_eq : Sall.card = N * Sroot.card := by
    have hbij : Sall.card = ((Finset.univ : Finset (Fin N)) ×ˢ Sroot).card := by
      refine Finset.card_bij
        (fun π _ => (π.symm ⟨0, by omega⟩, π * (cyclicShift N) ^ (π.symm ⟨0, by omega⟩).val))
        ?_ ?_ ?_
      · intro π hπ
        have hsimp := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · rw [Equiv.Perm.mul_apply, hpow0, π.apply_symm_apply]
        · exact (s.isSimpleWalk_comp_dihedral π
            (pow_mem (cyclicShift_mem_dihedralSubgroup N) _)).mpr hsimp
      · intro π₁ _ π₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rw [heq.1] at heq; exact mul_right_cancel heq.2
      · rintro ⟨k, π⟩ hmem
        obtain ⟨_, hπS⟩ := Finset.mem_product.mp hmem
        obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
        let τ := π * ((cyclicShift N) ^ k.val)⁻¹
        refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact (s.isSimpleWalk_comp_dihedral π
            (inv_mem (pow_mem (cyclicShift_mem_dihedralSubgroup N) _))).mpr hsimp
        · have hτ0 : τ.symm ⟨0, by omega⟩ = k := by
            change (π * ((cyclicShift N) ^ k.val)⁻¹)⁻¹ ⟨0, by omega⟩ = k
            rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
            have hπinv : π⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
              apply π.injective
              change π (π.symm ⟨0, by omega⟩) = _
              rw [π.apply_symm_apply, hπ0]
            rw [hπinv, hpow0]
          refine Prod.ext hτ0 ?_
          rw [hτ0]; exact inv_mul_cancel_right π ((cyclicShift N) ^ k.val)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by
    have h1 : N.factorial = N * ((N - 1) * (N - 2).factorial) := by
      have ha' := (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
      have hb' := (Nat.mul_factorial_pred (by omega : N - 1 ≠ 0)).symm
      rw [show N - 1 - 1 = N - 2 by omega] at hb'
      rw [ha', hb']
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    calc (N.factorial : ℝ) = ((N * ((N - 1) * (N - 2).factorial) : ℕ) : ℝ) := by rw [h1]
      _ = (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by push_cast; rw [hcast]; ring
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  rw [StepList.treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Sall.card : ℝ) / (N.factorial : ℝ) ≤ 2 / ((N : ℝ) - 1)
  rw [div_le_div_iff₀ hfac_pos hNm1_pos, hfac_eq]
  have hcard_real : (Sall.card : ℝ) ≤ 2 * (N : ℝ) * ((N - 2).factorial : ℝ) := by
    have hnat : Sall.card ≤ 2 * N * (N - 2).factorial := by
      rw [hSall_eq]
      calc N * Sroot.card ≤ N * (2 * (N - 2).factorial) := Nat.mul_le_mul_left _ hSroot_le
        _ = 2 * N * (N - 2).factorial := by ring
    exact_mod_cast hnat
  nlinarith

end Assembly

end ThreeRayMultiTinyC

end Rwd
