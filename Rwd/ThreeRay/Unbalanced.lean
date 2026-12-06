/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.Bound
public import Rwd.Umlaufsatz.Main
public import Rwd.ThreeRay.HullSpitzer

/-!
# Complete Resolution of the Unbalanced Three-Ray Depth-3 Regime (`b ≥ 7a - 1`)

This module proves `s.treatProb ≤ 2 / (n - 1)` for all three-ray depth-3 step lists `(3, a, b)`
with `3 ≤ a` and `7 * a - 1 ≤ b`, complementing `Rwd.ThreeRayBound.threeRay_stepList_treatProb_le`
(`3 ≤ a ≤ b ≤ 7 * a - 2`) to settle **all** three-ray depth-3 step lists `(3, a, b)`.

## Structure
* Section 1 (Lemma 5): Positive association of permutation prefix sums
  (`chebyshev_perm_prefixSum`) via induction on `b` and 1D Chebyshev's sum inequality.
* Section 2 (Lemma 7): Exact polynomial inequality `threeRay_unbalanced_poly` for all
  `3 ≤ a`, `7 * a - 1 ≤ b`.
* Section 3 (Lemmas 1–3): Reversal symmetry, turning-angle identity `n_AB - n_BA = 1`, and
  extreme-vertex conditions `c_1`, `c_5` for CCW simple three-ray polygons.
* Section 4 (Lemma 4 + Lemma 5 corollary): Decoupling and Raney bound `|E_1| ≤ (b+1)(b+2)(a+b-1)!`.
* Section 5 (Lemma 6 + Assembly): Exact expectation of `|E_2|` and final theorem
  `threeRay_stepList_treatProb_le_all`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Positive Association of Permutation Prefix Sums (Lemma 5) -/

/-- Prefix sum vector `X(σ) : Fin (b + 1) → ℝ` of a permutation `σ : Equiv.Perm (Fin b)` of
weights `c : Fin b → ℝ`: `X(σ) i = ∑_{j < i} c (σ j)`. -/
def permPrefixVec {b : ℕ} (c : Fin b → ℝ) (σ : Equiv.Perm (Fin b)) (i : Fin (b + 1)) : ℝ :=
  ∑ j : Fin b with j.val < i.val, c (σ j)

/-- **Positive Association of Permutation Prefix Sums (Lemma 5)**:
for any `b : ℕ`, any weights `c : Fin b → ℝ`, and any two coordinatewise non-decreasing
functions `f, g : (Fin (b + 1) → ℝ) → ℝ`,
`b! * ∑ σ ∈ S_b, f (permPrefixVec c σ) * g (permPrefixVec c σ) ≥
  (∑ σ ∈ S_b, f (permPrefixVec c σ)) * (∑ σ ∈ S_b, g (permPrefixVec c σ))`. -/
theorem chebyshev_perm_prefixSum :
    ∀ (b : ℕ) (c : Fin b → ℝ) (f g : (Fin (b + 1) → ℝ) → ℝ),
      (∀ x y : Fin (b + 1) → ℝ, (∀ i, x i ≤ y i) → f x ≤ f y) →
      (∀ x y : Fin (b + 1) → ℝ, (∀ i, x i ≤ y i) → g x ≤ g y) →
      (∑ σ : Equiv.Perm (Fin b), f (permPrefixVec c σ)) *
          (∑ σ : Equiv.Perm (Fin b), g (permPrefixVec c σ)) ≤
        (b.factorial : ℝ) *
          ∑ σ : Equiv.Perm (Fin b), f (permPrefixVec c σ) * g (permPrefixVec c σ) := by
  intro b
  induction b with
  | zero =>
    intro c f g _ _
    simp
  | succ b ih =>
    intro c f g hf hg
    -- Pick `iMax : Fin (b + 1)` maximizing `c`:
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (b + 1))) c
      Finset.univ_nonempty
    -- Equivalence `eRest : Fin b ≃ {x : Fin (b + 1) // x ≠ iMax}`:
    let restSet : Finset (Fin (b + 1)) := Finset.univ.erase iMax
    have hrest_card : restSet.card = b := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let eRest : Fin b ↪o Fin (b + 1) := restSet.orderEmbOfFin hrest_card
    have heRest_ne : ∀ j : Fin b, eRest j ≠ iMax := fun j =>
      (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem restSet hrest_card j)).1
    let c' : Fin b → ℝ := fun j => c (eRest j)
    -- Biject `Fin (b + 1) × Equiv.Perm (Fin b)` onto `Equiv.Perm (Fin (b + 1))` by placing
    -- `iMax` at position `p : Fin (b + 1)` and filling the remaining `b` positions in order
    -- with `eRest ∘ τ`:
    let ins (p : Fin (b + 1)) (τ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (b + 1)) :=
      let hfun : Fin (b + 1) → Fin (b + 1) := fun q =>
        if hlt : q.val < p.val then eRest (τ ⟨q.val, by omega⟩)
        else if heq : q.val = p.val then iMax
        else eRest (τ ⟨q.val - 1, by omega⟩)
      have hinj : Function.Injective hfun := by
        intro q₁ q₂ h
        dsimp only [hfun] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        · have hv := congrArg Fin.val (τ.injective (eRest.injective h))
          exact Fin.ext (by simpa using hv)
        · exact absurd h (heRest_ne _)
        · have hv := congrArg Fin.val (τ.injective (eRest.injective h))
          simp at hv; omega
        · exact absurd h.symm (heRest_ne _)
        · exact Fin.ext (by omega)
        · exact absurd h.symm (heRest_ne _)
        · have hv := congrArg Fin.val (τ.injective (eRest.injective h))
          simp at hv; omega
        · exact absurd h (heRest_ne _)
        · have hv := congrArg Fin.val (τ.injective (eRest.injective h))
          simp at hv; exact Fin.ext (by omega)
      Equiv.ofBijective hfun (Finite.injective_iff_bijective.mp hinj)
    have hins_bij :
        Function.Bijective (fun x : Fin (b + 1) × Equiv.Perm (Fin b) => ins x.1 x.2) := by
      have hinj : Function.Injective (fun x : Fin (b + 1) × Equiv.Perm (Fin b) => ins x.1 x.2) := by
        intro ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h
        have hp : p₁ = p₂ := by
          have h1 := congrArg (fun σ => σ p₁) h
          dsimp only [ins, Equiv.ofBijective_apply] at h1
          have hlt1 : ¬ p₁.val < p₁.val := lt_irrefl _
          simp only [hlt1, ↓reduceDIte] at h1
          split_ifs at h1 with hlt2 heq2
          · exact absurd h1.symm (heRest_ne _)
          · exact Fin.ext heq2
          · exact absurd h1.symm (heRest_ne _)
        subst hp
        congr 1
        ext j
        by_cases hj : j.val < p₁.val
        · have h1 := congrArg (fun σ => σ ⟨j.val, by omega⟩) h
          dsimp only [ins, Equiv.ofBijective_apply] at h1
          simp only [hj, ↓reduceDIte] at h1
          exact congrArg Fin.val (eRest.injective h1)
        · have h1 := congrArg (fun σ => σ ⟨j.val + 1, by omega⟩) h
          dsimp only [ins, Equiv.ofBijective_apply] at h1
          have hnot1 : ¬ (j.val + 1 < p₁.val) := by omega
          have hnot2 : ¬ (j.val + 1 = p₁.val) := by omega
          simp only [hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel] at h1
          exact congrArg Fin.val (eRest.injective h1)
      have hcard : Fintype.card (Fin (b + 1) × Equiv.Perm (Fin b)) =
          Fintype.card (Equiv.Perm (Fin (b + 1))) := by
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
          Fintype.card_fin, Nat.factorial_succ]
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
    let eIns : Fin (b + 1) × Equiv.Perm (Fin b) ≃ Equiv.Perm (Fin (b + 1)) :=
      Equiv.ofBijective _ hins_bij
    -- Formula for `permPrefixVec c (ins p τ)` in terms of `permPrefixVec c' τ`:
    have hpref_ins : ∀ (p : Fin (b + 1)) (τ : Equiv.Perm (Fin b)) (i : Fin (b + 2)),
        permPrefixVec c (ins p τ) i =
          if hi : i.val ≤ p.val then permPrefixVec c' τ ⟨i.val, by omega⟩
          else permPrefixVec c' τ ⟨i.val - 1, by omega⟩ + c iMax := by
      intro p τ i
      unfold permPrefixVec
      split_ifs with hi
      · refine Finset.sum_bij (fun q hq => ⟨q.val, by have := (Finset.mem_filter.mp hq).2; omega⟩)
          ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          exact ⟨⟨j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        · intro q hq
          have hlt : q.val < p.val := by have := (Finset.mem_filter.mp hq).2; omega
          simp only [ins, Equiv.ofBijective_apply, hlt, ↓reduceDIte, c']
      · push Not at hi
        -- Split `{q | q.val < i.val}` into `p` and `{q | q.val < i.val ∧ q ≠ p}`!
        have hp_in : p ∈ Finset.univ.filter fun q : Fin (b + 1) => q.val < i.val :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [← Finset.sum_erase_add _ _ hp_in]
        have hcp : c (ins p τ p) = c iMax := by
          simp only [ins, Equiv.ofBijective_apply, lt_irrefl, ↓reduceDIte]
        rw [hcp]
        congr 1
        refine Finset.sum_bij (fun q hq =>
            if hlt : q.val < p.val then ⟨q.val, by omega⟩
            else ⟨q.val - 1, by
              have := (Finset.mem_erase.mp hq).1
              have : q.val ≠ p.val := fun h => this (Fin.ext h); omega⟩)
          ?_ ?_ ?_ ?_
        · intro q hq
          have hne : q ≠ p := (Finset.mem_erase.mp hq).1
          have hqi : q.val < i.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
          split_ifs with hlt
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
          · have hgt : p.val < q.val := lt_of_le_of_ne (by omega) (fun h => hne (Fin.ext h.symm))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
        · intro q₁ hq₁ q₂ hq₂ h
          have hne₁ : q₁ ≠ p := (Finset.mem_erase.mp hq₁).1
          have hne₂ : q₂ ≠ p := (Finset.mem_erase.mp hq₂).1
          split_ifs at h with h1 h2 h2
          · exact Fin.ext (by simpa using congrArg Fin.val h)
          · have hv := congrArg Fin.val h; simp at hv
            have : p.val < q₂.val := lt_of_le_of_ne (by omega) (fun hh => hne₂ (Fin.ext hh.symm))
            omega
          · have hv := congrArg Fin.val h; simp at hv
            have : p.val < q₁.val := lt_of_le_of_ne (by omega) (fun hh => hne₁ (Fin.ext hh.symm))
            omega
          · have hv := congrArg Fin.val h; simp at hv
            have : p.val < q₁.val := lt_of_le_of_ne (by omega) (fun hh => hne₁ (Fin.ext hh.symm))
            have : p.val < q₂.val := lt_of_le_of_ne (by omega) (fun hh => hne₂ (Fin.ext hh.symm))
            exact Fin.ext (by omega)
        · intro j hj
          have hji : j.val < i.val - 1 := (Finset.mem_filter.mp hj).2
          by_cases hjp : j.val < p.val
          · refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩, ?_⟩
            simp only [hjp, ↓reduceDIte]
          · refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩, ?_⟩
            have hnot : ¬ (j.val + 1 < p.val) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
        · intro q hq
          have hne : q ≠ p := (Finset.mem_erase.mp hq).1
          have hne_v : q.val ≠ p.val := fun h => hne (Fin.ext h)
          dsimp only [ins, Equiv.ofBijective_apply, c']
          by_cases hlt : q.val < p.val
          · simp only [hlt, ↓reduceDIte]
          · simp only [hlt, hne_v, ↓reduceDIte]
    -- Step 1: For fixed `p`, `f (permPrefixVec c (ins p τ))` and `g (permPrefixVec c (ins p τ))`
    -- are coordinatewise non-decreasing in `permPrefixVec c' τ`, so IH applies!
    let fbar (p : Fin (b + 1)) : ℝ := ∑ τ : Equiv.Perm (Fin b), f (permPrefixVec c (ins p τ))
    let gbar (p : Fin (b + 1)) : ℝ := ∑ τ : Equiv.Perm (Fin b), g (permPrefixVec c (ins p τ))
    have hIH_p : ∀ p : Fin (b + 1),
        fbar p * gbar p ≤ (b.factorial : ℝ) *
          ∑ τ : Equiv.Perm (Fin b),
            f (permPrefixVec c (ins p τ)) * g (permPrefixVec c (ins p τ)) := by
      intro p
      let lift (x : Fin (b + 1) → ℝ) (i : Fin (b + 2)) : ℝ :=
        if hi : i.val ≤ p.val then x ⟨i.val, by omega⟩ else x ⟨i.val - 1, by omega⟩ + c iMax
      have hlift_mono : ∀ x y : Fin (b + 1) → ℝ, (∀ j, x j ≤ y j) → ∀ i, lift x i ≤ lift y i := by
        intro x y hxy i; dsimp only [lift]; split_ifs
        · exact hxy _
        · linarith [hxy ⟨i.val - 1, by omega⟩]
      have h1 := ih c' (fun x => f (lift x)) (fun x => g (lift x))
        (fun x y hxy => hf _ _ (hlift_mono x y hxy))
        (fun x y hxy => hg _ _ (hlift_mono x y hxy))
      have heq_f : ∀ τ, f (lift (permPrefixVec c' τ)) = f (permPrefixVec c (ins p τ)) := fun τ => by
        congr 1; ext i; exact (hpref_ins p τ i).symm
      have heq_g : ∀ τ, g (lift (permPrefixVec c' τ)) = g (permPrefixVec c (ins p τ)) := fun τ => by
        congr 1; ext i; exact (hpref_ins p τ i).symm
      simpa only [fbar, gbar, heq_f, heq_g] using h1
    -- Step 2: `p ↦ permPrefixVec c (ins p τ)` is coordinatewise ANTITONE in `p`!
    have hanti_step : ∀ (p₁ p₂ : Fin (b + 1)), p₁ ≤ p₂ →
        ∀ (τ : Equiv.Perm (Fin b)) (i : Fin (b + 2)),
          permPrefixVec c (ins p₂ τ) i ≤ permPrefixVec c (ins p₁ τ) i := by
      -- Prove step `p.val + 1` ≤ `p.val`, then induct on `p₂.val - p₁.val`!
      have hstep1 : ∀ (k : ℕ) (hk : k + 1 < b + 1) (τ : Equiv.Perm (Fin b)) (i : Fin (b + 2)),
          permPrefixVec c (ins ⟨k + 1, hk⟩ τ) i ≤ permPrefixVec c (ins ⟨k, by omega⟩ τ) i := by
        intro k hk τ i
        rw [hpref_ins ⟨k + 1, hk⟩ τ i, hpref_ins ⟨k, by omega⟩ τ i]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · change i.val ≤ k + 1 at h1; change ¬ (i.val ≤ k) at h2
          have hik : i.val = k + 1 := by omega
          have hdiff : permPrefixVec c' τ ⟨i.val, by omega⟩ =
              permPrefixVec c' τ ⟨i.val - 1, by omega⟩ + c' (τ ⟨k, by omega⟩) := by
            unfold permPrefixVec
            have hset : (Finset.univ.filter fun j : Fin b => j.val < i.val) =
                insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin b => j.val < i.val - 1) := by
              ext j; simp [Fin.ext_iff]; omega
            rw [hset, Finset.sum_insert (by simp; omega)]; ring
          rw [hdiff]
          have hle : c' (τ ⟨k, by omega⟩) ≤ c iMax := hiMax _ (Finset.mem_univ _)
          linarith
        · change ¬ (i.val ≤ k + 1) at h1; change i.val ≤ k at h2; omega
        · exact le_rfl
      intro p₁ p₂ hle τ i
      rcases p₁ with ⟨m₁, hm₁⟩; rcases p₂ with ⟨m₂, hm₂⟩
      change m₁ ≤ m₂ at hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simp
      | succ d ihd =>
        exact le_trans (hstep1 (m₁ + d) hm₂ τ i) (ihd (by omega) (by omega))
    have hfbar_anti : Antitone fbar := fun p₁ p₂ hle =>
      Finset.sum_le_sum fun τ _ => hf _ _ (hanti_step p₁ p₂ hle τ)
    have hgbar_anti : Antitone gbar := fun p₁ p₂ hle =>
      Finset.sum_le_sum fun τ _ => hg _ _ (hanti_step p₁ p₂ hle τ)
    -- Step 3: 1D Chebyshev's sum inequality on `Fin (b + 1)`!
    have hcheb : (∑ p : Fin (b + 1), fbar p) * (∑ p : Fin (b + 1), gbar p) ≤
        ((b + 1 : ℕ) : ℝ) * ∑ p : Fin (b + 1), fbar p * gbar p := by
      have hnn : 0 ≤ ∑ p : Fin (b + 1), ∑ q : Fin (b + 1),
          (fbar p - fbar q) * (gbar p - gbar q) := by
        refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
        rcases le_total p q with hpq | hqp
        · exact mul_nonneg (sub_nonneg.mpr (hfbar_anti hpq)) (sub_nonneg.mpr (hgbar_anti hpq))
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hfbar_anti hqp)) (sub_nonpos.mpr (hgbar_anti hqp))
      have hexp : ∑ p : Fin (b + 1), ∑ q : Fin (b + 1),
            (fbar p - fbar q) * (gbar p - gbar q) =
          2 * (((b + 1 : ℕ) : ℝ) * (∑ p : Fin (b + 1), fbar p * gbar p) -
            (∑ p : Fin (b + 1), fbar p) * (∑ p : Fin (b + 1), gbar p)) := by
        have hterm : ∀ p q : Fin (b + 1), (fbar p - fbar q) * (gbar p - gbar q) =
            fbar p * gbar p - fbar p * gbar q - fbar q * gbar p + fbar q * gbar q := by
          intro p q; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]; ring
      linarith
    -- Combine via `eIns`:
    have hsum_f : ∑ σ : Equiv.Perm (Fin (b + 1)), f (permPrefixVec c σ) =
        ∑ p : Fin (b + 1), fbar p := by
      rw [← Equiv.sum_comp eIns, Fintype.sum_prod_type]; rfl
    have hsum_g : ∑ σ : Equiv.Perm (Fin (b + 1)), g (permPrefixVec c σ) =
        ∑ p : Fin (b + 1), gbar p := by
      rw [← Equiv.sum_comp eIns, Fintype.sum_prod_type]; rfl
    have hsum_fg : ∑ σ : Equiv.Perm (Fin (b + 1)),
          f (permPrefixVec c σ) * g (permPrefixVec c σ) =
        ∑ p : Fin (b + 1), ∑ τ : Equiv.Perm (Fin b),
          f (permPrefixVec c (ins p τ)) * g (permPrefixVec c (ins p τ)) := by
      rw [← Equiv.sum_comp eIns, Fintype.sum_prod_type]; rfl
    rw [hsum_f, hsum_g, hsum_fg, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    calc (∑ p : Fin (b + 1), fbar p) * (∑ p : Fin (b + 1), gbar p)
        ≤ ((b + 1 : ℕ) : ℝ) * ∑ p : Fin (b + 1), fbar p * gbar p := hcheb
      _ ≤ ((b + 1 : ℕ) : ℝ) * ∑ p : Fin (b + 1), ((b.factorial : ℝ) *
            ∑ τ : Equiv.Perm (Fin b),
              f (permPrefixVec c (ins p τ)) * g (permPrefixVec c (ins p τ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hIH_p p) (Nat.cast_nonneg _)
      _ = ((b + 1 : ℕ) : ℝ) * ((b.factorial : ℝ) *
            ∑ p : Fin (b + 1), ∑ τ : Equiv.Perm (Fin b),
              f (permPrefixVec c (ins p τ)) * g (permPrefixVec c (ins p τ))) := by
          rw [← Finset.mul_sum]

/-! ### Section 2: Algebraic Polynomial Inequality for `b ≥ 7a - 1` (Lemma 7) -/

/-- **Lemma 7 (Algebraic Assembly Inequality)**:
for all `a ≥ 3` and `b ≥ 7 * a - 1` (with `k = a + b`),
`(b + 1)(b + 2)(k - 1)(k - 2) + 3a(a - 1)^2(a - 2) + 12a(a - 1)(k - 2) + 12a(a - 1)b(b - 1) ≤
  (a + b)(a + b + 1)(k - 1)(k - 2)`. -/
lemma threeRay_unbalanced_poly {a b : ℕ} (ha : 3 ≤ a) (hb : 7 * a - 1 ≤ b) :
    ((b + 1 : ℤ) * (b + 2) * ((a + b : ℤ) - 1) * ((a + b : ℤ) - 2)) +
      (3 * (a : ℤ) * ((a : ℤ) - 1) ^ 2 * ((a : ℤ) - 2) +
       12 * (a : ℤ) * ((a : ℤ) - 1) * ((a + b : ℤ) - 2) +
       12 * (a : ℤ) * ((a : ℤ) - 1) * (b : ℤ) * ((b : ℤ) - 1)) ≤
    ((a + b : ℤ) * ((a + b : ℤ) + 1) * ((a + b : ℤ) - 1) * ((a + b : ℤ) - 2)) := by
  set u : ℤ := (a : ℤ) - 3
  set t : ℤ := (b : ℤ) - (7 * (a : ℤ) - 1)
  have hu : 0 ≤ u := by omega
  have ht : 0 ≤ t := by omega
  have ha_eq : (a : ℤ) = u + 3 := by omega
  have hb_eq : (b : ℤ) = 7 * u + 20 + t := by omega
  have hdiff : ((a + b : ℤ) * ((a + b : ℤ) + 1) * ((a + b : ℤ) - 1) * ((a + b : ℤ) - 2)) -
      (((b + 1 : ℤ) * (b + 2) * ((a + b : ℤ) - 1) * ((a + b : ℤ) - 2)) +
        (3 * (a : ℤ) * ((a : ℤ) - 1) ^ 2 * ((a : ℤ) - 2) +
         12 * (a : ℤ) * ((a : ℤ) - 1) * ((a + b : ℤ) - 2) +
         12 * (a : ℤ) * ((a : ℤ) - 1) * (b : ℤ) * ((b : ℤ) - 1))) =
      369 * u ^ 4 + 200 * u ^ 3 * t + 35 * u ^ 2 * t ^ 2 + 2 * u * t ^ 3 +
      3624 * u ^ 3 + 1469 * u ^ 2 * t + 165 * u * t ^ 2 + 4 * t ^ 3 +
      13221 * u ^ 2 + 3557 * u * t + 190 * t ^ 2 + 21234 * u + 2838 * t + 12672 := by
    rw [ha_eq, hb_eq]; ring
  have hpos : 0 ≤ 369 * u ^ 4 + 200 * u ^ 3 * t + 35 * u ^ 2 * t ^ 2 + 2 * u * t ^ 3 +
      3624 * u ^ 3 + 1469 * u ^ 2 * t + 165 * u * t ^ 2 + 4 * t ^ 3 +
      13221 * u ^ 2 + 3557 * u * t + 190 * t ^ 2 + 21234 * u + 2838 * t + 12672 := by
    positivity
  linarith


/-! ### Section 3: Orientation, Turning-Angle Identity, and Extreme Vertices (Lemmas 1–3) -/

/-- Ray classification for `threeRayStepList`: `0 = B`, `1 = C`, `2 = A`. -/
def threeRayType (nB nC : ℕ) (x : Fin (nB + nC + 3)) : Fin 3 :=
  if x.val < nB then 0
  else if x.val < nB + nC then 1
  else 2

/-- Number of cyclic transitions from ray `r₁` to ray `r₂` in a three-ray permutation `π`. -/
def threeRayTransCount (nB nC : ℕ) (π : Equiv.Perm (Fin (nB + nC + 3))) (r₁ r₂ : Fin 3) : ℕ :=
  (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
    threeRayType nB nC (π t) = r₁ ∧ threeRayType nB nC (π (t + 1)) = r₂).card

/-- A permutation `π` is *CW simple* for `s` if it is simple and has `turningSum = -(2 * π)`.
In the `(u, v)` coordinates of `threeRayStepList` (`B = (+b,+b)`, `C = (+c,-c)`, `A = (-2a,0)`),
CW simple polygons are the ones satisfying `n_AB - n_BA = 1`, `c_1`, and `c_5`. -/
def IsCwSimple {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ h : s.IsSimpleWalk π, (SimplePoly.ofStepList hn s π h).turningSum = -(2 * Real.pi)

/-- **Lemma 1 (Reversal Symmetry)**:
for any `s : StepList n` (`n ≥ 3`), `#{simple} = 2 * #{CW simple}`. -/
lemma card_isSimpleWalk_eq_two_mul_isCwSimple {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : StepList n) :
    letI := Classical.decPred s.IsSimpleWalk
    letI := Classical.decPred (IsCwSimple hn s)
    (Finset.univ.filter s.IsSimpleWalk).card =
      2 * (Finset.univ.filter (IsCwSimple hn s)).card := by
  classical
  let rev (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := π * reversePerm n
  have hrev_inv : ∀ π, rev (rev π) = π := fun π => by
    ext i; simp [rev, Equiv.Perm.coe_mul, reversePerm_apply]
  have hrev_simp : ∀ π, s.IsSimpleWalk π → s.IsSimpleWalk (rev π) := fun π h =>
    (s.isSimpleWalk_comp_reversePerm π).mpr h
  have hrev_turn : ∀ (π : Equiv.Perm (Fin n)) (h : s.IsSimpleWalk π),
      (SimplePoly.ofStepList hn s (rev π) (hrev_simp π h)).turningSum =
        -(SimplePoly.ofStepList hn s π h).turningSum := by
    intro π h
    rw [← SimplePoly.turningSum_reverse (SimplePoly.ofStepList hn s π h)]
    rw [SimplePoly.turningSum_ofStepList hn s (rev π) (hrev_simp π h)]
    unfold SimplePoly.turningSum
    -- `ofStepList π` has edge `j ↦ s.steps (π j)`, so its `.reverse` has
    -- `edge i = -(edge (Fin.rev (i + 1))) = -(s.steps (π (Fin.rev (i + 1))))`.
    -- Meanwhile `rev π (i + 1) = π (Fin.rev (i + 1))`, so shifting `i ↦ i - 1` matches them!
    have hedge : ∀ j : Fin n, (SimplePoly.ofStepList hn s π h).edge j = s.steps (π j) := by
      intro j
      have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      simp only [SimplePoly.edge, SimplePoly.ofStepList]
      by_cases hlt : j.val + 1 < n
      · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
      · have hlast : j.val + 1 = n := by omega
        have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        have hws := s.waypoint_succ π j; rw [hlast] at hws
        rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
    refine Finset.sum_bij (fun i _ => i - 1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => sub_left_inj.mp heq)
      (fun j _ => ⟨j + 1, Finset.mem_univ _, add_sub_cancel_right j 1⟩) (fun i _ => ?_)
    have hrev_edge : ∀ k : Fin n,
        (SimplePoly.ofStepList hn s π h).reverse.edge k = -s.steps (π (Fin.rev (k + 1))) := by
      intro k
      have hrev1 : Fin.rev (k + 1) + 1 = Fin.rev k := by rw [Fin.rev_add]; abel
      have he : (SimplePoly.ofStepList hn s π h).reverse.edge k =
          -((SimplePoly.ofStepList hn s π h).edge (Fin.rev (k + 1))) := by
        simp only [SimplePoly.edge, SimplePoly.reverse]; rw [← hrev1]; abel
      rw [he, hedge]
    rw [hrev_edge (i - 1), hrev_edge (i - 1 + 1), sub_add_cancel, turnAngle_neg_both]
    rfl
  let S := Finset.univ.filter s.IsSimpleWalk
  let Scw := Finset.univ.filter (IsCwSimple hn s)
  let Sccw := Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    ∃ h : s.IsSimpleWalk π, (SimplePoly.ofStepList hn s π h).turningSum = 2 * Real.pi
  have hpart : S = Scw ∪ Sccw := by
    ext π; simp only [S, Scw, Sccw, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and, IsCwSimple]
    constructor
    · intro h
      rcases (SimplePoly.ofStepList hn s π h).turningSum_eq_pm_two_pi with hpos | hneg
      · exact Or.inr ⟨h, hpos⟩
      · exact Or.inl ⟨h, hneg⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Scw Sccw := by
    rw [Finset.disjoint_left]; intro π h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, ht1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, ht2⟩
    have : -(2 * Real.pi) = 2 * Real.pi := ht1.symm.trans ht2
    linarith [Real.pi_pos]
  have hcard_eq : Sccw.card = Scw.card := by
    refine Finset.card_bij (fun π _ => rev π) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hs, ht⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_simp π hs, ?_⟩
      rw [hrev_turn π hs, ht]
    · intro π₁ _ π₂ _ h
      have := congrArg rev h; rwa [hrev_inv, hrev_inv] at this
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hs, ht⟩
      refine ⟨rev π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_simp π hs, ?_⟩, hrev_inv π⟩
      rw [hrev_turn π hs, ht, neg_neg]
  change S.card = 2 * Scw.card
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

/-- **Lemma 2 (Turning-Angle Identity)**:
every CW simple permutation `π` for `threeRayStepList` satisfies `n_AB - n_BA = 1`. -/
lemma transCount_AB_sub_BA_eq_one {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hcw : IsCwSimple (by omega) (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    (threeRayTransCount nB nC π 2 0 : ℤ) - (threeRayTransCount nB nC π 0 2 : ℤ) = 1 := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  rw [SimplePoly.turningSum_ofStepList (by omega) s π hsimp] at hturn
  -- Flow conservation on the 3-state transition multigraph:
  have hflow : ∀ r : Fin 3,
      ∑ r' : Fin 3, threeRayTransCount nB nC π r r' =
      ∑ r' : Fin 3, threeRayTransCount nB nC π r' r := by
    intro r
    have h1 : ∑ r' : Fin 3, threeRayTransCount nB nC π r r' =
        (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π t) = r).card := by
      unfold threeRayTransCount
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.2.symm.trans (Finset.mem_filter.mp ht2).2.2)
    have h2 : ∑ r' : Fin 3, threeRayTransCount nB nC π r' r =
        (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π (t + 1)) = r).card := by
      unfold threeRayTransCount
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.1.symm.trans (Finset.mem_filter.mp ht2).2.1)
    rw [h1, h2]
    refine Finset.card_bij (fun t _ => t - 1) ?_ ?_ ?_
    · intro t ht; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sub_add_cancel]; exact (Finset.mem_filter.mp ht).2
    · intro _ _ _ _ h; exact sub_left_inj.mp h
    · intro t ht
      exact ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
        add_sub_cancel_right t 1⟩
  have hflow0 := hflow 0
  have hflow2 := hflow 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hflow0 hflow2
  have hstep_angle : ∀ t : Fin (nB + nC + 3),
      turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
        match threeRayType nB nC (π t), threeRayType nB nC (π (t + 1)) with
        | 0, 1 => -(Real.pi / 2)
        | 1, 0 => Real.pi / 2
        | 1, 2 => -(3 * Real.pi / 4)
        | 2, 1 => 3 * Real.pi / 4
        | 2, 0 => -(3 * Real.pi / 4)
        | 0, 2 => 3 * Real.pi / 4
        | _, _ => 0 := by
    intro t
    have hdir : ∀ x : Fin (nB + nC + 3),
        ∃ cpos : ℝ, 0 < cpos ∧ s.steps x =
          match threeRayType nB nC x with
          | 0 => cpos • ((1, 1) : Plane)
          | 1 => cpos • ((1, -1) : Plane)
          | 2 => cpos • ((-2, 0) : Plane) := by
      intro x
      by_cases h1 : x.val < nB
      · have h2 : x.val < nB + nC := by omega
        refine ⟨b ⟨x.val, h1⟩, hb _, ?_⟩
        simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
          Prod.smul_mk, smul_eq_mul, mul_one]
      · by_cases h2 : x.val < nB + nC
        · refine ⟨c ⟨x.val - nB, by omega⟩, hc _, ?_⟩
          simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_one, mul_neg]
        · refine ⟨a ⟨x.val - (nB + nC), by omega⟩, ha _, ?_⟩
          simp only [s, threeRayStepList, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_zero]
          ext
          · simp; ring
          · simp
    obtain ⟨c₁, hc₁, hs₁⟩ := hdir (π t)
    obtain ⟨c₂, hc₂, hs₂⟩ := hdir (π (t + 1))
    rw [hs₁, hs₂]
    have hself : ∀ u : Plane, u ≠ 0 → turnAngle u u = 0 := fun u hu => by
      simpa using turnAngle_eq_zero_of_pos_smul hu zero_lt_one
    rcases threeRayType nB nC (π t) with ⟨r₁, hr₁⟩
    rcases threeRayType nB nC (π (t + 1)) with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      (simp only [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂,
        turnAngle_BA, turnAngle_AC, turnAngle_CB, turnAngle_AB, turnAngle_CA, turnAngle_BC];
       try rfl)
    · exact hself (1, 1) (fun h => by norm_num [Prod.ext_iff] at h)
    · exact hself (1, -1) (fun h => by norm_num [Prod.ext_iff] at h)
    · exact hself (-2, 0) (fun h => by norm_num [Prod.ext_iff] at h)
  -- Group `∑ t, turnAngle ...` by `(threeRayType (π t), threeRayType (π (t + 1)))`:
  have hsum_val : ∑ t : Fin (nB + nC + 3), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
      (-(Real.pi / 2)) * (threeRayTransCount nB nC π 0 1 : ℝ) +
      (Real.pi / 2) * (threeRayTransCount nB nC π 1 0 : ℝ) +
      (-(3 * Real.pi / 4)) * (threeRayTransCount nB nC π 1 2 : ℝ) +
      (3 * Real.pi / 4) * (threeRayTransCount nB nC π 2 1 : ℝ) +
      (-(3 * Real.pi / 4)) * (threeRayTransCount nB nC π 2 0 : ℝ) +
      (3 * Real.pi / 4) * (threeRayTransCount nB nC π 0 2 : ℝ) := by
    let w : Fin 3 × Fin 3 → ℝ := fun p =>
      match p.1, p.2 with
      | 0, 1 => -(Real.pi / 2)
      | 1, 0 => Real.pi / 2
      | 1, 2 => -(3 * Real.pi / 4)
      | 2, 1 => 3 * Real.pi / 4
      | 2, 0 => -(3 * Real.pi / 4)
      | 0, 2 => 3 * Real.pi / 4
      | _, _ => 0
    have hgroup : ∑ t : Fin (nB + nC + 3), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
        ∑ p : Fin 3 × Fin 3, w p * (threeRayTransCount nB nC π p.1 p.2 : ℝ) := by
      have h1 : ∑ t : Fin (nB + nC + 3), turnAngle (s.steps (π t)) (s.steps (π (t + 1))) =
          ∑ t : Fin (nB + nC + 3), w (threeRayType nB nC (π t), threeRayType nB nC (π (t + 1))) :=
        Finset.sum_congr rfl fun t _ => hstep_angle t
      rw [h1]
      trans ∑ p : Fin 3 × Fin 3,
          ∑ _t ∈ Finset.univ.filter (fun t : Fin (nB + nC + 3) =>
            threeRayType nB nC (π t) = p.1 ∧ threeRayType nB nC (π (t + 1)) = p.2), w p
      · symm
        calc ∑ p : Fin 3 × Fin 3, ∑ _t ∈ Finset.univ.filter (fun t =>
                threeRayType nB nC (π t) = p.1 ∧ threeRayType nB nC (π (t + 1)) = p.2), w p
            = ∑ p : Fin 3 × Fin 3, ∑ t ∈ Finset.univ.filter (fun t =>
                (threeRayType nB nC (π t), threeRayType nB nC (π (t + 1))) = p),
                w (threeRayType nB nC (π t), threeRayType nB nC (π (t + 1))) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              have hfeq : (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
                  threeRayType nB nC (π t) = p.1 ∧ threeRayType nB nC (π (t + 1)) = p.2) =
                (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
                  (threeRayType nB nC (π t), threeRayType nB nC (π (t + 1))) = p) := by
                ext t; simp [Prod.ext_iff]
              rw [hfeq]
              exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = ∑ t : Fin (nB + nC + 3),
                w (threeRayType nB nC (π t), threeRayType nB nC (π (t + 1))) :=
              Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [hgroup, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, w]
    ring
  rw [hsum_val] at hturn
  have hf0R : (threeRayTransCount nB nC π 0 1 : ℝ) + (threeRayTransCount nB nC π 0 2 : ℝ) =
      (threeRayTransCount nB nC π 1 0 : ℝ) + (threeRayTransCount nB nC π 2 0 : ℝ) := by
    have : threeRayTransCount nB nC π 0 1 + threeRayTransCount nB nC π 0 2 =
        threeRayTransCount nB nC π 1 0 + threeRayTransCount nB nC π 2 0 := by omega
    exact_mod_cast this
  have hf2R : (threeRayTransCount nB nC π 2 0 : ℝ) + (threeRayTransCount nB nC π 2 1 : ℝ) =
      (threeRayTransCount nB nC π 0 2 : ℝ) + (threeRayTransCount nB nC π 1 2 : ℝ) := by
    have : threeRayTransCount nB nC π 2 0 + threeRayTransCount nB nC π 2 1 =
        threeRayTransCount nB nC π 0 2 + threeRayTransCount nB nC π 1 2 := by omega
    exact_mod_cast this
  have hreal : ((threeRayTransCount nB nC π 2 0 : ℝ) - (threeRayTransCount nB nC π 0 2 : ℝ)) *
      (-(2 * Real.pi)) = -(2 * Real.pi) := by
    linear_combination hturn + (Real.pi / 2) * hf0R - (3 * Real.pi / 4) * hf2R
  have hreal1 : (threeRayTransCount nB nC π 2 0 : ℝ) - (threeRayTransCount nB nC π 0 2 : ℝ) = 1 :=
    mul_right_cancel₀ (show -(2 * Real.pi) ≠ 0 by linarith [Real.pi_pos])
      (by simpa [one_mul] using hreal)
  exact_mod_cast hreal1

/-- Orientation-preserving similarity `L₅(u, v) = (u - v, u + v)` (`√2 · rot45`). -/
noncomputable def rot45Scale : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap
    { toFun := fun p => (p.1 - p.2, p.1 + p.2)
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
    { toFun := fun p => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
    (by ext <;> simp <;> norm_num)
    (by ext <;> simp)

lemma det2_rot45Scale (p q : Plane) : det2 (rot45Scale p) (rot45Scale q) = 2 * det2 p q := by
  simp only [rot45Scale, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk, det2]; ring

lemma turnAngle_rot45Scale (p q : Plane) :
    turnAngle (rot45Scale p) (rot45Scale q) = turnAngle p q := by
  unfold turnAngle
  have h1 : toComplex (rot45Scale p) = (⟨1, 1⟩ : ℂ) * toComplex p := by
    apply Complex.ext
    · simp [rot45Scale, toComplex]
    · simp [rot45Scale, toComplex]; ring
  have h2 : toComplex (rot45Scale q) = (⟨1, 1⟩ : ℂ) * toComplex q := by
    apply Complex.ext
    · simp [rot45Scale, toComplex]
    · simp [rot45Scale, toComplex]; ring
  have hne : (⟨1, 1⟩ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  rw [h1, h2, mul_div_mul_left _ _ hne]

lemma turningSum_mapRot45Scale {K : ℕ} [NeZero K] (P : SimplePoly K) :
    (P.mapLinear rot45Scale).turningSum = P.turningSum := by
  unfold SimplePoly.turningSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∀ j, (P.mapLinear rot45Scale).edge j = rot45Scale (P.edge j) := fun j => by
    simp [SimplePoly.edge, SimplePoly.mapLinear, map_sub]
  rw [he i, he (i + 1), turnAngle_rot45Scale]

/-- **Lemma 3a (Extreme-Vertex Condition `c₁`)**:
every CW simple permutation `π` for `threeRayStepList` has a min-`v` vertex `i_min` whose incoming
step is `C` (`1`) and whose outgoing step is `A` (`2`). -/
lemma cw_threeRay_c1 {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hcw : IsCwSimple (by omega) (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∃ i_min : Fin (nB + nC + 3),
      (∀ j : Fin (nB + nC + 3),
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i_min.val).2 ≤
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).2) ∧
      threeRayType nB nC (π (i_min - 1)) = 1 ∧
      threeRayType nB nC (π i_min) = 2 := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  let P := SimplePoly.ofStepList (by omega) s π hsimp
  let τ : Fin (nB + nC + 3) → ThreeRayType := fun i =>
    match threeRayType nB nC (π i) with
    | 0 => .B
    | 1 => .C
    | 2 => .A
  have hedge : ∀ j : Fin (nB + nC + 3), P.edge j = s.steps (π j) := by
    intro j
    have h1val : (1 : Fin (nB + nC + 3)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [P, SimplePoly.edge, SimplePoly.ofStepList]
    by_cases hlt : j.val + 1 < nB + nC + 3
    · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
    · have hlast : j.val + 1 = nB + nC + 3 := by omega
      have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π j; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  have hτ : ∀ i : Fin (nB + nC + 3), OnThreeRay (τ i) (P.edge i) := by
    intro i; rw [hedge i]
    by_cases h1 : (π i).val < nB
    · have h2 : (π i).val < nB + nC := by omega
      simp only [τ, s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
        OnThreeRay]
      exact ⟨hb _, trivial⟩
    · by_cases h2 : (π i).val < nB + nC
      · simp only [τ, s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
          OnThreeRay]
        exact ⟨hc _, trivial⟩
      · simp only [τ, s, threeRayStepList, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte,
          OnThreeRay]
        exact ⟨by linarith [ha ⟨(π i).val - (nB + nC), by omega⟩], trivial⟩
  obtain ⟨i_min, hmin_v, _, hin_C, hcase⟩ := threeRay_min_vertex_dichotomy P τ hτ
  have hout_A : τ i_min = .A := by
    rcases hcase with ⟨hA, _⟩ | ⟨_, hpos⟩
    · exact hA
    · exfalso; have : -(2 * Real.pi) = 2 * Real.pi := hturn.symm.trans hpos; linarith [Real.pi_pos]
  refine ⟨i_min, fun j => hmin_v j, ?_, ?_⟩
  · rcases h : threeRayType nB nC (π (i_min - 1)) with ⟨r, hr⟩
    interval_cases r <;> simp [τ, h] at hin_C ⊢
  · rcases h : threeRayType nB nC (π i_min) with ⟨r, hr⟩
    interval_cases r <;> simp [τ, h] at hout_A ⊢

/-- **Lemma 3b (Extreme-Vertex Condition `c₅`)**:
every CW simple permutation `π` for `threeRayStepList` has a min-`(u - v)` vertex `i₅` whose
incoming step is `A` (`2`) and whose outgoing step is `B` (`0`). -/
lemma cw_threeRay_c5 {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hcw : IsCwSimple (by omega) (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∃ i₅ : Fin (nB + nC + 3),
      (∀ j : Fin (nB + nC + 3),
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i₅.val).1 -
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π i₅.val).2 ≤
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).1 -
        ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π j.val).2) ∧
      threeRayType nB nC (π (i₅ - 1)) = 2 ∧
      threeRayType nB nC (π i₅) = 0 := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  rcases hcw with ⟨hsimp, hturn⟩
  let P := SimplePoly.ofStepList (by omega) s π hsimp
  let Q := P.mapLinear rot45Scale
  obtain ⟨i₅, hi₅⟩ := Q.exists_lexMin
  have hmin_uv : ∀ j : Fin (nB + nC + 3),
      (P.v i₅).1 - (P.v i₅).2 ≤ (P.v j).1 - (P.v j).2 := fun j => by
    rcases hi₅ j with h | ⟨heq, _⟩
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at heq
      linarith
  have hmin_upv : ∀ j : Fin (nB + nC + 3),
      (P.v j).1 - (P.v j).2 = (P.v i₅).1 - (P.v i₅).2 →
      (P.v i₅).1 + (P.v i₅).2 ≤ (P.v j).1 + (P.v j).2 := fun j heq => by
    rcases hi₅ j with h | ⟨_, hle⟩
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, rot45Scale, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk] at hle
      exact hle
  have hedge : ∀ j : Fin (nB + nC + 3), P.edge j = s.steps (π j) := by
    intro j
    have h1val : (1 : Fin (nB + nC + 3)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [P, SimplePoly.edge, SimplePoly.ofStepList]
    by_cases hlt : j.val + 1 < nB + nC + 3
    · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
    · have hlast : j.val + 1 = nB + nC + 3 := by omega
      have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π j; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  -- Helper describing `(u, v)` of `P.edge j` from `threeRayType nB nC (π j)`:
  have hedge_sign : ∀ j : Fin (nB + nC + 3),
      (threeRayType nB nC (π j) = 0 → 0 < (P.edge j).1 ∧ (P.edge j).2 = (P.edge j).1) ∧
      (threeRayType nB nC (π j) = 1 → 0 < (P.edge j).1 ∧ (P.edge j).2 = -(P.edge j).1) ∧
      (threeRayType nB nC (π j) = 2 → (P.edge j).1 < 0 ∧ (P.edge j).2 = 0) := by
    intro j; rw [hedge j]
    by_cases h1 : (π j).val < nB
    · have h2 : (π j).val < nB + nC := by omega
      simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact ⟨fun _ => ⟨hb _, trivial⟩, (fun h => by cases h), (fun h => by cases h)⟩
    · by_cases h2 : (π j).val < nB + nC
      · simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), fun _ => ⟨hc _, trivial⟩, (fun h => by cases h)⟩
      · simp only [s, threeRayStepList, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), (fun h => by cases h),
          fun _ => ⟨by linarith [ha ⟨(π j).val - (nB + nC), by omega⟩], trivial⟩⟩
  -- Incoming edge `i₅ - 1` must be type `2` (`A`):
  have hin_A : threeRayType nB nC (π (i₅ - 1)) = 2 := by
    have hprev_uv := hmin_uv (i₅ - 1)
    have hsub : P.edge (i₅ - 1) = P.v i₅ - P.v (i₅ - 1) := by
      simp only [SimplePoly.edge, sub_add_cancel]
    rcases h : threeRayType nB nC (π (i₅ - 1)) with ⟨r, hr⟩
    interval_cases r
    · exfalso
      have ⟨hpos, heq⟩ := (hedge_sign (i₅ - 1)).1 h
      rw [hsub] at hpos heq
      have huv_eq : (P.v (i₅ - 1)).1 - (P.v (i₅ - 1)).2 = (P.v i₅).1 - (P.v i₅).2 := by
        simp only [Prod.fst_sub, Prod.snd_sub] at heq; linarith
      have hupv := hmin_upv (i₅ - 1) huv_eq
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos heq; linarith
    · exfalso
      have ⟨hpos, heq⟩ := (hedge_sign (i₅ - 1)).2.1 h
      rw [hsub] at hpos heq
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos heq; linarith
    · rfl
  -- Outgoing edge `i₅` must be type `0` (`B`):
  have hout_B : threeRayType nB nC (π i₅) = 0 := by
    have hnext_uv := hmin_uv (i₅ + 1)
    rcases h : threeRayType nB nC (π i₅) with ⟨r, hr⟩
    interval_cases r
    · rfl
    · exfalso
      -- If `i₅` is `C` (`1`), then `det2 (Q.edge (i₅ - 1)) (Q.edge i₅) = 2 * det2 A C > 0`,
      -- forcing `P.turningSum = +2π`, contradicting CW (`-2π`)!
      have ⟨hA1, hA2⟩ := (hedge_sign (i₅ - 1)).2.2 hin_A
      have ⟨hC1, hC2⟩ := (hedge_sign i₅).2.1 h
      have hdet_pos : 0 < det2 (Q.edge (i₅ - 1)) (Q.edge i₅) := by
        have hQe : ∀ j, Q.edge j = rot45Scale (P.edge j) := fun j => by
          simp [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
        rw [hQe, hQe, det2_rot45Scale]
        simp only [det2, hA2, hC2]; nlinarith
      have hQpos : Q.turningSum = 2 * Real.pi := Q.turningSum_eq_two_pi_of_lexMin_pos hi₅ hdet_pos
      have hQeq : Q.turningSum = P.turningSum := turningSum_mapRot45Scale P
      have : -(2 * Real.pi) = 2 * Real.pi := hturn.symm.trans (hQeq.symm.trans hQpos)
      linarith [Real.pi_pos]
    · exfalso
      have ⟨hA1, hA2⟩ := (hedge_sign i₅).2.2 h
      simp only [SimplePoly.edge, Prod.fst_sub, Prod.snd_sub] at hA1 hA2
      linarith
  exact ⟨i₅, fun j => hmin_uv j, hin_A, hout_B⟩

/-! ### Section 4: Decoupling of `E₁` and Raney–Chebyshev Bound (Lemma 4 + Lemma 5 Corollary) -/

/-- Extract the induced `Fin q` permutation from `σ : Equiv.Perm (Fin (p + q))` on the upper block
`{p, ..., p + q - 1}` in the order those elements appear in `σ`. -/
noncomputable def upperSubPerm {p q : ℕ} (σ : Equiv.Perm (Fin (p + q))) : Equiv.Perm (Fin q) := by
  classical
  let S : Finset (Fin (p + q)) := Finset.univ.filter fun i => p ≤ (σ i).val
  have hS : S.card = q := by
    have hbij : S.card = (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun i hi => ⟨(σ i).val - p, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hval : (σ i₁).val = (σ i₂).val := by
          have := congrArg Fin.val heq; dsimp at this; omega
        exact σ.injective (Fin.ext hval)
      · intro r _
        let j : Fin (p + q) := ⟨p + r.val, by omega⟩
        refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [j]
        · ext; simp [j]
    simpa using hbij
  let emb := S.orderEmbOfFin hS
  have hinj : Function.Injective (fun r : Fin q =>
      (⟨(σ (emb r)).val - p, by
        have hmem : emb r ∈ S := S.orderEmbOfFin_mem hS r
        have := (Finset.mem_filter.mp hmem).2; omega⟩ : Fin q)) := by
    intro r₁ r₂ heq
    have h1 : p ≤ (σ (emb r₁)).val := (Finset.mem_filter.mp (S.orderEmbOfFin_mem hS r₁)).2
    have h2 : p ≤ (σ (emb r₂)).val := (Finset.mem_filter.mp (S.orderEmbOfFin_mem hS r₂)).2
    have hval : (σ (emb r₁)).val = (σ (emb r₂)).val := by
      have := congrArg Fin.val heq; dsimp only at this; omega
    exact emb.injective (σ.injective (Fin.ext hval))
  exact Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)

/-- Extract the induced `Fin p` permutation from `σ : Equiv.Perm (Fin (p + q))` on the lower block
`{0, ..., p - 1}` in the order those elements appear in `σ`. -/
noncomputable def lowerSubPerm {p q : ℕ} (σ : Equiv.Perm (Fin (p + q))) : Equiv.Perm (Fin p) := by
  classical
  let T : Finset (Fin (p + q)) := Finset.univ.filter fun i => (σ i).val < p
  have hT : T.card = p := by
    have hbij : T.card = (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun i hi => ⟨(σ i).val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        have hval : (σ i₁).val = (σ i₂).val := by simpa using congrArg Fin.val heq
        exact σ.injective (Fin.ext hval)
      · intro l _
        let j : Fin (p + q) := ⟨l.val, by omega⟩
        refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [j]
        · ext; simp [j]
    simpa using hbij
  let emb := T.orderEmbOfFin hT
  have hinj : Function.Injective (fun l : Fin p =>
      (⟨(σ (emb l)).val, (Finset.mem_filter.mp (T.orderEmbOfFin_mem hT l)).2⟩ : Fin p)) := by
    intro l₁ l₂ heq
    have hval : (σ (emb l₁)).val = (σ (emb l₂)).val := by simpa using congrArg Fin.val heq
    exact emb.injective (σ.injective (Fin.ext hval))
  exact Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)

/-- Merge `(σ_p, σ_q, S)` (where `S ⊆ Fin (p + q)` has card `q`) into a permutation in
`Equiv.Perm (Fin (p + q))` placing `p + σ_q r` at `S.orderEmbOfFin r` and `σ_p l` at
`Sᶜ.orderEmbOfFin l`. -/
noncomputable def mergePerm {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = q)
    (σp : Equiv.Perm (Fin p)) (σq : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) := by
  classical
  have hSc : Sᶜ.card = p := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  let eS := S.orderEmbOfFin hS
  let eSc := Sᶜ.orderEmbOfFin hSc
  -- Inverse map: given `i : Fin (p + q)`, find its rank in `S` or `Sᶜ`:
  let f : Fin (p + q) → Fin (p + q) := fun i =>
    if hi : i ∈ S then
      let r : Fin q := ⟨(S.filter (· < i)).card, by
        have hss : S.filter (· < i) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨i, hi, by simp⟩
        have := Finset.card_lt_card hss; omega⟩
      ⟨p + (σq r).val, by omega⟩
    else
      let l : Fin p := ⟨(Sᶜ.filter (· < i)).card, by
        have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hss : Sᶜ.filter (· < i) ⊂ Sᶜ := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨i, hi', by simp⟩
        have := Finset.card_lt_card hss; omega⟩
      ⟨(σp l).val, by omega⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hlt1 : (S.filter (· < i₁)).card < q := by
        have hss : S.filter (· < i₁) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨i₁, h1, by simp⟩
        have := Finset.card_lt_card hss; omega
      have hlt2 : (S.filter (· < i₂)).card < q := by
        have hss : S.filter (· < i₂) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨i₂, h2, by simp⟩
        have := Finset.card_lt_card hss; omega
      have hval : (σq ⟨(S.filter (· < i₁)).card, hlt1⟩).val =
          (σq ⟨(S.filter (· < i₂)).card, hlt2⟩).val := by
        have := congrArg Fin.val heq; dsimp at this; omega
      have hcard : (S.filter (· < i₁)).card = (S.filter (· < i₂)).card :=
        congrArg Fin.val (σq.injective (Fin.ext hval))
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hss : S.filter (· < i₁) ⊂ S.filter (· < i₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨h1, hlt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
      · rfl
      · exfalso
        have hss : S.filter (· < i₂) ⊂ S.filter (· < i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨h2, hgt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hgt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
    · exfalso; simp only [f, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; dsimp at this; omega
    · exfalso; simp only [f, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; dsimp at this; omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have h1' : i₁ ∈ Sᶜ := Finset.mem_compl.mpr h1
      have h2' : i₂ ∈ Sᶜ := Finset.mem_compl.mpr h2
      have hlt1 : (Sᶜ.filter (· < i₁)).card < p := by
        have hss : Sᶜ.filter (· < i₁) ⊂ Sᶜ := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨i₁, h1', by simp⟩
        have := Finset.card_lt_card hss; omega
      have hlt2 : (Sᶜ.filter (· < i₂)).card < p := by
        have hss : Sᶜ.filter (· < i₂) ⊂ Sᶜ := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨i₂, h2', by simp⟩
        have := Finset.card_lt_card hss; omega
      have hval : (σp ⟨(Sᶜ.filter (· < i₁)).card, hlt1⟩).val =
          (σp ⟨(Sᶜ.filter (· < i₂)).card, hlt2⟩).val := by simpa using congrArg Fin.val heq
      have hcard : (Sᶜ.filter (· < i₁)).card = (Sᶜ.filter (· < i₂)).card :=
        congrArg Fin.val (σp.injective (Fin.ext hval))
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hss : Sᶜ.filter (· < i₁) ⊂ Sᶜ.filter (· < i₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨h1', hlt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
      · rfl
      · exfalso
        have hss : Sᶜ.filter (· < i₂) ⊂ Sᶜ.filter (· < i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨h2', hgt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hgt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- For any `S ⊆ Fin (p + q)` with `S.card = q`, `mergePerm S hS σp σq` recovers `S`, `σp`, `σq`,
and conversely every `σ : Equiv.Perm (Fin (p + q))` equals `mergePerm` of its upper-position set,
`lowerSubPerm σ`, and `upperSubPerm σ`. -/
lemma mergePerm_upperSubPerm {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = q)
    (σp : Equiv.Perm (Fin p)) (σq : Equiv.Perm (Fin q)) :
    upperSubPerm (mergePerm S hS σp σq) = σq := by
  classical
  ext r
  have hS_eq : (Finset.univ.filter fun i : Fin (p + q) =>
      p ≤ (mergePerm S hS σp σq i).val) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mergePerm,
      Equiv.ofBijective_apply]
    split_ifs with hi
    · simp [hi]
    · simp only [hi, iff_false, not_le]; exact (σp _).isLt
  have hrank : ∀ r : Fin q,
      (S.filter (· < S.orderEmbOfFin hS r)).card = r.val := by
    intro r
    have hbij : (S.filter (· < S.orderEmbOfFin hS r)).card = (Finset.range r.val).card := by
      refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
      · -- Find `r'` with `S.orderEmbOfFin hS r' = x`:
        have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
        exact (Classical.choose hmem).val
      · intro x hx
        have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
        have hlt : S.orderEmbOfFin hS (Classical.choose hmem) < S.orderEmbOfFin hS r := by
          rw [Classical.choose_spec hmem]; exact (Finset.mem_filter.mp hx).2
        rw [Finset.mem_range]
        exact (S.orderEmbOfFin hS).lt_iff_lt.mp hlt
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁ ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
        have h2 : x₂ ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
        have hce : Classical.choose h1 = Classical.choose h2 := Fin.ext heq
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hce]
      · intro k hk
        rw [Finset.mem_range] at hk
        let r' : Fin q := ⟨k, by omega⟩
        refine ⟨S.orderEmbOfFin hS r', Finset.mem_filter.mpr
          ⟨S.orderEmbOfFin_mem hS r', (S.orderEmbOfFin hS).lt_iff_lt.mpr hk⟩, ?_⟩
        have hmem : S.orderEmbOfFin hS r' ∈ Set.range (S.orderEmbOfFin hS) := ⟨r', rfl⟩
        have hce : Classical.choose hmem = r' :=
          (S.orderEmbOfFin hS).injective (Classical.choose_spec hmem)
        simp [r']
    simpa using hbij
  simp only [upperSubPerm, Equiv.ofBijective_apply]
  have hemb_eq : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = q) (hB : B.card = q),
      A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _; rfl
  rw [hemb_eq _ S hS_eq _ hS]
  have hmem : S.orderEmbOfFin hS r ∈ S := S.orderEmbOfFin_mem hS r
  simp only [mergePerm, Equiv.ofBijective_apply, hmem, ↓reduceDIte]
  have hfin : (⟨(S.filter (· < S.orderEmbOfFin hS r)).card, by
      have hss : S.filter (· < S.orderEmbOfFin hS r) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨_, hmem, by simp⟩
      have := Finset.card_lt_card hss; omega⟩ : Fin q) = r := Fin.ext (hrank r)
  simp [hfin]

lemma mergePerm_lowerSubPerm {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = q)
    (σp : Equiv.Perm (Fin p)) (σq : Equiv.Perm (Fin q)) :
    lowerSubPerm (mergePerm S hS σp σq) = σp := by
  classical
  ext l
  have hSc : Sᶜ.card = p := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hT_eq : (Finset.univ.filter fun i : Fin (p + q) =>
      (mergePerm S hS σp σq i).val < p) = Sᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, mergePerm,
      Equiv.ofBijective_apply]
    split_ifs with hi
    · simp only [hi, not_true_eq_false, iff_false, not_lt]; omega
    · simp only [hi, not_false_eq_true, iff_true]; exact (σp _).isLt
  have hrank : ∀ l : Fin p,
      (Sᶜ.filter (· < Sᶜ.orderEmbOfFin hSc l)).card = l.val := by
    intro l
    have hbij : (Sᶜ.filter (· < Sᶜ.orderEmbOfFin hSc l)).card = (Finset.range l.val).card := by
      refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
      · have hmem : x ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
        exact (Classical.choose hmem).val
      · intro x hx
        have hmem : x ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
        have hlt : Sᶜ.orderEmbOfFin hSc (Classical.choose hmem) < Sᶜ.orderEmbOfFin hSc l := by
          rw [Classical.choose_spec hmem]; exact (Finset.mem_filter.mp hx).2
        rw [Finset.mem_range]
        exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mp hlt
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁ ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
        have h2 : x₂ ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
        have hce : Classical.choose h1 = Classical.choose h2 := Fin.ext heq
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hce]
      · intro k hk
        rw [Finset.mem_range] at hk
        let l' : Fin p := ⟨k, by omega⟩
        refine ⟨Sᶜ.orderEmbOfFin hSc l', Finset.mem_filter.mpr
          ⟨Sᶜ.orderEmbOfFin_mem hSc l', (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr hk⟩, ?_⟩
        have hmem : Sᶜ.orderEmbOfFin hSc l' ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := ⟨l', rfl⟩
        have hce : Classical.choose hmem = l' :=
          (Sᶜ.orderEmbOfFin hSc).injective (Classical.choose_spec hmem)
        simp [l']
    simpa using hbij
  simp only [lowerSubPerm, Equiv.ofBijective_apply]
  have hemb_eq : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = p) (hB : B.card = p),
      A.orderEmbOfFin hA l = B.orderEmbOfFin hB l := by rintro A _ rfl _ _; rfl
  rw [hemb_eq _ Sᶜ hT_eq _ hSc]
  have hmem : Sᶜ.orderEmbOfFin hSc l ∉ S :=
    Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hSc l)
  simp only [mergePerm, Equiv.ofBijective_apply, hmem, ↓reduceDIte]
  have hfin : (⟨(Sᶜ.filter (· < Sᶜ.orderEmbOfFin hSc l)).card, by
      have hss : Sᶜ.filter (· < Sᶜ.orderEmbOfFin hSc l) ⊂ Sᶜ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨_, Finset.mem_compl.mpr hmem, by simp⟩
      have := Finset.card_lt_card hss; omega⟩ : Fin p) = l := Fin.ext (hrank l)
  simp [hfin]

lemma mergePerm_eq_self {p q : ℕ} (σ : Equiv.Perm (Fin (p + q))) :
    let S := Finset.univ.filter fun i : Fin (p + q) => p ≤ (σ i).val
    have hS : S.card = q := by
      have hbij : S.card = (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun i hi => ⟨(σ i).val - p, by
          have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hval : (σ i₁).val = (σ i₂).val := by
            have := congrArg Fin.val heq; dsimp at this; omega
          exact σ.injective (Fin.ext hval)
        · intro r _
          let j : Fin (p + q) := ⟨p + r.val, by omega⟩
          refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [j]
          · ext; simp [j]
      simpa using hbij
    mergePerm S hS (lowerSubPerm σ) (upperSubPerm σ) = σ := by
  classical
  intro S hS
  have hSc : Sᶜ.card = p := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hT_eq : (Finset.univ.filter fun i : Fin (p + q) => (σ i).val < p) = Sᶜ := by
    ext i; simp [S, not_le]
  -- For any `A` and `i ∈ A`, `A.orderEmbOfFin hA ⟨(A.filter (· < i)).card, _⟩ = i`.
  have hord_rank : ∀ (A : Finset (Fin (p + q))) (k : ℕ) (hA : A.card = k) (i : Fin (p + q))
      (hi : i ∈ A) (hlt : (A.filter (· < i)).card < k),
      A.orderEmbOfFin hA ⟨(A.filter (· < i)).card, hlt⟩ = i := by
    intro A k hA i hi hlt
    have hmem : i ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨r, hr⟩ := hmem
    have hcard : (A.filter (· < i)).card = r.val := by
      have hbij : (A.filter (· < i)).card = (Finset.range r.val).card := by
        refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
        · have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          exact (Classical.choose hx').val
        · intro x hx
          have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          have hlt' : A.orderEmbOfFin hA (Classical.choose hx') < A.orderEmbOfFin hA r := by
            rw [Classical.choose_spec hx', hr]; exact (Finset.mem_filter.mp hx).2
          rw [Finset.mem_range]; exact (A.orderEmbOfFin hA).lt_iff_lt.mp hlt'
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
          have h2 : x₂ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
          rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, Fin.ext heq]
        · intro t ht
          rw [Finset.mem_range] at ht
          let r' : Fin k := ⟨t, by omega⟩
          refine ⟨A.orderEmbOfFin hA r', Finset.mem_filter.mpr
            ⟨A.orderEmbOfFin_mem hA r', hr ▸ (A.orderEmbOfFin hA).lt_iff_lt.mpr ht⟩, ?_⟩
          have hx' : A.orderEmbOfFin hA r' ∈ Set.range (A.orderEmbOfFin hA) := ⟨r', rfl⟩
          have hce : Classical.choose hx' = r' :=
            (A.orderEmbOfFin hA).injective (Classical.choose_spec hx')
          simp [r']
      simpa using hbij
    have hfin : (⟨(A.filter (· < i)).card, hlt⟩ : Fin k) = r := Fin.ext hcard
    rw [hfin, hr]
  ext i
  simp only [mergePerm, Equiv.ofBijective_apply]
  split_ifs with hi
  · simp only [upperSubPerm, Equiv.ofBijective_apply]
    have heq := hord_rank S q hS i hi (by
      have hss : S.filter (· < i) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i, hi, by simp⟩
      have := Finset.card_lt_card hss; omega)
    rw [heq]
    have hge : p ≤ (σ i).val := (Finset.mem_filter.mp hi).2
    omega
  · simp only [lowerSubPerm, Equiv.ofBijective_apply]
    have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    have hlt : (Sᶜ.filter (· < i)).card < p := by
      have hss : Sᶜ.filter (· < i) ⊂ Sᶜ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i, hi', by simp⟩
      have := Finset.card_lt_card hss; omega
    have hemb_eq : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = p) (hB : B.card = p)
        (l : Fin p), A.orderEmbOfFin hA l = B.orderEmbOfFin hB l := by rintro A _ rfl _ _ _; rfl
    rw [hemb_eq _ Sᶜ hT_eq _ hSc, hord_rank Sᶜ p hSc i hi' hlt]


/-- Prefix sum of a merged permutation `mergePerm S hS σp σq` splits cleanly into the lower-block
prefix sum of `σp` and the upper-block prefix sum of `σq`. -/
lemma prefixSum_mergePerm {p q : ℕ} (S : Finset (Fin (p + q))) (hS : S.card = q)
    (σp : Equiv.Perm (Fin p)) (σq : Equiv.Perm (Fin q))
    (wp : Fin p → ℝ) (wq : Fin q → ℝ) (j : ℕ) :
    let z : Fin (p + q) → ℝ := fun i =>
      if h : i.val < p then wp ⟨i.val, h⟩ else wq ⟨i.val - p, by omega⟩
    let qj := (S.filter fun i : Fin (p + q) => i.val < j).card
    let pj := (Sᶜ.filter fun i : Fin (p + q) => i.val < j).card
    prefixSum z (mergePerm S hS σp σq) j =
      (∑ l ∈ Finset.univ.filter fun l : Fin p => l.val < pj, wp (σp l)) +
      (∑ r ∈ Finset.univ.filter fun r : Fin q => r.val < qj, wq (σq r)) := by
  classical
  intro z qj pj
  unfold prefixSum
  -- Split `Finset.univ.filter (·.val < j)` into those in `Sᶜ` and those in `S`:
  have hsplit : (Finset.univ.filter fun i : Fin (p + q) => i.val < j) =
      (Sᶜ.filter fun i : Fin (p + q) => i.val < j) ∪
      (S.filter fun i : Fin (p + q) => i.val < j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_compl]
    tauto
  have hdisj : Disjoint (Sᶜ.filter fun i : Fin (p + q) => i.val < j)
      (S.filter fun i : Fin (p + q) => i.val < j) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).1
  rw [hsplit, Finset.sum_union hdisj]
  have hSc : Sᶜ.card = p := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  congr 1
  · -- Lower block (`i ∈ Sᶜ`, `i.val < j`) bijects with `l : Fin p`, `l.val < pj`:
    refine Finset.sum_bij (fun i hi =>
        ⟨(Sᶜ.filter (· < i)).card, by
          have hi' : i ∈ Sᶜ := (Finset.mem_filter.mp hi).1
          have hss : Sᶜ.filter (· < i) ⊂ Sᶜ := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨i, hi', by simp⟩
          have := Finset.card_lt_card hss; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hss : Sᶜ.filter (· < i) ⊂ Sᶜ.filter (fun x : Fin (p + q) => x.val < j) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, Finset.mem_filter.mpr hi, by simp⟩
        · intro x hx; rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, lt_trans hx.2 hi.2⟩
      exact Finset.card_lt_card hss
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ∈ Sᶜ := (Finset.mem_filter.mp hi₁).1
      have h2 : i₂ ∈ Sᶜ := (Finset.mem_filter.mp hi₂).1
      have hcard : (Sᶜ.filter (· < i₁)).card = (Sᶜ.filter (· < i₂)).card := by
        simpa using congrArg Fin.val heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hss : Sᶜ.filter (· < i₁) ⊂ Sᶜ.filter (· < i₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨h1, hlt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
      · rfl
      · exfalso
        have hss : Sᶜ.filter (· < i₂) ⊂ Sᶜ.filter (· < i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨h2, hgt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hgt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
    · intro l hl
      have hlt_pj : l.val < pj := (Finset.mem_filter.mp hl).2
      let A := Sᶜ.filter fun x : Fin (p + q) => x.val < j
      have hA : A.card = pj := rfl
      let i := A.orderEmbOfFin hA ⟨l.val, hlt_pj⟩
      have hiA : i ∈ A := A.orderEmbOfFin_mem hA ⟨l.val, hlt_pj⟩
      refine ⟨i, hiA, ?_⟩
      ext
      have hfilt_eq : Sᶜ.filter (· < i) = A.filter (· < i) := by
        ext x; simp only [A, Finset.mem_filter]
        constructor
        · rintro ⟨hxSc, hxlt⟩; exact ⟨⟨hxSc, lt_trans hxlt (Finset.mem_filter.mp hiA).2⟩, hxlt⟩
        · rintro ⟨⟨hxSc, _⟩, hxlt⟩; exact ⟨hxSc, hxlt⟩
      dsimp only; rw [hfilt_eq]
      have hbij : (A.filter (· < i)).card = (Finset.range l.val).card := by
        refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
        · have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          exact (Classical.choose hx').val
        · intro x hx
          have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          have hlt' : A.orderEmbOfFin hA (Classical.choose hx') <
              A.orderEmbOfFin hA ⟨l.val, hlt_pj⟩ := by
            rw [Classical.choose_spec hx']; exact (Finset.mem_filter.mp hx).2
          rw [Finset.mem_range]
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp hlt'
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
          have h2 : x₂ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
          rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, Fin.ext heq]
        · intro t ht
          rw [Finset.mem_range] at ht
          let r' : Fin pj := ⟨t, by omega⟩
          refine ⟨A.orderEmbOfFin hA r', Finset.mem_filter.mpr
            ⟨A.orderEmbOfFin_mem hA r', (A.orderEmbOfFin hA).lt_iff_lt.mpr ht⟩, ?_⟩
          have hx' : A.orderEmbOfFin hA r' ∈ Set.range (A.orderEmbOfFin hA) := ⟨r', rfl⟩
          have hce : Classical.choose hx' = r' :=
            (A.orderEmbOfFin hA).injective (Classical.choose_spec hx')
          simp [r']
      simpa using hbij
    · intro i hi
      have hiS : i ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hi).1
      simp only [z, mergePerm, Equiv.ofBijective_apply, hiS, ↓reduceDIte, Fin.is_lt]
  · -- Upper block (`i ∈ S`, `i.val < j`) bijects with `r : Fin q`, `r.val < qj`:
    refine Finset.sum_bij (fun i hi =>
        ⟨(S.filter (· < i)).card, by
          have hi' : i ∈ S := (Finset.mem_filter.mp hi).1
          have hss : S.filter (· < i) ⊂ S := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨i, hi', by simp⟩
          have := Finset.card_lt_card hss; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hss : S.filter (· < i) ⊂ S.filter (fun x : Fin (p + q) => x.val < j) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, Finset.mem_filter.mpr hi, by simp⟩
        · intro x hx; rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, lt_trans hx.2 hi.2⟩
      exact Finset.card_lt_card hss
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ∈ S := (Finset.mem_filter.mp hi₁).1
      have h2 : i₂ ∈ S := (Finset.mem_filter.mp hi₂).1
      have hcard : (S.filter (· < i₁)).card = (S.filter (· < i₂)).card := by
        simpa using congrArg Fin.val heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hss : S.filter (· < i₁) ⊂ S.filter (· < i₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨h1, hlt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
      · rfl
      · exfalso
        have hss : S.filter (· < i₂) ⊂ S.filter (· < i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨h2, hgt⟩, by simp⟩
          · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hgt⟩
        exact absurd (Finset.card_lt_card hss) (by omega)
    · intro r hr
      have hlt_qj : r.val < qj := (Finset.mem_filter.mp hr).2
      let A := S.filter fun x : Fin (p + q) => x.val < j
      have hA : A.card = qj := rfl
      let i := A.orderEmbOfFin hA ⟨r.val, hlt_qj⟩
      have hiA : i ∈ A := A.orderEmbOfFin_mem hA ⟨r.val, hlt_qj⟩
      refine ⟨i, hiA, ?_⟩
      ext
      have hfilt_eq : S.filter (· < i) = A.filter (· < i) := by
        ext x; simp only [A, Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hxlt⟩; exact ⟨⟨hxS, lt_trans hxlt (Finset.mem_filter.mp hiA).2⟩, hxlt⟩
        · rintro ⟨⟨hxS, _⟩, hxlt⟩; exact ⟨hxS, hxlt⟩
      dsimp only; rw [hfilt_eq]
      have hbij : (A.filter (· < i)).card = (Finset.range r.val).card := by
        refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
        · have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          exact (Classical.choose hx').val
        · intro x hx
          have hx' : x ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
          have hlt' : A.orderEmbOfFin hA (Classical.choose hx') <
              A.orderEmbOfFin hA ⟨r.val, hlt_qj⟩ := by
            rw [Classical.choose_spec hx']; exact (Finset.mem_filter.mp hx).2
          rw [Finset.mem_range]
          exact (A.orderEmbOfFin hA).lt_iff_lt.mp hlt'
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
          have h2 : x₂ ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
          rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, Fin.ext heq]
        · intro t ht
          rw [Finset.mem_range] at ht
          let r' : Fin qj := ⟨t, by omega⟩
          refine ⟨A.orderEmbOfFin hA r', Finset.mem_filter.mpr
            ⟨A.orderEmbOfFin_mem hA r', (A.orderEmbOfFin hA).lt_iff_lt.mpr ht⟩, ?_⟩
          have hx' : A.orderEmbOfFin hA r' ∈ Set.range (A.orderEmbOfFin hA) := ⟨r', rfl⟩
          have hce : Classical.choose hx' = r' :=
            (A.orderEmbOfFin hA).injective (Classical.choose_spec hx')
          simp [r']
      simpa using hbij
    · intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      simp only [z, mergePerm, Equiv.ofBijective_apply, hiS, ↓reduceDIte]
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
      congr 1; ext; simp

/-- Weight vector `z_BC` on `Fin (nB + nC)`: `+b` on the lower block, `-c` on the upper block. -/
def zBC {nB nC : ℕ} (b : Fin nB → ℝ) (c : Fin nC → ℝ) : Fin (nB + nC) → ℝ :=
  fun i => if h : i.val < nB then b ⟨i.val, h⟩ else -c ⟨i.val - nB, by omega⟩

/-- Weight vector `z_AC` on `Fin (3 + nC)`: `-a` on the lower block, `+c` on the upper block. -/
def zAC {nC : ℕ} (a : Fin 3 → ℝ) (c : Fin nC → ℝ) : Fin (3 + nC) → ℝ :=
  fun i => if h : i.val < 3 then -a ⟨i.val, h⟩ else c ⟨i.val - 3, by omega⟩

/-- **Chebyshev–Raney Product Bound**:
for any generic positive normalized `(a, b, c)`,
`∑_{σC} |PosBC(σC)| · |PosAC(σC)| ≤ (nC + 1) · (nC + 2) · (nB + nC - 1)!`. -/
theorem sum_posBC_mul_posAC_le {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (_hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) :
    letI := Classical.decPred fun σ : Equiv.Perm (Fin (nB + nC)) =>
      ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j
    letI := Classical.decPred fun σ : Equiv.Perm (Fin (3 + nC)) =>
      ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j
    ∑ σC : Equiv.Perm (Fin nC),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
        upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (3 + nC)) =>
        upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j).card ≤
      (nC + 1) * (nC + 2) * (nB + nC - 1).factorial := by
  classical
  -- Clamped evaluation `x (min q nC)` on `x : Fin (nC + 1) → ℝ`:
  let evalX (x : Fin (nC + 1) → ℝ) (q : ℕ) : ℝ := x ⟨min q nC, by omega⟩
  have hevalX_eq : ∀ (σC : Equiv.Perm (Fin nC)) (q : ℕ), q ≤ nC →
      evalX (permPrefixVec c σC) q =
        ∑ r ∈ Finset.univ.filter fun r : Fin nC => r.val < q, c (σC r) := by
    intro σC q hq
    simp only [evalX, Nat.min_eq_left hq, permPrefixVec]
  have hevalX_mono : ∀ {x y : Fin (nC + 1) → ℝ}, (∀ k, x k ≤ y k) →
      ∀ q, evalX x q ≤ evalX y q := fun hxy q => hxy _
  -- Index sets `(S, σp)` for `BC` and `AC`:
  let idxBC := (Finset.powersetCard nC (Finset.univ : Finset (Fin (nB + nC)))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin nB)))
  let idxAC := (Finset.powersetCard nC (Finset.univ : Finset (Fin (3 + nC)))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin 3)))
  let fBC (x : Fin (nC + 1) → ℝ) : ℝ :=
    ((idxBC.filter fun p =>
      ∀ j : ℕ, 0 < j → j < nB + nC →
        evalX x (p.1.filter fun i : Fin (nB + nC) => i.val < j).card <
        ∑ l ∈ Finset.univ.filter fun l : Fin nB =>
            l.val < (p.1ᶜ.filter fun i : Fin (nB + nC) => i.val < j).card, b (p.2 l)).card : ℝ)
  let fAC (x : Fin (nC + 1) → ℝ) : ℝ :=
    ((idxAC.filter fun p =>
      ∀ j : ℕ, 0 < j → j < 3 + nC →
        ∑ l ∈ Finset.univ.filter fun l : Fin 3 =>
            l.val < (p.1ᶜ.filter fun i : Fin (3 + nC) => i.val < j).card, a (p.2 l) <
        evalX x (p.1.filter fun i : Fin (3 + nC) => i.val < j).card).card : ℝ)
  -- Match `fBC (permPrefixVec c σC)` with `|PosBC(σC)|` via `mergePerm`:
  have hfBC_eq : ∀ σC : Equiv.Perm (Fin nC),
      fBC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
          upperSubPerm σ = σC ∧
          ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card : ℝ) := by
    intro σC; simp only [fBC]; congr 1
    refine Finset.card_bij
      (fun p hp => mergePerm p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2 p.2 σC) ?_ ?_ ?_
    · intro p hp
      have hcard : p.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mergePerm_upperSubPerm p.1 hcard p.2 σC, ?_⟩
      intro j hj0 hjn
      have hps := prefixSum_mergePerm p.1 hcard p.2 σC b (fun r => -c r) j
      have hz : (fun i : Fin (nB + nC) =>
          if h : i.val < nB then b ⟨i.val, h⟩ else -c ⟨i.val - nB, by omega⟩) = zBC b c := rfl
      rw [hz] at hps
      have hqle : (p.1.filter fun i : Fin (nB + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hcard)
      have hlt := hcond j hj0 hjn
      rw [hevalX_eq σC _ hqle] at hlt
      rw [hps, Finset.sum_neg_distrib]
      linarith
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
      have hS : p₁.1 = p₂.1 := by
        ext i
        have hi := congrArg (fun τ : Equiv.Perm (Fin (nB + nC)) => nB ≤ (τ i).val) heq
        have hiff : ∀ (S : Finset (Fin (nB + nC))) (hS : S.card = nC) (σB : Equiv.Perm (Fin nB)),
            (nB ≤ (mergePerm S hS σB σC i).val) ↔ i ∈ S := fun S hS σB => by
          simp only [mergePerm, Equiv.ofBijective_apply]
          split_ifs with hmem
          · simp [hmem]
          · simp only [hmem, iff_false, not_le]; exact (σB _).isLt
        rw [← hiff p₁.1 h1 p₁.2, ← hiff p₂.1 h2 p₂.2, hi]
      have hσ : p₁.2 = p₂.2 := by
        have := congrArg lowerSubPerm heq
        rwa [mergePerm_lowerSubPerm, mergePerm_lowerSubPerm] at this
      exact Prod.ext hS hσ
    · intro σ hσ
      have ⟨hup, hpos⟩ := (Finset.mem_filter.mp hσ).2
      let S : Finset (Fin (nB + nC)) := Finset.univ.filter fun i => nB ≤ (σ i).val
      have hS : S.card = nC := by
        have hbij : S.card = (Finset.univ : Finset (Fin nC)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val - nB, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hval : (σ i₁).val = (σ i₂).val := by
              have := congrArg Fin.val heq; dsimp at this; omega
            exact σ.injective (Fin.ext hval)
          · intro r _
            let j : Fin (nB + nC) := ⟨nB + r.val, by omega⟩
            refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [j]
            · ext; simp [j]
        simpa using hbij
      have hmerge : mergePerm S hS (lowerSubPerm σ) σC = σ := by
        rw [← hup]; exact mergePerm_eq_self σ
      refine ⟨(S, lowerSubPerm σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩, ?_⟩, hmerge⟩
      intro j hj0 hjn
      have hqle : (S.filter fun i : Fin (nB + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hS)
      rw [hevalX_eq σC _ hqle]
      have hps := prefixSum_mergePerm S hS (lowerSubPerm σ) σC b (fun r => -c r) j
      have hz : (fun i : Fin (nB + nC) =>
          if h : i.val < nB then b ⟨i.val, h⟩ else -c ⟨i.val - nB, by omega⟩) = zBC b c := rfl
      dsimp only at hps; rw [hz, hmerge, Finset.sum_neg_distrib] at hps
      linarith [hpos j hj0 hjn]
  -- Match `fAC (permPrefixVec c σC)` with `|PosAC(σC)|` via `mergePerm`:
  have hfAC_eq : ∀ σC : Equiv.Perm (Fin nC),
      fAC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (3 + nC)) =>
          upperSubPerm σ = σC ∧
          ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j).card : ℝ) := by
    intro σC; simp only [fAC]; congr 1
    refine Finset.card_bij
      (fun p hp => mergePerm p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2 p.2 σC) ?_ ?_ ?_
    · intro p hp
      have hcard : p.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mergePerm_upperSubPerm p.1 hcard p.2 σC, ?_⟩
      intro j hj0 hjn
      have hps := prefixSum_mergePerm p.1 hcard p.2 σC (fun l => -a l) c j
      have hz : (fun i : Fin (3 + nC) =>
          if h : i.val < 3 then -a ⟨i.val, h⟩ else c ⟨i.val - 3, by omega⟩) = zAC a c := rfl
      rw [hz] at hps
      have hqle : (p.1.filter fun i : Fin (3 + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hcard)
      have hlt := hcond j hj0 hjn
      rw [hevalX_eq σC _ hqle] at hlt
      rw [hps, Finset.sum_neg_distrib]
      linarith
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂.1.card = nC :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
      have hS : p₁.1 = p₂.1 := by
        ext i
        have hi := congrArg (fun τ : Equiv.Perm (Fin (3 + nC)) => 3 ≤ (τ i).val) heq
        have hiff : ∀ (S : Finset (Fin (3 + nC))) (hS : S.card = nC) (σA : Equiv.Perm (Fin 3)),
            (3 ≤ (mergePerm S hS σA σC i).val) ↔ i ∈ S := fun S hS σA => by
          simp only [mergePerm, Equiv.ofBijective_apply]
          split_ifs with hmem
          · simp [hmem]
          · simp only [hmem, iff_false, not_le]; exact (σA _).isLt
        rw [← hiff p₁.1 h1 p₁.2, ← hiff p₂.1 h2 p₂.2, hi]
      have hσ : p₁.2 = p₂.2 := by
        have := congrArg lowerSubPerm heq
        rwa [mergePerm_lowerSubPerm, mergePerm_lowerSubPerm] at this
      exact Prod.ext hS hσ
    · intro σ hσ
      have ⟨hup, hpos⟩ := (Finset.mem_filter.mp hσ).2
      let S : Finset (Fin (3 + nC)) := Finset.univ.filter fun i => 3 ≤ (σ i).val
      have hS : S.card = nC := by
        have hbij : S.card = (Finset.univ : Finset (Fin nC)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val - 3, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hval : (σ i₁).val = (σ i₂).val := by
              have := congrArg Fin.val heq; dsimp at this; omega
            exact σ.injective (Fin.ext hval)
          · intro r _
            let j : Fin (3 + nC) := ⟨3 + r.val, by omega⟩
            refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [j]
            · ext; simp [j]
        simpa using hbij
      have hmerge : mergePerm S hS (lowerSubPerm σ) σC = σ := by
        rw [← hup]; exact mergePerm_eq_self σ
      refine ⟨(S, lowerSubPerm σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩, ?_⟩, hmerge⟩
      intro j hj0 hjn
      have hqle : (S.filter fun i : Fin (3 + nC) => i.val < j).card ≤ nC :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hS)
      rw [hevalX_eq σC _ hqle]
      have hps := prefixSum_mergePerm S hS (lowerSubPerm σ) σC (fun l => -a l) c j
      have hz : (fun i : Fin (3 + nC) =>
          if h : i.val < 3 then -a ⟨i.val, h⟩ else c ⟨i.val - 3, by omega⟩) = zAC a c := rfl
      dsimp only at hps; rw [hz, hmerge, Finset.sum_neg_distrib] at hps
      linarith [hpos j hj0 hjn]
  -- Monotonicity of `fAC` (non-decreasing) and `-fBC` (non-decreasing):
  have hfAC_mono : ∀ x y : Fin (nC + 1) → ℝ, (∀ i, x i ≤ y i) → fAC x ≤ fAC y := by
    intro x y hxy; simp only [fAC]; exact_mod_cast Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun j hj0 hjn => lt_of_lt_of_le (hp.2 j hj0 hjn) (hevalX_mono hxy _)⟩
  have hfBC_anti : ∀ x y : Fin (nC + 1) → ℝ, (∀ i, x i ≤ y i) → -fBC x ≤ -fBC y := by
    intro x y hxy; rw [neg_le_neg_iff]; simp only [fBC]
    exact_mod_cast Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun j hj0 hjn => lt_of_le_of_lt (hevalX_mono hxy _) (hp.2 j hj0 hjn)⟩
  -- Apply Lemma 5 (`chebyshev_perm_prefixSum`) to `fAC` and `-fBC`:
  have hcheb := chebyshev_perm_prefixSum nC c fAC (fun x => -fBC x) hfAC_mono hfBC_anti
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hcheb
  -- Evaluate `∑ σC, fBC (permPrefixVec c σC)` and `∑ σC, fAC (permPrefixVec c σC)` via Raney:
  have hsum_BC : ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) =
      ((nB + nC - 1).factorial : ℝ) := by
    have h1 : ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
          ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card : ℝ) := by
      simp_rw [hfBC_eq]; norm_cast
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨upperSubPerm σ, rfl, h⟩⟩
      · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [h1]; congr 1
    refine card_posRoot_eq_factorial (by omega) (zBC b c) ?_ ?_
    · -- `∑ i, zBC b c i = ∑ b - ∑ c = 1 - 1 = 0`:
      have hsplit : (Finset.univ : Finset (Fin (nB + nC))) =
          (Finset.univ.filter fun i : Fin (nB + nC) => i.val < nB) ∪
          (Finset.univ.filter fun i : Fin (nB + nC) => ¬ i.val < nB) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (nB + nC) => i.val < nB)
          (Finset.univ.filter fun i : Fin (nB + nC) => ¬ i.val < nB) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) => i.val < nB), zBC b c i =
          ∑ j : Fin nB, b j := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) => ¬ i.val < nB), zBC b c i =
          -(∑ k : Fin nC, c k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨nB + k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      rw [hs1, hs2, hb_sum, hc_sum, add_neg_cancel]
    · -- No proper nonempty subset sums to 0 (from `hgen.bc_ne`):
      intro S hSne hSuniv
      let SB : Finset (Fin nB) := Finset.univ.filter fun j => ⟨j.val, by omega⟩ ∈ S
      let SC : Finset (Fin nC) := Finset.univ.filter fun k => ⟨nB + k.val, by omega⟩ ∈ S
      have hsumS : ∑ i ∈ S, zBC b c i = (∑ j ∈ SB, b j) - (∑ k ∈ SC, c k) := by
        have hsplit : S = (S.filter fun i => i.val < nB) ∪ (S.filter fun i => ¬ i.val < nB) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (S.filter fun i => i.val < nB) (S.filter fun i => ¬ i.val < nB) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
            (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩)
            (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
        · refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by omega⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert h1 using 1; ext; dsimp; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun k hk => ⟨⟨nB + k.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hk).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by simp [zBC, (Finset.mem_filter.mp hi).2])
      rw [hsumS, sub_ne_zero]
      have hne_empty : SB ≠ ∅ ∨ SC ≠ ∅ := by
        obtain ⟨i, hi⟩ := hSne
        by_cases hlt : i.val < nB
        · left; exact Finset.ne_empty_iff_nonempty.mpr
            ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        · right; exact Finset.ne_empty_iff_nonempty.mpr
            ⟨⟨i.val - nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              convert hi using 1; ext; dsimp; omega⟩⟩
      have hne_univ : SB ≠ Finset.univ ∨ SC ≠ Finset.univ := by
        by_contra hall; push Not at hall
        apply hSuniv; ext i; simp only [Finset.mem_univ, iff_true]
        by_cases hlt : i.val < nB
        · have : ⟨i.val, hlt⟩ ∈ SB := by rw [hall.1]; exact Finset.mem_univ _
          exact (Finset.mem_filter.mp this).2
        · have : ⟨i.val - nB, by omega⟩ ∈ SC := by rw [hall.2]; exact Finset.mem_univ _
          have hm := (Finset.mem_filter.mp this).2
          convert hm using 1; ext; dsimp; omega
      exact hgen.bc_ne SB SC hne_empty hne_univ
  have hsum_AC : ∑ σC : Equiv.Perm (Fin nC), fAC (permPrefixVec c σC) =
      ((nC + 2).factorial : ℝ) := by
    have h1 : ∑ σC : Equiv.Perm (Fin nC), fAC (permPrefixVec c σC) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin (3 + nC)) =>
          ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j).card : ℝ) := by
      simp_rw [hfAC_eq]; norm_cast
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨upperSubPerm σ, rfl, h⟩⟩
      · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [h1]; congr 1
    have hfac : 3 + nC - 1 = nC + 2 := by omega
    rw [← hfac]
    refine card_posRoot_eq_factorial (by omega) (zAC a c) ?_ ?_
    · have hsplit : (Finset.univ : Finset (Fin (3 + nC))) =
          (Finset.univ.filter fun i : Fin (3 + nC) => i.val < 3) ∪
          (Finset.univ.filter fun i : Fin (3 + nC) => ¬ i.val < 3) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (3 + nC) => i.val < 3)
          (Finset.univ.filter fun i : Fin (3 + nC) => ¬ i.val < 3) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 + nC) => i.val < 3), zAC a c i =
          -(∑ l : Fin 3, a l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l _ => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
          (fun i hi => by simp [zAC, (Finset.mem_filter.mp hi).2])
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 + nC) => ¬ i.val < 3), zAC a c i =
          ∑ k : Fin nC, c k := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - 3, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨3 + k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by simp [zAC, (Finset.mem_filter.mp hi).2])
      rw [hs1, hs2, ha_sum, hc_sum, neg_add_cancel]
    · intro S hSne hSuniv
      let SA : Finset (Fin 3) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
      let SC : Finset (Fin nC) := Finset.univ.filter fun k => ⟨3 + k.val, by omega⟩ ∈ S
      have hsumS : ∑ i ∈ S, zAC a c i = (∑ k ∈ SC, c k) - (∑ l ∈ SA, a l) := by
        have hsplit : S = (S.filter fun i => i.val < 3) ∪ (S.filter fun i => ¬ i.val < 3) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (S.filter fun i => i.val < 3) (S.filter fun i => ¬ i.val < 3) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [hsplit, Finset.sum_union hdisj, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val - 3, by omega⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              convert h1 using 1; ext; dsimp; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun k hk => ⟨⟨3 + k.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hk).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by simp [zAC, (Finset.mem_filter.mp hi).2])
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
            (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
            (fun i hi => by simp [zAC, (Finset.mem_filter.mp hi).2])
      rw [hsumS, sub_ne_zero]
      -- Handle boundary cases (empty/univ) via positivity of `a, c`, interior via `hgen.ac_ne`:
      by_cases hSA0 : SA = ∅
      · have hSCne : SC.Nonempty := by
          obtain ⟨i, hi⟩ := hSne
          by_cases hlt : i.val < 3
          · exfalso; have : ⟨i.val, hlt⟩ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hSA0] at this; exact absurd this (by simp)
          · exact ⟨⟨i.val - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              convert hi using 1; ext; dsimp; omega⟩⟩
        rw [hSA0, Finset.sum_empty]
        exact ne_of_gt (Finset.sum_pos (fun k _ => hc k) hSCne)
      · by_cases hSC0 : SC = ∅
        · rw [hSC0, Finset.sum_empty]
          exact ne_of_lt (Finset.sum_pos (fun l _ => ha l) (Finset.ne_empty_iff_nonempty.mp hSA0))
        · by_cases hSAu : SA = Finset.univ
          · have hSCne_u : SC ≠ Finset.univ := by
              intro hSCu; apply hSuniv; ext i; simp only [Finset.mem_univ, iff_true]
              by_cases hlt : i.val < 3
              · have : ⟨i.val, hlt⟩ ∈ SA := by rw [hSAu]; exact Finset.mem_univ _
                exact (Finset.mem_filter.mp this).2
              · have : ⟨i.val - 3, by omega⟩ ∈ SC := by rw [hSCu]; exact Finset.mem_univ _
                have hm := (Finset.mem_filter.mp this).2
                convert hm using 1; ext; dsimp; omega
            rw [hSAu, ha_sum]
            have hlt1 : ∑ k ∈ SC, c k < ∑ k : Fin nC, c k := by
              obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin nC, k₀ ∉ SC := by
                by_contra hall; push Not at hall; apply hSCne_u; ext k; simp [hall k]
              have hss : SC ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
                exact ⟨k₀, Finset.mem_univ _, hk₀⟩
              exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k₀) hk₀
                (hc k₀) (fun k _ _ => le_of_lt (hc k))
            exact ne_of_lt (by linarith)
          · by_cases hSCu : SC = Finset.univ
            · rw [hSCu, hc_sum]
              have hlt1 : ∑ l ∈ SA, a l < ∑ l : Fin 3, a l := by
                obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin 3, l₀ ∉ SA := by
                  by_contra hall; push Not at hall; apply hSAu; ext l; simp [hall l]
                exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ l₀) hl₀
                  (ha l₀) (fun l _ _ => le_of_lt (ha l))
              exact ne_of_gt (by linarith)
            · exact (hgen.ac_ne SA SC (Finset.ne_empty_iff_nonempty.mp hSA0) hSAu
                (Finset.ne_empty_iff_nonempty.mp hSC0) hSCu).symm
  -- Combine Chebyshev + Raney and divide by `nC! > 0`:
  rw [hsum_AC, hsum_BC] at hcheb
  have hfac_eq : ((nC + 2).factorial : ℝ) = (nC.factorial : ℝ) * (nC + 1 : ℝ) * (nC + 2 : ℝ) := by
    have : (nC + 2).factorial = nC.factorial * (nC + 1) * (nC + 2) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  have hreal_le : ∑ σC : Equiv.Perm (Fin nC),
      fBC (permPrefixVec c σC) * fAC (permPrefixVec c σC) ≤
      ((nC + 1 : ℝ) * (nC + 2 : ℝ) * ((nB + nC - 1).factorial : ℝ)) := by
    have hpos : (0 : ℝ) < (nC.factorial : ℝ) := by positivity
    have hmul : (nC.factorial : ℝ) *
        ∑ σC : Equiv.Perm (Fin nC), fBC (permPrefixVec c σC) * fAC (permPrefixVec c σC) ≤
        (nC.factorial : ℝ) * ((nC + 1 : ℝ) * (nC + 2 : ℝ) * ((nB + nC - 1).factorial : ℝ)) := by
      have hcomm : ∑ σC : Equiv.Perm (Fin nC),
          fBC (permPrefixVec c σC) * fAC (permPrefixVec c σC) =
          ∑ σC : Equiv.Perm (Fin nC),
          fAC (permPrefixVec c σC) * fBC (permPrefixVec c σC) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]; nlinarith [hcheb, hfac_eq]
    exact le_of_mul_le_mul_left hmul hpos
  have hnat_cast : ((∑ σC : Equiv.Perm (Fin nC),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
        upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (3 + nC)) =>
        upperSubPerm σ = σC ∧
        ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j).card : ℕ) : ℝ) ≤
      (((nC + 1) * (nC + 2) * (nB + nC - 1).factorial : ℕ) : ℝ) := by
    push_cast
    simpa only [hfBC_eq, hfAC_eq] using hreal_le
  exact_mod_cast hnat_cast


/-- Induced `(B ∪ C)` sub-permutation of `π : Equiv.Perm (Fin (nB + nC + 3))`. -/
noncomputable def subPermBC {nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + 3))) :
    Equiv.Perm (Fin (nB + nC)) :=
  lowerSubPerm (p := nB + nC) (q := 3) π

/-- Step-label permutation on `Fin (nB + (3 + nC))` sending `B` (`0..nB-1`) to `0..nB-1`,
`C` (`nB..nB+nC-1`) to `nB+3..nB+3+nC-1`, and `A` (`nB+nC..nB+nC+2`) to `nB..nB+2`. -/
def relabelAC (nB nC : ℕ) : Equiv.Perm (Fin (nB + (3 + nC))) where
  toFun x :=
    if _h1 : x.val < nB then x
    else if _h2 : x.val < nB + nC then ⟨x.val + 3, by omega⟩
    else ⟨x.val - nC, by have := x.isLt; omega⟩
  invFun x :=
    if _h1 : x.val < nB then x
    else if _h2 : x.val < nB + 3 then ⟨x.val + nC, by omega⟩
    else ⟨x.val - 3, by have := x.isLt; omega⟩
  left_inv x := by
    have hx := x.isLt; ext; dsimp only
    by_cases h1 : x.val < nB
    · simp [h1]
    · by_cases h2 : x.val < nB + nC
      · have h3 : ¬ (x.val + 3 < nB) := by omega
        have h4 : ¬ (x.val + 3 < nB + 3) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - nC < nB) := by omega
        have h4 : x.val - nC < nB + 3 := by omega
        simp [h1, h2, h3, h4]; omega
  right_inv x := by
    have hx := x.isLt; ext; dsimp only
    by_cases h1 : x.val < nB
    · simp [h1]
    · by_cases h2 : x.val < nB + 3
      · have h3 : ¬ (x.val + nC < nB) := by omega
        have h4 : ¬ (x.val + nC < nB + nC) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - 3 < nB) := by omega
        have h4 : x.val - 3 < nB + nC := by omega
        simp [h1, h2, h3, h4]; omega

/-- Induced `(A ∪ C)` sub-permutation of `π : Equiv.Perm (Fin (nB + nC + 3))`, with `A` as the
lower block `{0, 1, 2}` and `C` as the upper block `{3, ..., 3 + nC - 1}`. -/
noncomputable def subPermAC {nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + 3))) :
    Equiv.Perm (Fin (3 + nC)) :=
  let e : Fin (nB + nC + 3) ≃ Fin (nB + (3 + nC)) := (finCongr (by omega))
  upperSubPerm (p := nB) (q := 3 + nC) (relabelAC nB nC * e.permCongr π)

/-- `subPermBC π` and `subPermAC π` induce the exact same `C`-permutation `upperSubPerm`. -/
lemma upperSubPerm_subPermAC_eq_subPermBC {nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + 3))) :
    upperSubPerm (subPermAC π) = upperSubPerm (subPermBC π) := by
  classical
  -- Both extract `{nB, ..., nB + nC - 1}` in increasing order of position in `π`:
  let SC : Finset (Fin (nB + nC + 3)) :=
    Finset.univ.filter fun t => nB ≤ (π t).val ∧ (π t).val < nB + nC
  have hSC : SC.card = nC := by
    have hbij : SC.card = (Finset.univ : Finset (Fin nC)).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).val - nB, by
        have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
        have hv : (π t₁).val = (π t₂).val := by have := congrArg Fin.val heq; dsimp at this; omega
        exact π.injective (Fin.ext hv)
      · intro r _
        let j : Fin (nB + nC + 3) := ⟨nB + r.val, by omega⟩
        refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [j]
        · ext; simp [j]
    simpa using hbij
  -- Show both `upperSubPerm (subPermBC π) r` and `upperSubPerm (subPermAC π) r` equal
  -- `⟨(π (SC.orderEmbOfFin hSC r)).val - nB, _⟩`:
  have hBC : ∀ r : Fin nC,
      (upperSubPerm (subPermBC π) r).val = (π (SC.orderEmbOfFin hSC r)).val - nB := by
    intro r
    let TBC : Finset (Fin (nB + nC + 3)) := Finset.univ.filter fun t => (π t).val < nB + nC
    have hTBC : TBC.card = nB + nC := by
      have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
        refine Finset.card_bij (fun t ht => ⟨(π t).val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ _ t₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    let eBC := TBC.orderEmbOfFin hTBC
    let S₁ : Finset (Fin (nB + nC)) :=
      Finset.univ.filter fun i => nB ≤ (subPermBC π i).val
    have hS₁ : S₁.card = nC := by
      have hbij : S₁.card = SC.card := by
        refine Finset.card_bij (fun i _ => eBC i) ?_ ?_ ?_
        · intro i hi
          have hmem : eBC i ∈ TBC := TBC.orderEmbOfFin_mem hTBC i
          have hlt : (π (eBC i)).val < nB + nC := (Finset.mem_filter.mp hmem).2
          have hge : nB ≤ (subPermBC π i).val := (Finset.mem_filter.mp hi).2
          have hval : (subPermBC π i).val = (π (eBC i)).val := by
            simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval ▸ hge, hlt⟩
        · intro _ _ _ _ h; exact eBC.injective h
        · intro t ht
          have htT : t ∈ TBC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
          have hmem : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
          obtain ⟨i, hi⟩ := hmem
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
          have hval : (subPermBC π i).val = (π (eBC i)).val := by
            simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          rw [hval, hi]; exact (Finset.mem_filter.mp ht).2.1
      omega
    -- `eBC ∘ (S₁.orderEmbOfFin hS₁)` is a strictly increasing map `Fin nC → Fin (nB + nC + 3)`
    -- with range `SC`, so it equals `SC.orderEmbOfFin hSC`!
    have hcomp : ∀ k : Fin nC, eBC (S₁.orderEmbOfFin hS₁ k) = SC.orderEmbOfFin hSC k := by
      let emb' : Fin nC ↪o Fin (nB + nC + 3) := (S₁.orderEmbOfFin hS₁).trans eBC
      have hrange : Set.range emb' = (SC : Set (Fin (nB + nC + 3))) := by
        ext t; simp only [Set.mem_range, Finset.mem_coe, emb', RelEmbedding.trans_apply]
        constructor
        · rintro ⟨k, rfl⟩
          have h1 : S₁.orderEmbOfFin hS₁ k ∈ S₁ := S₁.orderEmbOfFin_mem hS₁ k
          have h2 : eBC (S₁.orderEmbOfFin hS₁ k) ∈ TBC := TBC.orderEmbOfFin_mem hTBC _
          have hval : (subPermBC π (S₁.orderEmbOfFin hS₁ k)).val =
              (π (eBC (S₁.orderEmbOfFin hS₁ k))).val := by
            simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
                (hA : A.card = nB + nC) (hB : B.card = nB + nC) (i : Fin (nB + nC)),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
            rw [hemb _ TBC rfl _ hTBC]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hval ▸ (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · intro ht
          have htT : t ∈ TBC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
          obtain ⟨i, hi⟩ : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
          have hiS : i ∈ S₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : (subPermBC π i).val = (π (eBC i)).val := by
              simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
                  (hA : A.card = nB + nC) (hB : B.card = nB + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TBC rfl _ hTBC]
            rw [hval, hi]; exact (Finset.mem_filter.mp ht).2.1
          obtain ⟨k, hk⟩ : i ∈ Set.range (S₁.orderEmbOfFin hS₁) := by
            rw [Finset.range_orderEmbOfFin]; exact hiS
          exact ⟨k, by simp [hk, hi]⟩
      have heq_emb : emb' = SC.orderEmbOfFin hSC :=
        OrderEmbedding.eq_of_range_eq (hrange.trans (Finset.range_orderEmbOfFin SC hSC).symm)
      intro k; exact congrArg (fun f => f k) heq_emb
    simp only [upperSubPerm, Equiv.ofBijective_apply]
    have hemb1 : ∀ (A B : Finset (Fin (nB + nC))) (hAB : A = B)
        (hA : A.card = nC) (hB : B.card = nC),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _; rfl
    rw [hemb1 _ S₁ rfl _ hS₁]
    have hval : (subPermBC π (S₁.orderEmbOfFin hS₁ r)).val =
        (π (eBC (S₁.orderEmbOfFin hS₁ r))).val := by
      simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
      have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
          (hA : A.card = nB + nC) (hB : B.card = nB + nC) (i : Fin (nB + nC)),
          A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
      rw [hemb _ TBC rfl _ hTBC]
    rw [hval, hcomp r]
  have hAC : ∀ r : Fin nC,
      (upperSubPerm (subPermAC π) r).val = (π (SC.orderEmbOfFin hSC r)).val - nB := by
    intro r
    let e : Fin (nB + nC + 3) ≃ Fin (nB + (3 + nC)) := (finCongr (by omega))
    let τ : Equiv.Perm (Fin (nB + (3 + nC))) := relabelAC nB nC * e.permCongr π
    have hτ_val : ∀ t : Fin (nB + nC + 3),
        (τ (e t)).val =
          if (π t).val < nB then (π t).val
          else if (π t).val < nB + nC then (π t).val + 3
          else (π t).val - nC := by
      intro t
      simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelAC, e, finCongr_apply]
      by_cases h1 : (π t).val < nB
      · simp [h1]
      · by_cases h2 : (π t).val < nB + nC
        · simp [h1, h2]
        · simp [h1, h2]
    let TAC : Finset (Fin (nB + (3 + nC))) := Finset.univ.filter fun t => nB ≤ (τ t).val
    have hTAC : TAC.card = 3 + nC := by
      have hbij : TAC.card = (Finset.univ : Finset (Fin (3 + nC))).card := by
        refine Finset.card_bij (fun t ht => ⟨(τ t).val - nB, by
          have := (Finset.mem_filter.mp ht).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun t₁ ht₁ t₂ ht₂ h => by
            have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
          (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    let eAC := TAC.orderEmbOfFin hTAC
    let S₂ : Finset (Fin (3 + nC)) :=
      Finset.univ.filter fun i => 3 ≤ (subPermAC π i).val
    have hS₂ : S₂.card = nC := by
      have hbij : S₂.card = SC.card := by
        refine Finset.card_bij (fun i _ => e.symm (eAC i)) ?_ ?_ ?_
        · intro i hi
          have hmem : eAC i ∈ TAC := TAC.orderEmbOfFin_mem hTAC i
          have hge_nB : nB ≤ (τ (eAC i)).val := (Finset.mem_filter.mp hmem).2
          have hge_3 : 3 ≤ (subPermAC π i).val := (Finset.mem_filter.mp hi).2
          have hval : (subPermAC π i).val = (τ (eAC i)).val - nB := by
            simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
                (hA : A.card = 3 + nC) (hB : B.card = 3 + nC),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
            rw [hemb _ TAC rfl _ hTAC]
          have ht := hτ_val (e.symm (eAC i))
          rw [Equiv.apply_symm_apply] at ht
          rw [hval] at hge_3
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at ht; omega
          · by_contra hge; push Not at hge
            have hnot1 : ¬ (π (e.symm (eAC i))).val < nB := by omega
            have hnot2 : ¬ (π (e.symm (eAC i))).val < nB + nC := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at ht
            have := (π (e.symm (eAC i))).isLt; omega
        · intro _ _ _ _ h; exact eAC.injective (e.symm.injective h)
        · intro t ht
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
          have htv := hτ_val t
          have hnot1 : ¬ (π t).val < nB := by omega
          simp only [hnot1, h2, ↓reduceIte] at htv
          have het : e t ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact het
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hval : (subPermAC π i).val = (τ (eAC i)).val - nB := by
              simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
                  (hA : A.card = 3 + nC) (hB : B.card = 3 + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TAC rfl _ hTAC]
            rw [hval, hi, htv]; omega
          · rw [hi, Equiv.symm_apply_apply]
      omega
    have hcomp : ∀ k : Fin nC, e.symm (eAC (S₂.orderEmbOfFin hS₂ k)) = SC.orderEmbOfFin hSC k := by
      let eSymmOrd : Fin (nB + (3 + nC)) ↪o Fin (nB + nC + 3) :=
        ⟨e.symm.toEmbedding, by intro a b; simp [e]⟩
      let emb' : Fin nC ↪o Fin (nB + nC + 3) := ((S₂.orderEmbOfFin hS₂).trans eAC).trans eSymmOrd
      have hrange : Set.range emb' = (SC : Set (Fin (nB + nC + 3))) := by
        ext t; simp only [Set.mem_range, Finset.mem_coe, emb', RelEmbedding.trans_apply,
          eSymmOrd, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨k, rfl⟩
          have h1 : S₂.orderEmbOfFin hS₂ k ∈ S₂ := S₂.orderEmbOfFin_mem hS₂ k
          have h2 : eAC (S₂.orderEmbOfFin hS₂ k) ∈ TAC := TAC.orderEmbOfFin_mem hTAC _
          have hval : (subPermAC π (S₂.orderEmbOfFin hS₂ k)).val =
              (τ (eAC (S₂.orderEmbOfFin hS₂ k))).val - nB := by
            simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
            have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
                (hA : A.card = 3 + nC) (hB : B.card = 3 + nC) (i : Fin (3 + nC)),
                A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
            rw [hemb _ TAC rfl _ hTAC]
          have hge3 : 3 ≤ (τ (eAC (S₂.orderEmbOfFin hS₂ k))).val - nB :=
            hval ▸ (Finset.mem_filter.mp h1).2
          have hge_nB : nB ≤ (τ (eAC (S₂.orderEmbOfFin hS₂ k))).val := (Finset.mem_filter.mp h2).2
          have ht := hτ_val (e.symm (eAC (S₂.orderEmbOfFin hS₂ k)))
          rw [Equiv.apply_symm_apply] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at ht; omega
          · by_contra hge; push Not at hge
            have hnot1 : ¬ (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ k)))).val < nB := by omega
            have hnot2 : ¬ (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ k)))).val < nB + nC := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at ht
            have := (π (e.symm (eAC (S₂.orderEmbOfFin hS₂ k)))).isLt; omega
        · intro ht
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
          have htv := hτ_val t
          have hnot1 : ¬ (π t).val < nB := by omega
          simp only [hnot1, h2, ↓reduceIte] at htv
          have het : e t ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact het
          have hiS : i ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : (subPermAC π i).val = (τ (eAC i)).val - nB := by
              simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
              have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
                  (hA : A.card = 3 + nC) (hB : B.card = 3 + nC),
                  A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
              rw [hemb _ TAC rfl _ hTAC]
            rw [hval, hi, htv]; omega
          obtain ⟨k, hk⟩ : i ∈ Set.range (S₂.orderEmbOfFin hS₂) := by
            rw [Finset.range_orderEmbOfFin]; exact hiS
          exact ⟨k, by simp [hk, hi]⟩
      have heq_emb : emb' = SC.orderEmbOfFin hSC :=
        OrderEmbedding.eq_of_range_eq (hrange.trans (Finset.range_orderEmbOfFin SC hSC).symm)
      intro k; exact congrArg (fun f => f k) heq_emb
    simp only [upperSubPerm, Equiv.ofBijective_apply]
    have hemb2 : ∀ (A B : Finset (Fin (3 + nC))) (hAB : A = B)
        (hA : A.card = nC) (hB : B.card = nC),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _; rfl
    rw [hemb2 _ S₂ rfl _ hS₂]
    have hval : (subPermAC π (S₂.orderEmbOfFin hS₂ r)).val =
        (τ (eAC (S₂.orderEmbOfFin hS₂ r))).val - nB := by
      simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
      have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
          (hA : A.card = 3 + nC) (hB : B.card = 3 + nC) (i : Fin (3 + nC)),
          A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _ _; rfl
      rw [hemb _ TAC rfl _ hTAC]
    rw [hval]
    have ht := hτ_val (SC.orderEmbOfFin hSC r)
    have hmem : SC.orderEmbOfFin hSC r ∈ SC := SC.orderEmbOfFin_mem hSC r
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
    have hnot1 : ¬ (π (SC.orderEmbOfFin hSC r)).val < nB := by omega
    simp only [hnot1, h2, ↓reduceIte] at ht
    have heq_pos : eAC (S₂.orderEmbOfFin hS₂ r) = e (SC.orderEmbOfFin hSC r) := by
      rw [← hcomp r, Equiv.apply_symm_apply]
    rw [heq_pos, ht]; omega
  ext r; rw [hAC r, hBC r]


/-- The `E₁` subset of CW simple permutations: `n_AB = 1` (hence `n_BA = 0` by Lemma 2). -/
def IsE1 {nB nC : ℕ} (s : StepList (nB + nC + 3)) (π : Equiv.Perm (Fin (nB + nC + 3))) : Prop :=
  IsCwSimple (by omega) s π ∧ threeRayTransCount nB nC π 2 0 = 1

/-- The rooted `E₁` subset: `π ∈ E₁` whose unique `A → B` transition occurs across `(last, 0)`. -/
def IsE1Rooted {nB nC : ℕ} (s : StepList (nB + nC + 3))
    (π : Equiv.Perm (Fin (nB + nC + 3))) : Prop :=
  IsE1 s π ∧
  threeRayType nB nC (π (Fin.last (nB + nC + 2))) = 2 ∧
  threeRayType nB nC (π 0) = 0

/-- Cyclic shift `Equiv.addRight r` lies in `dihedralSubgroup n` (when `0 < n`). -/
lemma addRight_mem_dihedralSubgroup {n : ℕ} [NeZero n] (r : Fin n) :
    Equiv.addRight r ∈ dihedralSubgroup n := by
  have hpow : ∀ k : ℕ, Equiv.addRight (Fin.ofNat n k) = (cyclicShift n) ^ k := by
    intro k; induction k with
    | zero => ext i; simp [Fin.ofNat]
    | succ k ih =>
      ext i
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      simp only [Equiv.coe_addRight, cyclicShift_apply]
      have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [hsucc, ← add_assoc, add_right_comm]
  have hfin : Fin.ofNat n r.val = r := by apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt r.isLt]
  rw [← hfin, hpow r.val]
  exact pow_mem (cyclicShift_mem_dihedralSubgroup n) r.val

/-- Cyclic shift preserves `IsCwSimple`. -/
lemma isCwSimple_comp_addRight {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (r : Fin n) :
    IsCwSimple hn s (π * Equiv.addRight r) ↔ IsCwSimple hn s π := by
  have hsimp_iff : s.IsSimpleWalk (π * Equiv.addRight r) ↔ s.IsSimpleWalk π :=
    s.isSimpleWalk_comp_dihedral π (addRight_mem_dihedralSubgroup r)
  have hturn_eq : ∀ (h1 : s.IsSimpleWalk (π * Equiv.addRight r)) (h2 : s.IsSimpleWalk π),
      (SimplePoly.ofStepList hn s (π * Equiv.addRight r) h1).turningSum =
        (SimplePoly.ofStepList hn s π h2).turningSum := by
    intro h1 h2
    rw [SimplePoly.turningSum_ofStepList hn s _ h1, SimplePoly.turningSum_ofStepList hn s _ h2]
    refine Finset.sum_bij (fun i _ => i + r) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun j _ => ⟨j - r, Finset.mem_univ _, sub_add_cancel j r⟩) (fun i _ => ?_)
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight]
    rw [add_right_comm]
  constructor
  · rintro ⟨h1, ht1⟩
    have h2 := hsimp_iff.mp h1
    exact ⟨h2, (hturn_eq h1 h2).symm.trans ht1⟩
  · rintro ⟨h2, ht2⟩
    have h1 := hsimp_iff.mpr h2
    exact ⟨h1, (hturn_eq h1 h2).trans ht2⟩

/-- Cyclic shift preserves `threeRayTransCount`. -/
lemma threeRayTransCount_comp_addRight {nB nC : ℕ} (π : Equiv.Perm (Fin (nB + nC + 3)))
    (r : Fin (nB + nC + 3)) (r₁ r₂ : Fin 3) :
    threeRayTransCount nB nC (π * Equiv.addRight r) r₁ r₂ = threeRayTransCount nB nC π r₁ r₂ := by
  unfold threeRayTransCount
  refine Finset.card_bij (fun t _ => t + r) ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight] at h1 h2
    rw [add_right_comm t 1 r] at h2
    exact ⟨h1, h2⟩
  · intro _ _ _ _ h; exact add_right_cancel h
  · intro t ht
    refine ⟨t - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel t r⟩
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]
    rw [add_right_comm (t - r) 1 r, sub_add_cancel]
    exact ⟨h1, h2⟩

/-- `|E₁| = (nB + nC + 3) · |E₁Rooted|` via cyclic shifting to the unique `A → B` transition. -/
lemma card_E1_eq_n_mul_rooted {nB nC : ℕ} (s : StepList (nB + nC + 3)) :
    letI := Classical.decPred (IsE1 (nB := nB) (nC := nC) s)
    letI := Classical.decPred (IsE1Rooted (nB := nB) (nC := nC) s)
    (Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card =
      (nB + nC + 3) * (Finset.univ.filter (IsE1Rooted (nB := nB) (nC := nC) s)).card := by
  classical
  have hlast_add : Fin.last (nB + nC + 2) + (1 : Fin (nB + nC + 3)) = 0 := by
    ext; simp [Fin.val_add, Fin.last]
  have hprod : ((Finset.univ : Finset (Fin (nB + nC + 3))) ×ˢ
      (Finset.univ.filter (IsE1Rooted (nB := nB) (nC := nC) s))).card =
      (Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card := by
    refine Finset.card_bij (fun p _ => p.2 * Equiv.addRight p.1) ?_ ?_ ?_
    · intro p hp
      have hroot := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (isCwSimple_comp_addRight (by omega) s p.2 p.1).mpr hroot.1.1
      · rw [threeRayTransCount_comp_addRight]; exact hroot.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
      -- In `π = p₁.2 * addRight p₁.1`, the unique `A → B` transition is at `Fin.last - p₁.1`:
      let π := p₁.2 * Equiv.addRight p₁.1
      have hcard1 : (Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0).card = 1 :=
        (threeRayTransCount_comp_addRight p₁.2 p₁.1 2 0).trans h1.1.2
      have hmem1 : Fin.last (nB + nC + 2) - p₁.1 ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]; exact h1.2.1
        · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight]
          rw [add_right_comm (Fin.last (nB + nC + 2) - p₁.1) 1 p₁.1, sub_add_cancel, hlast_add]
          exact h1.2.2
      have hmem2 : Fin.last (nB + nC + 2) - p₂.1 ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [π, heq, Equiv.Perm.mul_apply, Equiv.coe_addRight, sub_add_cancel]
          exact h2.2.1
        · simp only [π, heq, Equiv.Perm.mul_apply, Equiv.coe_addRight]
          rw [add_right_comm (Fin.last (nB + nC + 2) - p₂.1) 1 p₂.1, sub_add_cancel, hlast_add]
          exact h2.2.2
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard1
      have ht1 : Fin.last (nB + nC + 2) - p₁.1 = t₀ := Finset.mem_singleton.mp (ht₀ ▸ hmem1)
      have ht2 : Fin.last (nB + nC + 2) - p₂.1 = t₀ := Finset.mem_singleton.mp (ht₀ ▸ hmem2)
      have hp12 : p₁.1 = p₂.1 := by
        have hsub : Fin.last (nB + nC + 2) - p₁.1 = Fin.last (nB + nC + 2) - p₂.1 :=
          ht1.trans ht2.symm
        exact sub_right_inj.mp hsub
      have hπ12 : p₁.2 = p₂.2 := by
        rw [hp12] at heq; exact mul_right_cancel heq
      exact Prod.ext hp12 hπ12
    · intro π hπ
      have hE1 := (Finset.mem_filter.mp hπ).2
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hE1.2
      have ht₀_mem : t₀ ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) =>
          threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0 := by
        rw [ht₀]; exact Finset.mem_singleton_self t₀
      have ⟨htA, htB⟩ := (Finset.mem_filter.mp ht₀_mem).2
      let r : Fin (nB + nC + 3) := -(t₀ + 1)
      let π₀ : Equiv.Perm (Fin (nB + nC + 3)) := π * Equiv.addRight (t₀ + 1)
      refine ⟨(r, π₀), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
      · exact (isCwSimple_comp_addRight (by omega) s π (t₀ + 1)).mpr hE1.1
      · rw [threeRayTransCount_comp_addRight]; exact hE1.2
      · simp only [π₀, Equiv.Perm.mul_apply, Equiv.coe_addRight]
        have hlast_eq : Fin.last (nB + nC + 2) + (t₀ + 1) = t₀ := by
          calc Fin.last (nB + nC + 2) + (t₀ + 1)
              = (Fin.last (nB + nC + 2) + 1) + t₀ := by abel
            _ = t₀ := by rw [hlast_add, zero_add]
        rw [hlast_eq]; exact htA
      · simp only [π₀, Equiv.Perm.mul_apply, Equiv.coe_addRight, zero_add]; exact htB
      · ext i; simp only [π₀, r, Equiv.Perm.mul_apply, Equiv.coe_addRight]; congr 1; abel_nf
  rw [← hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- For every `π ∈ E₁Rooted` of `threeRayStepList`, both `v(k) ≥ 0` and `(u - v)(k) ≥ 0`
at all waypoints `k ≤ nB + nC + 3`. -/
lemma waypoint_nonneg_of_isE1Rooted {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hroot : IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
    ∀ j : Fin (nB + nC + 3),
      0 ≤ (s.waypoint π j.val).2 ∧
      0 ≤ (s.waypoint π j.val).1 - (s.waypoint π j.val).2 := by
  classical
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  have hlast_add : Fin.last (nB + nC + 2) + (1 : Fin (nB + nC + 3)) = 0 := by
    ext; simp [Fin.val_add, Fin.last]
  have huniq_AB : ∀ i : Fin (nB + nC + 3),
      threeRayType nB nC (π (i - 1)) = 2 → threeRayType nB nC (π i) = 0 → i = 0 := by
    intro i hA hB
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hroot.1.2
    have h1 : Fin.last (nB + nC + 2) ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) =>
        threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2.1, ?_⟩
      rw [hlast_add]; exact hroot.2.2
    have h2 : i - 1 ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) =>
        threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, ?_⟩
      rw [sub_add_cancel]; exact hB
    have heq : i - 1 = Fin.last (nB + nC + 2) :=
      (Finset.mem_singleton.mp (ht₀ ▸ h2)).trans (Finset.mem_singleton.mp (ht₀ ▸ h1)).symm
    calc i = (i - 1) + 1 := (sub_add_cancel i 1).symm
      _ = Fin.last (nB + nC + 2) + 1 := by rw [heq]
      _ = 0 := hlast_add
  -- Part 1: `0 ≤ u - v` from Lemma 3b (`cw_threeRay_c5`):
  obtain ⟨i₅, hmin_uv, h5A, h5B⟩ := cw_threeRay_c5 a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
  have hi5_zero : i₅ = 0 := huniq_AB i₅ h5A h5B
  have huv_nonneg : ∀ j : Fin (nB + nC + 3),
      0 ≤ (s.waypoint π j.val).1 - (s.waypoint π j.val).2 := by
    intro j; have := hmin_uv j; rw [hi5_zero] at this
    simpa [s, StepList.waypoint_zero] using this
  -- Part 2: `0 ≤ v` from Lemma 3a (`cw_threeRay_c1`) + following the `A`-run to the unique `AB`:
  obtain ⟨i_min, hmin_v, _, hminA⟩ := cw_threeRay_c1 a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
  let D : Finset (Fin (nB + nC + 3)) := Finset.univ.filter fun d =>
    0 < d.val ∧ threeRayType nB nC (π (i_min + d)) ≠ 2
  have hD_ne : D.Nonempty := by
    refine ⟨-i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hne0 : i_min ≠ 0 := by
        intro h0; rw [h0] at hminA; have := hminA.symm.trans hroot.2.2; cases this
      have hne0' : -i_min ≠ 0 := neg_ne_zero.mpr hne0
      exact Nat.pos_of_ne_zero fun h => hne0' (Fin.ext h)
    · rw [add_neg_cancel, hroot.2.2]; decide
  let d := D.min' hD_ne
  have hd_mem : d ∈ D := D.min'_mem hD_ne
  have hd_pos : 0 < d.val := (Finset.mem_filter.mp hd_mem).2.1
  have hd_neA : threeRayType nB nC (π (i_min + d)) ≠ 2 := (Finset.mem_filter.mp hd_mem).2.2
  -- Waypoint step recursion in `v` for any `t : Fin (nB + nC + 3)`:
  have hwp_step : ∀ t : Fin (nB + nC + 3),
      (s.waypoint π (t + 1).val).2 = (s.waypoint π t.val).2 + (s.steps (π t)).2 := by
    intro t
    have h1v : (1 : Fin (nB + nC + 3)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : t.val + 1 < nB + nC + 3
    · have hv : (t + 1).val = t.val + 1 := by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π t]; rfl
    · have hlast : t.val + 1 = nB + nC + 3 := by omega
      have hv : (t + 1).val = 0 := by rw [Fin.val_add, h1v, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π t; rw [hlast, s.waypoint_self π] at hws
      rw [hv, s.waypoint_zero, hws]; rfl
  have hstep_v : ∀ x : Fin (nB + nC + 3),
      (threeRayType nB nC x = 2 → (s.steps x).2 = 0) ∧
      (threeRayType nB nC x = 1 → (s.steps x).2 < 0) := by
    intro x
    by_cases h1 : x.val < nB
    · have h2 : x.val < nB + nC := by omega
      simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · by_cases h2 : x.val < nB + nC
      · simp only [s, threeRayStepList, bcSteps, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨(fun h => by cases h), fun _ => by linarith [hc ⟨x.val - nB, by omega⟩]⟩
      · simp only [s, threeRayStepList, threeRayType, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact ⟨fun _ => trivial, (fun h => by cases h)⟩
  -- Every `m < d.val` has `threeRayType nB nC (π (i_min + ⟨m, _⟩)) = 2`:
  have hall_A : ∀ m : ℕ, (hm : m < d.val) →
      threeRayType nB nC (π (i_min + ⟨m, by omega⟩)) = 2 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simpa using hminA
    · by_contra hne
      have hmem : (⟨m, by omega⟩ : Fin (nB + nC + 3)) ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hm0, hne⟩
      have hle : d ≤ ⟨m, by omega⟩ := D.min'_le _ hmem
      exact absurd hle (not_le.mpr hm)
  -- By induction on `m ≤ d.val`, `(s.waypoint π (i_min + m).val).2 = (s.waypoint π i_min.val).2`:
  have hconst_v : ∀ m : ℕ, (hm : m ≤ d.val) →
      (s.waypoint π (i_min + ⟨m, by omega⟩).val).2 = (s.waypoint π i_min.val).2 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < d.val := by omega
      have hadd : i_min + (⟨m + 1, by omega⟩ : Fin (nB + nC + 3)) =
          (i_min + ⟨m, by omega⟩) + 1 := by
        have h1 : (⟨m + 1, by omega⟩ : Fin (nB + nC + 3)) = ⟨m, by omega⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < nB + nC + 3)]
        rw [h1, ← add_assoc]
      rw [hadd, hwp_step, (hstep_v _).1 (hall_A m hm_lt), add_zero, ih (by omega)]
  have hd_v : (s.waypoint π (i_min + d).val).2 = (s.waypoint π i_min.val).2 := by
    simpa [Fin.eta] using hconst_v d.val le_rfl
  have hd_prev_A : threeRayType nB nC (π (i_min + d - 1)) = 2 := by
    have hsub : i_min + d - 1 = i_min + ⟨d.val - 1, by omega⟩ := by
      have hd_eq : d = ⟨d.val - 1, by omega⟩ + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : d.val - 1 + 1 < nB + nC + 3)]; omega
      conv_lhs => rw [hd_eq, ← add_assoc, add_sub_cancel_right]
    rw [hsub]; exact hall_A (d.val - 1) (by omega)
  have hd_B : threeRayType nB nC (π (i_min + d)) = 0 := by
    rcases h : threeRayType nB nC (π (i_min + d)) with ⟨r, hr⟩
    interval_cases r
    · rfl
    · exfalso
      have hneg := (hstep_v _).2 h
      have hnext := hwp_step (i_min + d)
      have hmin' := hmin_v (i_min + d + 1)
      linarith
    · exact absurd h hd_neA
  have hid_zero : i_min + d = 0 := huniq_AB (i_min + d) hd_prev_A hd_B
  have hv_nonneg : ∀ j : Fin (nB + nC + 3), 0 ≤ (s.waypoint π j.val).2 := by
    intro j
    have := hmin_v j
    rw [← hd_v, hid_zero] at this
    simpa [s, StepList.waypoint_zero] using this
  exact fun j => ⟨hv_nonneg j, huv_nonneg j⟩


/-- For `π ∈ E₁Rooted` of a generic `threeRayStepList`, every nontrivial prefix sum of
`subPermBC π` with weights `zBC b c` is strictly positive. -/
lemma subPermBC_pos_of_isE1Rooted {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hroot : IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) (subPermBC π) j := by
  classical
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  have hwp_nn := waypoint_nonneg_of_isE1Rooted a b c ha hb hc ha_sum hb_sum hc_sum hroot
  let TBC : Finset (Fin (nB + nC + 3)) := Finset.univ.filter fun t => (π t).val < nB + nC
  have hTBC : TBC.card = nB + nC := by
    have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ _ t₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  let eBC := TBC.orderEmbOfFin hTBC
  have hsub_val : ∀ i : Fin (nB + nC), (subPermBC π i).val = (π (eBC i)).val := by
    intro i; simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
        (hA : A.card = nB + nC) (hB : B.card = nB + nC),
        A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
    rw [hemb _ TBC rfl _ hTBC]
  intro j hj0 hjn
  let tj : Fin (nB + nC + 3) := eBC ⟨j, hjn⟩
  -- `prefixSum (zBC b c) (subPermBC π) j = (s.waypoint π tj.val).2`:
  have hwp_eq : prefixSum (zBC b c) (subPermBC π) j = (s.waypoint π tj.val).2 := by
    -- `(s.waypoint π k).2 = ∑ t < k, (s.steps (π t)).2`:
    have hwp_sum : ∀ k : ℕ, k ≤ nB + nC + 3 →
        (s.waypoint π k).2 =
          ∑ t ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k, (s.steps (π t)).2 := by
      intro k; induction k with
      | zero => intro _; simp [StepList.waypoint_zero]
      | succ k ih =>
        intro hk
        rw [s.waypoint_succ π ⟨k, by omega⟩, Prod.snd_add, ih (by omega)]
        have hfilt : (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k + 1) =
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [hwp_sum tj.val (le_of_lt tj.isLt)]
    -- Split `t < tj` into `t ∈ TBC` and `t ∉ TBC` (where `(s.steps (π t)).2 = 0`):
    have hzero : ∑ t ∈ (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter
        (fun t => t ∉ TBC), (s.steps (π t)).2 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ (π t).val < nB + nC := by
        have := (Finset.mem_filter.mp ht).2; simp [TBC] at this; omega
      simp [s, threeRayStepList, hnot]
    have hsplit : (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val) =
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter (· ∈ TBC)) ∪
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter (· ∉ TBC)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter (· ∈ TBC))
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter (· ∉ TBC)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    unfold prefixSum
    refine Finset.sum_bij (fun i _ => eBC i) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < j := (Finset.mem_filter.mp hi).2
      have hlt : eBC i < eBC ⟨j, hjn⟩ := eBC.lt_iff_lt.mpr hilt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        TBC.orderEmbOfFin_mem hTBC i⟩
    · intro _ _ _ _ h; exact eBC.injective h
    · intro t ht
      have htT : t ∈ TBC := (Finset.mem_filter.mp ht).2
      have htlt : t < eBC ⟨j, hjn⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨i, hi⟩ : t ∈ Set.range eBC := by rw [Finset.range_orderEmbOfFin]; exact htT
      have hilt : i < ⟨j, hjn⟩ := eBC.lt_iff_lt.mp (hi.symm ▸ htlt)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, hi⟩
    · intro i _
      have hmem : eBC i ∈ TBC := TBC.orderEmbOfFin_mem hTBC i
      have hlt_bc : (π (eBC i)).val < nB + nC := (Finset.mem_filter.mp hmem).2
      have hv := hsub_val i
      simp only [zBC, s, threeRayStepList, bcSteps, hlt_bc, ↓reduceDIte]
      by_cases h1 : (subPermBC π i).val < nB
      · have h1' : (π (eBC i)).val < nB := by omega
        simp only [h1, h1', ↓reduceDIte]
        have hidx : (⟨(subPermBC π i).val, h1⟩ : Fin nB) = ⟨(π (eBC i)).val, h1'⟩ := Fin.ext hv
        rw [hidx]
      · have h1' : ¬ (π (eBC i)).val < nB := by omega
        simp only [h1, h1', ↓reduceDIte]
        have hidx : (⟨(subPermBC π i).val - nB, by omega⟩ : Fin nC) =
            ⟨(π (eBC i)).val - nB, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
  have hge0 : 0 ≤ prefixSum (zBC b c) (subPermBC π) j := by
    rw [hwp_eq]; exact (hwp_nn tj).1
  -- Strict positivity from `hgen.bc_ne`:
  have hne0 : prefixSum (zBC b c) (subPermBC π) j ≠ 0 := by
    let S : Finset (Fin (nB + nC)) :=
      (Finset.univ.filter fun i : Fin (nB + nC) => i.val < j).image (subPermBC π)
    have hps_S : prefixSum (zBC b c) (subPermBC π) j = ∑ x ∈ S, zBC b c x := by
      unfold prefixSum
      rw [Finset.sum_image (fun x _ y _ h => (subPermBC π).injective h)]
    have hcardS : S.card = j := by
      rw [Finset.card_image_of_injective _ (subPermBC π).injective]
      have hbij : (Finset.univ.filter fun i : Fin (nB + nC) => i.val < j).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      simpa using hbij
    let SB : Finset (Fin nB) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
    let SC : Finset (Fin nC) := Finset.univ.filter fun k => ⟨nB + k.val, by omega⟩ ∈ S
    have hsumS : ∑ x ∈ S, zBC b c x = (∑ l ∈ SB, b l) - (∑ k ∈ SC, c k) := by
      have hsplit : S = (S.filter fun x => x.val < nB) ∪ (S.filter fun x => ¬ x.val < nB) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun x => x.val < nB) (S.filter fun x => ¬ x.val < nB) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
      · refine Finset.sum_bij (fun x hx =>
          ⟨x.val - nB, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun x hx => by
            have h1 := (Finset.mem_filter.mp hx).1; have h2 := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert h1 using 1; ext; dsimp; omega)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k hk => ⟨⟨nB + k.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun x hx => by simp [zBC, (Finset.mem_filter.mp hx).2])
    rw [hps_S, hsumS, sub_ne_zero]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcardS, Finset.card_univ, Fintype.card_fin] at this; omega
    have hne_empty : SB ≠ ∅ ∨ SC ≠ ∅ := by
      obtain ⟨x, hx⟩ := hSne
      by_cases hlt : x.val < nB
      · left; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · right; exact Finset.ne_empty_iff_nonempty.mpr
          ⟨⟨x.val - nB, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hx using 1; ext; dsimp; omega⟩⟩
    have hne_univ : SB ≠ Finset.univ ∨ SC ≠ Finset.univ := by
      by_contra hall; push Not at hall
      apply hSuniv; ext x; simp only [Finset.mem_univ, iff_true]
      by_cases hlt : x.val < nB
      · have : ⟨x.val, hlt⟩ ∈ SB := by rw [hall.1]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp this).2
      · have : ⟨x.val - nB, by omega⟩ ∈ SC := by rw [hall.2]; exact Finset.mem_univ _
        have hm := (Finset.mem_filter.mp this).2
        convert hm using 1; ext; dsimp; omega
    exact hgen.bc_ne SB SC hne_empty hne_univ
  exact lt_of_le_of_ne hge0 hne0.symm

/-- For `π ∈ E₁Rooted` of a generic `threeRayStepList`, every nontrivial prefix sum of
`subPermAC π` with weights `zAC a c` is strictly positive. -/
lemma subPermAC_pos_of_isE1Rooted {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c)
    {π : Equiv.Perm (Fin (nB + nC + 3))}
    (hroot : IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π) :
    ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) (subPermAC π) j := by
  classical
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  have hwp_nn := waypoint_nonneg_of_isE1Rooted a b c ha hb hc ha_sum hb_sum hc_sum hroot
  let e : Fin (nB + nC + 3) ≃ Fin (nB + (3 + nC)) := finCongr (by omega)
  let τ : Equiv.Perm (Fin (nB + (3 + nC))) := relabelAC nB nC * e.permCongr π
  have hτ_val : ∀ t : Fin (nB + nC + 3),
      (τ (e t)).val =
        if (π t).val < nB then (π t).val
        else if (π t).val < nB + nC then (π t).val + 3
        else (π t).val - nC := by
    intro t
    simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelAC, e, finCongr_apply]
    by_cases h1 : (π t).val < nB
    · simp [h1]
    · by_cases h2 : (π t).val < nB + nC
      · simp [h1, h2]
      · simp [h1, h2]
  let TAC : Finset (Fin (nB + (3 + nC))) := Finset.univ.filter fun t => nB ≤ (τ t).val
  have hTAC : TAC.card = 3 + nC := by
    have hbij : TAC.card = (Finset.univ : Finset (Fin (3 + nC))).card := by
      refine Finset.card_bij (fun t ht => ⟨(τ t).val - nB, by
        have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ h => by
          have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
        (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  let eAC := TAC.orderEmbOfFin hTAC
  have hsub_val : ∀ i : Fin (3 + nC), (subPermAC π i).val = (τ (eAC i)).val - nB := by
    intro i; simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
        (hA : A.card = 3 + nC) (hB : B.card = 3 + nC),
        A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by rintro A _ rfl _ _; rfl
    rw [hemb _ TAC rfl _ hTAC]
  intro j hj0 hjn
  let tj : Fin (nB + nC + 3) := e.symm (eAC ⟨j, hjn⟩)
  -- `2 * prefixSum (zAC a c) (subPermAC π) j = (s.waypoint π tj.val).1 - (s.waypoint π tj.val).2`:
  have hwp_eq : 2 * prefixSum (zAC a c) (subPermAC π) j =
      (s.waypoint π tj.val).1 - (s.waypoint π tj.val).2 := by
    have hwp_sum : ∀ k : ℕ, k ≤ nB + nC + 3 →
        (s.waypoint π k).1 - (s.waypoint π k).2 =
          ∑ t ∈ Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k,
            ((s.steps (π t)).1 - (s.steps (π t)).2) := by
      intro k; induction k with
      | zero => intro _; simp [StepList.waypoint_zero]
      | succ k ih =>
        intro hk
        rw [s.waypoint_succ π ⟨k, by omega⟩, Prod.fst_add, Prod.snd_add]
        have hfilt : (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k + 1) =
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < k) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), ← ih (by omega)]; ring
    rw [hwp_sum tj.val (le_of_lt tj.isLt)]
    let P : Fin (nB + nC + 3) → Prop := fun t => e t ∈ TAC
    have hzero : ∑ t ∈ (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter
        (fun t => ¬ P t), ((s.steps (π t)).1 - (s.steps (π t)).2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ nB ≤ (τ (e t)).val := by
        have := (Finset.mem_filter.mp ht).2; simp [P, TAC] at this; omega
      have hlt_nB : (π t).val < nB := by
        have htv := hτ_val t
        by_contra hge; push Not at hge
        by_cases h2 : (π t).val < nB + nC
        · simp only [show ¬ (π t).val < nB by omega, h2, ↓reduceIte] at htv; omega
        · simp only [show ¬ (π t).val < nB by omega, h2, ↓reduceIte] at htv; omega
      have hlt_bc : (π t).val < nB + nC := by omega
      simp [s, threeRayStepList, bcSteps, hlt_bc, hlt_nB]
    have hsplit : (Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val) =
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter P) ∪
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter
          (fun t => ¬ P t)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter P)
        ((Finset.univ.filter fun t : Fin (nB + nC + 3) => t.val < tj.val).filter
          (fun t => ¬ P t)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    unfold prefixSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => e.symm (eAC i)) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val < j := (Finset.mem_filter.mp hi).2
      have hlt : eAC i < eAC ⟨j, hjn⟩ := eAC.lt_iff_lt.mpr hilt
      have hlt' : (e.symm (eAC i)).val < tj.val := by simpa [tj, e] using hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, ?_⟩
      simp only [P, Equiv.apply_symm_apply]; exact TAC.orderEmbOfFin_mem hTAC i
    · intro _ _ _ _ h; exact eAC.injective (e.symm.injective h)
    · intro t ht
      have htT : e t ∈ TAC := (Finset.mem_filter.mp ht).2
      have htlt : t.val < tj.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨i, hi⟩ : e t ∈ Set.range eAC := by rw [Finset.range_orderEmbOfFin]; exact htT
      have hlt : eAC i < eAC ⟨j, hjn⟩ := by
        rw [hi]; change (e t).val < (eAC ⟨j, hjn⟩).val
        have : (e t).val = t.val := by simp [e]
        have : (eAC ⟨j, hjn⟩).val = tj.val := by simp [tj, e]
        omega
      have hilt : i < ⟨j, hjn⟩ := eAC.lt_iff_lt.mp hlt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, by rw [hi, Equiv.symm_apply_apply]⟩
    · intro i _
      have hmem : eAC i ∈ TAC := TAC.orderEmbOfFin_mem hTAC i
      have hge_nB : nB ≤ (τ (eAC i)).val := (Finset.mem_filter.mp hmem).2
      have htv := hτ_val (e.symm (eAC i)); rw [Equiv.apply_symm_apply] at htv
      have hnot_B : ¬ (π (e.symm (eAC i))).val < nB := by
        intro h1; simp only [h1, ↓reduceIte] at htv; omega
      have hv := hsub_val i
      by_cases hC : (π (e.symm (eAC i))).val < nB + nC
      · simp only [hnot_B, hC, ↓reduceIte] at htv
        have hnot3 : ¬ (subPermAC π i).val < 3 := by omega
        simp only [zAC, hnot3, ↓reduceDIte, s, threeRayStepList, bcSteps, hC, hnot_B]
        have hidx : (⟨(subPermAC π i).val - 3, by omega⟩ : Fin nC) =
            ⟨(π (e.symm (eAC i))).val - nB, by omega⟩ := by ext; dsimp; omega
        rw [hidx]; ring
      · simp only [hnot_B, hC, ↓reduceIte] at htv
        have hlt3 : (subPermAC π i).val < 3 := by
          have := (π (e.symm (eAC i))).isLt; omega
        simp only [zAC, hlt3, ↓reduceDIte, s, threeRayStepList, hC]
        have hidx : (⟨(subPermAC π i).val, hlt3⟩ : Fin 3) =
            ⟨(π (e.symm (eAC i))).val - (nB + nC), by omega⟩ := by ext; dsimp; omega
        rw [hidx]; ring
  have hge0 : 0 ≤ prefixSum (zAC a c) (subPermAC π) j := by linarith [(hwp_nn tj).2, hwp_eq]
  -- Strict positivity from `hgen.ac_ne` + positivity:
  have hne0 : prefixSum (zAC a c) (subPermAC π) j ≠ 0 := by
    let S : Finset (Fin (3 + nC)) :=
      (Finset.univ.filter fun i : Fin (3 + nC) => i.val < j).image (subPermAC π)
    have hps_S : prefixSum (zAC a c) (subPermAC π) j = ∑ x ∈ S, zAC a c x := by
      unfold prefixSum
      rw [Finset.sum_image (fun x _ y _ h => (subPermAC π).injective h)]
    have hcardS : S.card = j := by
      rw [Finset.card_image_of_injective _ (subPermAC π).injective]
      have hbij : (Finset.univ.filter fun i : Fin (3 + nC) => i.val < j).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      simpa using hbij
    let SA : Finset (Fin 3) := Finset.univ.filter fun l => ⟨l.val, by omega⟩ ∈ S
    let SC : Finset (Fin nC) := Finset.univ.filter fun k => ⟨3 + k.val, by omega⟩ ∈ S
    have hsumS : ∑ x ∈ S, zAC a c x = (∑ k ∈ SC, c k) - (∑ l ∈ SA, a l) := by
      have hsplit : S = (S.filter fun x => x.val < 3) ∪ (S.filter fun x => ¬ x.val < 3) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.filter fun x => x.val < 3) (S.filter fun x => ¬ x.val < 3) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_bij (fun x hx =>
          ⟨x.val - 3, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun x hx => by
            have h1 := (Finset.mem_filter.mp hx).1; have h2 := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert h1 using 1; ext; dsimp; omega)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k hk => ⟨⟨3 + k.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).2, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun x hx => by simp [zAC, (Finset.mem_filter.mp hx).2])
      · refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
          (fun x hx => by simp [zAC, (Finset.mem_filter.mp hx).2])
    rw [hps_S, hsumS, sub_ne_zero]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcardS, Finset.card_univ, Fintype.card_fin] at this; omega
    by_cases hSA0 : SA = ∅
    · have hSCne : SC.Nonempty := by
        obtain ⟨x, hx⟩ := hSne
        by_cases hlt : x.val < 3
        · exfalso; have : ⟨x.val, hlt⟩ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [hSA0] at this; exact absurd this (by simp)
        · exact ⟨⟨x.val - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hx using 1; ext; dsimp; omega⟩⟩
      rw [hSA0, Finset.sum_empty]
      exact ne_of_gt (Finset.sum_pos (fun k _ => hc k) hSCne)
    · by_cases hSC0 : SC = ∅
      · rw [hSC0, Finset.sum_empty]
        exact ne_of_lt (Finset.sum_pos (fun l _ => ha l) (Finset.ne_empty_iff_nonempty.mp hSA0))
      · by_cases hSAu : SA = Finset.univ
        · have hSCne_u : SC ≠ Finset.univ := by
            intro hSCu; apply hSuniv; ext x; simp only [Finset.mem_univ, iff_true]
            by_cases hlt : x.val < 3
            · have : ⟨x.val, hlt⟩ ∈ SA := by rw [hSAu]; exact Finset.mem_univ _
              exact (Finset.mem_filter.mp this).2
            · have : ⟨x.val - 3, by omega⟩ ∈ SC := by rw [hSCu]; exact Finset.mem_univ _
              have hm := (Finset.mem_filter.mp this).2
              convert hm using 1; ext; dsimp; omega
          rw [hSAu, ha_sum]
          have hlt1 : ∑ k ∈ SC, c k < ∑ k : Fin nC, c k := by
            obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin nC, k₀ ∉ SC := by
              by_contra hall; push Not at hall; apply hSCne_u; ext k; simp [hall k]
            exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k₀) hk₀
              (hc k₀) (fun k _ _ => le_of_lt (hc k))
          exact ne_of_lt (by linarith)
        · by_cases hSCu : SC = Finset.univ
          · rw [hSCu, hc_sum]
            have hlt1 : ∑ l ∈ SA, a l < ∑ l : Fin 3, a l := by
              obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin 3, l₀ ∉ SA := by
                by_contra hall; push Not at hall; apply hSAu; ext l; simp [hall l]
              exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ l₀) hl₀
                (ha l₀) (fun l _ _ => le_of_lt (ha l))
            exact ne_of_gt (by linarith)
          · exact (hgen.ac_ne SA SC (Finset.ne_empty_iff_nonempty.mp hSA0) hSAu
              (Finset.ne_empty_iff_nonempty.mp hSC0) hSCu).symm
  exact lt_of_le_of_ne hge0 hne0.symm

/-- **Lemma 4 (Decoupling Injectivity)**:
on `E₁Rooted`, the pair `(subPermBC π, subPermAC π)` uniquely determines `π`. -/
lemma subPermBC_subPermAC_injOn_E1Rooted {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {π₁ π₂ : Equiv.Perm (Fin (nB + nC + 3))}
    (h1 : IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π₁)
    (h2 : IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π₂)
    (hBC : subPermBC π₁ = subPermBC π₂) (hAC : subPermAC π₁ = subPermAC π₂) :
    π₁ = π₂ := by
  classical
  -- In `π ∈ E₁Rooted`, there are no `B → A` transitions and no interior `A → B` transitions:
  have hno_cross : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))),
      IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π →
      ∀ t : Fin (nB + nC + 3), t.val + 1 < nB + nC + 3 →
        ¬ (threeRayType nB nC (π t) = 0 ∧ threeRayType nB nC (π (t + 1)) = 2) ∧
        ¬ (threeRayType nB nC (π t) = 2 ∧ threeRayType nB nC (π (t + 1)) = 0) := by
    intro π hroot t ht
    have hdiff := transCount_AB_sub_BA_eq_one a b c ha hb hc ha_sum hb_sum hc_sum hroot.1.1
    have hAB1 : threeRayTransCount nB nC π 2 0 = 1 := hroot.1.2
    have hBA0 : threeRayTransCount nB nC π 0 2 = 0 := by omega
    constructor
    · rintro ⟨hB, hA⟩
      have hmem : t ∈ Finset.univ.filter fun u : Fin (nB + nC + 3) =>
          threeRayType nB nC (π u) = 0 ∧ threeRayType nB nC (π (u + 1)) = 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hA⟩
      have hpos : 0 < threeRayTransCount nB nC π 0 2 := Finset.card_pos.mpr ⟨t, hmem⟩
      omega
    · rintro ⟨hA, hB⟩
      have hlast_add : Fin.last (nB + nC + 2) + (1 : Fin (nB + nC + 3)) = 0 := by
        ext; simp [Fin.val_add, Fin.last]
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hAB1
      have hm1 : Fin.last (nB + nC + 2) ∈ Finset.univ.filter fun u : Fin (nB + nC + 3) =>
          threeRayType nB nC (π u) = 2 ∧ threeRayType nB nC (π (u + 1)) = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot.2.1, by rw [hlast_add]; exact hroot.2.2⟩
      have hm2 : t ∈ Finset.univ.filter fun u : Fin (nB + nC + 3) =>
          threeRayType nB nC (π u) = 2 ∧ threeRayType nB nC (π (u + 1)) = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩
      have heq : t = Fin.last (nB + nC + 2) :=
        (Finset.mem_singleton.mp (ht₀ ▸ hm2)).trans (Finset.mem_singleton.mp (ht₀ ▸ hm1)).symm
      have hv := congrArg Fin.val heq; simp [Fin.last] at hv; omega
  -- Evaluate `subPermBC π` at rank `k = |{u < t | (π u).val < nB + nC}|`:
  have hBC_at : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))) (t : Fin (nB + nC + 3))
      (ht : (π t).val < nB + nC),
      let k := (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π u).val < nB + nC).card
      ∃ hk : k < nB + nC, (subPermBC π ⟨k, hk⟩).val = (π t).val := by
    intro π t ht
    let TBC : Finset (Fin (nB + nC + 3)) := Finset.univ.filter fun u => (π u).val < nB + nC
    have hTBC : TBC.card = nB + nC := by
      have hbij : TBC.card = (Finset.univ : Finset (Fin (nB + nC))).card := by
        refine Finset.card_bij (fun u hu => ⟨(π u).val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have htT : t ∈ TBC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hfilt : (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π u).val < nB + nC) =
        TBC.filter (· < t) := by ext u; simp [TBC, and_comm]
    have hlt : (TBC.filter (· < t)).card < nB + nC := by
      have hss : TBC.filter (· < t) ⊂ TBC := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨t, htT, by simp⟩
      have := Finset.card_lt_card hss; omega
    refine ⟨hfilt.symm ▸ hlt, ?_⟩
    -- `TBC.orderEmbOfFin hTBC ⟨(TBC.filter (· < t)).card, hlt⟩ = t`:
    have hord : TBC.orderEmbOfFin hTBC ⟨(TBC.filter (· < t)).card, hlt⟩ = t := by
      obtain ⟨r, hr⟩ : t ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
        rw [Finset.range_orderEmbOfFin]; exact htT
      have hcard : (TBC.filter (· < t)).card = r.val := by
        have hbij : (TBC.filter (· < t)).card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
          · have hx' : x ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            exact (Classical.choose hx').val
          · intro x hx
            have hx' : x ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            have hlt' : TBC.orderEmbOfFin hTBC (Classical.choose hx') <
                TBC.orderEmbOfFin hTBC r := by
              rw [Classical.choose_spec hx', hr]; exact (Finset.mem_filter.mp hx).2
            rw [Finset.mem_range]; exact (TBC.orderEmbOfFin hTBC).lt_iff_lt.mp hlt'
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1' : x₁ ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
            have h2' : x₂ ∈ Set.range (TBC.orderEmbOfFin hTBC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
            rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
          · intro m hm
            rw [Finset.mem_range] at hm
            let r' : Fin (nB + nC) := ⟨m, by omega⟩
            refine ⟨TBC.orderEmbOfFin hTBC r', Finset.mem_filter.mpr
              ⟨TBC.orderEmbOfFin_mem hTBC r', hr ▸ (TBC.orderEmbOfFin hTBC).lt_iff_lt.mpr hm⟩, ?_⟩
            have hx' : TBC.orderEmbOfFin hTBC r' ∈ Set.range (TBC.orderEmbOfFin hTBC) := ⟨r', rfl⟩
            have hce : Classical.choose hx' = r' :=
              (TBC.orderEmbOfFin hTBC).injective (Classical.choose_spec hx')
            simp [r']
        simpa using hbij
      have hfin : (⟨(TBC.filter (· < t)).card, hlt⟩ : Fin (nB + nC)) = r := Fin.ext hcard
      rw [hfin, hr]
    simp only [subPermBC, lowerSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + nC + 3))) (hAB : A = B)
        (hA : A.card = nB + nC) (hB : B.card = nB + nC) (r : Fin (nB + nC)),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _ _; rfl
    rw [hemb _ TBC rfl _ hTBC]
    have hfin_eq : (⟨(Finset.univ.filter fun u : Fin (nB + nC + 3) =>
        u < t ∧ (π u).val < nB + nC).card, hfilt.symm ▸ hlt⟩ : Fin (nB + nC)) =
        ⟨(TBC.filter (· < t)).card, hlt⟩ := Fin.ext (congrArg Finset.card hfilt)
    rw [hfin_eq, hord]
  -- Evaluate `subPermAC π` at rank `k = |{u < t | nB ≤ (π u).val}|`:
  have hAC_at : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))) (t : Fin (nB + nC + 3))
      (ht : nB ≤ (π t).val),
      let k := (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ nB ≤ (π u).val).card
      ∃ hk : k < 3 + nC,
        (subPermAC π ⟨k, hk⟩).val =
          if (π t).val < nB + nC then (π t).val - nB + 3 else (π t).val - (nB + nC) := by
    intro π t ht
    let e : Fin (nB + nC + 3) ≃ Fin (nB + (3 + nC)) := finCongr (by omega)
    let τ : Equiv.Perm (Fin (nB + (3 + nC))) := relabelAC nB nC * e.permCongr π
    have hτ_val : ∀ u : Fin (nB + nC + 3),
        (τ (e u)).val =
          if (π u).val < nB then (π u).val
          else if (π u).val < nB + nC then (π u).val + 3
          else (π u).val - nC := by
      intro u
      simp only [τ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, relabelAC, e, finCongr_apply]
      by_cases h1 : (π u).val < nB
      · simp [h1]
      · by_cases h2 : (π u).val < nB + nC <;> simp [h1, h2]
    let TAC : Finset (Fin (nB + (3 + nC))) := Finset.univ.filter fun u => nB ≤ (τ u).val
    have hTAC : TAC.card = 3 + nC := by
      have hbij : TAC.card = (Finset.univ : Finset (Fin (3 + nC))).card := by
        refine Finset.card_bij (fun u hu => ⟨(τ u).val - nB, by
          have := (Finset.mem_filter.mp hu).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ h => by
            have h1' := (Finset.mem_filter.mp hu₁).2; have h2' := (Finset.mem_filter.mp hu₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact τ.injective (Fin.ext (by omega)))
          (fun l _ => ⟨τ.symm ⟨nB + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have het : e t ∈ TAC := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have htv := hτ_val t
      have hnot : ¬ (π t).val < nB := by omega
      by_cases h2 : (π t).val < nB + nC <;> simp only [hnot, h2, ↓reduceIte] at htv <;> omega
    have hcard_eq : (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ nB ≤ (π u).val).card =
        (TAC.filter (· < e t)).card := by
      refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro u hu
        have ⟨hult, huge⟩ := (Finset.mem_filter.mp hu).2
        have htv := hτ_val u
        have hnot : ¬ (π u).val < nB := by omega
        have heu : e u ∈ TAC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_cases h2 : (π u).val < nB + nC <;> simp only [hnot, h2, ↓reduceIte] at htv <;> omega⟩
        exact Finset.mem_filter.mpr ⟨heu, by simpa [e] using hult⟩
      · intro v hv
        have ⟨hvT, hvlt⟩ := Finset.mem_filter.mp hv
        have htv := hτ_val (e.symm v); rw [Equiv.apply_symm_apply] at htv
        have hge : nB ≤ (τ v).val := (Finset.mem_filter.mp hvT).2
        have huge : nB ≤ (π (e.symm v)).val := by
          by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at htv; omega
        refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huge⟩,
          Equiv.apply_symm_apply e v⟩
        change (e.symm v).val < t.val
        have : (e.symm v).val = v.val := by simp [e]
        have : (e t).val = t.val := by simp [e]
        have : v.val < (e t).val := hvlt
        omega
    have hlt : (TAC.filter (· < e t)).card < 3 + nC := by
      have hss : TAC.filter (· < e t) ⊂ TAC := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨e t, het, by simp⟩
      have := Finset.card_lt_card hss; omega
    refine ⟨hcard_eq.symm ▸ hlt, ?_⟩
    have hord : TAC.orderEmbOfFin hTAC ⟨(TAC.filter (· < e t)).card, hlt⟩ = e t := by
      obtain ⟨r, hr⟩ : e t ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
        rw [Finset.range_orderEmbOfFin]; exact het
      have hcard : (TAC.filter (· < e t)).card = r.val := by
        have hbij : (TAC.filter (· < e t)).card = (Finset.range r.val).card := by
          refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
          · have hx' : x ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            exact (Classical.choose hx').val
          · intro x hx
            have hx' : x ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
            have hlt' : TAC.orderEmbOfFin hTAC (Classical.choose hx') <
                TAC.orderEmbOfFin hTAC r := by
              rw [Classical.choose_spec hx', hr]; exact (Finset.mem_filter.mp hx).2
            rw [Finset.mem_range]; exact (TAC.orderEmbOfFin hTAC).lt_iff_lt.mp hlt'
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1' : x₁ ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₁).1
            have h2' : x₂ ∈ Set.range (TAC.orderEmbOfFin hTAC) := by
              rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx₂).1
            rw [← Classical.choose_spec h1', ← Classical.choose_spec h2', Fin.ext heq]
          · intro m hm
            rw [Finset.mem_range] at hm
            let r' : Fin (3 + nC) := ⟨m, by omega⟩
            refine ⟨TAC.orderEmbOfFin hTAC r', Finset.mem_filter.mpr
              ⟨TAC.orderEmbOfFin_mem hTAC r', hr ▸ (TAC.orderEmbOfFin hTAC).lt_iff_lt.mpr hm⟩, ?_⟩
            have hx' : TAC.orderEmbOfFin hTAC r' ∈ Set.range (TAC.orderEmbOfFin hTAC) := ⟨r', rfl⟩
            have hce : Classical.choose hx' = r' :=
              (TAC.orderEmbOfFin hTAC).injective (Classical.choose_spec hx')
            simp [r']
        simpa using hbij
      have hfin : (⟨(TAC.filter (· < e t)).card, hlt⟩ : Fin (3 + nC)) = r := Fin.ext hcard
      rw [hfin, hr]
    simp only [subPermAC, upperSubPerm, Equiv.ofBijective_apply]
    have hemb : ∀ (A B : Finset (Fin (nB + (3 + nC)))) (hAB : A = B)
        (hA : A.card = 3 + nC) (hB : B.card = 3 + nC) (r : Fin (3 + nC)),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by rintro A _ rfl _ _ _; rfl
    rw [hemb _ TAC rfl _ hTAC]
    have hfin_eq : (⟨(Finset.univ.filter fun u : Fin (nB + nC + 3) =>
        u < t ∧ nB ≤ (π u).val).card, hcard_eq.symm ▸ hlt⟩ : Fin (3 + nC)) =
        ⟨(TAC.filter (· < e t)).card, hlt⟩ := Fin.ext hcard_eq
    rw [hfin_eq, hord]
    have htv := hτ_val t
    have hnot : ¬ (π t).val < nB := by omega
    change (τ (e t)).val - nB =
      if (π t).val < nB + nC then (π t).val - nB + 3 else (π t).val - (nB + nC)
    by_cases hC : (π t).val < nB + nC
    · simp only [hnot, hC, ↓reduceIte] at htv ⊢; omega
    · simp only [hnot, hC, ↓reduceIte] at htv ⊢; omega
  -- Strong induction on `m : ℕ` (`m < nB + nC + 3`) to prove `π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩`:
  have hrec : ∀ m : ℕ, (hm : m < nB + nC + 3) → π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let t : Fin (nB + nC + 3) := ⟨m, hm⟩
      have hprev : ∀ u : Fin (nB + nC + 3), u < t → π₁ u = π₂ u := fun u hu =>
        ih u.val hu u.isLt
      -- Ranks before `t` are identical in `π₁` and `π₂`:
      have hrankBC :
          (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π₁ u).val < nB + nC).card =
          (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π₂ u).val < nB + nC).card := by
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, hprev u hu ▸ h⟩, fun ⟨hu, h⟩ => ⟨hu, (hprev u hu).symm ▸ h⟩⟩
      have hrankAC :
          (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ nB ≤ (π₁ u).val).card =
          (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ nB ≤ (π₂ u).val).card := by
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, hprev u hu ▸ h⟩, fun ⟨hu, h⟩ => ⟨hu, (hprev u hu).symm ▸ h⟩⟩
      -- Helper: if `π ∈ E₁Rooted` has `type(π t) = 2` (`A`), then the first `B ∪ C` element at or
      -- after `t` (if any) must be `C` (cannot be `B`, since no interior `A → B` transition!):
      have hA_blocks_B : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))),
          IsE1Rooted (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) π →
          threeRayType nB nC (π t) = 2 →
          ∀ u : Fin (nB + nC + 3), t ≤ u → (π u).val < nB + nC →
            (∀ w : Fin (nB + nC + 3), t ≤ w → w < u → nB + nC ≤ (π w).val) →
            nB ≤ (π u).val := by
        intro π hroot htA u htu huBC hmin
        by_contra huB; push Not at huB
        have hlt_tu : t < u := by
          rcases eq_or_lt_of_le htu with rfl | hlt
          · simp only [threeRayType, huB, ↓reduceIte] at htA; cases htA
          · exact hlt
        let u' : Fin (nB + nC + 3) := ⟨u.val - 1, by omega⟩
        have hu'_add : u' + 1 = u := by
          ext; simp [u', Fin.val_add, Nat.mod_eq_of_lt (by omega : u.val - 1 + 1 < nB + nC + 3)]
          omega
        have hu'_ge : t ≤ u' := by change t.val ≤ u.val - 1; have : t.val < u.val := hlt_tu; omega
        have hu'_lt : u' < u := by change u.val - 1 < u.val; have : t.val < u.val := hlt_tu; omega
        have hu'_A : threeRayType nB nC (π u') = 2 := by
          have hge := hmin u' hu'_ge hu'_lt
          have h1' : ¬ (π u').val < nB := by omega
          have h2' : ¬ (π u').val < nB + nC := by omega
          simp [threeRayType, h1', h2']
        have hu_B : threeRayType nB nC (π (u' + 1)) = 0 := by
          rw [hu'_add]; simp [threeRayType, huB]
        exact (hno_cross π hroot u' (by dsimp [u']; omega)).2 ⟨hu'_A, hu_B⟩
      -- Case-split on `(threeRayType (π₁ t), threeRayType (π₂ t))`:
      by_cases h1BC : (π₁ t).val < nB + nC <;> by_cases h2BC : (π₂ t).val < nB + nC
      · -- Both are in `B ∪ C`: direct from `hBC`!
        obtain ⟨hk1, hv1⟩ := hBC_at π₁ t h1BC
        obtain ⟨hk2, hv2⟩ := hBC_at π₂ t h2BC
        have hfin : (⟨_, hk1⟩ : Fin (nB + nC)) = ⟨_, hk2⟩ := Fin.ext hrankBC
        have heq_sub : (subPermBC π₁ ⟨_, hk1⟩).val = (subPermBC π₂ ⟨_, hk2⟩).val := by
          rw [hBC, hfin]
        exact Fin.ext (hv1.symm.trans (heq_sub.trans hv2))
      · -- `π₁ t ∈ B ∪ C`, `π₂ t ∈ A`: impossible!
        exfalso
        obtain ⟨hk1, hv1⟩ := hBC_at π₁ t h1BC
        -- In `π₂`, look at the next `B ∪ C` step at or after `t`:
        let S2 := Finset.univ.filter fun u : Fin (nB + nC + 3) => t ≤ u ∧ (π₂ u).val < nB + nC
        have hS2_ne : S2.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₂ u).val < nB + nC) =
              (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π₂ u).val < nB + nC) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hu
              by_cases hlt : u < t
              · exact ⟨hlt, hu⟩
              · exfalso; have hmem : u ∈ S2 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hlt, hu⟩
                rw [hempty] at hmem; exact absurd hmem (by simp)
            · exact fun h => h.2
          have hcardT :
              (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₂ u).val < nB + nC).card =
              nB + nC := by
            have hbij :
                (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₂ u).val < nB + nC).card =
                (Finset.univ : Finset (Fin (nB + nC))).card := by
              refine Finset.card_bij (fun u hu => ⟨(π₂ u).val, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun u₁ _ u₂ _ h => π₂.injective (Fin.ext (by simpa using congrArg Fin.val h)))
                (fun l _ => ⟨π₂.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
            simpa using hbij
          rw [hall, ← hrankBC] at hcardT; omega
        let u := S2.min' hS2_ne
        have hu_mem : u ∈ S2 := S2.min'_mem hS2_ne
        have ⟨htu, huBC⟩ := (Finset.mem_filter.mp hu_mem).2
        have hu_min : ∀ w, t ≤ w → w < u → nB + nC ≤ (π₂ w).val := by
          intro w htw hwu; by_contra hlt; push Not at hlt
          have hle := S2.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hlt⟩)
          exact absurd hle (not_le.mpr hwu)
        have ht2A : threeRayType nB nC (π₂ t) = 2 := by
          have hnot1 : ¬ (π₂ t).val < nB := by omega
          simp [threeRayType, hnot1, h2BC]
        -- So `π₂ u` is `C` (`nB ≤ (π₂ u).val`), AND `u` has the SAME `BC`-rank as `t` in `π₁`!
        have huC : nB ≤ (π₂ u).val := hA_blocks_B π₂ h2 ht2A u htu huBC hu_min
        have hrank_u :
            (Finset.univ.filter fun w : Fin (nB + nC + 3) => w < u ∧ (π₂ w).val < nB + nC).card =
            (Finset.univ.filter fun w : Fin (nB + nC + 3) =>
              w < t ∧ (π₂ w).val < nB + nC).card := by
          congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwu, hwBC⟩
            refine ⟨?_, hwBC⟩
            by_contra hge; push Not at hge
            have := hu_min w hge hwu; omega
          · rintro ⟨hwt, hwBC⟩; exact ⟨lt_of_lt_of_le hwt htu, hwBC⟩
        obtain ⟨hku, hvu⟩ := hBC_at π₂ u huBC
        have hfin : (⟨_, hk1⟩ : Fin (nB + nC)) = ⟨_, hku⟩ := Fin.ext (hrankBC.trans hrank_u.symm)
        have h1_eq_u : (π₁ t).val = (π₂ u).val := by
          rw [← hv1, ← hvu, hBC, hfin]
        -- Thus `π₁ t` is ALSO `C` (`nB ≤ (π₁ t).val`), so BOTH `π₁ t` and `π₂ t` are in `A ∪ C`!
        -- Compare their `AC`-ranks: `subPermAC π₁ = subPermAC π₂` forces `π₁ t ∈ C` ↔ `π₂ t ∈ C`!
        have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (3 + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermAC π₁ ⟨_, hka1⟩).val = (subPermAC π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        have := (π₂ t).isLt; omega
      · -- `π₁ t ∈ A`, `π₂ t ∈ B ∪ C`: symmetric contradiction!
        exfalso
        obtain ⟨hk2, hv2⟩ := hBC_at π₂ t h2BC
        let S1 := Finset.univ.filter fun u : Fin (nB + nC + 3) => t ≤ u ∧ (π₁ u).val < nB + nC
        have hS1_ne : S1.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₁ u).val < nB + nC) =
              (Finset.univ.filter fun u : Fin (nB + nC + 3) => u < t ∧ (π₁ u).val < nB + nC) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hu
              by_cases hlt : u < t
              · exact ⟨hlt, hu⟩
              · exfalso; have hmem : u ∈ S1 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hlt, hu⟩
                rw [hempty] at hmem; exact absurd hmem (by simp)
            · exact fun h => h.2
          have hcardT :
              (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₁ u).val < nB + nC).card =
              nB + nC := by
            have hbij :
                (Finset.univ.filter fun u : Fin (nB + nC + 3) => (π₁ u).val < nB + nC).card =
                (Finset.univ : Finset (Fin (nB + nC))).card := by
              refine Finset.card_bij (fun u hu => ⟨(π₁ u).val, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun u₁ _ u₂ _ h => π₁.injective (Fin.ext (by simpa using congrArg Fin.val h)))
                (fun l _ => ⟨π₁.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
            simpa using hbij
          rw [hall, hrankBC] at hcardT; omega
        let u := S1.min' hS1_ne
        have hu_mem : u ∈ S1 := S1.min'_mem hS1_ne
        have ⟨htu, huBC⟩ := (Finset.mem_filter.mp hu_mem).2
        have hu_min : ∀ w, t ≤ w → w < u → nB + nC ≤ (π₁ w).val := by
          intro w htw hwu; by_contra hlt; push Not at hlt
          have hle := S1.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hlt⟩)
          exact absurd hle (not_le.mpr hwu)
        have ht1A : threeRayType nB nC (π₁ t) = 2 := by
          have hnot1 : ¬ (π₁ t).val < nB := by omega
          simp [threeRayType, hnot1, h1BC]
        have huC : nB ≤ (π₁ u).val := hA_blocks_B π₁ h1 ht1A u htu huBC hu_min
        have hrank_u :
            (Finset.univ.filter fun w : Fin (nB + nC + 3) => w < u ∧ (π₁ w).val < nB + nC).card =
            (Finset.univ.filter fun w : Fin (nB + nC + 3) =>
              w < t ∧ (π₁ w).val < nB + nC).card := by
          congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwu, hwBC⟩
            refine ⟨?_, hwBC⟩
            by_contra hge; push Not at hge
            have := hu_min w hge hwu; omega
          · rintro ⟨hwt, hwBC⟩; exact ⟨lt_of_lt_of_le hwt htu, hwBC⟩
        obtain ⟨hku, hvu⟩ := hBC_at π₁ u huBC
        have hfin : (⟨_, hku⟩ : Fin (nB + nC)) = ⟨_, hk2⟩ := Fin.ext (hrank_u.trans hrankBC)
        have h2_eq_u : (π₂ t).val = (π₁ u).val := by
          rw [← hv2, ← hvu, hBC, hfin]
        have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (3 + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermAC π₁ ⟨_, hka1⟩).val = (subPermAC π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        have := (π₁ t).isLt; omega
      · -- Both are in `A`: direct from `hAC`!
        have h1AC : nB ≤ (π₁ t).val := by omega
        have h2AC : nB ≤ (π₂ t).val := by omega
        obtain ⟨hka1, hva1⟩ := hAC_at π₁ t h1AC
        obtain ⟨hka2, hva2⟩ := hAC_at π₂ t h2AC
        have hfinA : (⟨_, hka1⟩ : Fin (3 + nC)) = ⟨_, hka2⟩ := Fin.ext hrankAC
        have heqA : (subPermAC π₁ ⟨_, hka1⟩).val = (subPermAC π₂ ⟨_, hka2⟩).val := by
          rw [hAC, hfinA]
        rw [hva1, hva2] at heqA
        simp only [h1BC, h2BC, ↓reduceIte] at heqA
        exact Fin.ext (by change (π₁ t).val = (π₂ t).val; omega)
  ext t; exact congrArg Fin.val (hrec t.val t.isLt)

/-- **Lemma 4 + Lemma 5 Combined Bound (`|E₁|`)**:
for any generic positive normalized `(a, b, c)` with `1 ≤ nB, 1 ≤ nC`,
`|E₁| ≤ (nB + nC + 3) · (nC + 1) · (nC + 2) · (nB + nC - 1)!`. -/
theorem card_E1_le {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) :
    let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
    letI := Classical.decPred (IsE1 (nB := nB) (nC := nC) s)
    (Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card ≤
      (nB + nC + 3) * ((nC + 1) * (nC + 2) * (nB + nC - 1).factorial) := by
  classical
  intro s
  rw [card_E1_eq_n_mul_rooted s]
  refine Nat.mul_le_mul_left (nB + nC + 3) ?_
  -- Inject `E₁Rooted` into `⨆ σC, PosBC(σC) × PosAC(σC)`:
  let posBC (σC : Equiv.Perm (Fin nC)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) =>
      upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < nB + nC → 0 < prefixSum (zBC b c) σ j
  let posAC (σC : Equiv.Perm (Fin nC)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin (3 + nC)) =>
      upperSubPerm σ = σC ∧ ∀ j : ℕ, 0 < j → j < 3 + nC → 0 < prefixSum (zAC a c) σ j
  let target := (Finset.univ : Finset (Equiv.Perm (Fin nC))).biUnion fun σC =>
    posBC σC ×ˢ posAC σC
  have hinj : (Finset.univ.filter (IsE1Rooted (nB := nB) (nC := nC) s)).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun π => (subPermBC π, subPermAC π)) ?_ ?_
    · intro π hπ
      have hroot := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_biUnion.mpr ⟨upperSubPerm (subPermBC π), Finset.mem_univ _,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
          subPermBC_pos_of_isE1Rooted a b c ha hb hc ha_sum hb_sum hc_sum hgen hroot⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          upperSubPerm_subPermAC_eq_subPermBC π,
          subPermAC_pos_of_isE1Rooted a b c ha hb hc ha_sum hb_sum hc_sum hgen hroot⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      exact subPermBC_subPermAC_injOn_E1Rooted a b c ha hb hc ha_sum hb_sum hc_sum
        (Finset.mem_filter.mp hπ₁).2 (Finset.mem_filter.mp hπ₂).2
        (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have htarget_card : target.card =
      ∑ σC : Equiv.Perm (Fin nC), (posBC σC).card * (posAC σC).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σC _ => Finset.card_product _ _
    · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      have eq1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      have eq2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      exact hne (eq1.symm.trans eq2)
  exact le_trans hinj (htarget_card ▸
    sum_posBC_mul_posAC_le hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen)


/-! ### Section 5: Exact Fiber Count of `E₂` (Lemma 6) and Complete Three-Ray Resolution -/

/-- The `E₂` subset of CW simple permutations: `2 ≤ n_AB`. -/
def IsE2 {nB nC : ℕ} (s : StepList (nB + nC + 3)) (π : Equiv.Perm (Fin (nB + nC + 3))) : Prop :=
  IsCwSimple (by omega) s π ∧ 2 ≤ threeRayTransCount nB nC π 2 0

/-- Rooted `E₂` fiber over a `(B ∪ C)` permutation `σ : Equiv.Perm (Fin (nB + nC))`. -/
noncomputable def e2Fiber {nB nC : ℕ} (s : StepList (nB + nC + 3))
    (σ : Equiv.Perm (Fin (nB + nC))) : Finset (Equiv.Perm (Fin (nB + nC + 3))) := by
  classical
  exact Finset.univ.filter fun π =>
    (π ⟨0, by omega⟩).val < nB + nC ∧ residualPerm π = σ ∧ IsE2 (nB := nB) (nC := nC) s π

/-- Double-counting cyclic shifts: `(nB + nC) · |E₂| = (nB + nC + 3) · ∑ σ, |e2Fiber σ|`. -/
lemma mul_card_E2_eq_sum_e2Fiber {nB nC : ℕ} (s : StepList (nB + nC + 3)) :
    letI := Classical.decPred (IsE2 (nB := nB) (nC := nC) s)
    (nB + nC) * (Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card =
      (nB + nC + 3) * ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2Fiber s σ).card := by
  classical
  let E2 := Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)
  let R := Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) =>
    (π ⟨0, by omega⟩).val < nB + nC ∧ IsE2 (nB := nB) (nC := nC) s π
  -- Step 1: `R.card = ∑ σ, (e2Fiber s σ).card`:
  have hR_sum : R.card = ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2Fiber s σ).card := by
    have hpart : R = (Finset.univ : Finset (Equiv.Perm (Fin (nB + nC)))).biUnion (e2Fiber s) := by
      ext π
      simp only [R, e2Fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨h0, hE⟩ => ⟨residualPerm π, h0, rfl, hE⟩, fun ⟨_, h0, _, hE⟩ => ⟨h0, hE⟩⟩
    rw [hpart, Finset.card_biUnion]
    intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [e2Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  -- Step 2: Double-count `{(π, r) | π ∈ E2 ∧ (π r).val < nB + nC}` = `(nB + nC) * E2.card`
  -- and via `(π, r) ↦ (π * Equiv.addRight r, r)` it bijects with `R × Fin (nB + nC + 3)`:
  have hdouble : (nB + nC) * E2.card = (nB + nC + 3) * R.card := by
    let P := (E2 ×ˢ (Finset.univ : Finset (Fin (nB + nC + 3)))).filter fun p =>
      (p.1 p.2).val < nB + nC
    have hleft : P.card = (nB + nC) * E2.card := by
      have h1 : P.card = ∑ π ∈ E2,
          (Finset.univ.filter fun r : Fin (nB + nC + 3) => (π r).val < nB + nC).card := by
        have hbi : P = E2.biUnion fun π =>
            (Finset.univ.filter fun r : Fin (nB + nC + 3) => (π r).val < nB + nC).image
              (fun r => (π, r)) := by
          ext ⟨π, r⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hπ, hr⟩ => ⟨π, hπ, r, hr, rfl, rfl⟩,
            fun ⟨_, hπ, _, hr, h1, h2⟩ => ⟨h1 ▸ hπ, h1 ▸ h2 ▸ hr⟩⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun π _ =>
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro π₁ _ π₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj h2).1.symm
      rw [h1]
      have hconst : ∀ π : Equiv.Perm (Fin (nB + nC + 3)),
          (Finset.univ.filter fun r : Fin (nB + nC + 3) => (π r).val < nB + nC).card = nB + nC := by
        intro π
        have hbij : (Finset.univ.filter fun r : Fin (nB + nC + 3) => (π r).val < nB + nC).card =
            (Finset.univ : Finset (Fin (nB + nC))).card := by
          refine Finset.card_bij (fun r hr => ⟨(π r).val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun l _ => ⟨π.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        simpa using hbij
      simp_rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : P.card = (nB + nC + 3) * R.card := by
      have hbij : P.card = ((Finset.univ : Finset (Fin (nB + nC + 3))) ×ˢ R).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1 * Equiv.addRight p.2)) ?_ ?_ ?_
        · intro p hp
          have ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
          have hE2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
          · simpa [Equiv.Perm.mul_apply, Equiv.coe_addRight] using hlt
          · exact (isCwSimple_comp_addRight (by omega) s p.1 p.2).mpr hE2.1
          · rw [threeRayTransCount_comp_addRight]; exact hE2.2
        · intro p₁ _ p₂ _ heq
          have hr : p₁.2 = p₂.2 := (Prod.mk.inj heq).1
          have hπ : p₁.1 = p₂.1 := by
            have h2 := (Prod.mk.inj heq).2; rw [hr] at h2; exact mul_right_cancel h2
          exact Prod.ext hπ hr
        · intro q hq
          have ⟨h0, hE2⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          let π := q.2 * Equiv.addRight (-q.1)
          refine ⟨(π, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · exact (isCwSimple_comp_addRight (by omega) s q.2 (-q.1)).mpr hE2.1
          · rw [threeRayTransCount_comp_addRight]; exact hE2.2
          · simpa [π, Equiv.Perm.mul_apply, Equiv.coe_addRight] using h0
          · ext
            · rfl
            · simp only [π, Equiv.Perm.mul_apply, Equiv.coe_addRight]; congr 1; abel_nf
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact hleft.symm.trans hright
  rw [← hR_sum]; exact hdouble

/-- For any rooted `π` with `(π 0).val < nB + nC` and `σ = residualPerm π`,
`threeRayTransCount nB nC π 2 0` equals the number of used gaps `g ∈ usedGaps hm π`
whose outgoing residual step `σ g` is of type `B` (`(σ g).val < nB`). -/
lemma transCount_AB_eq_card_usedGaps_B {nB nC : ℕ} (hm : 0 < nB + nC) [NeZero (nB + nC)]
    (π : Equiv.Perm (Fin (nB + nC + 3))) (h0 : (π ⟨0, by omega⟩).val < nB + nC) :
    threeRayTransCount nB nC π 2 0 =
      ((usedGaps hm π).filter fun g : Fin (nB + nC) => (residualPerm π g).val < nB).card := by
  classical
  unfold threeRayTransCount
  refine Finset.card_bij (fun t ht =>
      ⟨bcCountBefore π (t + 1), by
        have hB : threeRayType nB nC (π (t + 1)) = 0 := (Finset.mem_filter.mp ht).2.2
        have hlt_nB : (π (t + 1)).val < nB := by
          by_contra hge; simp only [threeRayType, hge, ↓reduceIte] at hB
          split_ifs at hB <;> cases hB
        obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (t + 1)).mpr (by omega)
        rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩) ?_ ?_ ?_
  · intro t ht
    have ⟨hA, hB⟩ := (Finset.mem_filter.mp ht).2
    have hlt_nB : (π (t + 1)).val < nB := by
      by_contra hge; simp only [threeRayType, hge, ↓reduceIte] at hB
      split_ifs at hB <;> cases hB
    have hge_bc : nB + nC ≤ (π t).val := by
      by_contra hlt; push Not at hlt
      by_cases h1 : (π t).val < nB
      · simp only [threeRayType, h1, ↓reduceIte] at hA; cases hA
      · simp only [threeRayType, h1, hlt, ↓reduceIte] at hA; cases hA
    obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (t + 1)).mpr (by omega)
    have hg_eq : (⟨bcCountBefore π (t + 1), by
        rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩ : Fin (nB + nC)) = g :=
      Fin.ext (by dsimp; rw [← hg, bcCountBefore_bcPos])
    rw [hg_eq]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_usedGaps_iff_prev_A hm π h0 g]
      have ht_eq : bcPos π g - 1 = t := by rw [hg]; simp
      rw [ht_eq]; unfold threeRayTypeOf
      simp [show ¬ (π t).val < nB by omega, show ¬ (π t).val < nB + nC by omega]
    · have hres : (residualPerm π g).val = (π (bcPos π g)).val := rfl
      rw [hres, hg]; exact hlt_nB
  · intro t₁ ht₁ t₂ ht₂ heq
    have hB1 : (π (t₁ + 1)).val < nB := by
      have hB := (Finset.mem_filter.mp ht₁).2.2
      by_contra hge; simp only [threeRayType, hge, ↓reduceIte] at hB
      split_ifs at hB <;> cases hB
    have hB2 : (π (t₂ + 1)).val < nB := by
      have hB := (Finset.mem_filter.mp ht₂).2.2
      by_contra hge; simp only [threeRayType, hge, ↓reduceIte] at hB
      split_ifs at hB <;> cases hB
    obtain ⟨g₁, hg₁⟩ := (mem_range_bcPos_iff π (t₁ + 1)).mpr (by omega)
    obtain ⟨g₂, hg₂⟩ := (mem_range_bcPos_iff π (t₂ + 1)).mpr (by omega)
    have hval : bcCountBefore π (t₁ + 1) = bcCountBefore π (t₂ + 1) := by
      simpa using congrArg Fin.val heq
    rw [← hg₁, bcCountBefore_bcPos, ← hg₂, bcCountBefore_bcPos] at hval
    have hg12 : g₁ = g₂ := Fin.ext hval
    have ht12 : t₁ + 1 = t₂ + 1 := hg₁.symm.trans (by rw [hg12, hg₂])
    exact add_right_cancel ht12
  · intro g hg
    have ⟨hgU, hgB⟩ := Finset.mem_filter.mp hg
    have hprevA : nB + nC ≤ (π (bcPos π g - 1)).val := by
      have hA := (mem_usedGaps_iff_prev_A hm π h0 g).mp hgU
      unfold threeRayTypeOf at hA
      by_contra hlt; push Not at hlt
      by_cases h1 : (π (bcPos π g - 1)).val < nB
      · simp [h1] at hA
      · simp [h1, hlt] at hA
    refine ⟨bcPos π g - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · have h1 : ¬ (π (bcPos π g - 1)).val < nB := by omega
      have h2 : ¬ (π (bcPos π g - 1)).val < nB + nC := by omega
      simp [threeRayType, h1, h2]
    · rw [sub_add_cancel]
      have hres : (residualPerm π g).val = (π (bcPos π g)).val := rfl
      simp [threeRayType, hres ▸ hgB]
    · ext; dsimp; rw [sub_add_cancel, bcCountBefore_bcPos]

/-- **Lemma 6 (Per-Fiber `E₂` Bound)**:
for generic positive normalized `(a, b, c)` (`1 ≤ nB, 1 ≤ nC`) and `σ : Equiv.Perm (Fin (nB + nC))`,
with `r = runCount nB nC σ`,
`|e2Fiber s σ| ≤ 3·nB² + 9·nB + 6·nB·nC - (12·nB + 6·nC)·r + 15·r·(r - 1)`. -/
theorem card_e2Fiber_le {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c)
    (σ : Equiv.Perm (Fin (nB + nC))) :
    let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
    let r : ℤ := runCount nB nC σ
    ((e2Fiber s σ).card : ℤ) ≤
      3 * (nB : ℤ) ^ 2 + 9 * (nB : ℤ) + 6 * (nB : ℤ) * (nC : ℤ) -
      (12 * (nB : ℤ) + 6 * (nC : ℤ)) * r + 15 * r * (r - 1) := by
  classical
  intro s r_int
  have hm : 0 < nB + nC := by omega
  -- Gap-type sets on `Fin (nB + nC)`:
  let isBB (g : Fin (nB + nC)) : Prop := (σ (g - 1)).val < nB ∧ (σ g).val < nB
  let isCC (g : Fin (nB + nC)) : Prop := nB ≤ (σ (g - 1)).val ∧ nB ≤ (σ g).val
  let BB := Finset.univ.filter isBB
  let CC := Finset.univ.filter isCC
  let BC := Finset.univ.filter (isBCGap σ)
  let CB := Finset.univ.filter (isCBGap σ)
  -- Exact cardinalities: `|BC| = |CB| = runCount`, `|BB| = nB - runCount`, `|CC| = nC - runCount`:
  have hBC_card : BC.card = runCount nB nC σ := by
    unfold BC runCount isBCGap
    refine Finset.card_bij (fun g _ => g - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      rw [sub_add_cancel]; exact h2
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      refine ⟨g + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2⟩, add_sub_cancel_right g 1⟩
      rw [add_sub_cancel_right]; exact h1
  have hBB_add_BC : BB.card + BC.card = nB := by
    have hdisj : Disjoint BB BC := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : BB ∪ BC = Finset.univ.filter fun g : Fin (nB + nC) => (σ (g - 1)).val < nB := by
      ext g; simp only [BB, BC, isBB, isBCGap, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; by_cases h2 : (σ g).val < nB
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, by omega⟩
    rw [hunion]
    have hbij : (Finset.univ.filter fun g : Fin (nB + nC) => (σ (g - 1)).val < nB).card =
        (Finset.univ : Finset (Fin nB)).card := by
      refine Finset.card_bij (fun g hg => ⟨(σ (g - 1)).val, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g₁ _ g₂ _ h =>
          sub_left_inj.mp (σ.injective (Fin.ext (by simpa using congrArg Fin.val h))))
        (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩ + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  have hBB_add_CB : BB.card + CB.card = nB := by
    have hdisj : Disjoint BB CB := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : BB ∪ CB = Finset.univ.filter fun g : Fin (nB + nC) => (σ g).val < nB := by
      ext g; simp only [BB, CB, isBB, isCBGap, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
      · intro h2; by_cases h1 : (σ (g - 1)).val < nB
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨by omega, h2⟩
    rw [hunion]
    have hbij : (Finset.univ.filter fun g : Fin (nB + nC) => (σ g).val < nB).card =
        (Finset.univ : Finset (Fin nB)).card := by
      refine Finset.card_bij (fun g hg => ⟨(σ g).val, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g₁ _ g₂ _ h => σ.injective (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  have hCC_add_BC : CC.card + BC.card = nC := by
    have hdisj : Disjoint CC BC := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : CC ∪ BC = Finset.univ.filter fun g : Fin (nB + nC) => nB ≤ (σ g).val := by
      ext g; simp only [CC, BC, isCC, isBCGap, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
      · intro h2; by_cases h1 : (σ (g - 1)).val < nB
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, h2⟩
    rw [hunion]
    have hbij : (Finset.univ.filter fun g : Fin (nB + nC) => nB ≤ (σ g).val).card =
        (Finset.univ : Finset (Fin nC)).card := by
      refine Finset.card_bij (fun g hg => ⟨(σ g).val - nB, by
          have := (Finset.mem_filter.mp hg).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g₁ h1 g₂ h2 h => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val h; dsimp at hv; exact σ.injective (Fin.ext (by omega)))
        (fun k _ => ⟨σ.symm ⟨nB + k.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
    simpa using hbij
  have hCB_card : CB.card = runCount nB nC σ := by omega
  -- Unique `g_max` and `g_min` of `gapHeight (residualSteps b c σ)`:
  let rs := residualSteps b c σ
  obtain ⟨g_max, _, hmax_⟩ :=
    Finset.exists_max_image Finset.univ (gapHeight rs) Finset.univ_nonempty
  obtain ⟨g_min, _, hmin_⟩ :=
    Finset.exists_min_image Finset.univ (gapHeight rs) Finset.univ_nonempty
  have hmax : ∀ g, gapHeight rs g ≤ gapHeight rs g_max := fun g => hmax_ g (Finset.mem_univ g)
  have hmin : ∀ g, gapHeight rs g_min ≤ gapHeight rs g := fun g => hmin_ g (Finset.mem_univ g)
  have hgmin_CB : isCBGap σ g_min := isCBGap_of_min_gapHeight hb hc hb_sum hc_sum σ g_min hmin
  have hinj_gh : Function.Injective (gapHeight rs) := gapHeight_residualSteps_inj hgen σ
  -- Every `π ∈ e2Fiber s σ` has `g_min ∈ U`, `|U ∩ CB| - |U ∩ BC| = 1`, `|U| ∈ {2, 3}`:
  have hprop : ∀ π ∈ e2Fiber s σ,
      let U := usedGaps hm π
      g_min ∈ U ∧
      ((U.filter (isCBGap σ)).card : ℤ) - ((U.filter (isBCGap σ)).card : ℤ) = 1 ∧
      2 ≤ (U.filter fun g => (σ g).val < nB).card ∧
      (U.card = 2 ∨ U.card = 3) := by
    intro π hπ
    have ⟨h0, hres, hcw, hAB2⟩ := (Finset.mem_filter.mp hπ).2
    -- Show `g_min ∈ usedGaps hm π` from Lemma 3a (`cw_threeRay_c1`):
    obtain ⟨i_min, hmin_v, _, hminA⟩ := cw_threeRay_c1 a b c ha hb hc ha_sum hb_sum hc_sum hcw
    have hv_eq : ∀ p : Fin (nB + nC + 3),
        (s.waypoint π p.val).2 = gapHeight rs ⟨bcCountBefore π p % (nB + nC), Nat.mod_lt _ hm⟩ := by
      intro p
      have := waypoint_v_eq_gapHeight hm a b c ha hb hc ha_sum hb_sum hc_sum π p
      simpa [s, rs, hres] using this
    have hv_bcPos : ∀ g : Fin (nB + nC), (s.waypoint π (bcPos π g).val).2 = gapHeight rs g := by
      intro g; rw [hv_eq]; congr 1; apply Fin.ext; dsimp only
      rw [bcCountBefore_bcPos, Nat.mod_eq_of_lt g.isLt]
    have hg_imin : (⟨bcCountBefore π i_min % (nB + nC), Nat.mod_lt _ hm⟩ : Fin (nB + nC)) = g_min :=
      hinj_gh (le_antisymm
        (by rw [← hv_eq, ← hv_bcPos]; exact hmin_v (bcPos π g_min))
        (hmin _))
    have hge_A : nB + nC ≤ (π i_min).val := by
      by_contra hlt; push Not at hlt
      by_cases h1 : (π i_min).val < nB
      · simp only [threeRayType, h1, ↓reduceIte] at hminA; cases hminA
      · simp only [threeRayType, h1, hlt, ↓reduceIte] at hminA; cases hminA
    have hgmin_in : g_min ∈ usedGaps hm π := by
      let j : Fin 3 := ⟨(π i_min).val - (nB + nC), by have := (π i_min).isLt; omega⟩
      have hj_symm : π.symm ⟨nB + nC + j.val, by omega⟩ = i_min := by
        have : (⟨nB + nC + j.val, by omega⟩ : Fin (nB + nC + 3)) = π i_min :=
          Fin.ext (by dsimp [j]; omega)
        rw [this, π.symm_apply_apply]
      have hgap_j : gapOfA hm π j = g_min := by
        apply Fin.ext; simp only [gapOfA, hj_symm]; exact congrArg Fin.val hg_imin
      rw [← hgap_j]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    -- Apply `usedGaps_theoremA`:
    have hThmA := usedGaps_theoremA hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen π h0 hcw.1
      g_max g_min (by simpa [rs, hres] using hmax) (by simpa [rs, hres] using hmin)
    dsimp only at hThmA
    rw [hres] at hThmA
    have hdiff : ((usedGaps hm π |>.filter (isCBGap σ)).card : ℤ) -
        ((usedGaps hm π |>.filter (isBCGap σ)).card : ℤ) = 1 := by
      rcases hThmA with ⟨_, hnot, _⟩ | ⟨_, _, hd⟩
      · exact absurd hgmin_in hnot
      · linarith
    have hAB_eq := transCount_AB_eq_card_usedGaps_B hm π h0
    rw [hres] at hAB_eq
    have hB2 : 2 ≤ ((usedGaps hm π).filter fun g => (σ g).val < nB).card := by omega
    have hle3 : (usedGaps hm π).card ≤ 3 := Finset.card_image_le.trans (by simp)
    have hge2 : 2 ≤ (usedGaps hm π).card :=
      le_trans hB2 (Finset.card_le_card (Finset.filter_subset _ _))
    exact ⟨hgmin_in, hdiff, hB2, by omega⟩
  -- Split `e2Fiber s σ` into `F₂` (`|U| = 2`) and `F₃` (`|U| = 3`):
  let F2 := (e2Fiber s σ).filter fun π => (usedGaps hm π).card = 2
  let F3 := (e2Fiber s σ).filter fun π => (usedGaps hm π).card = 3
  have hpart : e2Fiber s σ = F2 ∪ F3 := by
    ext π; simp only [F2, F3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hπ; rcases (hprop π hπ).2.2.2 with h2 | h3
      · exact Or.inl ⟨hπ, h2⟩
      · exact Or.inr ⟨hπ, h3⟩
    · rintro (⟨hπ, _⟩ | ⟨hπ, _⟩) <;> exact hπ
  have hdisj : Disjoint F2 F3 := by
    rw [Finset.disjoint_left]; intro π h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  -- Bound 1: `F2.card ≤ 12 * BB.card` via injection into `BB × Fin 3 × Bool × Bool`:
  have hF2_le : F2.card ≤ 12 * BB.card := by
    let target2 := BB ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)))
    have ht2_card : target2.card = 12 * BB.card := by
      simp [target2, Finset.card_product]; ring
    rw [← ht2_card]
    -- For each `π ∈ F2`, `U = {g_min, g}` where `g ∈ BB`, one `A`-step `i_solo` sits alone in one
    -- gap (`b_solo` = whether `gapOfA i_solo = g_min`), and `swap` orders the other two `A`-steps!
    let otherTwo (i : Fin 3) : Fin 3 × Fin 3 :=
      match i with
      | 0 => (1, 2)
      | 1 => (0, 2)
      | 2 => (0, 1)
    have hother_ne : ∀ i : Fin 3, (otherTwo i).1 ≠ i ∧ (otherTwo i).2 ≠ i ∧
        (otherTwo i).1 ≠ (otherTwo i).2 := by
      intro i; fin_cases i <;> decide
    have hother_all : ∀ i j : Fin 3, j = i ∨ j = (otherTwo i).1 ∨ j = (otherTwo i).2 := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    -- Pick the unique `g ≠ g_min` in `U` and the unique solo `i_solo : Fin 3`:
    have hex2 : ∀ π ∈ F2, ∃ (g : Fin (nB + nC)) (i_solo : Fin 3),
        g ∈ BB ∧ g ≠ g_min ∧ usedGaps hm π = {g_min, g} ∧
        gapOfA hm π (otherTwo i_solo).1 = gapOfA hm π (otherTwo i_solo).2 ∧
        gapOfA hm π i_solo ≠ gapOfA hm π (otherTwo i_solo).1 := by
      intro π hπ
      have ⟨hE, hU2⟩ := Finset.mem_filter.mp hπ
      have ⟨hgmin_in, hdiff, hB2, _⟩ := hprop π hE
      obtain ⟨g, hg_in, hg_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (usedGaps hm π).card) g_min
      have hUeq : usedGaps hm π = {g_min, g} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hgmin_in
          · rw [Finset.mem_singleton.mp hx']; exact hg_in
        · rw [Finset.card_pair hg_ne.symm, hU2]
      -- Show `g ∈ BB`:
      have hg_BB : g ∈ BB := by
        have hB_in : (σ g).val < nB := by
          by_contra hge
          have hfilt : ((usedGaps hm π).filter fun x => (σ x).val < nB) ⊆ {g_min} := by
            intro x hx; rw [hUeq, Finset.mem_filter] at hx
            rcases Finset.mem_insert.mp hx.1 with rfl | hx'
            · exact Finset.mem_singleton_self _
            · rw [Finset.mem_singleton.mp hx'] at hx; exact absurd hx.2 hge
          have := Finset.card_le_card hfilt; simp at this; omega
        have hprev_B : (σ (g - 1)).val < nB := by
          by_contra hge; push Not at hge
          -- Then `isCBGap σ g`, so `|U ∩ CB| = 2` and `|U ∩ BC| = 0`, contradicting `hdiff`:
          have hg_CB : isCBGap σ g := ⟨hge, hB_in⟩
          have hCB2 : ((usedGaps hm π).filter (isCBGap σ)).card = 2 := by
            rw [hUeq, Finset.filter_insert, ite_eq_left hgmin_CB, Finset.filter_singleton,
              ite_eq_left hg_CB,
              Finset.card_pair hg_ne.symm]
          have hBC0 : ((usedGaps hm π).filter (isBCGap σ)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx hBCx; rw [hUeq] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · have := hgmin_CB.2; have := hBCx.2; omega
            · rw [Finset.mem_singleton.mp hx'] at hBCx; have := hBCx.2; omega
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_B, hB_in⟩
      -- Among the 3 values `gapOfA 0, gapOfA 1, gapOfA 2` in `{g_min, g}` (surjective), exactly
      -- two are equal and one is solo:
      have hmem : ∀ i : Fin 3, gapOfA hm π i = g_min ∨ gapOfA hm π i = g := fun i => by
        have : gapOfA hm π i ∈ usedGaps hm π := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hUeq] at this; simpa using this
      have hnot_all : ¬ (gapOfA hm π 0 = gapOfA hm π 1 ∧ gapOfA hm π 1 = gapOfA hm π 2) := by
        rintro ⟨h01, h12⟩
        have hsub : usedGaps hm π ⊆ {gapOfA hm π 0} := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          fin_cases i <;> simp [h01, h12]
        have := Finset.card_le_card hsub; simp at this; omega
      refine ⟨g, ?_⟩
      by_cases h12 : gapOfA hm π 1 = gapOfA hm π 2
      · exact ⟨0, hg_BB, hg_ne, hUeq, h12, fun h01 => hnot_all ⟨h01, h12⟩⟩
      · by_cases h02 : gapOfA hm π 0 = gapOfA hm π 2
        · exact ⟨1, hg_BB, hg_ne, hUeq, h02, fun h10 => h12 (h10.trans h02)⟩
        · have h01 : gapOfA hm π 0 = gapOfA hm π 1 := by
            rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;>
              rcases hmem 2 with h2 | h2 <;> simp_all
          exact ⟨2, hg_BB, hg_ne, hUeq, h01, fun h20 => h02 h20.symm⟩
    let encode2 (π : Equiv.Perm (Fin (nB + nC + 3))) :
        Fin (nB + nC) × Fin 3 × Bool × Bool :=
      if hπ : π ∈ F2 then
        let g := Classical.choose (hex2 π hπ)
        let i_solo := Classical.choose (Classical.choose_spec (hex2 π hπ))
        let b_solo := decide (gapOfA hm π i_solo = g_min)
        let p := otherTwo i_solo
        let b_ord := decide ((π.symm ⟨nB + nC + p.1.val, by omega⟩).val <
          (π.symm ⟨nB + nC + p.2.val, by omega⟩).val)
        (g, i_solo, b_solo, b_ord)
      else (g_min, 0, false, false)
    refine Finset.card_le_card_of_injOn encode2 ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe] at hπ ⊢
      simp only [encode2, hπ, ↓reduceDIte, target2, Finset.mem_product, Finset.mem_univ, and_true]
      exact (Classical.choose_spec (Classical.choose_spec (hex2 π hπ))).1
    · intro π₁ hπ₁ π₂ hπ₂ heq
      rw [Finset.mem_coe] at hπ₁ hπ₂
      set g₁ := Classical.choose (hex2 π₁ hπ₁)
      set i₁ := Classical.choose (Classical.choose_spec (hex2 π₁ hπ₁))
      have hspec₁ : g₁ ∈ BB ∧ g₁ ≠ g_min ∧ usedGaps hm π₁ = {g_min, g₁} ∧
          gapOfA hm π₁ (otherTwo i₁).1 = gapOfA hm π₁ (otherTwo i₁).2 ∧
          gapOfA hm π₁ i₁ ≠ gapOfA hm π₁ (otherTwo i₁).1 :=
        Classical.choose_spec (Classical.choose_spec (hex2 π₁ hπ₁))
      set g₂ := Classical.choose (hex2 π₂ hπ₂)
      set i₂ := Classical.choose (Classical.choose_spec (hex2 π₂ hπ₂))
      have hspec₂ : g₂ ∈ BB ∧ g₂ ≠ g_min ∧ usedGaps hm π₂ = {g_min, g₂} ∧
          gapOfA hm π₂ (otherTwo i₂).1 = gapOfA hm π₂ (otherTwo i₂).2 ∧
          gapOfA hm π₂ i₂ ≠ gapOfA hm π₂ (otherTwo i₂).1 :=
        Classical.choose_spec (Classical.choose_spec (hex2 π₂ hπ₂))
      simp only [encode2, hπ₁, hπ₂, ↓reduceDIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hg_eq, hi_eq, hb_eq, hord_eq⟩
      change g₁ = g₂ at hg_eq
      change i₁ = i₂ at hi_eq
      change decide (gapOfA hm π₁ i₁ = g_min) = decide (gapOfA hm π₂ i₂ = g_min) at hb_eq
      change decide ((π₁.symm ⟨nB + nC + (otherTwo i₁).1.val, by omega⟩).val <
          (π₁.symm ⟨nB + nC + (otherTwo i₁).2.val, by omega⟩).val) =
        decide ((π₂.symm ⟨nB + nC + (otherTwo i₂).1.val, by omega⟩).val <
          (π₂.symm ⟨nB + nC + (otherTwo i₂).2.val, by omega⟩).val) at hord_eq
      have h01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₁).1).2.1
      have h02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₂).1).2.1
      have hres1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₁).1).2.2.1
      have hres2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₂).1).2.2.1
      -- Step 1: `gapOfA hm π₁ = gapOfA hm π₂`:
      have hgap_eq : gapOfA hm π₁ = gapOfA hm π₂ := by
        ext j
        have hmem1 : ∀ k : Fin 3, gapOfA hm π₁ k = g_min ∨ gapOfA hm π₁ k = g₁ := fun k => by
          have : gapOfA hm π₁ k ∈ usedGaps hm π₁ := Finset.mem_image_of_mem _ (Finset.mem_univ k)
          rw [hspec₁.2.2.1] at this; simpa using this
        have hmem2 : ∀ k : Fin 3, gapOfA hm π₂ k = g_min ∨ gapOfA hm π₂ k = g₂ := fun k => by
          have : gapOfA hm π₂ k ∈ usedGaps hm π₂ := Finset.mem_image_of_mem _ (Finset.mem_univ k)
          rw [hspec₂.2.2.1] at this; simpa using this
        have hsolo_eq : gapOfA hm π₁ i₁ = gapOfA hm π₂ i₂ := by
          have hiff : gapOfA hm π₁ i₁ = g_min ↔ gapOfA hm π₂ i₂ = g_min := by
            simpa using hb_eq
          rcases hmem1 i₁ with h1 | h1
          · rw [h1, (hiff.mp h1).symm]
          · have hne1 : gapOfA hm π₁ i₁ ≠ g_min := h1.symm ▸ hspec₁.2.1
            have hne2 : gapOfA hm π₂ i₂ ≠ g_min := mt hiff.mpr hne1
            rcases hmem2 i₂ with h2 | h2
            · exact absurd h2 hne2
            · rw [h1, h2, hg_eq]
        have hpair_eq : gapOfA hm π₁ (otherTwo i₁).1 = gapOfA hm π₂ (otherTwo i₂).1 := by
          rcases hmem1 (otherTwo i₁).1 with h1 | h1 <;> rcases hmem2 (otherTwo i₂).1 with h2 | h2
          · rw [h1, h2]
          · exfalso; rcases hmem1 i₁ with hs | hs
            · exact hspec₁.2.2.2.2 (hs.trans h1.symm)
            · have hs2 : gapOfA hm π₂ i₂ = g₂ := by rw [← hsolo_eq, hs, hg_eq]
              exact hspec₂.2.2.2.2 (hs2.trans h2.symm)
          · exfalso; rcases hmem2 i₂ with hs | hs
            · exact hspec₂.2.2.2.2 (hs.trans h2.symm)
            · have hs1 : gapOfA hm π₁ i₁ = g₁ := by rw [hsolo_eq, hs, hg_eq]
              exact hspec₁.2.2.2.2 (hs1.trans h1.symm)
          · rw [h1, h2, hg_eq]
        rcases hother_all i₁ j with rfl | rfl | rfl
        · rw [← hi_eq] at hsolo_eq; exact congrArg Fin.val hsolo_eq
        · rw [← hi_eq] at hpair_eq; exact congrArg Fin.val hpair_eq
        · rw [← hspec₁.2.2.2.1, hpair_eq, hspec₂.2.2.2.1, hi_eq]
      -- Step 2: Relative order of the 3 `A`-steps agrees!
      -- For `j, k` in DIFFERENT gaps, their relative order is determined by `gapOfA`!
      -- For `j, k` in the SAME gap (i.e. `otherTwo i₁`), their relative order is `hord_eq`!
      have hdiff_ord : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))) (h0 : (π ⟨0, by omega⟩).val < nB + nC)
          (j k : Fin 3), gapOfA hm π j ≠ gapOfA hm π k →
          ((π.symm ⟨nB + nC + j.val, by omega⟩).val < (π.symm ⟨nB + nC + k.val, by omega⟩).val ↔
            (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val) <
            (if (gapOfA hm π k).val = 0 then nB + nC else (gapOfA hm π k).val)) := by
        intro π h0 j k hne
        have hgj := (gapOfA_eq_iff hm π h0 j (gapOfA hm π j)).mp rfl
        have hgk := (gapOfA_eq_iff hm π h0 k (gapOfA hm π k)).mp rfl
        rw [← hgj, ← hgk]
        set pj := π.symm ⟨nB + nC + j.val, by omega⟩
        set pk := π.symm ⟨nB + nC + k.val, by omega⟩
        have hne_bc : bcCountBefore π pj ≠ bcCountBefore π pk := by
          rw [hgj, hgk]; intro h
          apply hne; apply Fin.ext
          split_ifs at h with hj0 hk0
          · omega
          · have := (gapOfA hm π k).isLt; omega
          · have := (gapOfA hm π j).isLt; omega
          · exact h
        constructor
        · intro hlt
          have hsub : (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
              q.val < pj.val ∧ (π q).val < nB + nC) ⊆
              (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
              q.val < pk.val ∧ (π q).val < nB + nC) := by
            intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, lt_trans hq.2.1 hlt, hq.2.2⟩
          exact lt_of_le_of_ne (Finset.card_le_card hsub) hne_bc
        · intro hlt
          by_contra hge; push Not at hge
          have hsub : (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
              q.val < pk.val ∧ (π q).val < nB + nC) ⊆
              (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
              q.val < pj.val ∧ (π q).val < nB + nC) := by
            intro q hq; rw [Finset.mem_filter] at hq ⊢
            exact ⟨hq.1, lt_of_lt_of_le hq.2.1 hge, hq.2.2⟩
          exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
      refine rooted_perm_eq_of_data hm h01 h02 (hres1.trans hres2.symm) hgap_eq fun j k => ?_
      by_cases hjk : gapOfA hm π₁ j = gapOfA hm π₁ k
      · by_cases heqjk : j = k
        · subst heqjk; simp
        · -- `j ≠ k` in same gap, so `{j, k} = {(otherTwo i₁).1, (otherTwo i₁).2}`:
          have hpair_ord :
              ((π₁.symm ⟨nB + nC + (otherTwo i₁).1.val, by omega⟩).val <
                (π₁.symm ⟨nB + nC + (otherTwo i₁).2.val, by omega⟩).val) ↔
              ((π₂.symm ⟨nB + nC + (otherTwo i₁).1.val, by omega⟩).val <
                (π₂.symm ⟨nB + nC + (otherTwo i₁).2.val, by omega⟩).val) := by
            simp only [← hi_eq] at hord_eq; simpa using hord_eq
          rcases hother_all i₁ j with rfl | rfl | rfl <;>
            rcases hother_all i₁ k with rfl | rfl | rfl
          · exact absurd rfl heqjk
          · exact absurd hjk hspec₁.2.2.2.2
          · exact absurd (hjk.trans hspec₁.2.2.2.1.symm) hspec₁.2.2.2.2
          · exact absurd hjk.symm hspec₁.2.2.2.2
          · exact absurd rfl heqjk
          · exact hpair_ord
          · exact absurd (hjk.symm.trans hspec₁.2.2.2.1.symm) hspec₁.2.2.2.2
          · have hne1 : (π₁.symm ⟨nB + nC + (otherTwo i₁).1.val, by omega⟩).val ≠
                (π₁.symm ⟨nB + nC + (otherTwo i₁).2.val, by omega⟩).val := fun h =>
              (hother_ne i₁).2.2 (Fin.ext (by
                have := congrArg Fin.val (π₁.symm.injective (Fin.ext h)); dsimp at this; omega))
            have hne2 : (π₂.symm ⟨nB + nC + (otherTwo i₁).1.val, by omega⟩).val ≠
                (π₂.symm ⟨nB + nC + (otherTwo i₁).2.val, by omega⟩).val := fun h =>
              (hother_ne i₁).2.2 (Fin.ext (by
                have := congrArg Fin.val (π₂.symm.injective (Fin.ext h)); dsimp at this; omega))
            omega
          · exact absurd rfl heqjk
      · rw [hdiff_ord π₁ h01 j k hjk, hdiff_ord π₂ h02 j k (hgap_eq ▸ hjk), hgap_eq]
  -- Bound 2 on `F3.card`:
  have hF3_le : F3.card ≤
      3 * (BB.card * (BB.card - 1) + 2 * BB.card * CC.card + 2 * BC.card * (CB.card - 1)) := by
    let P_BB := (BB ×ˢ BB).filter fun p => p.1 ≠ p.2
    let P_BBCC := BB ×ˢ CC
    let P_CCBB := CC ×ˢ BB
    let P_CBBC := (CB.erase g_min) ×ˢ BC
    let P_BCCB := BC ×ˢ (CB.erase g_min)
    let pairs := P_BB ∪ P_BBCC ∪ P_CCBB ∪ P_CBBC ∪ P_BCCB
    let target3 := (Finset.univ : Finset (Fin 3)) ×ˢ pairs
    have hpairs_le : pairs.card ≤
        BB.card * (BB.card - 1) + 2 * BB.card * CC.card + 2 * BC.card * (CB.card - 1) := by
      have hPBB : P_BB.card = BB.card * (BB.card - 1) := by
        have hdiag : (BB ×ˢ BB).card = P_BB.card + BB.card := by
          have hpart' : BB ×ˢ BB = P_BB ∪ BB.image (fun x => (x, x)) := by
            ext ⟨x, y⟩; simp only [P_BB, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hx, hy⟩; by_cases hxy : x = y
              · exact Or.inr ⟨x, hx, rfl, hxy⟩
              · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
            · rintro (⟨h, _⟩ | ⟨z, hz, rfl, rfl⟩)
              · exact h
              · exact ⟨hz, hz⟩
          have hd : Disjoint P_BB (BB.image fun x => (x, x)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
            exact (Finset.mem_filter.mp h1).2 rfl
          rw [hpart', Finset.card_union_of_disjoint hd,
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
        rw [Finset.card_product] at hdiag
        cases hBB0 : BB.card with
        | zero => rw [hBB0] at hdiag; simp at hdiag; omega
        | succ k => rw [hBB0] at hdiag; simp [Nat.mul_succ] at hdiag ⊢; omega
      have hCB_erase : (CB.erase g_min).card = CB.card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgmin_CB⟩)
      have h1 := Finset.card_union_le (P_BB ∪ P_BBCC ∪ P_CCBB ∪ P_CBBC) P_BCCB
      have h2 := Finset.card_union_le (P_BB ∪ P_BBCC ∪ P_CCBB) P_CBBC
      have h3 := Finset.card_union_le (P_BB ∪ P_BBCC) P_CCBB
      have h4 := Finset.card_union_le P_BB P_BBCC
      have hle : pairs.card ≤
          P_BB.card + P_BBCC.card + P_CCBB.card + P_CBBC.card + P_BCCB.card := by
        change (P_BB ∪ P_BBCC ∪ P_CCBB ∪ P_CBBC ∪ P_BCCB).card ≤ _; omega
      simp only [P_BBCC, P_CCBB, P_CBBC, P_BCCB, Finset.card_product, hCB_erase, hPBB] at hle
      linarith
    have ht3_le : target3.card ≤
        3 * (BB.card * (BB.card - 1) + 2 * BB.card * CC.card + 2 * BC.card * (CB.card - 1)) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left 3 hpairs_le
    refine le_trans ?_ ht3_le
    let otherTwo (i : Fin 3) : Fin 3 × Fin 3 :=
      match i with
      | 0 => (1, 2)
      | 1 => (0, 2)
      | 2 => (0, 1)
    have hother_all : ∀ i j : Fin 3, j = i ∨ j = (otherTwo i).1 ∨ j = (otherTwo i).2 := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    have hex3 : ∀ π ∈ F3, ∃ i₀ : Fin 3, gapOfA hm π i₀ = g_min := fun π hπ => by
      have hgmin_in := (hprop π (Finset.mem_filter.mp hπ).1).1
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hgmin_in
      exact ⟨i₀, hi₀⟩
    let encode3 (π : Equiv.Perm (Fin (nB + nC + 3))) :
        Fin 3 × (Fin (nB + nC) × Fin (nB + nC)) :=
      if hπ : π ∈ F3 then
        let i₀ := Classical.choose (hex3 π hπ)
        (i₀, (gapOfA hm π (otherTwo i₀).1, gapOfA hm π (otherTwo i₀).2))
      else (0, (g_min, g_min))
    refine Finset.card_le_card_of_injOn encode3 ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe] at hπ ⊢
      simp only [encode3, hπ, ↓reduceDIte, target3, Finset.mem_product, Finset.mem_univ, true_and]
      have ⟨hE, hU3⟩ := Finset.mem_filter.mp hπ
      have ⟨hgmin_in, hdiff, hB2, _⟩ := hprop π hE
      set i₀ := Classical.choose (hex3 π hπ)
      have hi₀ : gapOfA hm π i₀ = g_min := Classical.choose_spec (hex3 π hπ)
      -- `gapOfA hm π` is injective since `|usedGaps| = 3`:
      have hgap_inj : Function.Injective (gapOfA hm π) := fun j k hjk =>
        Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset (Fin 3)))
          (by simpa [usedGaps] using hU3) (Finset.mem_univ j) (Finset.mem_univ k) hjk
      set g₁ := gapOfA hm π (otherTwo i₀).1
      set g₂ := gapOfA hm π (otherTwo i₀).2
      have hother_ne3 : ∀ i : Fin 3, (otherTwo i).1 ≠ i ∧ (otherTwo i).2 ≠ i ∧
          (otherTwo i).1 ≠ (otherTwo i).2 := by intro i; fin_cases i <;> decide
      have hne_01 : g_min ≠ g₁ := hi₀ ▸ hgap_inj.ne (hother_ne3 i₀).1.symm
      have hne_02 : g_min ≠ g₂ := hi₀ ▸ hgap_inj.ne (hother_ne3 i₀).2.1.symm
      have hne_12 : g₁ ≠ g₂ := hgap_inj.ne (hother_ne3 i₀).2.2
      have hUeq : usedGaps hm π = {g_min, g₁, g₂} := by
        ext x; simp only [usedGaps, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl⟩
          rcases hother_all i₀ j with rfl | rfl | rfl
          · exact Or.inl hi₀
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨i₀, hi₀⟩
          · exact ⟨(otherTwo i₀).1, rfl⟩
          · exact ⟨(otherTwo i₀).2, rfl⟩
      -- Classify `(g₁, g₂)` into the 4 gap types each (`B`/`C` incoming × `B`/`C` outgoing):
      have hCB_sum : ((usedGaps hm π).filter (isCBGap σ)).card =
          1 + (if isCBGap σ g₁ then 1 else 0) + (if isCBGap σ g₂ then 1 else 0) := by
        rw [hUeq, Finset.filter_insert, ite_eq_left hgmin_CB, Finset.filter_insert,
          Finset.filter_singleton]
        split_ifs <;> simp [hne_01, hne_02, hne_12]
      have hBC_sum : ((usedGaps hm π).filter (isBCGap σ)).card =
          (if isBCGap σ g₁ then 1 else 0) + (if isBCGap σ g₂ then 1 else 0) := by
        have hnot : ¬ isBCGap σ g_min := fun h => by have := hgmin_CB.2; have := h.2; omega
        rw [hUeq, Finset.filter_insert, ite_eq_right hnot, Finset.filter_insert,
          Finset.filter_singleton]
        split_ifs <;> simp [hne_12]
      have hB_sum : ((usedGaps hm π).filter fun g => (σ g).val < nB).card =
          1 + (if (σ g₁).val < nB then 1 else 0) + (if (σ g₂).val < nB then 1 else 0) := by
        rw [hUeq, Finset.filter_insert, ite_eq_left hgmin_CB.2, Finset.filter_insert,
          Finset.filter_singleton]
        split_ifs <;> simp [hne_01, hne_02, hne_12]
      -- Split on the 4 boolean signs of `σ (g₁ - 1), σ g₁, σ (g₂ - 1), σ g₂`:
      have hmem_pairs : (g₁, g₂) ∈ pairs := by
        simp only [pairs, P_BB, P_BBCC, P_CCBB, P_CBBC, P_BCCB, BB, CC, BC, CB, isBB, isCC,
          isBCGap, isCBGap, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases h1p : (σ (g₁ - 1)).val < nB <;> by_cases h1n : (σ g₁).val < nB <;>
          by_cases h2p : (σ (g₂ - 1)).val < nB <;> by_cases h2n : (σ g₂).val < nB
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨h1p, h1n⟩, ⟨h2p, h2n⟩⟩, hne_12⟩)))
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1p, h1n⟩, ⟨by omega, by omega⟩⟩)))
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exact Or.inr ⟨⟨h1p, by omega⟩, ⟨hne_02.symm, ⟨by omega, h2n⟩⟩⟩
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exact Or.inl (Or.inr ⟨⟨hne_01.symm, ⟨by omega, h1n⟩⟩, ⟨h2p, by omega⟩⟩)
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ⟨h2p, h2n⟩⟩))
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [isCBGap, isBCGap] at hCB_sum hBC_sum
          split_ifs at hCB_sum hBC_sum <;> omega
        · exfalso; simp only [h1n, h2n, ↓reduceIte] at hB_sum; omega
      exact hmem_pairs
    · -- Injectivity of `encode3` on `F3`:
      intro π₁ hπ₁ π₂ hπ₂ heq
      rw [Finset.mem_coe] at hπ₁ hπ₂
      simp only [encode3, hπ₁, hπ₂, ↓reduceDIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hi_eq, hg1_eq, hg2_eq⟩
      have h01 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₁).1).2.1
      have h02 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₂).1).2.1
      have hres1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₁).1).2.2.1
      have hres2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₂).1).2.2.1
      have hU3₁ := (Finset.mem_filter.mp hπ₁).2
      set i₁ := Classical.choose (hex3 π₁ hπ₁)
      have hi₁ := Classical.choose_spec (hex3 π₁ hπ₁)
      have hi₂ := Classical.choose_spec (hex3 π₂ hπ₂)
      have hgap_eq : gapOfA hm π₁ = gapOfA hm π₂ := by
        ext j
        rcases hother_all i₁ j with rfl | rfl | rfl
        · rw [hi₁, hi_eq, hi₂]
        · rw [← hi_eq] at hg1_eq; exact congrArg Fin.val hg1_eq
        · rw [← hi_eq] at hg2_eq; exact congrArg Fin.val hg2_eq
      have hgap_inj : Function.Injective (gapOfA hm π₁) := fun j k hjk =>
        Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset (Fin 3)))
          (by simpa [usedGaps] using hU3₁) (Finset.mem_univ j) (Finset.mem_univ k) hjk
      refine rooted_perm_eq_of_data hm h01 h02 (hres1.trans hres2.symm) hgap_eq fun j k => ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : gapOfA hm π₁ j ≠ gapOfA hm π₁ k := hgap_inj.ne hjk
        have hdiff_ord : ∀ (π : Equiv.Perm (Fin (nB + nC + 3)))
            (h0 : (π ⟨0, by omega⟩).val < nB + nC)
            (hne' : gapOfA hm π j ≠ gapOfA hm π k),
            ((π.symm ⟨nB + nC + j.val, by omega⟩).val < (π.symm ⟨nB + nC + k.val, by omega⟩).val ↔
              (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val) <
              (if (gapOfA hm π k).val = 0 then nB + nC else (gapOfA hm π k).val)) := by
          intro π h0 hne'
          have hgj := (gapOfA_eq_iff hm π h0 j (gapOfA hm π j)).mp rfl
          have hgk := (gapOfA_eq_iff hm π h0 k (gapOfA hm π k)).mp rfl
          rw [← hgj, ← hgk]
          set pj := π.symm ⟨nB + nC + j.val, by omega⟩
          set pk := π.symm ⟨nB + nC + k.val, by omega⟩
          have hne_bc : bcCountBefore π pj ≠ bcCountBefore π pk := by
            rw [hgj, hgk]; intro h
            apply hne'; apply Fin.ext
            split_ifs at h with hj0 hk0
            · omega
            · have := (gapOfA hm π k).isLt; omega
            · have := (gapOfA hm π j).isLt; omega
            · exact h
          constructor
          · intro hlt
            have hsub : (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
                q.val < pj.val ∧ (π q).val < nB + nC) ⊆
                (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
                q.val < pk.val ∧ (π q).val < nB + nC) := by
              intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, lt_trans hq.2.1 hlt, hq.2.2⟩
            exact lt_of_le_of_ne (Finset.card_le_card hsub) hne_bc
          · intro hlt
            by_contra hge; push Not at hge
            have hsub : (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
                q.val < pk.val ∧ (π q).val < nB + nC) ⊆
                (Finset.univ.filter fun q : Fin (nB + nC + 3) =>
                q.val < pj.val ∧ (π q).val < nB + nC) := by
              intro q hq; rw [Finset.mem_filter] at hq ⊢
              exact ⟨hq.1, lt_of_lt_of_le hq.2.1 hge, hq.2.2⟩
            exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
        rw [hdiff_ord π₁ h01 hne, hdiff_ord π₂ h02 (hgap_eq ▸ hne), hgap_eq]
  -- Combine `hF2_le` and `hF3_le` and rewrite in terms of `r = runCount nB nC σ`:
  have htot : (e2Fiber s σ).card ≤
      12 * BB.card +
      3 * (BB.card * (BB.card - 1) + 2 * BB.card * CC.card + 2 * BC.card * (CB.card - 1)) := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]; omega
  have hr_pos : 1 ≤ runCount nB nC σ := by
    rw [← hCB_card]
    exact Finset.card_pos.mpr ⟨g_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgmin_CB⟩⟩
  have hr_leB : runCount nB nC σ ≤ nB := by omega
  have hr_leC : runCount nB nC σ ≤ nC := by omega
  have hBB_z : (BB.card : ℤ) = (nB : ℤ) - r_int := by omega
  have hCC_z : (CC.card : ℤ) = (nC : ℤ) - r_int := by omega
  have hBC_z : (BC.card : ℤ) = r_int := by omega
  have hCB_z : (CB.card : ℤ) = r_int := by omega
  have hCB1_z : ((CB.card - 1 : ℕ) : ℤ) = r_int - 1 := by omega
  have hBB_prod :
      (BB.card : ℤ) * ((BB.card - 1 : ℕ) : ℤ) = (BB.card : ℤ) * ((BB.card : ℤ) - 1) := by
    cases h : BB.card with
    | zero => simp
    | succ k => push_cast; ring
  have htot_z : ((e2Fiber s σ).card : ℤ) ≤
      12 * (BB.card : ℤ) +
      3 * ((BB.card : ℤ) * ((BB.card : ℤ) - 1) + 2 * (BB.card : ℤ) * (CC.card : ℤ) +
        2 * (BC.card : ℤ) * (r_int - 1)) := by
    have hnat : ((e2Fiber s σ).card : ℤ) ≤
        ((12 * BB.card +
          3 * (BB.card * (BB.card - 1) + 2 * BB.card * CC.card +
            2 * BC.card * (CB.card - 1)) : ℕ) : ℤ) := by exact_mod_cast htot
    push_cast at hnat
    rw [hBB_prod, hCB1_z] at hnat
    exact hnat
  rw [hBB_z, hCC_z, hBC_z] at htot_z
  linarith


/-- **Unbalanced Three-Ray Bound (Generic Case)**:
for any generic positive normalized `(a, b, c)` with `3 ≤ nB` and `7 * nB - 1 ≤ nC`,
`(threeRayStepList a b c ...).treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_unbalanced_generic {nB nC : ℕ}
    (hB : 3 ≤ nB) (hC : 7 * nB - 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) :
    (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + 3 : ℝ) - 1) := by
  classical
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let _ : NeZero (nB + nC) := ⟨by omega⟩
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  -- Step 1: Partition `IsCwSimple` into `IsE1 ⊔ IsE2`:
  have hcw_le : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      (Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card +
      (Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card := by
    have hsub : Finset.univ.filter (IsCwSimple (by omega) s) ⊆
        Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s) ∪
        Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s) := by
      intro π hπ
      have hcw := (Finset.mem_filter.mp hπ).2
      have hdiff := transCount_AB_sub_BA_eq_one a b c ha hb hc ha_sum hb_sum hc_sum hcw
      have hge1 : 1 ≤ threeRayTransCount nB nC π 2 0 := by omega
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : threeRayTransCount nB nC π 2 0 = 1
      · exact Or.inl ⟨Finset.mem_univ _, hcw, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, hcw, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Step 2: Sum `card_e2Fiber_le` over all `σ : Equiv.Perm (Fin (nB + nC))`:
  let m : ℕ := nB + nC
  have hm4 : 4 ≤ m := by omega
  have hsum_e2 : (∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ)) ≤
      (m.factorial : ℤ) * (3 * (nB : ℤ) ^ 2 + 9 * (nB : ℤ) + 6 * (nB : ℤ) * (nC : ℤ)) -
      (12 * (nB : ℤ) + 6 * (nC : ℤ)) *
        ((m : ℤ) * (nB : ℤ) * (nC : ℤ) * ((m - 2).factorial : ℤ)) +
      15 * ((m : ℤ) * ((m - 3 : ℕ) : ℤ) * (nB : ℤ) * ((nB - 1 : ℕ) : ℤ) *
        (nC : ℤ) * ((nC - 1 : ℕ) : ℤ) * ((m - 4).factorial : ℤ)) := by
    have hpt : (∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ)) ≤
        ∑ σ : Equiv.Perm (Fin (nB + nC)),
          (3 * (nB : ℤ) ^ 2 + 9 * (nB : ℤ) + 6 * (nB : ℤ) * (nC : ℤ) -
           (12 * (nB : ℤ) + 6 * (nC : ℤ)) * (runCount nB nC σ : ℤ) +
           15 * (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) :=
      Finset.sum_le_sum fun σ _ =>
        card_e2Fiber_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hpt
    have hsr1 : (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) =
        (m : ℤ) * (nB : ℤ) * (nC : ℤ) * ((m - 2).factorial : ℤ) := by
      exact_mod_cast sum_runCount_eq (nB := nB) (nC := nC) (by omega) (by omega)
    have hsr2 : (∑ σ : Equiv.Perm (Fin (nB + nC)),
        (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) =
        (m : ℤ) * ((m - 3 : ℕ) : ℤ) * (nB : ℤ) * ((nB - 1 : ℕ) : ℤ) *
          (nC : ℤ) * ((nC - 1 : ℕ) : ℤ) * ((m - 4).factorial : ℤ) := by
      have hnat := sum_runCount_mul_sub_one_eq (nB := nB) (nC := nC) (by omega) (by omega)
      have hcast : ∑ σ : Equiv.Perm (Fin (nB + nC)),
          ((runCount nB nC σ * (runCount nB nC σ - 1) : ℕ) : ℤ) =
          (m : ℤ) * ((m - 3 : ℕ) : ℤ) * (nB : ℤ) * ((nB - 1 : ℕ) : ℤ) *
            (nC : ℤ) * ((nC - 1 : ℕ) : ℤ) * ((m - 4).factorial : ℤ) := by
        exact_mod_cast hnat
      rw [← hcast]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases h : runCount nB nC σ with
      | zero => simp
      | succ k => push_cast; ring
    have h15 : (∑ σ : Equiv.Perm (Fin (nB + nC)),
        15 * (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) =
        15 * ∑ σ : Equiv.Perm (Fin (nB + nC)),
          (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h15, hsr1, hsr2] at hpt
    exact hpt
  -- Step 3: Multiply by `(m - 1) * (m - 2)` to align all factorials to `(m - 1)! * m`:
  have hfac_m : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
    have : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    exact_mod_cast this
  have hfac_m1 : ((m - 1).factorial : ℤ) = ((m : ℤ) - 1) * ((m - 2).factorial : ℤ) := by
    have : (m - 1).factorial = (m - 1) * (m - 2).factorial := by
      have h1 : m - 1 = (m - 2) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by exact Nat.cast_sub (by omega)
    rw [← hcast]; exact_mod_cast this
  have hfac_m2 : ((m - 2).factorial : ℤ) = ((m : ℤ) - 2) * ((m - 3).factorial : ℤ) := by
    have : (m - 2).factorial = (m - 2) * (m - 3).factorial := by
      have h1 : m - 2 = (m - 3) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hcast : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by exact Nat.cast_sub (by omega)
    rw [← hcast]; exact_mod_cast this
  have hfac_m3 : ((m - 3).factorial : ℤ) = ((m : ℤ) - 3) * ((m - 4).factorial : ℤ) := by
    have : (m - 3).factorial = (m - 3) * (m - 4).factorial := by
      have h1 : m - 3 = (m - 4) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hcast : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by exact Nat.cast_sub (by omega)
    rw [← hcast]; exact_mod_cast this
  have hm3_z : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by exact Nat.cast_sub (by omega)
  have hnB1_z : ((nB - 1 : ℕ) : ℤ) = (nB : ℤ) - 1 := by exact Nat.cast_sub (by omega)
  have hnC1_z : ((nC - 1 : ℕ) : ℤ) = (nC : ℤ) - 1 := by exact Nat.cast_sub (by omega)
  have hsum_e2_scaled :
      ((m : ℤ) - 1) * ((m : ℤ) - 2) * (∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ)) ≤
      (m : ℤ) * ((m - 1).factorial : ℤ) *
        (3 * (nB : ℤ) * ((nB : ℤ) - 1) ^ 2 * ((nB : ℤ) - 2) +
         12 * (nB : ℤ) * ((nB : ℤ) - 1) * ((m : ℤ) - 2) +
         12 * (nB : ℤ) * ((nB : ℤ) - 1) * (nC : ℤ) * ((nC : ℤ) - 1)) := by
    have hpos12 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((m : ℤ) - 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum_e2 hpos12
    have hrhs_eq :
        ((m : ℤ) - 1) * ((m : ℤ) - 2) *
          ((m.factorial : ℤ) * (3 * (nB : ℤ) ^ 2 + 9 * (nB : ℤ) + 6 * (nB : ℤ) * (nC : ℤ)) -
           (12 * (nB : ℤ) + 6 * (nC : ℤ)) *
             ((m : ℤ) * (nB : ℤ) * (nC : ℤ) * ((m - 2).factorial : ℤ)) +
           15 * ((m : ℤ) * ((m - 3 : ℕ) : ℤ) * (nB : ℤ) * ((nB - 1 : ℕ) : ℤ) *
             (nC : ℤ) * ((nC - 1 : ℕ) : ℤ) * ((m - 4).factorial : ℤ))) =
        (m : ℤ) * ((m - 1).factorial : ℤ) *
          (3 * (nB : ℤ) * ((nB : ℤ) - 1) ^ 2 * ((nB : ℤ) - 2) +
           12 * (nB : ℤ) * ((nB : ℤ) - 1) * ((m : ℤ) - 2) +
           12 * (nB : ℤ) * ((nB : ℤ) - 1) * (nC : ℤ) * ((nC : ℤ) - 1)) := by
      have hm_eq : (m : ℤ) = (nB : ℤ) + (nC : ℤ) := by push_cast [m]; rfl
      rw [hfac_m, hfac_m1, hfac_m2, hfac_m3, hm3_z, hnB1_z, hnC1_z, hm_eq]
      ring
    linarith
  -- Step 4: Combine `|E₁|` (`card_E1_le`), `|E₂|` (`mul_card_E2_eq_sum_e2Fiber`), and Lemma 7:
  have hE1_z : ((Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card : ℤ) ≤
      ((m + 3 : ℕ) : ℤ) * (((nC : ℤ) + 1) * ((nC : ℤ) + 2) * ((m - 1).factorial : ℤ)) := by
    have h1 := card_E1_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen
    exact_mod_cast h1
  have hE2_eq : (m : ℤ) * ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ) =
      ((m + 3 : ℕ) : ℤ) * ∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ) := by
    exact_mod_cast mul_card_E2_eq_sum_e2Fiber s
  have hpoly := threeRay_unbalanced_poly hB hC
  have hm_eq : (m : ℤ) = (nB : ℤ) + (nC : ℤ) := by push_cast [m]; rfl
  have hcw_bound : ((Finset.univ.filter (IsCwSimple (by omega) s)).card : ℤ) ≤
      ((m + 3 : ℕ) : ℤ) * ((m + 1).factorial : ℤ) := by
    have hscale_pos : (0 : ℤ) < (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
      have hm_ge : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm4
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hfac_m1_up : ((m + 1).factorial : ℤ) =
        ((m : ℤ) + 1) * (m : ℤ) * ((m - 1).factorial : ℤ) := by
      have : (m + 1).factorial = (m + 1) * m * (m - 1).factorial := by
        rw [Nat.factorial_succ, mul_assoc, Nat.mul_factorial_pred (by omega)]
      exact_mod_cast this
    have h1_scaled :
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
          ((Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card : ℤ) ≤
        ((m + 3 : ℕ) : ℤ) * (m : ℤ) * ((m - 1).factorial : ℤ) *
          (((nC : ℤ) + 1) * ((nC : ℤ) + 2) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hE1_z (le_of_lt hscale_pos)
      linarith
    have h2_scaled :
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
          ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ) ≤
        ((m + 3 : ℕ) : ℤ) * (m : ℤ) * ((m - 1).factorial : ℤ) *
          (3 * (nB : ℤ) * ((nB : ℤ) - 1) ^ 2 * ((nB : ℤ) - 2) +
           12 * (nB : ℤ) * ((nB : ℤ) - 1) * ((m : ℤ) - 2) +
           12 * (nB : ℤ) * ((nB : ℤ) - 1) * (nC : ℤ) * ((nC : ℤ) - 1)) := by
      have hrew :
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
            ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ) =
          ((m + 3 : ℕ) : ℤ) *
            (((m : ℤ) - 1) * ((m : ℤ) - 2) *
              ∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ)) := by
        calc (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
              ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ)
            = ((m : ℤ) - 1) * ((m : ℤ) - 2) *
                ((m : ℤ) * ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ)) := by
              ring
          _ = ((m : ℤ) - 1) * ((m : ℤ) - 2) *
                (((m + 3 : ℕ) : ℤ) *
                  ∑ σ : Equiv.Perm (Fin (nB + nC)), ((e2Fiber s σ).card : ℤ)) := by
              rw [hE2_eq]
          _ = _ := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hsum_e2_scaled
        (by positivity : (0 : ℤ) ≤ ((m + 3 : ℕ) : ℤ))
      linarith
    have hcoeff_pos : (0 : ℤ) ≤ ((m + 3 : ℕ) : ℤ) * (m : ℤ) * ((m - 1).factorial : ℤ) := by
      positivity
    have hpoly_m :
        ((nC : ℤ) + 1) * ((nC : ℤ) + 2) * ((m : ℤ) - 1) * ((m : ℤ) - 2) +
          3 * (nB : ℤ) * ((nB : ℤ) - 1) ^ 2 * ((nB : ℤ) - 2) +
          12 * (nB : ℤ) * ((nB : ℤ) - 1) * ((m : ℤ) - 2) +
          12 * (nB : ℤ) * ((nB : ℤ) - 1) * (nC : ℤ) * ((nC : ℤ) - 1) ≤
        (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
      rw [hm_eq]; linarith
    have hpoly_scaled := mul_le_mul_of_nonneg_left hpoly_m hcoeff_pos
    have hcw_z : ((Finset.univ.filter (IsCwSimple (by omega) s)).card : ℤ) ≤
        ((Finset.univ.filter (IsE1 (nB := nB) (nC := nC) s)).card : ℤ) +
        ((Finset.univ.filter (IsE2 (nB := nB) (nC := nC) s)).card : ℤ) := by exact_mod_cast hcw_le
    have hcw_scaled := mul_le_mul_of_nonneg_left hcw_z (le_of_lt hscale_pos)
    have htot_scaled :
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
          ((Finset.univ.filter (IsCwSimple (by omega) s)).card : ℤ) ≤
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) *
          (((m + 3 : ℕ) : ℤ) * ((m + 1).factorial : ℤ)) := by
      rw [hfac_m1_up]; linarith
    exact le_of_mul_le_mul_left htot_scaled hscale_pos
  -- Step 5: Convert via Lemma 1 (`card_isSimpleWalk_eq_two_mul_isCwSimple`) to `s.treatProb`:
  have hsimp_le : (Finset.univ.filter s.IsSimpleWalk).card ≤
      2 * ((m + 3) * (m + 1).factorial) := by
    rw [card_isSimpleWalk_eq_two_mul_isCwSimple (by omega) s]
    have hcw_nat : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
        (m + 3) * (m + 1).factorial := by exact_mod_cast hcw_bound
    exact Nat.mul_le_mul_left 2 hcw_nat
  unfold StepList.treatProb
  have hfac_n : ((m + 3).factorial : ℝ) =
      ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
    have : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast this
  have hpos_den : (0 : ℝ) < ((m + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_nm1 : (0 : ℝ) < ((nB + nC + 3 : ℝ) - 1) := by
    have : (4 : ℝ) ≤ (nB + nC : ℝ) := by exact_mod_cast hm4
    linarith
  rw [div_le_div_iff₀ hpos_den hpos_nm1]
  have hcast_le : ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      2 * (((m + 3 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by exact_mod_cast hsimp_le
  have hm2_eq : ((m + 2 : ℕ) : ℝ) = (nB + nC + 3 : ℝ) - 1 := by
    push_cast [m]; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfac_n, hm2_eq]
  nlinarith

/-- **Unbalanced Three-Ray Bound (Arbitrary Positive Lengths)**:
for any positive normalized `(a, b, c)` with `3 ≤ nB` and `7 * nB - 1 ≤ nC`,
`(threeRayStepList a b c ...).treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_unbalanced {nB nC : ℕ}
    (hB : 3 ≤ nB) (hC : 7 * nB - 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + 3 : ℝ) - 1) := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  obtain ⟨a', b', c', ha', hb', hc', ha'_sum, hb'_sum, hc'_sum, hca, hcb, hcc, hgen⟩ :=
    exists_generic_threeRay_close (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum
      (by linarith : 0 < δ / 3)
  let s' := threeRayStepList a' b' c' ha' hb' hc' ha'_sum hb'_sum hc'_sum
  have hle : s.treatProb ≤ s'.treatProb := by
    refine hclose s' fun i => ?_
    by_cases h1 : i.val < nB
    · have h2 : i.val < nB + nC := by omega
      simp only [s, s', threeRayStepList, bcSteps, h1, h2, ↓reduceDIte]
      have hb' := hcb ⟨i.val, h1⟩; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : i.val < nB + nC
      · simp only [s, s', threeRayStepList, bcSteps, h1, h2, ↓reduceDIte]
        have hc' := hcc ⟨i.val - nB, by omega⟩
        refine ⟨by linarith, ?_⟩
        rw [show -c' ⟨i.val - nB, by omega⟩ - -c ⟨i.val - nB, by omega⟩ =
          -(c' ⟨i.val - nB, by omega⟩ - c ⟨i.val - nB, by omega⟩) by ring, abs_neg]
        linarith
      · simp only [s, s', threeRayStepList, h2, ↓reduceDIte]
        have ha' := hca ⟨i.val - (nB + nC), by have := i.isLt; omega⟩
        refine ⟨?_, by simp [hδ]⟩
        rw [show -2 * a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            -2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ =
          -(2 * (a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩)) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  exact hle.trans (threeRay_treatProb_le_unbalanced_generic hB hC a' b' c' ha' hb' hc'
    ha'_sum hb'_sum hc'_sum hgen)

/-- **Complete Normalized Three-Ray Depth-3 Bound**:
for **all** `3 ≤ nB ≤ nC` (no upper bound on `nC`!) and arbitrary positive normalized `(a, b, c)`,
`(threeRayStepList a b c ...).treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_all_normalized {nB nC : ℕ}
    (hB : 3 ≤ nB) (hBC : nB ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + 3 : ℝ) - 1) := by
  by_cases hupper : nC ≤ 7 * nB - 2
  · exact threeRay_treatProb_le hB hBC hupper a b c ha hb hc ha_sum hb_sum hc_sum
  · exact threeRay_treatProb_le_unbalanced hB (by omega) a b c ha hb hc ha_sum hb_sum hc_sum

/-- **Complete Three-Ray Depth-3 Theorem (`Rwd.threeRay_stepList_treatProb_le_all`)**:
for **all** `1 ≤ nB`, `1 ≤ nC` (unconditionally, with no balance restriction whatsoever!) and any
zero-sum step list `s : StepList (nB + nC + 3)` supported on three rays `uA, uB, uC` with
`det2 uB uC ≠ 0` having `3` positive multiples of `uA`, `nB` of `uB`, and `nC` of `uC` (in any
index order `e`),
`s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_stepList_treatProb_le_all {nB nC : ℕ}
    (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + 3))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + 3)))
    (α : Fin 3 → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ k, 0 < γ k)
    (hsteps : ∀ i : Fin (nB + nC + 3),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1) := by
  -- Case 1: balanced regime -> `threeRay_stepList_treatProb_le`:
  by_cases hbal : 3 ≤ min nB nC ∧ max nB nC ≤ 7 * min nB nC - 2
  · exact threeRay_stepList_treatProb_le hbal.1 hbal.2 s uA uB uC hdet e α β γ hα hβ hγ hsteps
  -- Compute ray totals `SA, SB, SC > 0` and `SB • uB + SC • uC + SA • uA = 0`:
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  set SA : ℝ := ∑ i : Fin 3, α i
  set SB : ℝ := ∑ j : Fin nB, β j
  set SC : ℝ := ∑ k : Fin nC, γ k
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => hα i) ⟨0, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hβ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun k _ => hγ k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_rays : SB • uB + SC • uC + SA • uA = 0 := by
    have h0 := s1.sum_eq_zero
    have hpart : (∑ i : Fin (nB + nC + 3), s1.steps i) =
        (∑ j : Fin nB, β j • uB) + (∑ k : Fin nC, γ k • uC) + (∑ i : Fin 3, α i • uA) := by
      have hU : (Finset.univ : Finset (Fin (nB + nC + 3))) =
          (Finset.univ.filter fun i : Fin (nB + nC + 3) => i.val < nB) ∪
          ((Finset.univ.filter fun i : Fin (nB + nC + 3) => nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + 3) => nB + nC ≤ i.val)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + 3) => i.val < nB)
          ((Finset.univ.filter fun i : Fin (nB + nC + 3) => nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + 3) => nB + nC ≤ i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + 3) => nB ≤ i.val ∧ i.val < nB + nC)
          (Finset.univ.filter fun i : Fin (nB + nC + 3) => nB + nC ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _; rw [hsteps i, dite_eq_left h1])
        · refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun k _ => ⟨⟨nB + k.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _
              rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB), dite_eq_left h2])
      · refine Finset.sum_bij (fun i hi => ⟨i.val - (nB + nC), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun l _ => ⟨⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have h2 := (Finset.mem_filter.mp hi).2
            change s.steps (e i) = _
            rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB),
              dite_eq_right (by omega : ¬ i.val < nB + nC)])
    rw [hpart, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul] at h0
    exact h0
  -- Linear equivalence sending `SB • uB ↦ (1, 1)`, `SC • uC ↦ (1, -1)`, `SA • uA ↦ (-2, 0)`:
  set vB : Plane := SB • uB
  set vC : Plane := SC • uC
  have hdet_v : det2 vB vC ≠ 0 := by
    have : det2 vB vC = SB * SC * det2 uB uC := by simp [vB, vC, det2]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet
  let fL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p =>
        (((vC.2 - vB.2) * p.1 + (vB.1 - vC.1) * p.2) / det2 vB vC,
         ((vC.2 + vB.2) * p.1 - (vB.1 + vC.1) * p.2) / det2 vB vC)
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let gL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => ((q.1 + q.2) / 2) • vB + ((q.1 - q.2) / 2) • vC
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let L : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap fL gL
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
  have hLvB : L vB = (1, 1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvC : L vC = (1, -1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvA : L (SA • uA) = (-2, 0) := by
    have hsum' : L (vB + vC + SA • uA) = 0 := by
      rw [show vB + vC + SA • uA = 0 from hsum_rays, map_zero]
    rw [map_add, map_add, hLvB, hLvC] at hsum'
    ext
    · have := congrArg Prod.fst hsum'; simp only [Prod.fst_add, Prod.fst_zero] at this; linarith
    · have := congrArg Prod.snd hsum'; simp only [Prod.snd_add, Prod.snd_zero] at this; linarith
  -- Normalized weights `a, b, c`:
  let a : Fin 3 → ℝ := fun i => α i / SA
  let b : Fin nB → ℝ := fun j => β j / SB
  let c : Fin nC → ℝ := fun k => γ k / SC
  have ha : ∀ i, 0 < a i := fun i => div_pos (hα i) hSA
  have hb : ∀ j, 0 < b j := fun j => div_pos (hβ j) hSB
  have hc : ∀ k, 0 < c k := fun k => div_pos (hγ k) hSC
  have ha_sum : ∑ i, a i = 1 := by simp only [a, ← Finset.sum_div]; exact div_self (ne_of_gt hSA)
  have hb_sum : ∑ j, b j = 1 := by simp only [b, ← Finset.sum_div]; exact div_self (ne_of_gt hSB)
  have hc_sum : ∑ k, c k = 1 := by simp only [c, ← Finset.sum_div]; exact div_self (ne_of_gt hSC)
  let sN := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  have hsN_steps : ∀ i : Fin (nB + nC + 3), (s1.mapLinear L).steps i = sN.steps i := by
    intro i
    change L (s.steps (e i)) = sN.steps i
    rw [hsteps i]
    by_cases hi1 : i.val < nB
    · have hi2 : i.val < nB + nC := by omega
      simp only [hi1, hi2, ↓reduceDIte, sN, threeRayStepList, bcSteps]
      have hsc : β ⟨i.val, hi1⟩ • uB = b ⟨i.val, hi1⟩ • vB := by
        simp [b, vB, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSB)]
      rw [hsc, map_smul, hLvB]; ext <;> simp
    · by_cases hi2 : i.val < nB + nC
      · simp only [hi1, hi2, ↓reduceDIte, sN, threeRayStepList, bcSteps]
        have hsc : γ ⟨i.val - nB, by omega⟩ • uC = c ⟨i.val - nB, by omega⟩ • vC := by
          simp [c, vC, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [hsc, map_smul, hLvC]; ext <;> simp
      · simp only [hi1, hi2, ↓reduceDIte, sN, threeRayStepList]
        have hsc : α ⟨i.val - (nB + nC), by omega⟩ • uA =
            a ⟨i.val - (nB + nC), by omega⟩ • (SA • uA) := by
          simp [a, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSA)]
        rw [hsc, map_smul, hLvA]; ext
        · simp; ring
        · simp
  have hsN_eq : s1.mapLinear L = sN := by
    cases h1 : s1.mapLinear L; cases h2 : sN; congr
    funext i; simpa [h1, h2] using hsN_steps i
  have hprobN : s.treatProb = sN.treatProb := by
    rw [hprob1, ← s1.treatProb_mapLinear L, hsN_eq]
  rw [hprobN]
  -- Case 2: `nB ≤ 2` -> `sN` has closed half-plane depth `≤ 2` (`ℓ(u, v) = v`):
  by_cases hnB2 : nB ≤ 2
  · have hcast : ((nB + nC + 3 : ℕ) : ℝ) = (nB : ℝ) + (nC : ℝ) + 3 := by push_cast; ring
    rw [← hcast]; refine sN.treatProb_le_of_closedDepthTwo (by omega) ?_
    let ℓ : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    refine ⟨⟨0, by omega⟩, ⟨nB - 1, by omega⟩, ℓ, ?_, ?_⟩
    · have h0B : (0 : ℕ) < nB := by omega
      have h0BC : (0 : ℕ) < nB + nC := by omega
      simp [sN, threeRayStepList, bcSteps, ℓ, h0B, h0BC, hb]
    · intro j hj0 hj1
      have hnotB : ¬ j.val < nB := by
        intro hlt
        have : j.val = 0 ∨ j.val = nB - 1 := by omega
        rcases this with h | h
        · exact hj0 (Fin.ext h)
        · exact hj1 (Fin.ext h)
      by_cases hC' : j.val < nB + nC
      · simp only [sN, threeRayStepList, bcSteps, ℓ, LinearMap.snd_apply, hnotB, hC', ↓reduceDIte]
        linarith [hc ⟨j.val - nB, by omega⟩]
      · simp [sN, threeRayStepList, ℓ, hC']
  -- Case 3: `nC ≤ 2` -> `sN` has closed half-plane depth `≤ 2` (`ℓ(u, v) = -v`):
  · by_cases hnC2 : nC ≤ 2
    · have hcast : ((nB + nC + 3 : ℕ) : ℝ) = (nB : ℝ) + (nC : ℝ) + 3 := by push_cast; ring
      rw [← hcast]; refine sN.treatProb_le_of_closedDepthTwo (by omega) ?_
      let ℓ : Plane →ₗ[ℝ] ℝ := -(LinearMap.snd ℝ ℝ ℝ)
      refine ⟨⟨nB, by omega⟩, ⟨nB + nC - 1, by omega⟩, ℓ, ?_, ?_⟩
      · have h1 : ¬ (nB < nB) := by omega
        have h2 : nB < nB + nC := by omega
        simp only [sN, threeRayStepList, bcSteps, ℓ, LinearMap.neg_apply, LinearMap.snd_apply,
          h1, h2, ↓reduceDIte]
        linarith [hc ⟨nB - nB, by omega⟩]
      · intro j hj0 hj1
        by_cases h1 : j.val < nB
        · have h2 : j.val < nB + nC := by omega
          simp only [sN, threeRayStepList, bcSteps, ℓ, LinearMap.neg_apply, LinearMap.snd_apply,
            h1, h2, ↓reduceDIte]
          linarith [hb ⟨j.val, h1⟩]
        · by_cases h2 : j.val < nB + nC
          · exfalso
            have : j.val = nB ∨ j.val = nB + nC - 1 := by omega
            rcases this with h | h
            · exact hj0 (Fin.ext h)
            · exact hj1 (Fin.ext h)
          · simp [sN, threeRayStepList, ℓ, h2]
    -- Case 4: `3 ≤ nB` and `3 ≤ nC`:
    · by_cases hBC : nB ≤ nC
      · exact threeRay_treatProb_le_all_normalized (by omega) hBC a b c ha hb hc
          ha_sum hb_sum hc_sum
      · -- `nC < nB`: reflect `(u, v) ↦ (u, -v)` and swap blocks `B ↔ C`!
        let reflV : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap
          { toFun := fun p => (p.1, -p.2)
            map_add' := fun p q => by ext <;> simp [add_comm]
            map_smul' := fun r p => by ext <;> simp }
          { toFun := fun p => (p.1, -p.2)
            map_add' := fun p q => by ext <;> simp [add_comm]
            map_smul' := fun r p => by ext <;> simp }
          (by ext <;> simp) (by ext <;> simp)
        let sSwap := threeRayStepList a c b ha hc hb ha_sum hc_sum hb_sum
        let swapBC : Equiv.Perm (Fin (nC + nB + 3)) :=
          { toFun := fun i =>
              if _h1 : i.val < nC then ⟨nB + i.val, by omega⟩
              else if _h2 : i.val < nC + nB then ⟨i.val - nC, by omega⟩
              else i
            invFun := fun i =>
              if _h1 : i.val < nB then ⟨nC + i.val, by omega⟩
              else if _h2 : i.val < nB + nC then ⟨i.val - nB, by omega⟩
              else i
            left_inv := fun i => by
              have hi := i.isLt; ext; dsimp only
              by_cases h1 : i.val < nC
              · have h3 : ¬ (nB + i.val < nB) := by omega
                have h4 : nB + i.val < nB + nC := by omega
                simp [h1, h3, h4]
              · by_cases h2 : i.val < nC + nB
                · have h3 : i.val - nC < nB := by omega
                  simp [h1, h2, h3]; omega
                · have h3 : ¬ (i.val < nB) := by omega
                  have h4 : ¬ (i.val < nB + nC) := by omega
                  simp [h1, h2, h3, h4]
            right_inv := fun i => by
              have hi := i.isLt; ext; dsimp only
              by_cases h1 : i.val < nB
              · have h3 : ¬ (nC + i.val < nC) := by omega
                have h4 : nC + i.val < nC + nB := by omega
                simp [h1, h3, h4]
              · by_cases h2 : i.val < nB + nC
                · have h3 : i.val - nB < nC := by omega
                  simp [h1, h2, h3]; omega
                · have h3 : ¬ (i.val < nC) := by omega
                  have h4 : ¬ (i.val < nC + nB) := by omega
                  simp [h1, h2, h3, h4] }
        have hcast : nB + nC + 3 = nC + nB + 3 := by omega
        have hsN_swap : sN.treatProb = sSwap.treatProb := by
          rw [← sN.treatProb_mapLinear reflV]
          let sRefl := sN.mapLinear reflV
          have hprob_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (t₁ : StepList m₁) (t₂ : StepList m₂),
              (∀ i : Fin m₁, t₁.steps i = t₂.steps (finCongr hm i)) →
              t₁.treatProb = t₂.treatProb := by
            rintro m₁ _ rfl t₁ t₂ heq
            have : t₁ = t₂ := by cases t₁; cases t₂; congr; funext i; simpa using heq i
            rw [this]
          rw [hprob_eq hcast sRefl (sSwap.relabel swapBC.symm) ?_, sSwap.treatProb_relabel]
          intro i
          simp only [sRefl, StepList.mapLinear, StepList.relabel, reflV,
            LinearEquiv.coe_ofLinearMap,
            LinearMap.coe_mk, AddHom.coe_mk, swapBC, Equiv.coe_fn_symm_mk, finCongr_apply,
            Fin.val_cast]
          by_cases h1 : i.val < nB
          · have h2 : i.val < nB + nC := by omega
            have h3 : ¬ (nC + i.val < nC) := by omega
            have h4 : nC + i.val < nC + nB := by omega
            simp only [sN, sSwap, threeRayStepList, bcSteps, h1, h2, h3, h4, ↓reduceDIte]
            ext
            · simp
            · simp
          · by_cases h2 : i.val < nB + nC
            · have h3 : i.val - nB < nC := by omega
              have h4 : i.val - nB < nC + nB := by omega
              simp only [sN, sSwap, threeRayStepList, bcSteps, h1, h2, h3, h4, ↓reduceDIte]
              ext
              · simp
              · simp
            · have h4 : ¬ (i.val < nC + nB) := by omega
              simp only [sN, sSwap, threeRayStepList, h1, h2, Fin.val_cast, h4, ↓reduceDIte]
              have hidx : (⟨i.val - (nB + nC), by have := i.isLt; omega⟩ : Fin 3) =
                  ⟨i.val - (nC + nB), by have := i.isLt; omega⟩ := by ext; dsimp; omega
              rw [hidx]; ext <;> simp
        rw [hsN_swap]
        have hres := threeRay_treatProb_le_all_normalized (by omega) (by omega) a c b ha hc hb
          ha_sum hc_sum hb_sum
        simpa [sSwap, add_comm] using hres

end Rwd
