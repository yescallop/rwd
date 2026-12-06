/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Weak-Composition Combinatorics for the Giant-Step Full-Window Bound

Formalizes the stars-and-bars, Paley-Zygmund second-moment, and truncated-run expectation lemmas
used in **Lemma B**, **Lemma C**, **Theorem 1**, and **Theorem 2** of
`notes/2026-12-04/022-three-ray-giant-step-joint-count.md`:

1. `WeakComp M r` and exact cardinality `card_weakComp`: `|WeakComp M r| = C(r + M - 1, r)`.
2. `card_weakComp_zero_on`: exact count of compositions vanishing on a subset `S`.
3. `card_weakComp_subset_ge_le` & `weakComp_subset_ge_prob_le`: stars-and-bars tail bound
   `Pr(∑_{g ∈ G} c g ≥ t) ≤ C(t + |G| - 1, t) * (r / (r + M - 1))^t` (engine for Lemma B and
   end-spill `Spill_low + Spill_high`).
4. `choose_add_sub_one_le_exp_pow`: `C(t + g - 1, t) ≤ (e * (1 + g / t))^t`.
5. `weakComp_gap0_capture_lower` & `weakComp_singleton_lower`: marginal lower bounds for `L ≥ 1`
   and `L = 0`.
6. `weakComp_pair_pos_prob_le`: pairwise upper bound `Pr(c g₁ ≥ 1 ∧ c g₂ ≥ 1) ≤ (r / (r + M - 1))²`.
7. `paley_zygmund_union_lower`: elementary Cauchy-Schwarz / Paley-Zygmund lower bound on
   `Pr(⋃ j, E j)`.
8. `weakComp_sum_min_lower`: exact lower bound on `∑_{c ∈ WeakComp d m} ∑_j min(c j, L)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepCombinatorics

/-- Weak compositions of `r` into `M` nonnegative integer parts. -/
@[ext]
structure WeakComp (M r : ℕ) where
  val : Fin M → ℕ
  sum_eq : ∑ g : Fin M, val g = r
  deriving DecidableEq

instance instFintypeWeakComp (M r : ℕ) : Fintype (WeakComp M r) := by
  let S : Finset (Fin M → Fin (r + 1)) :=
    Finset.univ.filter fun f => ∑ g : Fin M, (f g).val = r
  refine Fintype.ofEquiv S ?_
  exact
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fun g => (f g).val, (Finset.mem_filter.mp hf).2⟩
      invFun := fun ⟨c, hc⟩ =>
        ⟨fun g => ⟨c g, Nat.lt_succ_of_le (hc ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ g))⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      left_inv := fun ⟨f, _⟩ => by ext g; rfl
      right_inv := fun ⟨c, _⟩ => by ext g; rfl }

private lemma choose_step (a b : ℕ) (h : b ≤ a) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
  rw [Nat.succ_sub_succ_eq_sub] at h2
  have hfac_a : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a := Nat.factorial_succ a
  have hfac_b : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b := Nat.factorial_succ b
  have hmul :
      ((a + 1) * Nat.choose a b) * (Nat.factorial b * Nat.factorial (a - b)) =
      ((b + 1) * Nat.choose (a + 1) (b + 1)) * (Nat.factorial b * Nat.factorial (a - b)) := by
    calc ((a + 1) * Nat.choose a b) * (Nat.factorial b * Nat.factorial (a - b))
        = (a + 1) * (Nat.choose a b * Nat.factorial b * Nat.factorial (a - b)) := by ring
      _ = (a + 1) * Nat.factorial a := by rw [h1]
      _ = Nat.factorial (a + 1) := hfac_a.symm
      _ = Nat.choose (a + 1) (b + 1) * Nat.factorial (b + 1) * Nat.factorial (a - b) := h2.symm
      _ = ((b + 1) * Nat.choose (a + 1) (b + 1)) * (Nat.factorial b * Nat.factorial (a - b)) := by
          rw [hfac_b]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b)))
    hmul

/-- Exact stars-and-bars count: `|WeakComp M r| = Nat.choose (r + M - 1) r` for `1 ≤ M`. -/
theorem card_weakComp (M r : ℕ) (hM : 1 ≤ M) :
    Fintype.card (WeakComp M r) = Nat.choose (r + M - 1) r := by
  induction M generalizing r with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero =>
      have hcard : Fintype.card (WeakComp 1 r) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => r, by simp⟩, ?_⟩
        rintro ⟨c, hc⟩
        ext g
        have hg : g = 0 := Subsingleton.elim g 0
        subst hg
        simpa using hc
      rw [hcard]
      simp
    | succ M' =>
      let M₁ := M' + 1
      have heq : Fintype.card (WeakComp (M₁ + 1) r) =
          ∑ k : Fin (r + 1), Fintype.card (WeakComp M₁ (r - k.val)) := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨c, hc⟩ =>
              let k : ℕ := c (Fin.last M₁)
              have hk : k ≤ r := hc ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ _)
              ⟨⟨k, Nat.lt_succ_of_le hk⟩,
                ⟨fun g => c g.castSucc, by
                  have hsum := Fin.sum_univ_castSucc c
                  rw [hc] at hsum; dsimp only [k]
                  omega⟩⟩
            invFun := fun ⟨k, ⟨c', hc'⟩⟩ =>
              ⟨Fin.snoc c' k.val, by
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, hc']
                omega⟩
            left_inv := fun ⟨c, hc⟩ => by
              ext g
              refine Fin.lastCases ?_ ?_ g
              · simp
              · intro i; simp
            right_inv := fun ⟨k, ⟨c', hc'⟩⟩ => by
              ext
              · simp
              · dsimp only
                have hmk : ∀ {m₁ m₂ : ℕ} {f₁ f₂ : Fin M₁ → ℕ} (hm : m₁ = m₂) (hf : f₁ = f₂)
                    (h1 : ∑ g, f₁ g = m₁) (h2 : ∑ g, f₂ g = m₂),
                    (WeakComp.mk f₁ h1 : WeakComp M₁ m₁)
                      ≍ (WeakComp.mk f₂ h2 : WeakComp M₁ m₂) := by
                  rintro m₁ _ f₁ _ rfl rfl h1 h2; exact HEq.rfl
                exact hmk (by simp) (funext fun g => by simp) _ _ }
      rw [heq]
      have hsum : (∑ k : Fin (r + 1), Fintype.card (WeakComp M₁ (r - k.val))) =
          ∑ j ∈ Finset.range (r + 1), Nat.choose (j + M₁ - 1) j := by
        trans ∑ k ∈ Finset.range (r + 1), Nat.choose ((r - k) + M₁ - 1) (r - k)
        · rw [Fin.sum_univ_eq_sum_range (fun k => Fintype.card (WeakComp M₁ (r - k)))]
          refine Finset.sum_congr rfl fun k _ => ih (r - k) (by omega)
        · rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + M₁ - 1) j) (r + 1)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp
      rw [hsum]
      have hhs : ∀ R : ℕ,
          ∑ j ∈ Finset.range (R + 1), Nat.choose (j + M₁ - 1) j = Nat.choose (R + M₁) R := by
        intro R
        induction R with
        | zero => simp
        | succ R ihR =>
          rw [Finset.sum_range_succ, ihR,
            show R + 1 + M₁ - 1 = R + M₁ by omega,
            show R + 1 + M₁ = (R + M₁) + 1 by omega,
            Nat.choose_succ_succ]
      simpa [M₁] using hhs r

/-- Exact count of weak compositions vanishing on a specified subset `S : Finset (Fin M)`. -/
theorem card_weakComp_zero_on {M r : ℕ} (S : Finset (Fin M)) (hS : S.card < M) :
    (Finset.univ.filter fun c : WeakComp M r => ∀ g ∈ S, c.val g = 0).card =
      Nat.choose (r + (M - S.card) - 1) r := by
  let T : Finset (Fin M) := Sᶜ
  have hT_card : T.card = M - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hT_pos : 1 ≤ T.card := by omega
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  rw [← hT_card, ← card_weakComp T.card r hT_pos, ← Finset.card_univ]
  refine Finset.card_bij
    (fun c hc => ⟨fun i => c.val (e i).val, by
      have hsum : ∑ i : Fin T.card, c.val (e i).val = ∑ g ∈ T, c.val g := by
        rw [← Finset.sum_coe_sort T c.val]
        exact Fintype.sum_equiv e (fun i => c.val (e i).val) (fun x => c.val x.val) (fun _ => rfl)
      rw [hsum]
      have hsplit := Finset.sum_add_sum_compl S c.val
      have hzero : ∑ g ∈ S, c.val g = 0 :=
        Finset.sum_eq_zero fun g hg => (Finset.mem_filter.mp hc).2 g hg
      rw [hzero, zero_add, c.sum_eq] at hsplit
      exact hsplit⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun c₁ hc₁ c₂ hc₂ h => by
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      ext g
      by_cases hg : g ∈ S
      · rw [h1 g hg, h2 g hg]
      · have hgT : g ∈ T := Finset.mem_compl.mpr hg
        let i := e.symm ⟨g, hgT⟩
        have hi : (e i).val = g := by simp [i]
        have := congrFun (congrArg WeakComp.val h) i
        simpa [hi] using this)
    (fun ⟨c', hc'⟩ _ => by
      let c : Fin M → ℕ := fun g =>
        if hg : g ∈ T then c' (e.symm ⟨g, hg⟩) else 0
      have hc_sum : ∑ g : Fin M, c g = r := by
        rw [← Finset.sum_add_sum_compl T c]
        have hzero : ∑ g ∈ Tᶜ, c g = 0 := Finset.sum_eq_zero fun g hg => by
          simp [c, Finset.mem_compl.mp hg]
        rw [hzero, add_zero, ← Finset.sum_coe_sort T c]
        have heq : ∑ x : T, c x.val = ∑ i : Fin T.card, c' i := by
          refine Fintype.sum_equiv e.symm (fun x : T => c x.val) c' fun x => ?_
          simp [c, x.property]
        rw [heq, hc']
      refine ⟨⟨c, hc_sum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ?_⟩, ?_⟩
      · simp [c, T, hg]
      · ext i; simp [c, (e i).property])

/-- **Stars-and-Bars Tail Bound (Counting Form)**:
The number of `c : WeakComp M r` with `∑_{g ∈ G} c g ≥ t` is at most
`Nat.choose (t + G.card - 1) t * Nat.choose (r - t + M - 1) (r - t)`. -/
theorem card_weakComp_subset_ge_le {M r t : ℕ} (hM : 1 ≤ M) (G : Finset (Fin M))
    (hG : 1 ≤ G.card) (ht : t ≤ r) :
    (Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g).card ≤
      Nat.choose (t + G.card - 1) t * Nat.choose (r - t + M - 1) (r - t) := by
  rw [← card_weakComp G.card t hG, ← card_weakComp M (r - t) hM, ← Fintype.card_prod]
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let f : WeakComp G.card t × WeakComp M (r - t) → WeakComp M r := fun ⟨c₁, c₂⟩ =>
    ⟨fun g => (if hg : g ∈ G then c₁.val (eG.symm ⟨g, hg⟩) else 0) + c₂.val g, by
      rw [Finset.sum_add_distrib, c₂.sum_eq]
      have h1 : ∑ g : Fin M, (if hg : g ∈ G then c₁.val (eG.symm ⟨g, hg⟩) else 0) = t := by
        rw [← Finset.sum_add_sum_compl G]
        have hzero : ∑ g ∈ Gᶜ, (if hg : g ∈ G then c₁.val (eG.symm ⟨g, hg⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun g hg => by simp [Finset.mem_compl.mp hg]
        rw [hzero, add_zero, ← Finset.sum_coe_sort G]
        trans ∑ i : Fin G.card, c₁.val i
        · exact Fintype.sum_equiv eG.symm _ c₁.val fun x => by simp [x.property]
        · exact c₁.sum_eq
      omega⟩
  have hsub : (Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g) ⊆
      Finset.univ.image f := by
    intro c hc
    have hge : t ≤ ∑ g ∈ G, c.val g := (Finset.mem_filter.mp hc).2
    have hex : ∀ (k : ℕ) (a : Fin k → ℕ) (s : ℕ), s ≤ ∑ i : Fin k, a i →
        ∃ b : Fin k → ℕ, (∀ i, b i ≤ a i) ∧ ∑ i : Fin k, b i = s := by
      intro k
      induction k with
      | zero => 
        intro a s hs
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hs
        subst hs; exact ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
      | succ k ih =>
        intro a s hs
        rw [Fin.sum_univ_castSucc] at hs
        let sLast := min s (a (Fin.last k))
        have hsRem : s - sLast ≤ ∑ i : Fin k, a i.castSucc := by omega
        obtain ⟨b', hb'_le, hb'_sum⟩ := ih (fun i => a i.castSucc) (s - sLast) hsRem
        refine ⟨Fin.snoc b' sLast, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [sLast]
          · intro j; simpa using hb'_le j
        · rw [Fin.sum_univ_castSucc]; simp [hb'_sum, sLast]
    have hsumG : ∑ i : Fin G.card, c.val (eG i).val = ∑ g ∈ G, c.val g := by
      rw [← Finset.sum_coe_sort G c.val]
      exact Fintype.sum_equiv eG (fun i => c.val (eG i).val) (fun x => c.val x.val) (fun _ => rfl)
    obtain ⟨b, hb_le, hb_sum⟩ := hex G.card (fun i => c.val (eG i).val) t (by omega)
    let c₁ : WeakComp G.card t := ⟨b, hb_sum⟩
    let bExt : Fin M → ℕ := fun g => if hg : g ∈ G then b (eG.symm ⟨g, hg⟩) else 0
    have hbExt_le : ∀ g, bExt g ≤ c.val g := fun g => by
      dsimp only [bExt]
      split_ifs with hg
      · have := hb_le (eG.symm ⟨g, hg⟩); simpa using this
      · exact Nat.zero_le _
    have hbExt_sum : ∑ g : Fin M, bExt g = t := by
      rw [← Finset.sum_add_sum_compl G bExt]
      have hzero : ∑ g ∈ Gᶜ, bExt g = 0 := Finset.sum_eq_zero fun g hg => by
        simp [bExt, Finset.mem_compl.mp hg]
      rw [hzero, add_zero, ← Finset.sum_coe_sort G bExt]
      trans ∑ i : Fin G.card, b i
      · exact Fintype.sum_equiv eG.symm _ b fun x => by simp [bExt, x.property]
      · exact hb_sum
    let c₂ : WeakComp M (r - t) := ⟨fun g => c.val g - bExt g, by
      have hadd : ∑ g : Fin M, (bExt g + (c.val g - bExt g)) = ∑ g : Fin M, c.val g :=
        Finset.sum_congr rfl fun g _ => Nat.add_sub_of_le (hbExt_le g)
      rw [Finset.sum_add_distrib, hbExt_sum, c.sum_eq] at hadd
      omega⟩
    refine Finset.mem_image.mpr ⟨(c₁, c₂), Finset.mem_univ _, ?_⟩
    ext g
    exact Nat.add_sub_of_le (hbExt_le g)
  calc (Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card (WeakComp G.card t × WeakComp M (r - t)) := Finset.card_univ

/-- Exact falling-ratio bound:
`C(r - t + M - 1, r - t) / C(r + M - 1, r) ≤ (r / (r + M - 1))^t` for `1 ≤ M`, `t ≤ r`. -/
theorem choose_shift_ratio_le_pow {M r t : ℕ} (hM : 1 ≤ M) (ht : t ≤ r) :
    (Nat.choose (r - t + M - 1) (r - t) : ℝ) / (Nat.choose (r + M - 1) r : ℝ) ≤
      ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ t := by
  induction t with
  | zero =>
    have hpos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
    simp [div_self hpos.ne']
  | succ t ih =>
    have hstep_nat :
        (r - t + M - 1) * Nat.choose (r - (t + 1) + M - 1) (r - (t + 1)) =
          (r - t) * Nat.choose (r - t + M - 1) (r - t) := by
      have h1 := choose_step (r - (t + 1) + M - 1) (r - (t + 1)) (by omega)
      rw [show r - (t + 1) + M - 1 + 1 = r - t + M - 1 by omega,
        show r - (t + 1) + 1 = r - t by omega] at h1
      exact h1
    have hstep_R :
        ((r - t + M - 1 : ℕ) : ℝ) * (Nat.choose (r - (t + 1) + M - 1) (r - (t + 1)) : ℝ) =
          ((r - t : ℕ) : ℝ) * (Nat.choose (r - t + M - 1) (r - t) : ℝ) := by
      exact_mod_cast hstep_nat
    have hden_pos : (0 : ℝ) < ((r - t + M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < r - t + M - 1)
    have hN_pos : (0 : ℝ) < ((r + M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < r + M - 1)
    have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
    have hfrac : ((r - t : ℕ) : ℝ) / ((r - t + M - 1 : ℕ) : ℝ) ≤
        (r : ℝ) / ((r + M - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hN_pos]
      have hnat : (r - t) * (r + M - 1) ≤ r * (r - t + M - 1) := by
        have h1 : r = (r - t) + t := by omega
        have h2 : r + M - 1 = (r - t + M - 1) + t := by omega
        have h3 : r - t ≤ r - t + M - 1 := by omega
        nlinarith
      exact_mod_cast hnat
    have hratio : (Nat.choose (r - (t + 1) + M - 1) (r - (t + 1)) : ℝ) /
        (Nat.choose (r + M - 1) r : ℝ) =
        (((r - t : ℕ) : ℝ) / ((r - t + M - 1 : ℕ) : ℝ)) *
        ((Nat.choose (r - t + M - 1) (r - t) : ℝ) / (Nat.choose (r + M - 1) r : ℝ)) := by
      field_simp [hden_pos.ne', hC_pos.ne']
      linarith
    rw [hratio, pow_succ']
    exact mul_le_mul hfrac (ih (by omega)) (by positivity) (by positivity)

/-- **Stars-and-Bars Tail Bound (Probability Form)**:
`Pr_{c ∈ WeakComp M r}(∑_{g ∈ G} c g ≥ t) ≤ C(t + |G| - 1, t) * (r / (r + M - 1))^t`. -/
theorem weakComp_subset_ge_prob_le {M r t : ℕ} (hM : 1 ≤ M) (G : Finset (Fin M))
    (hG : 1 ≤ G.card) (ht : t ≤ r) :
    ((Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g).card : ℝ) /
      (Fintype.card (WeakComp M r) : ℝ) ≤
      (Nat.choose (t + G.card - 1) t : ℝ) * ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ t := by
  rw [card_weakComp M r hM]
  have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  have h1 : ((Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g).card : ℝ) ≤
      (Nat.choose (t + G.card - 1) t : ℝ) * (Nat.choose (r - t + M - 1) (r - t) : ℝ) := by
    exact_mod_cast card_weakComp_subset_ge_le hM G hG ht
  calc ((Finset.univ.filter fun c : WeakComp M r => t ≤ ∑ g ∈ G, c.val g).card : ℝ) /
        (Nat.choose (r + M - 1) r : ℝ)
      ≤ ((Nat.choose (t + G.card - 1) t : ℝ) * (Nat.choose (r - t + M - 1) (r - t) : ℝ)) /
        (Nat.choose (r + M - 1) r : ℝ) := div_le_div_of_nonneg_right h1 hC_pos.le
    _ = (Nat.choose (t + G.card - 1) t : ℝ) *
        ((Nat.choose (r - t + M - 1) (r - t) : ℝ) / (Nat.choose (r + M - 1) r : ℝ)) := by ring
    _ ≤ (Nat.choose (t + G.card - 1) t : ℝ) * ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_left (choose_shift_ratio_le_pow hM ht) (by positivity)

/-- Stirling-free elementary binomial bound:
`C(t + g - 1, t) ≤ (e * (1 + g / t))^t` for `1 ≤ t`, `1 ≤ g`. -/
theorem choose_add_sub_one_le_exp_pow {t g : ℕ} (ht : 1 ≤ t) (hg : 1 ≤ g) :
    (Nat.choose (t + g - 1) t : ℝ) ≤ (Real.exp 1 * (1 + (g : ℝ) / (t : ℝ))) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h1 : (Nat.choose (t + g - 1) t : ℝ) * (Nat.factorial t : ℝ) ≤ ((t : ℝ) + (g : ℝ)) ^ t := by
    have hnat : Nat.choose (t + g - 1) t * Nat.factorial t ≤ (t + g) ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact le_trans (Nat.descFactorial_le_pow (t + g - 1) t)
        (Nat.pow_le_pow_left (by omega) t)
    exact_mod_cast hnat
  have h2 : (t : ℝ) ^ t / (Nat.factorial t : ℝ) ≤ (Real.exp 1) ^ t := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (t : ℝ) ht_pos.le t
  have hmul : (Nat.choose (t + g - 1) t : ℝ) ≤
      (((t : ℝ) + (g : ℝ)) ^ t / (t : ℝ) ^ t) * ((t : ℝ) ^ t / (Nat.factorial t : ℝ)) := by
    rw [div_mul_div_cancel₀ (pow_pos ht_pos t).ne', le_div_iff₀ hfac_pos]
    exact h1
  have hdiv : ((t : ℝ) + (g : ℝ)) ^ t / (t : ℝ) ^ t = (1 + (g : ℝ) / (t : ℝ)) ^ t := by
    rw [← div_pow, add_div, div_self ht_pos.ne']
  rw [hdiv] at hmul
  calc (Nat.choose (t + g - 1) t : ℝ)
      ≤ (1 + (g : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (Nat.factorial t : ℝ)) := hmul
    _ ≤ (1 + (g : ℝ) / (t : ℝ)) ^ t * (Real.exp 1) ^ t :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (1 + (g : ℝ) / (t : ℝ))) ^ t := by rw [mul_pow, mul_comm]

/-- Pairwise positive-occupancy upper bound on `WeakComp M r`:
For `g₁ ≠ g₂`, `Pr(1 ≤ c g₁ ∧ 1 ≤ c g₂) ≤ (r / (r + M - 1))²`. -/
theorem weakComp_pair_pos_prob_le {M r : ℕ} (hM : 1 ≤ M) {g₁ g₂ : Fin M} (hne : g₁ ≠ g₂) :
    ((Finset.univ.filter fun c : WeakComp M r => 1 ≤ c.val g₁ ∧ 1 ≤ c.val g₂).card : ℝ) /
      (Fintype.card (WeakComp M r) : ℝ) ≤
      ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ 2 := by
  by_cases hr2 : r < 2
  · have hemp :
        (Finset.univ.filter fun c : WeakComp M r => 1 ≤ c.val g₁ ∧ 1 ≤ c.val g₂) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ ⟨h1, h2⟩
      have hsum : c.val g₁ + c.val g₂ ≤ ∑ g : Fin M, c.val g := by
        have hpair : ({g₁, g₂} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := c.val) hpair
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hne] at this
      have := c.sum_eq; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · push Not at hr2
    have hcard : (Finset.univ.filter fun c : WeakComp M r => 1 ≤ c.val g₁ ∧ 1 ≤ c.val g₂).card ≤
        Nat.choose (r - 2 + M - 1) (r - 2) := by
      rw [← card_weakComp M (r - 2) hM, ← Finset.card_univ]
      let f : WeakComp M r → WeakComp M (r - 2) := fun c =>
        if hc : 1 ≤ c.val g₁ ∧ 1 ≤ c.val g₂ then
          ⟨fun g => c.val g - (if g = g₁ then 1 else 0) - (if g = g₂ then 1 else 0), by
            have hsub : ∀ g : Fin M,
                (if g = g₁ then 1 else 0) + (if g = g₂ then 1 else 0) ≤ c.val g := fun g => by
              by_cases h1 : g = g₁
              · subst h1; simpa [hne] using hc.1
              · by_cases h2 : g = g₂
                · subst h2; simpa [h1] using hc.2
                · simp [h1, h2]
            have hsum_add : ∑ g : Fin M,
                ((c.val g - (if g = g₁ then 1 else 0) - (if g = g₂ then 1 else 0)) +
                 ((if g = g₁ then 1 else 0) + (if g = g₂ then 1 else 0))) =
                ∑ g : Fin M, c.val g := Finset.sum_congr rfl fun g _ => by
              have := hsub g; omega
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, c.sum_eq] at hsum_add
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum_add
            omega⟩
        else
          ⟨fun g => if g = g₁ then r - 2 else 0, by simp⟩
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ h => by
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          simp only [f, h1, h2] at h
          ext g
          have hg := congrFun (congrArg WeakComp.val h) g
          by_cases hg1 : g = g₁
          · subst hg1; simp [hne] at hg; omega
          · by_cases hg2 : g = g₂
            · subst hg2; simp [hg1] at hg; omega
            · simpa [hg1, hg2] using hg)
    rw [card_weakComp M r hM]
    have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
    calc ((Finset.univ.filter fun c : WeakComp M r => 1 ≤ c.val g₁ ∧ 1 ≤ c.val g₂).card : ℝ) /
          (Nat.choose (r + M - 1) r : ℝ)
        ≤ (Nat.choose (r - 2 + M - 1) (r - 2) : ℝ) / (Nat.choose (r + M - 1) r : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) hC_pos.le
      _ ≤ ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ 2 := choose_shift_ratio_le_pow hM hr2

/-- **Lemma C Marginal Lower Bound (`L ≥ 1`)**:
For `g₀ ∉ T` with `1 ≤ |T| ≤ L` and `1 + |T| < M`,
`Pr(c g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c g) ≥ c₁ * (r * |T| / (r + M - 1))`,
where `c₁ = (1 - r / (r + M - 1)) / (1 + r * L / (r + M - 1))`. -/
theorem weakComp_gap0_capture_lower {M r L : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r)
    (g₀ : Fin M) (T : Finset (Fin M)) (hg₀ : g₀ ∉ T) (hT_pos : 1 ≤ T.card)
    (hT_le : T.card ≤ L) (hTM : 1 + T.card < M) :
    let N : ℝ := ((r + M - 1 : ℕ) : ℝ)
    let c₁ : ℝ := (1 - (r : ℝ) / N) / (1 + (r : ℝ) * (L : ℝ) / N)
    c₁ * ((r : ℝ) * (T.card : ℝ) / N) ≤
      ((Finset.univ.filter fun c : WeakComp M r => c.val g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c.val g).card : ℝ) /
        (Fintype.card (WeakComp M r) : ℝ) := by
  intro N c₁
  have hcard_eq :
      (Finset.univ.filter fun c : WeakComp M r => c.val g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c.val g).card +
      (Finset.univ.filter fun c : WeakComp M r => ∀ g ∈ insert g₀ T, c.val g = 0).card =
      (Finset.univ.filter fun c : WeakComp M r => ∀ g ∈ ({g₀} : Finset (Fin M)),
         c.val g = 0).card :=
    by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨h0, _⟩ | hall) g rfl
        · exact h0
        · exact hall g (Or.inl rfl)
      · intro h0
        have hg0 : c.val g₀ = 0 := h0 g₀ rfl
        by_cases hex : ∃ g ∈ T, 1 ≤ c.val g
        · exact Or.inl ⟨hg0, hex⟩
        · push Not at hex
          refine Or.inr fun g hg => ?_
          rcases hg with rfl | hgT
          · exact hg0
          · have := hex g hgT; omega
    · rw [Finset.disjoint_left]
      intro c h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, g, hgT, hge⟩
      have := (Finset.mem_filter.mp h2).2 g (Finset.mem_insert_of_mem hgT)
      omega
  have hc1 := card_weakComp_zero_on (r := r) ({g₀} : Finset (Fin M)) (by simp; omega)
  have hc2 := card_weakComp_zero_on (r := r) (insert g₀ T)
    (by rw [Finset.card_insert_of_notMem hg₀]; omega)
  simp only [Finset.card_singleton] at hc1
  rw [Finset.card_insert_of_notMem hg₀] at hc2
  rw [hc1, hc2] at hcard_eq
  have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  have hC1_pos : (0 : ℝ) < (Nat.choose (r + (M - 1) - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + (M - 1) - 1)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < r + M - 1)
  have hf1 : (Nat.choose (r + (M - 1) - 1) r : ℝ) / (Nat.choose (r + M - 1) r : ℝ) =
      1 - (r : ℝ) / N := by
    have hnat : (M - 1) * Nat.choose (r + M - 1) r =
        (r + M - 1) * Nat.choose (r + (M - 1) - 1) r := by
      have hsym1 : Nat.choose (r + M - 1) r = Nat.choose (r + M - 1) (M - 1) := by
        rw [← Nat.choose_symm (by omega : r ≤ r + M - 1), show r + M - 1 - r = M - 1 by omega]
      have hsym2 : Nat.choose (r + (M - 1) - 1) r = Nat.choose (r + (M - 1) - 1) (M - 2) := by
        rw [← Nat.choose_symm (by omega : r ≤ r + (M - 1) - 1),
          show r + (M - 1) - 1 - r = M - 2 by omega]
      rw [hsym1, hsym2]
      have hmul := choose_step (r + (M - 1) - 1) (M - 2) (by omega)
      rw [show r + (M - 1) - 1 + 1 = r + M - 1 by omega, show M - 2 + 1 = M - 1 by omega] at hmul
      exact hmul.symm
    have hR : ((M - 1 : ℕ) : ℝ) * (Nat.choose (r + M - 1) r : ℝ) =
        N * (Nat.choose (r + (M - 1) - 1) r : ℝ) := by dsimp only [N]; exact_mod_cast hnat
    have hM1 : ((M - 1 : ℕ) : ℝ) = N - (r : ℝ) := by
      dsimp only [N]; rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ r + M)]
      push_cast; ring
    rw [hM1] at hR
    field_simp [hN_pos.ne', hC_pos.ne']; linarith
  have hratio_exp :
      (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) / (Nat.choose (r + (M - 1) - 1) r : ℝ) ≤
        Real.exp (-((r : ℝ) * (T.card : ℝ) / N)) := by
    have hpow : ∀ k : ℕ, k ≤ r →
        (Nat.choose (k + (M - (T.card + 1)) - 1) k : ℝ) / (Nat.choose (k + (M - 1) - 1) k : ℝ) ≤
          (1 - (T.card : ℝ) / N) ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep_num : (k + 1) * Nat.choose (k + 1 + (M - (T.card + 1)) - 1) (k + 1) =
            (k + (M - (T.card + 1))) * Nat.choose (k + (M - (T.card + 1)) - 1) k := by
          have := choose_step (k + (M - (T.card + 1)) - 1) k (by omega)
          rw [show k + (M - (T.card + 1)) - 1 + 1 = k + (M - (T.card + 1)) by omega] at this
          rw [show k + 1 + (M - (T.card + 1)) - 1 = k + (M - (T.card + 1)) by omega]
          exact this.symm
        have hstep_den : (k + 1) * Nat.choose (k + 1 + (M - 1) - 1) (k + 1) =
            (k + (M - 1)) * Nat.choose (k + (M - 1) - 1) k := by
          have := choose_step (k + (M - 1) - 1) k (by omega)
          rw [show k + (M - 1) - 1 + 1 = k + (M - 1) by omega] at this
          rw [show k + 1 + (M - 1) - 1 = k + (M - 1) by omega]
          exact this.symm
        have hnum_R :
            ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + (M - (T.card + 1)) - 1) (k + 1) : ℝ) =
            ((k + (M - (T.card + 1)) : ℕ) : ℝ) *
              (Nat.choose (k + (M - (T.card + 1)) - 1) k : ℝ) := by exact_mod_cast hstep_num
        have hden_R :
            ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + (M - 1) - 1) (k + 1) : ℝ) =
            ((k + (M - 1) : ℕ) : ℝ) * (Nat.choose (k + (M - 1) - 1) k : ℝ) := by
          exact_mod_cast hstep_den
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hD_pos : (0 : ℝ) < ((k + (M - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < k + (M - 1))
        have hCk_pos : (0 : ℝ) < (Nat.choose (k + (M - 1) - 1) k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k ≤ k + (M - 1) - 1)
        have hrat_eq :
            (Nat.choose (k + 1 + (M - (T.card + 1)) - 1) (k + 1) : ℝ) /
              (Nat.choose (k + 1 + (M - 1) - 1) (k + 1) : ℝ) =
            (((k + (M - (T.card + 1)) : ℕ) : ℝ) / ((k + (M - 1) : ℕ) : ℝ)) *
            ((Nat.choose (k + (M - (T.card + 1)) - 1) k : ℝ) /
              (Nat.choose (k + (M - 1) - 1) k : ℝ)) := by
          have h1 : (Nat.choose (k + 1 + (M - (T.card + 1)) - 1) (k + 1) : ℝ) =
              ((k + (M - (T.card + 1)) : ℕ) : ℝ) *
              (Nat.choose (k + (M - (T.card + 1)) - 1) k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            field_simp [hk1_pos.ne']; linarith
          have h2 : (Nat.choose (k + 1 + (M - 1) - 1) (k + 1) : ℝ) =
              ((k + (M - 1) : ℕ) : ℝ) *
              (Nat.choose (k + (M - 1) - 1) k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            field_simp [hk1_pos.ne']; linarith
          rw [h1, h2]; field_simp [hk1_pos.ne', hD_pos.ne', hCk_pos.ne']
        have hfac_le : ((k + (M - (T.card + 1)) : ℕ) : ℝ) / ((k + (M - 1) : ℕ) : ℝ) ≤
            1 - (T.card : ℝ) / N := by
          have hsub : ((k + (M - (T.card + 1)) : ℕ) : ℝ) =
              ((k + (M - 1) : ℕ) : ℝ) - (T.card : ℝ) := by
            have hnat : k + (M - (T.card + 1)) + T.card = k + (M - 1) := by omega
            have : ((k + (M - (T.card + 1)) : ℕ) : ℝ) + (T.card : ℝ) =
                ((k + (M - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h1 : ((k + (M - (T.card + 1)) : ℕ) : ℝ) / ((k + (M - 1) : ℕ) : ℝ) =
              1 - (T.card : ℝ) / ((k + (M - 1) : ℕ) : ℝ) := by
            rw [hsub, sub_div, div_self hD_pos.ne']
          rw [h1]
          have hDN : ((k + (M - 1) : ℕ) : ℝ) ≤ N := by
            dsimp only [N]; exact_mod_cast (by omega : k + (M - 1) ≤ r + M - 1)
          have hdiv_ge : (T.card : ℝ) / N ≤ (T.card : ℝ) / ((k + (M - 1) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hD_pos hDN
          linarith
        have hnonneg : 0 ≤ 1 - (T.card : ℝ) / N := by
          have : (T.card : ℝ) ≤ N := by
            dsimp only [N]; exact_mod_cast (by omega : T.card ≤ r + M - 1)
          rw [sub_nonneg, div_le_one hN_pos]; exact this
        rw [hrat_eq, pow_succ']
        exact mul_le_mul hfac_le (ih (by omega)) (by positivity) hnonneg
    have hnonneg : 0 ≤ 1 - (T.card : ℝ) / N := by
      have : (T.card : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : T.card ≤ r + M - 1)
      rw [sub_nonneg, div_le_one hN_pos]; exact this
    have hexp1 : 1 - (T.card : ℝ) / N ≤ Real.exp (-((T.card : ℝ) / N)) := by
      have := Real.add_one_le_exp (-((T.card : ℝ) / N)); linarith
    calc (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) / (Nat.choose (r + (M - 1) - 1) r : ℝ)
        ≤ (1 - (T.card : ℝ) / N) ^ r := hpow r le_rfl
      _ ≤ (Real.exp (-((T.card : ℝ) / N))) ^ r := pow_le_pow_left₀ hnonneg hexp1 r
      _ = Real.exp (-((r : ℝ) * (T.card : ℝ) / N)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  let u : ℝ := (r : ℝ) * (T.card : ℝ) / N
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hexp_inv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have h1sub : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    have : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [show (1 + u) ≠ 0 by linarith]; ring
    linarith
  have hden_le : 1 + u ≤ 1 + (r : ℝ) * (L : ℝ) / N := by
    dsimp only [u]
    have hTL : (T.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hT_le
    have : (r : ℝ) * (T.card : ℝ) / N ≤ (r : ℝ) * (L : ℝ) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTL (by positivity)) hN_pos.le
    linarith
  have hprob_eq :
      ((Finset.univ.filter fun c : WeakComp M r => c.val g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c.val g).card : ℝ) /
        (Fintype.card (WeakComp M r) : ℝ) =
      (1 - (r : ℝ) / N) *
        (1 - (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) /
          (Nat.choose (r + (M - 1) - 1) r : ℝ)) := by
    rw [card_weakComp M r (by omega)]
    have hcard_R :
        ((Finset.univ.filter fun c : WeakComp M r =>
            c.val g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c.val g).card : ℝ) =
        (Nat.choose (r + (M - 1) - 1) r : ℝ) -
        (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) := by
      have hR : ((Finset.univ.filter fun c : WeakComp M r =>
            c.val g₀ = 0 ∧ ∃ g ∈ T, 1 ≤ c.val g).card : ℝ) +
          (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) =
          (Nat.choose (r + (M - 1) - 1) r : ℝ) := by exact_mod_cast hcard_eq
      linarith
    rw [hcard_R, ← hf1]
    field_simp [hC_pos.ne', hC1_pos.ne']
  rw [hprob_eq]
  have hf1_nn : 0 ≤ 1 - (r : ℝ) / N := by rw [← hf1]; positivity
  have hstep1 : u / (1 + (r : ℝ) * (L : ℝ) / N) ≤ u / (1 + u) :=
    div_le_div_of_nonneg_left hu_nn (by linarith) hden_le
  have hstep2 : u / (1 + (r : ℝ) * (L : ℝ) / N) ≤
      1 - (Nat.choose (r + (M - (T.card + 1)) - 1) r : ℝ) /
        (Nat.choose (r + (M - 1) - 1) r : ℝ) := by linarith
  have hgoal : c₁ * u = (1 - (r : ℝ) / N) * (u / (1 + (r : ℝ) * (L : ℝ) / N)) := by
    dsimp only [c₁]; ring
  rw [show ((r : ℝ) * (T.card : ℝ) / N) = u from rfl, hgoal]
  exact mul_le_mul_of_nonneg_left hstep2 hf1_nn

/-- **`L = 0` Singleton-`B` Marginal Lower Bound**:
For `2 ≤ M`, `1 ≤ r`, and any `g : Fin M`,
`Pr(c g = 1) ≥ (1 - r / (r + M - 1)) * (r / (r + M - 1))`. -/
theorem weakComp_singleton_lower {M r : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r) (g : Fin M) :
    let N : ℝ := ((r + M - 1 : ℕ) : ℝ)
    (1 - (r : ℝ) / N) * ((r : ℝ) / N) ≤
      ((Finset.univ.filter fun c : WeakComp M r => c.val g = 1).card : ℝ) /
        (Fintype.card (WeakComp M r) : ℝ) := by
  intro N
  let T : Finset (Fin M) := ({g} : Finset (Fin M))ᶜ
  have hT_card : T.card = M - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  let e : Fin (M - 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  have hcard : (Finset.univ.filter fun c : WeakComp M r => c.val g = 1).card =
      Nat.choose (r - 1 + (M - 1) - 1) (r - 1) := by
    rw [← card_weakComp (M - 1) (r - 1) (by omega), ← Finset.card_univ]
    refine Finset.card_bij
      (fun c hc => ⟨fun i => c.val (e i).val, by
        have hsum : ∑ i : Fin (M - 1), c.val (e i).val = ∑ q ∈ T, c.val q := by
          rw [← Finset.sum_coe_sort T c.val]
          exact Fintype.sum_equiv e (fun i => c.val (e i).val) (fun x => c.val x.val) (fun _ => rfl)
        rw [hsum]
        have hsplit := Finset.sum_add_sum_compl ({g} : Finset (Fin M)) c.val
        rw [Finset.sum_singleton, (Finset.mem_filter.mp hc).2, c.sum_eq] at hsplit
        change 1 + ∑ q ∈ T, c.val q = r at hsplit
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ h => by
        ext q
        by_cases hq : q = g
        · subst hq; rw [(Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2]
        · have hqT : q ∈ T := Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hq)
          let i := e.symm ⟨q, hqT⟩
          have hi : (e i).val = q := by simp [i]
          have := congrFun (congrArg WeakComp.val h) i
          simpa [hi] using this)
      (fun ⟨c', hc'⟩ _ => by
        let c : Fin M → ℕ := fun q => if hq : q ∈ T then c' (e.symm ⟨q, hq⟩) else 1
        have hc_sum : ∑ q : Fin M, c q = r := by
          rw [← Finset.sum_add_sum_compl ({g} : Finset (Fin M)) c, Finset.sum_singleton]
          have hg_not : g ∉ T := by simp [T]
          simp only [c, hg_not, ↓reduceDIte]
          change 1 + ∑ q ∈ T, (if hq : q ∈ T then c' (e.symm ⟨q, hq⟩) else 1) = r
          rw [← Finset.sum_coe_sort T]
          have heq : ∑ x : T, (if hq : x.val ∈ T then c' (e.symm ⟨x.val, hq⟩) else 1) =
              ∑ i : Fin (M - 1), c' i :=
            Fintype.sum_equiv e.symm _ c' fun x => by simp [x.property]
          rw [heq, hc']; omega
        refine ⟨⟨c, hc_sum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, T]⟩, ?_⟩
        ext i; simp [c, (e i).property])
  rw [hcard, card_weakComp M r (by omega)]
  have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < r + M - 1)
  have hnat : (r + M - 1) * (r + M - 2) * Nat.choose (r - 1 + (M - 1) - 1) (r - 1) =
      r * (M - 1) * Nat.choose (r + M - 1) r := by
    have h1 := choose_step (r + M - 2) (r - 1) (by omega)
    rw [show r + M - 2 + 1 = r + M - 1 by omega, show r - 1 + 1 = r by omega] at h1
    have h2 : (M - 1) * Nat.choose (r + M - 2) (r - 1) =
        (r + M - 2) * Nat.choose (r - 1 + (M - 1) - 1) (r - 1) := by
      have hs1 : Nat.choose (r + M - 2) (r - 1) = Nat.choose (r + M - 2) (M - 1) := by
        rw [← Nat.choose_symm (by omega : r - 1 ≤ r + M - 2),
          show r + M - 2 - (r - 1) = M - 1 by omega]
      have hs2 : Nat.choose (r - 1 + (M - 1) - 1) (r - 1) =
          Nat.choose (r - 1 + (M - 1) - 1) (M - 2) := by
        rw [← Nat.choose_symm (by omega : r - 1 ≤ r - 1 + (M - 1) - 1),
          show r - 1 + (M - 1) - 1 - (r - 1) = M - 2 by omega]
      rw [hs1, hs2]
      have hm := choose_step (r - 1 + (M - 1) - 1) (M - 2) (by omega)
      rw [show r - 1 + (M - 1) - 1 + 1 = r + M - 2 by omega, show M - 2 + 1 = M - 1 by omega] at hm
      exact hm.symm
    nlinarith
  have hR : N * ((r + M - 2 : ℕ) : ℝ) * (Nat.choose (r - 1 + (M - 1) - 1) (r - 1) : ℝ) =
      (r : ℝ) * ((M - 1 : ℕ) : ℝ) * (Nat.choose (r + M - 1) r : ℝ) := by
    dsimp only [N]; exact_mod_cast hnat
  have hM1 : ((M - 1 : ℕ) : ℝ) = N - (r : ℝ) := by
    dsimp only [N]; rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ r + M)]
    push_cast; ring
  have hN2_pos : (0 : ℝ) < ((r + M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + M - 2)
  have hN2_le : ((r + M - 2 : ℕ) : ℝ) ≤ N := by
    dsimp only [N]; exact_mod_cast (by omega : r + M - 2 ≤ r + M - 1)
  have hprob : (Nat.choose (r - 1 + (M - 1) - 1) (r - 1) : ℝ) / (Nat.choose (r + M - 1) r : ℝ) =
      ((r : ℝ) / N) * ((N - (r : ℝ)) / ((r + M - 2 : ℕ) : ℝ)) := by
    rw [hM1] at hR
    field_simp [hN_pos.ne', hN2_pos.ne', hC_pos.ne']
    linarith
  rw [hprob]
  have h1 : 1 - (r : ℝ) / N = (N - (r : ℝ)) / N := by field_simp [hN_pos.ne']
  rw [h1, mul_comm ((N - (r : ℝ)) / N)]
  have hNr_nn : 0 ≤ N - (r : ℝ) := by rw [← hM1]; positivity
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNr_nn hN2_pos hN2_le) (by positivity)

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := fun x => by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show ∑ x ∈ s, 2 * f x = 2 * ∑ x ∈ s, f x from (Finset.mul_sum s f 2).symm]
    ring
  linarith

/-- **Paley-Zygmund / Cauchy-Schwarz Union Lower Bound**:
For a family `E : Fin k → Finset Ω` over a nonempty finite type `Ω`, if
`c₁ * S ≤ (∑ j, |E j|) / |Ω|` and `(∑ j, ∑ j' ≠ j, |E j ∩ E j'|) / |Ω| ≤ S²` with `0 < c₁`,
`0 ≤ S ≤ B`, then `|⋃ j, E j| / |Ω| ≥ (c₁² / (c₁ + B)) * S`. -/
theorem paley_zygmund_union_lower {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω) {k : ℕ} (E : Fin k → Finset Ω)
    {c₁ S B : ℝ} (hc₁ : 0 < c₁) (hS0 : 0 ≤ S) (hSB : S ≤ B)
    (hfirst : c₁ * S ≤ (∑ j : Fin k, ((E j).card : ℝ)) / (Fintype.card Ω : ℝ))
    (hpair : (∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, ((E j ∩ E j').card : ℝ)) /
      (Fintype.card Ω : ℝ) ≤ S ^ 2) :
    (c₁ ^ 2 / (c₁ + B)) * S ≤
      ((Finset.univ.biUnion E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  by_cases hS : S = 0
  · subst hS; simp only [mul_zero]; positivity
  have hS_pos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  let U : Finset Ω := Finset.univ.biUnion E
  let F : Ω → ℝ := fun ω => ((Finset.univ.filter fun j : Fin k => ω ∈ E j).card : ℝ)
  have hsum1 : ∑ ω ∈ U, F ω = ∑ j : Fin k, ((E j).card : ℝ) := by
    have hfull : ∑ ω : Ω, F ω = ∑ j : Fin k, ((E j).card : ℝ) := by
      simp only [F, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_ite_mem]
    rw [← hfull]
    refine Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_
    have h0 : Finset.univ.filter (fun j : Fin k => ω ∈ E j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hmem
      exact hω (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    simp [F, h0]
  have hsum2 : ∑ ω ∈ U, (F ω) ^ 2 =
      (∑ j : Fin k, ((E j).card : ℝ)) +
      (∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, ((E j ∩ E j').card : ℝ)) := by
    have hfull : ∑ ω : Ω, (F ω) ^ 2 =
        ∑ j : Fin k, ∑ j' : Fin k, ((E j ∩ E j').card : ℝ) := by
      have hsq : ∀ ω : Ω, (F ω) ^ 2 =
          ∑ j : Fin k, ∑ j' : Fin k, (if ω ∈ E j ∩ E j' then (1 : ℝ) else 0) := fun ω => by
        simp only [F, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        by_cases h1 : ω ∈ E j <;> by_cases h2 : ω ∈ E j' <;> simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hfil : Finset.univ.filter (fun ω : Ω => ω ∈ E j ∩ E j') = E j ∩ E j' := by
        ext ω; simp
      rw [Finset.sum_boole, hfil]
    have hsub_eq : ∑ ω ∈ U, (F ω) ^ 2 = ∑ ω : Ω, (F ω) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ U) fun ω _ hω => ?_
      have h0 : Finset.univ.filter (fun j : Fin k => ω ∈ E j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hmem
        exact hω (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
      simp [F, h0]
    rw [hsub_eq, hfull, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j' => ((E j ∩ E j').card : ℝ)) (Finset.mem_univ j),
      Finset.inter_self]
  have hcs := sq_sum_le_card_mul_sum_sq U F
  let μ : ℝ := (∑ j : Fin k, ((E j).card : ℝ)) / (Fintype.card Ω : ℝ)
  let p : ℝ := (U.card : ℝ) / (Fintype.card Ω : ℝ)
  have hμ_ge : c₁ * S ≤ μ := hfirst
  have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hc₁ hS_pos) hμ_ge
  have hcs_prob : μ ^ 2 ≤ p * (μ + S ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (Fintype.card Ω : ℝ))
    have hl : (∑ ω ∈ U, F ω) ^ 2 / (Fintype.card Ω : ℝ) ^ 2 = μ ^ 2 := by
      rw [hsum1, div_pow]
    have hr : (U.card : ℝ) * (∑ ω ∈ U, (F ω) ^ 2) / (Fintype.card Ω : ℝ) ^ 2 =
        p * (μ + (∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, ((E j ∩ E j').card : ℝ)) /
          (Fintype.card Ω : ℝ)) := by
      rw [hsum2]; dsimp only [p, μ]; rw [← add_div, div_mul_div_comm, sq]
    rw [hl, hr] at hdiv
    have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
    calc μ ^ 2
        ≤ p * (μ + (∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, ((E j ∩ E j').card : ℝ)) /
            (Fintype.card Ω : ℝ)) := hdiv
      _ ≤ p * (μ + S ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hp_nn
  have hS_le_μ : S ^ 2 ≤ μ ^ 2 / c₁ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc₁)]
    have : (c₁ * S) ^ 2 ≤ μ ^ 2 := sq_le_sq' (by nlinarith) hμ_ge
    nlinarith
  have hcs2 : μ ^ 2 ≤ p * (μ + μ ^ 2 / c₁ ^ 2) :=
    le_trans hcs_prob (mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg (Nat.cast_nonneg _) hΩ_pos.le))
  have hden_pos : 0 < c₁ ^ 2 + μ := add_pos (sq_pos_of_pos hc₁) hμ_pos
  have hp_ge_μ : c₁ ^ 2 * μ / (c₁ ^ 2 + μ) ≤ p := by
    rw [div_le_iff₀ hden_pos]
    have hmul : μ * (c₁ ^ 2 + μ) = c₁ ^ 2 * (μ + μ ^ 2 / c₁ ^ 2) := by
      symm; rw [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hc₁).ne']; ring
    have h1 : c₁ ^ 2 * μ ^ 2 ≤ p * (μ * (c₁ ^ 2 + μ)) := by
      rw [hmul]; nlinarith [sq_pos_of_pos hc₁]
    nlinarith
  have hmono : c₁ ^ 2 * (c₁ * S) / (c₁ ^ 2 + c₁ * S) ≤ c₁ ^ 2 * μ / (c₁ ^ 2 + μ) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hc4 : 0 < c₁ ^ 4 := pow_pos hc₁ 4; nlinarith
  have hsimp : c₁ ^ 2 * (c₁ * S) / (c₁ ^ 2 + c₁ * S) = (c₁ ^ 2 / (c₁ + S)) * S := by
    field_simp [hc₁.ne', show c₁ + S ≠ 0 by linarith]
  have hSB_le : (c₁ ^ 2 / (c₁ + B)) * S ≤ (c₁ ^ 2 / (c₁ + S)) * S :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg c₁) (by linarith) (by linarith)) hS0
  linarith

/-- **Truncated-Run Expectation Lower Bound (Lemma C, Step 4)**:
For `1 ≤ d`, `1 ≤ m`, `1 ≤ L ≤ m`,
`∑_{c ∈ WeakComp d m} ∑_j min(c j, L) ≥ |WeakComp d m| * d * L
  * (1 - (d - 1)(L + 1) / (2(m + d - L)))`. -/
theorem weakComp_sum_min_lower {d m L : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hL1 : 1 ≤ L) (hLm : L ≤ m) :
    (Fintype.card (WeakComp d m) : ℝ) * (d : ℝ) * (L : ℝ) *
      (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) ≤
      ∑ c : WeakComp d m, ∑ j : Fin d, ((min (c.val j) L : ℕ) : ℝ) := by
  have hmdL_pos : (0 : ℝ) < (m : ℝ) + (d : ℝ) - (L : ℝ) := by
    have : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLm
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hC_pos : (0 : ℝ) < (Nat.choose (m + d - 1) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + d - 1)
  have htail_card : ∀ (j : Fin d) (t : ℕ), t ≤ m →
      (Finset.univ.filter fun c : WeakComp d m => t ≤ c.val j).card =
        Nat.choose (m - t + d - 1) (m - t) := fun j t ht => by
    rw [← card_weakComp d (m - t) hd, ← Finset.card_univ]
    refine Finset.card_bij
      (fun c hc => ⟨fun q => if q = j then c.val j - t else c.val q, by
        have hj : t ≤ c.val j := (Finset.mem_filter.mp hc).2
        have hsum : ∑ q : Fin d, (if q = j then c.val j - t else c.val q) + t =
            ∑ q : Fin d, c.val q := by
          rw [← Finset.add_sum_erase Finset.univ (fun q => if q = j then c.val j - t else c.val q)
            (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ c.val (Finset.mem_univ j)]
          have hrest : ∑ q ∈ Finset.univ.erase j, (if q = j then c.val j - t else c.val q) =
              ∑ q ∈ Finset.univ.erase j, c.val q :=
            Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_erase.mp hq).1]
          simp only [↓reduceIte, hrest]; omega
        rw [c.sum_eq] at hsum; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ h => by
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        ext q
        have hq := congrFun (congrArg WeakComp.val h) q
        dsimp only at hq
        by_cases hqj : q = j
        · subst hqj; simp at hq; omega
        · simpa [hqj] using hq)
      (fun ⟨c', hc'⟩ _ => by
        refine ⟨⟨fun q => if q = j then c' j + t else c' q, by
          rw [← Finset.add_sum_erase Finset.univ (fun q => if q = j then c' j + t else c' q)
            (Finset.mem_univ j)]
          have hrest : ∑ q ∈ Finset.univ.erase j, (if q = j then c' j + t else c' q) =
              ∑ q ∈ Finset.univ.erase j, c' q :=
            Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_erase.mp hq).1]
          have hsum' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ j)
          rw [hc'] at hsum'
          simp only [↓reduceIte, hrest]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext q; by_cases hqj : q = j <;> simp [hqj])
  have htail_ratio : ∀ t : ℕ, t ≤ L →
      1 - (t : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ)) ≤
        (Nat.choose (m - t + d - 1) (m - t) : ℝ) / (Nat.choose (m + d - 1) m : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp [div_self hC_pos.ne']
    | succ t ih =>
      intro htL
      have hstep_nat : (m - t + d - 1) * Nat.choose (m - (t + 1) + d - 1) (m - (t + 1)) =
          (m - t) * Nat.choose (m - t + d - 1) (m - t) := by
        have h1 := choose_step (m - (t + 1) + d - 1) (m - (t + 1)) (by omega)
        rw [show m - (t + 1) + d - 1 + 1 = m - t + d - 1 by omega,
          show m - (t + 1) + 1 = m - t by omega] at h1
        exact h1
      have hstep_R : ((m - t + d - 1 : ℕ) : ℝ) *
          (Nat.choose (m - (t + 1) + d - 1) (m - (t + 1)) : ℝ) =
          ((m - t : ℕ) : ℝ) * (Nat.choose (m - t + d - 1) (m - t) : ℝ) := by
        exact_mod_cast hstep_nat
      have hden_pos : (0 : ℝ) < ((m - t + d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - t + d - 1)
      have hrat_eq : (Nat.choose (m - (t + 1) + d - 1) (m - (t + 1)) : ℝ) /
          (Nat.choose (m + d - 1) m : ℝ) =
          (((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ)) *
          ((Nat.choose (m - t + d - 1) (m - t) : ℝ) / (Nat.choose (m + d - 1) m : ℝ)) := by
        field_simp [hden_pos.ne', hC_pos.ne']; linarith
      have hfac_ge : 1 - ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ)) ≤
          ((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ) := by
        have hsub : ((m - t : ℕ) : ℝ) = ((m - t + d - 1 : ℕ) : ℝ) - ((d : ℝ) - 1) := by
          have : (m - t) + (d - 1) = m - t + d - 1 := by omega
          have hR : ((m - t : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) = ((m - t + d - 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub hd] at hR; simp at hR; linarith
        have h1 : ((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ) =
            1 - ((d : ℝ) - 1) / ((m - t + d - 1 : ℕ) : ℝ) := by
          rw [hsub, sub_div, div_self hden_pos.ne']
        rw [h1]
        have hD_ge : (m : ℝ) + (d : ℝ) - (L : ℝ) ≤ ((m - t + d - 1 : ℕ) : ℝ) := by
          have : m + d - L ≤ m - t + d - 1 := by omega
          have hR : ((m + d - L : ℕ) : ℝ) ≤ ((m - t + d - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : L ≤ m + d)] at hR; push_cast at hR; linarith
        have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have := div_le_div_of_nonneg_left hd1_nn hmdL_pos hD_ge
        linarith
      have hprev := ih (by omega)
      have hprev_nn : 0 ≤ (Nat.choose (m - t + d - 1) (m - t) : ℝ) /
          (Nat.choose (m + d - 1) m : ℝ) := by positivity
      have hfac_nn : 0 ≤ ((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ) := by positivity
      rw [hrat_eq]
      let x : ℝ := ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ))
      have hx_nn : 0 ≤ x := by
        dsimp only [x]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact div_nonneg (by linarith) hmdL_pos.le
      have h1x_le : 1 - x ≤ ((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ) := hfac_ge
      have htx_le : 1 - (t : ℝ) * x ≤
          (Nat.choose (m - t + d - 1) (m - t) : ℝ) / (Nat.choose (m + d - 1) m : ℝ) := by
        convert hprev using 1; dsimp only [x]; ring
      have htarget : 1 - ((t + 1 : ℕ) : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ)) =
          1 - ((t : ℝ) + 1) * x := by dsimp only [x]; push_cast; ring
      rw [htarget]
      by_cases hneg : 1 - (t : ℝ) * x ≤ 0
      · have : 1 - ((t : ℝ) + 1) * x ≤ 0 := by nlinarith
        exact le_trans this (mul_nonneg hfac_nn hprev_nn)
      · push Not at hneg
        have h1 : (1 - x) * (1 - (t : ℝ) * x) ≤
            (((m - t : ℕ) : ℝ) / ((m - t + d - 1 : ℕ) : ℝ)) *
            ((Nat.choose (m - t + d - 1) (m - t) : ℝ) / (Nat.choose (m + d - 1) m : ℝ)) := by
          by_cases h1x : 1 - x ≤ 0
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1x hneg.le)
              (mul_nonneg hfac_nn hprev_nn)
          · push Not at h1x
            exact mul_le_mul h1x_le htx_le hneg.le hfac_nn
        have h2 : 1 - ((t : ℝ) + 1) * x ≤ (1 - x) * (1 - (t : ℝ) * x) := by
          have : (1 - x) * (1 - (t : ℝ) * x) - (1 - ((t : ℝ) + 1) * x) = (t : ℝ) * x ^ 2 := by
            ring
          nlinarith [sq_nonneg x]
        linarith
  rw [Finset.sum_comm]
  have hj_bound : ∀ j : Fin d,
      (Fintype.card (WeakComp d m) : ℝ) * (L : ℝ) *
        (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) ≤
        ∑ c : WeakComp d m, ((min (c.val j) L : ℕ) : ℝ) := fun j => by
    have hmin_eq : ∀ c : WeakComp d m, ((min (c.val j) L : ℕ) : ℝ) =
        ∑ t ∈ Finset.Icc 1 L, (if t ≤ c.val j then (1 : ℝ) else 0) := fun c => by
      have hnat : min (c.val j) L = ((Finset.Icc 1 L).filter fun t => t ≤ c.val j).card := by
        have heq : (Finset.Icc 1 L).filter (fun t => t ≤ c.val j) =
            Finset.Icc 1 (min (c.val j) L) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
        rw [heq, Nat.card_Icc]; omega
      rw [hnat, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    simp_rw [hmin_eq]
    rw [Finset.sum_comm]
    have hsum_t : ∑ t ∈ Finset.Icc 1 L, ∑ c : WeakComp d m, (if t ≤ c.val j then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.Icc 1 L, (Nat.choose (m - t + d - 1) (m - t) : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htL : t ≤ L := (Finset.mem_Icc.mp ht).2
      rw [← htail_card j t (le_trans htL hLm), Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hsum_t, card_weakComp d m hd]
    have hlow : ∑ t ∈ Finset.Icc 1 L,
        (Nat.choose (m + d - 1) m : ℝ) *
          (1 - (t : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ))) ≤
        ∑ t ∈ Finset.Icc 1 L, (Nat.choose (m - t + d - 1) (m - t) : ℝ) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have h := htail_ratio t (Finset.mem_Icc.mp ht).2
      rwa [le_div_iff₀ hC_pos, mul_comm] at h
    have heval : ∑ t ∈ Finset.Icc 1 L,
        (Nat.choose (m + d - 1) m : ℝ) *
          (1 - (t : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ))) =
        (Nat.choose (m + d - 1) m : ℝ) * (L : ℝ) *
          (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one]
      have hsum_id : ∑ t ∈ Finset.Icc 1 L, (t : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
        have hnat : ∀ k : ℕ, 2 * ∑ t ∈ Finset.Icc 1 k, t = k * (k + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), mul_add, ihk]; ring
        have hR : (2 : ℝ) * ∑ t ∈ Finset.Icc 1 L, (t : ℝ) = (L : ℝ) * ((L : ℝ) + 1) := by
          have := hnat L
          have hcast : ((2 * ∑ t ∈ Finset.Icc 1 L, t : ℕ) : ℝ) = ((L * (L + 1) : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hcast; exact hcast
        linarith
      have hpull : ∑ t ∈ Finset.Icc 1 L, (t : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ)) =
          (∑ t ∈ Finset.Icc 1 L, (t : ℝ)) * (((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - (L : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [hpull, hsum_id]
      field_simp [hmdL_pos.ne']
    linarith
  calc (Fintype.card (WeakComp d m) : ℝ) * (d : ℝ) * (L : ℝ) *
        (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))
      = ∑ _j : Fin d, (Fintype.card (WeakComp d m) : ℝ) * (L : ℝ) *
          (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ j : Fin d, ∑ c : WeakComp d m, ((min (c.val j) L : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ => hj_bound j

end GiantStepCombinatorics

end Rwd
