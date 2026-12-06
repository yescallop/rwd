/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth
public import Rwd.LowDepth

/-!
# Disjoint-Triple Bound and Core/Tail Angular Partition

This module formalizes the disjoint-triple probability bound and the `k = d + 2 t` core/tail
slope partition for the angular alternative in the two-thirds proof:

1. **Disjoint-triple bound (`StepList.treatProb_le_exp_badTriples`,
   `StepList.card_badTriples_le_of_treatProb_gt_inv`)**: extracts the direct exponential upper
   bound in terms of the number `B` of strictly origin-enclosing triples from
   `Rwd.HighDepth.sum_two_thirds_pow_badBlockCount_le`, yielding `B ≤ 3 n^2 log n` whenever
   `s.treatProb > 1 / n` (`n ≥ 4`).
2. **Core/tail slope partition (`negSlope`, `negRank`, `botTrim`, `topTrim`, `tailSet`,
   `coreSet`)**: for a general-position step list `s : StepList n` (`n ≥ 4`) with `x > 0` on
   `i < d` and `x < 0` on `d ≤ i`, trims the bottom `t` and top `t` negative-`x` steps by slope
   `y / (-x)` into the core (`|coreSet| = d + 2 t`), leaving `|tailSet| = n - d - 2 t ≥ 2`
   middle tail steps whose reversed rays span `cone(b₀, b₁)` in `{x > 0}` with `det2 b₀ b₁ > 0`.
   Proves `|C⁻| ≥ t`, `|C⁺| ≥ t`, and the marked-interval triple-counting bound
   `|J| * t * (n - d - t) ≤ B`, hence `|J| ≤ 3 n^2 log n / (t (n - d - t))` whenever
   `s.treatProb > 1 / n`.
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### Section 1: Disjoint-triple bound on `B` -/

/-- Number of strictly origin-enclosing triples (`IsBadTriple`) in a step list `s : StepList n`. -/
noncomputable def badTripleCount {n : ℕ} (s : StepList n) : ℕ :=
  Nat.card {u : Finset (Fin n) //
    u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u}

/-- **Direct Disjoint-Triple Exponential Bound**: for every `n ≥ 4` and step list `s : StepList n`,
`s.treatProb ≤ exp(-65 * ⌊n / 3⌋ * B / (54 * n * (n - 1) * (n - 2)))`, where `B = s.badTripleCount`.
-/
theorem treatProb_le_exp_badTriples {n : ℕ} (hn : 4 ≤ n) (s : StepList n) :
    s.treatProb ≤ Real.exp
      (-(65 : ℝ) * ((n / 3 : ℕ) : ℝ) * (s.badTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  classical
  let t : ℕ := n / 3
  have ht : 3 * t ≤ n := Nat.mul_div_le n 3
  have h6t_pos : (0 : ℝ) < (6 : ℝ) ^ t := by positivity
  have horbit :
      (6 : ℝ) ^ t * ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        (6 : ℝ) ^ t * ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) := by
    have hcard_G : Fintype.card (Fin t → Equiv.Perm (Fin 3)) = 6 ^ t := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      norm_num
    have hswap :
        (6 ^ t : ℕ) * (Finset.univ.filter s.IsSimpleWalk).card =
          ∑ π : Equiv.Perm (Fin n),
            (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
              s.IsSimpleWalk (π * permBlock ht g)).card := by
      calc
        (6 ^ t : ℕ) * (Finset.univ.filter s.IsSimpleWalk).card
            = ∑ _g : Fin t → Equiv.Perm (Fin 3), (Finset.univ.filter s.IsSimpleWalk).card := by
              rw [Finset.sum_const, Finset.card_univ, hcard_G, smul_eq_mul]
        _ = ∑ g : Fin t → Equiv.Perm (Fin 3),
              (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                s.IsSimpleWalk (π * permBlock ht g)).card := by
              refine Finset.sum_congr rfl fun g _ => ?_
              symm
              refine Finset.card_bij (fun π _ => π * permBlock ht g)
                (fun π hπ => by simpa using hπ)
                (fun π₁ _ π₂ _ h => mul_right_cancel h)
                (fun σ hσ => ⟨σ * (permBlock ht g)⁻¹, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
                  rwa [mul_assoc, inv_mul_cancel, mul_one], by
                  rw [mul_assoc, inv_mul_cancel, mul_one]⟩)
        _ = ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
              if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ π : Equiv.Perm (Fin n), ∑ g : Fin t → Equiv.Perm (Fin 3),
              if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 := Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
                s.IsSimpleWalk (π * permBlock ht g)).card :=
              Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
    have hswap_real :
        (6 : ℝ) ^ t * ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) =
          ∑ π : Equiv.Perm (Fin n),
            ((Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
              s.IsSimpleWalk (π * permBlock ht g)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswap_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    refine le_trans ?_ (card_block_avoid_le ht s π)
    exact_mod_cast Finset.card_le_card fun g hg => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro r hord
      exact not_isSimpleWalk_of_isBadTripleOrder hn s (π * permBlock ht g) (3 * r.val)
        (by omega) hord hg
  have hcard_le :
      ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
    le_of_mul_le_mul_left horbit h6t_pos
  have hprob_eq :
      s.treatProb = ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ) := by
    simp only [treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hsum_le := sum_two_thirds_pow_badBlockCount_le (by omega) ht s
  rw [hprob_eq, div_le_iff₀ hnfact_pos]
  simpa [badTripleCount, mul_comm] using le_trans hcard_le hsum_le

/-- If `s.treatProb > 1 / n` (`n ≥ 4`), then `s.badTripleCount ≤ 3 * n^2 * log n`. -/
theorem card_badTriples_le_of_treatProb_gt_inv {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (hgt : 1 / (n : ℝ) < s.treatProb) :
    (s.badTripleCount : ℝ) ≤ 3 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hexp := lt_of_lt_of_le hgt (s.treatProb_le_exp_badTriples hn)
  have hinv_eq : 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) := by
    rw [one_div, Real.exp_neg, Real.exp_log hn_pos]
  rw [hinv_eq, Real.exp_lt_exp] at hexp
  have hden_pos : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
  have hlt : 65 * ((n / 3 : ℕ) : ℝ) * (s.badTripleCount : ℝ) /
      (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) < Real.log (n : ℝ) := by
    have hrew : -(65 : ℝ) * ((n / 3 : ℕ) : ℝ) * (s.badTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
      -(65 * ((n / 3 : ℕ) : ℝ) * (s.badTripleCount : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
    rw [hrew] at hexp
    linarith
  rw [div_lt_iff₀ hden_pos] at hlt
  have ht_ge : (n : ℝ) - 2 ≤ 3 * ((n / 3 : ℕ) : ℝ) := by
    have hnat : n ≤ 3 * (n / 3) + 2 := by omega
    have hcast : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hB_nn : (0 : ℝ) ≤ (s.badTripleCount : ℝ) := by positivity
  have h1 : 65 * ((n : ℝ) - 2) * (s.badTripleCount : ℝ) ≤
      3 * (65 * ((n / 3 : ℕ) : ℝ) * (s.badTripleCount : ℝ)) := by
    nlinarith
  have h2 : 65 * ((n : ℝ) - 2) * (s.badTripleCount : ℝ) <
      162 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * Real.log (n : ℝ) := by
    nlinarith
  have h3 : 65 * (s.badTripleCount : ℝ) < 162 * (n : ℝ) * ((n : ℝ) - 1) * Real.log (n : ℝ) := by
    nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h4 : 162 * (n : ℝ) * ((n : ℝ) - 1) * Real.log (n : ℝ) ≤
      195 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have : 162 * (n : ℝ) * ((n : ℝ) - 1) ≤ 195 * (n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hlog_nn
  linarith

/-! ### Section 2: Core/tail slope partition and marked-interval triple bound -/

/-- The slope `y / x` of a step `s.steps i` (monotone in counterclockwise angle on `{x < 0}`). -/
noncomputable def negSlope {n : ℕ} (s : StepList n) (i : Fin n) : ℝ :=
  (s.steps i).2 / (s.steps i).1

/-- The set of negative-`x` step indices `d ≤ i.val`. -/
def negIndices (n d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => d ≤ i.val

/-- The set of positive-`x` step indices `i.val < d`. -/
def posIndices (n d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < d

/-- The number of negative-`x` steps with strictly smaller `negSlope` than `i`. -/
noncomputable def negRank {n : ℕ} (s : StepList n) (d : ℕ) (i : Fin n) : ℕ :=
  letI := Classical.propDecidable
  ((negIndices n d).filter fun j => s.negSlope j < s.negSlope i).card

/-- Bottom `t` negative-`x` steps by `negSlope`. -/
noncomputable def botTrim {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) :=
  (negIndices n d).filter fun i => s.negRank d i < t

/-- Middle `n - d - 2 t` negative-`x` steps (the tail). -/
noncomputable def tailSet {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) :=
  (negIndices n d).filter fun i => t ≤ s.negRank d i ∧ s.negRank d i < (n - d) - t

/-- Top `t` negative-`x` steps by `negSlope`. -/
noncomputable def topTrim {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) :=
  (negIndices n d).filter fun i => (n - d) - t ≤ s.negRank d i

/-- The core step set `posIndices n d ∪ botTrim s d t ∪ topTrim s d t`. -/
noncomputable def coreSet {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) :=
  posIndices n d ∪ s.botTrim d t ∪ s.topTrim d t

lemma card_posIndices {n d : ℕ} (hdn : d ≤ n) : (posIndices n d).card = d := by
  have hbij : (posIndices n d).card = (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma card_negIndices {n d : ℕ} (hdn : d ≤ n) : (negIndices n d).card = n - d := by
  have hdisj : Disjoint (posIndices n d) (negIndices n d) := by
    unfold posIndices negIndices
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : posIndices n d ∪ negIndices n d = Finset.univ := by
    ext i
    simp only [posIndices, negIndices, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_ge i.val d
  have hsum : (posIndices n d).card + (negIndices n d).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_posIndices hdn] at hsum
  omega

/-- Under `IsGeneralPosition` (`n ≥ 3`), `negSlope` is injective on `negIndices n d`. -/
lemma negSlope_injOn {n d : ℕ} (hn : 3 ≤ n) {s : StepList n} (hgp : s.IsGeneralPosition)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    Set.InjOn s.negSlope (negIndices n d : Set (Fin n)) := by
  intro i hi j hj heq
  by_contra hij
  have hxi : (s.steps i).1 < 0 := hdown i (Finset.mem_filter.mp hi).2
  have hxj : (s.steps j).1 < 0 := hdown j (Finset.mem_filter.mp hj).2
  have hdet0 : det2 (s.steps i) (s.steps j) = 0 := by
    simp only [negSlope] at heq
    rw [div_eq_div_iff hxi.ne hxj.ne] at heq
    simp only [det2]
    linarith
  have hne_univ : ({i} : Finset (Fin n)) ∪ {j} ≠ Finset.univ := by
    intro huniv
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hle : (({i} : Finset (Fin n)) ∪ {j}).card ≤ 2 :=
      le_trans (Finset.card_union_le _ _) (by simp)
    omega
  have hdet_ne := hgp.2 {i} {j} (Finset.disjoint_singleton.mpr hij)
    (Finset.singleton_nonempty i) (Finset.singleton_nonempty j) hne_univ
  simp only [Finset.sum_singleton] at hdet_ne
  exact hdet_ne hdet0

/-- `negRank` gives a bijection from `negIndices n d` onto `Finset.range (n - d)` preserving
`negSlope` order. -/
private lemma negRank_bij {n d : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) {s : StepList n}
    (hgp : s.IsGeneralPosition) (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (∀ i ∈ negIndices n d, s.negRank d i < n - d) ∧
    (∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negRank d i < s.negRank d j ↔ s.negSlope i < s.negSlope j) ∧
    (∀ r < n - d, ∃ i ∈ negIndices n d, s.negRank d i = r) := by
  classical
  have hinj := s.negSlope_injOn hn hgp hdown
  have hmono : ∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negSlope i < s.negSlope j → s.negRank d i < s.negRank d j := by
    intro i hi j hj hlt
    unfold negRank
    refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
    · rcases Finset.mem_filter.mp hx with ⟨hxN, hxlt⟩
      exact Finset.mem_filter.mpr ⟨hxN, lt_trans hxlt hlt⟩
    · intro hsub
      have hi_in : i ∈ (negIndices n d).filter fun x => s.negSlope x < s.negSlope j :=
        Finset.mem_filter.mpr ⟨hi, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub hi_in)).2
  have hiff : ∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negRank d i < s.negRank d j ↔ s.negSlope i < s.negSlope j := by
    intro i hi j hj
    refine ⟨fun hr => ?_, hmono i hi j hj⟩
    rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hij : i = j := hinj hi hj heq
      subst hij; exact lt_irrefl _ hr
    · exfalso
      have := hmono j hj i hi hgt
      omega
  have hlt_card : ∀ i ∈ negIndices n d, s.negRank d i < n - d := by
    intro i hi
    rw [← card_negIndices hdn]
    unfold negRank
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub hi)).2
  have hrank_inj : Set.InjOn (s.negRank d) (negIndices n d : Set (Fin n)) := by
    intro i hi j hj heq
    by_contra hij
    rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt | hslope | hgt
    · have := hmono i hi j hj hlt; omega
    · exact hij (hinj hi hj hslope)
    · have := hmono j hj i hi hgt; omega
  have him_eq : (negIndices n d).image (s.negRank d) = Finset.range (n - d) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (hlt_card i hi)
    · rw [Finset.card_image_of_injOn hrank_inj, card_negIndices hdn, Finset.card_range]
  refine ⟨hlt_card, hiff, fun r hr => ?_⟩
  have hmem : r ∈ (negIndices n d).image (s.negRank d) := him_eq.symm ▸ Finset.mem_range.mpr hr
  exact Finset.mem_image.mp hmem

lemma card_botTrim {n d t : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) (ht : t ≤ n - d) {s : StepList n}
    (hgp : s.IsGeneralPosition) (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (s.botTrim d t).card = t := by
  obtain ⟨_, hiff, hsurj⟩ := s.negRank_bij hn hdn hgp hdown
  have hbij : (s.botTrim d t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun i _ => s.negRank d i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hiN := (Finset.mem_filter.mp hi).1
      have hjN := (Finset.mem_filter.mp hj).1
      by_contra hij
      rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt | hslope | hgt
      · have := (hiff i hiN j hjN).mpr hlt; omega
      · exact hij (s.negSlope_injOn hn hgp hdown hiN hjN hslope)
      · have := (hiff j hjN i hiN).mpr hgt; omega
    · intro r hr
      have hrt : r < t := Finset.mem_range.mp hr
      obtain ⟨i, hiN, hir⟩ := hsurj r (by omega)
      exact ⟨i, Finset.mem_filter.mpr ⟨hiN, by omega⟩, hir⟩
  rw [hbij, Finset.card_range]

lemma card_topTrim {n d t : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) (ht : t ≤ n - d) {s : StepList n}
    (hgp : s.IsGeneralPosition) (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (s.topTrim d t).card = t := by
  obtain ⟨hlt, hiff, hsurj⟩ := s.negRank_bij hn hdn hgp hdown
  have hbij : (s.topTrim d t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun i _ => s.negRank d i - (n - d - t)) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiN, hge⟩
      have hlti := hlt i hiN
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj heq
      rcases Finset.mem_filter.mp hi with ⟨hiN, hgei⟩
      rcases Finset.mem_filter.mp hj with ⟨hjN, hgej⟩
      have hreq : s.negRank d i = s.negRank d j := by omega
      by_contra hij
      rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt' | hslope | hgt'
      · have := (hiff i hiN j hjN).mpr hlt'; omega
      · exact hij (s.negSlope_injOn hn hgp hdown hiN hjN hslope)
      · have := (hiff j hjN i hiN).mpr hgt'; omega
    · intro r hr
      have hrt : r < t := Finset.mem_range.mp hr
      obtain ⟨i, hiN, hir⟩ := hsurj (n - d - t + r) (by omega)
      exact ⟨i, Finset.mem_filter.mpr ⟨hiN, by omega⟩, by omega⟩
  rw [hbij, Finset.card_range]

lemma card_coreSet {n d t : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) (h2t : 2 * t ≤ n - d)
    {s : StepList n} (hgp : s.IsGeneralPosition)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (s.coreSet d t).card = d + 2 * t := by
  unfold coreSet
  have hdisj1 : Disjoint (posIndices n d) (s.botTrim d t) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : i.val < d := (Finset.mem_filter.mp hi1).2
    have h2 : d ≤ i.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
    omega
  have hdisj2 : Disjoint (posIndices n d ∪ s.botTrim d t) (s.topTrim d t) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_filter.mp hi2 with ⟨hiN, hge⟩
    rcases Finset.mem_union.mp hi1 with hpos | hbot
    · have h1 : i.val < d := (Finset.mem_filter.mp hpos).2
      have h2 : d ≤ i.val := (Finset.mem_filter.mp hiN).2
      omega
    · have hlt : s.negRank d i < t := (Finset.mem_filter.mp hbot).2
      omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_posIndices hdn, s.card_botTrim hn hdn (by omega) hgp hdown,
    s.card_topTrim hn hdn (by omega) hgp hdown]
  omega

/-- Helper: sign of `det2 (-w_T) w` equals sign of `negSlope w - negSlope w_T` when both
have `x < 0`. -/
private lemma det2_neg_eq_mul_sub_negSlope {n : ℕ} (s : StepList n) {i j : Fin n}
    (hi : (s.steps i).1 < 0) (hj : (s.steps j).1 < 0) :
    det2 (-s.steps i) (s.steps j) =
      (-(s.steps i).1) * (-(s.steps j).1) * (s.negSlope i - s.negSlope j) := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg, negSlope]
  field_simp [hi.ne, hj.ne]
  ring

/-- Helper: if `b₀ = -s.steps i_lo` and `b₁ = -s.steps i_hi` with `negSlope i_lo < negSlope i_hi`,
then any step `z` in `cone°(b₀, b₁)` (i.e. `det2 b₀ z > 0 ∧ det2 z b₁ > 0`) has `z.1 > 0` and
`negSlope i_lo < z.2 / z.1 < negSlope i_hi`. -/
private lemma pos_fst_and_slope_of_in_interval {n : ℕ} (s : StepList n) {i_lo i_hi : Fin n}
    (hlo : (s.steps i_lo).1 < 0) (hhi : (s.steps i_hi).1 < 0)
    (hslope : s.negSlope i_lo < s.negSlope i_hi) {z : Plane}
    (hz0 : 0 < det2 (-s.steps i_lo) z) (hz1 : 0 < det2 z (-s.steps i_hi)) :
    0 < z.1 ∧ s.negSlope i_lo < z.2 / z.1 ∧ z.2 / z.1 < s.negSlope i_hi := by
  have h1 : 0 < -(s.steps i_lo).1 := by linarith
  have h2 : 0 < -(s.steps i_hi).1 := by linarith
  have hdet_b : 0 < det2 (-s.steps i_lo) (-s.steps i_hi) := by
    have heq2 : det2 (-s.steps i_lo) (-s.steps i_hi) =
        (-(s.steps i_lo).1) * (-(s.steps i_hi).1) * (s.negSlope i_hi - s.negSlope i_lo) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg, negSlope]
      field_simp [hlo.ne, hhi.ne]
    rw [heq2]
    exact mul_pos (mul_pos h1 h2) (sub_pos.mpr hslope)
  -- Express `z = a • (-s.steps i_lo) + b • (-s.steps i_hi)` via Cramer's rule with `a, b > 0`.
  let a : ℝ := det2 z (-s.steps i_hi) / det2 (-s.steps i_lo) (-s.steps i_hi)
  let b : ℝ := det2 (-s.steps i_lo) z / det2 (-s.steps i_lo) (-s.steps i_hi)
  have ha : 0 < a := div_pos hz1 hdet_b
  have hb : 0 < b := div_pos hz0 hdet_b
  have hz_fst : z.1 = a * (-(s.steps i_lo).1) + b * (-(s.steps i_hi).1) := by
    dsimp only [a, b]
    field_simp [hdet_b.ne']
    simp only [det2, Prod.fst_neg, Prod.snd_neg]
    ring
  have hz1_pos : 0 < z.1 := by rw [hz_fst]; nlinarith
  have hlo_eq : det2 (-s.steps i_lo) z =
      (-(s.steps i_lo).1) * z.1 * (z.2 / z.1 - s.negSlope i_lo) := by
    simp only [det2, Prod.fst_neg, Prod.snd_neg, negSlope]
    field_simp [hlo.ne, hz1_pos.ne']
    ring
  have hhi_eq : det2 z (-s.steps i_hi) =
      (-(s.steps i_hi).1) * z.1 * (s.negSlope i_hi - z.2 / z.1) := by
    simp only [det2, Prod.fst_neg, Prod.snd_neg, negSlope]
    field_simp [hhi.ne, hz1_pos.ne']
    ring
  have hsl1 : s.negSlope i_lo < z.2 / z.1 := by
    rw [hlo_eq] at hz0
    have hpos : 0 < (-(s.steps i_lo).1) * z.1 := mul_pos h1 hz1_pos
    have : 0 < z.2 / z.1 - s.negSlope i_lo := pos_of_mul_pos_right hz0 hpos.le
    linarith
  have hsl2 : z.2 / z.1 < s.negSlope i_hi := by
    rw [hhi_eq] at hz1
    have hpos : 0 < (-(s.steps i_hi).1) * z.1 := mul_pos h2 hz1_pos
    have : 0 < s.negSlope i_hi - z.2 / z.1 := pos_of_mul_pos_right hz1 hpos.le
    linarith
  exact ⟨hz1_pos, hsl1, hsl2⟩

open Classical in
/-- **Core/tail boundary rays & marked-interval triple bound**: for a general-position step list
`s : StepList n` (`n ≥ 4`) with `x > 0` on `i < d` and `x < 0` on `d ≤ i`, and `1 ≤ t` with
`2 * t + 2 ≤ n - d`, there exist extreme tail steps `i_lo, i_hi ∈ s.tailSet d t` such that
setting `b₀ = -s.steps i_lo` and `b₁ = -s.steps i_hi`:
1. `0 < b₀.1`, `0 < b₁.1`, and `0 < det2 b₀ b₁`;
2. every `u ∈ s.botTrim d t` has `det2 b₀ (s.steps u) < 0` and `det2 b₁ (s.steps u) < 0`;
3. every `v ∈ s.topTrim d t` has `0 < det2 b₀ (s.steps v)` and `0 < det2 b₁ (s.steps v)`;
4. every `z ∈ s.tailSet d t` has `0 ≤ det2 b₀ (-s.steps z)` and `0 ≤ det2 (-s.steps z) b₁`;
5. the marked set `J = {j | 0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁}` satisfies
   `J.card * (t * (n - d - t)) ≤ s.badTripleCount`. -/
theorem exists_tailInterval_and_marked_triple_bound {n d t : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (ht1 : 1 ≤ t) (h2t : 2 * t + 2 ≤ n - d) {s : StepList n} (hgp : s.IsGeneralPosition)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    ∃ i_lo i_hi : Fin n,
      i_lo ∈ s.tailSet d t ∧ i_hi ∈ s.tailSet d t ∧
      let b₀ := -s.steps i_lo
      let b₁ := -s.steps i_hi
      0 < b₀.1 ∧ 0 < b₁.1 ∧ 0 < det2 b₀ b₁ ∧
      (∀ u ∈ s.botTrim d t, 0 < det2 b₀ (s.steps u) ∧ 0 < det2 b₁ (s.steps u)) ∧
      (∀ v ∈ s.topTrim d t, det2 b₀ (s.steps v) < 0 ∧ det2 b₁ (s.steps v) < 0) ∧
      (∀ z ∈ s.tailSet d t, 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁) ∧
      (Finset.univ.filter fun j : Fin n =>
        0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁).card * (t * (n - d - t)) ≤
        s.badTripleCount := by
  obtain ⟨_, hiff, hsurj⟩ := s.negRank_bij (by omega) hdn hgp hdown
  obtain ⟨i_lo, hi_loN, hr_lo⟩ := hsurj t (by omega)
  obtain ⟨i_hi, hi_hiN, hr_hi⟩ := hsurj (n - d - t - 1) (by omega)
  have hi_lo_tail : i_lo ∈ s.tailSet d t := Finset.mem_filter.mpr ⟨hi_loN, by omega, by omega⟩
  have hi_hi_tail : i_hi ∈ s.tailSet d t := Finset.mem_filter.mpr ⟨hi_hiN, by omega, by omega⟩
  have hx_lo : (s.steps i_lo).1 < 0 := hdown i_lo (Finset.mem_filter.mp hi_loN).2
  have hx_hi : (s.steps i_hi).1 < 0 := hdown i_hi (Finset.mem_filter.mp hi_hiN).2
  have hslope_lt : s.negSlope i_lo < s.negSlope i_hi :=
    (hiff i_lo hi_loN i_hi hi_hiN).mp (by omega)
  let b₀ : Plane := -s.steps i_lo
  let b₁ : Plane := -s.steps i_hi
  have hb0_pos : 0 < b₀.1 := by dsimp only [b₀]; simp; linarith
  have hb1_pos : 0 < b₁.1 := by dsimp only [b₁]; simp; linarith
  have hdet_b : 0 < det2 b₀ b₁ := by
    have heq : det2 b₀ b₁ = (-(s.steps i_lo).1) * (-(s.steps i_hi).1) *
        (s.negSlope i_hi - s.negSlope i_lo) := by
      dsimp only [b₀, b₁, det2, negSlope]
      simp only [Prod.fst_neg, Prod.snd_neg]
      field_simp [hx_lo.ne, hx_hi.ne]
    rw [heq]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hslope_lt)
  refine ⟨i_lo, i_hi, hi_lo_tail, hi_hi_tail, hb0_pos, hb1_pos, hdet_b, ?_, ?_, ?_, ?_⟩
  · -- Bottom `t` negative steps lie in `C⁺`.
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huN, hru⟩
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
    have hsl1 : s.negSlope u < s.negSlope i_lo := (hiff u huN i_lo hi_loN).mp (by omega)
    have hsl2 : s.negSlope u < s.negSlope i_hi := lt_trans hsl1 hslope_lt
    rw [s.det2_neg_eq_mul_sub_negSlope hx_lo hxu, s.det2_neg_eq_mul_sub_negSlope hx_hi hxu]
    exact ⟨mul_pos (mul_pos (neg_pos.mpr hx_lo) (neg_pos.mpr hxu)) (sub_pos.mpr hsl1),
           mul_pos (mul_pos (neg_pos.mpr hx_hi) (neg_pos.mpr hxu)) (sub_pos.mpr hsl2)⟩
  · -- Top `t` negative steps lie in `C⁻`.
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvN, hrv⟩
    have hxv : (s.steps v).1 < 0 := hdown v (Finset.mem_filter.mp hvN).2
    have hsl2 : s.negSlope i_hi < s.negSlope v := (hiff i_hi hi_hiN v hvN).mp (by omega)
    have hsl1 : s.negSlope i_lo < s.negSlope v := lt_trans hslope_lt hsl2
    rw [s.det2_neg_eq_mul_sub_negSlope hx_lo hxv, s.det2_neg_eq_mul_sub_negSlope hx_hi hxv]
    exact ⟨mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (sub_neg.mpr hsl1),
           mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (sub_neg.mpr hsl2)⟩
  · -- Every tail step `z` has `-s.steps z ∈ cone(b₀, b₁)`.
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzN, hrz1, hrz2⟩
    have hxz : (s.steps z).1 < 0 := hdown z (Finset.mem_filter.mp hzN).2
    have hsl_lo : s.negSlope i_lo ≤ s.negSlope z := by
      rcases eq_or_lt_of_le hrz1 with heq | hlt
      · have hzi : z = i_lo := by
          by_contra hne
          rcases lt_trichotomy (s.negSlope z) (s.negSlope i_lo) with h1 | h2 | h3
          · have := (hiff z hzN i_lo hi_loN).mpr h1; omega
          · exact hne (s.negSlope_injOn (by omega) hgp hdown hzN hi_loN h2)
          · have := (hiff i_lo hi_loN z hzN).mpr h3; omega
        rw [hzi]
      · exact ((hiff i_lo hi_loN z hzN).mp (by omega)).le
    have hsl_hi : s.negSlope z ≤ s.negSlope i_hi := by
      rcases eq_or_lt_of_le (show s.negRank d z ≤ n - d - t - 1 by omega) with heq | hlt
      · have hzi : z = i_hi := by
          by_contra hne
          rcases lt_trichotomy (s.negSlope z) (s.negSlope i_hi) with h1 | h2 | h3
          · have := (hiff z hzN i_hi hi_hiN).mpr h1; omega
          · exact hne (s.negSlope_injOn (by omega) hgp hdown hzN hi_hiN h2)
          · have := (hiff i_hi hi_hiN z hzN).mpr h3; omega
        rw [hzi]
      · exact ((hiff z hzN i_hi hi_hiN).mp (by omega)).le
    have heq1 : det2 b₀ (-s.steps z) =
        (-(s.steps i_lo).1) * (-(s.steps z).1) * (s.negSlope z - s.negSlope i_lo) := by
      dsimp only [b₀, det2, negSlope]; simp only [Prod.fst_neg, Prod.snd_neg]
      field_simp [hx_lo.ne, hxz.ne]
    have heq2 : det2 (-s.steps z) b₁ =
        (-(s.steps z).1) * (-(s.steps i_hi).1) * (s.negSlope i_hi - s.negSlope z) := by
      dsimp only [b₁, det2, negSlope]; simp only [Prod.fst_neg, Prod.snd_neg]
      field_simp [hxz.ne, hx_hi.ne]
    rw [heq1, heq2]
    exact ⟨mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hsl_lo),
           mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hsl_hi)⟩
  · -- Marked-interval triple-counting bound: `|J| * (t * (n - d - t)) ≤ s.badTripleCount`.
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁
    let Bset : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard 3).filter s.IsBadTriple
    have hB_eq : s.badTripleCount = Bset.card := by
      unfold badTripleCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext u; simp [Bset]
    rw [hB_eq]
    -- For each `j ∈ J`, collect bad triples `{j, a, b}` with `a ∈ NegLo j` and `b ∈ NegHi j`.
    let NegLo : Fin n → Finset (Fin n) := fun j =>
      (negIndices n d).filter fun a => s.negSlope a < (s.steps j).2 / (s.steps j).1
    let NegHi : Fin n → Finset (Fin n) := fun j =>
      (negIndices n d).filter fun b => (s.steps j).2 / (s.steps j).1 < s.negSlope b
    let T_of : Fin n → Finset (Finset (Fin n)) := fun j =>
      (NegLo j ×ˢ NegHi j).image fun ab => ({j, ab.1, ab.2} : Finset (Fin n))
    have hj_props : ∀ j ∈ J,
        0 < (s.steps j).1 ∧
        s.negSlope i_lo < (s.steps j).2 / (s.steps j).1 ∧
        (s.steps j).2 / (s.steps j).1 < s.negSlope i_hi := fun j hj => by
      rcases (Finset.mem_filter.mp hj).2 with ⟨h0, h1⟩
      exact s.pos_fst_and_slope_of_in_interval hx_lo hx_hi hslope_lt h0 h1
    have hT_sub : J.biUnion T_of ⊆ Bset := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨j, hjJ, huT⟩
      rcases Finset.mem_image.mp huT with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rcases Finset.mem_filter.mp ha with ⟨haN, ha_sl⟩
      rcases Finset.mem_filter.mp hb with ⟨hbN, hb_sl⟩
      have hxj : 0 < (s.steps j).1 := (hj_props j hjJ).1
      have hxa : (s.steps a).1 < 0 := hdown a (Finset.mem_filter.mp haN).2
      have hxb : (s.steps b).1 < 0 := hdown b (Finset.mem_filter.mp hbN).2
      have hja : j ≠ a := fun h => by subst h; linarith
      have hjb : j ≠ b := fun h => by subst h; linarith
      have hab_ne : a ≠ b := fun h => by subst h; linarith
      have hcard3 : ({j, a, b} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hja, hjb]),
          Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
      -- Verify cyclic positive determinants: `det2 j a > 0`, `det2 a b > 0`, `det2 b j > 0`.
      have hdet_ja : 0 < det2 (s.steps j) (s.steps a) := by
        have heq : det2 (s.steps j) (s.steps a) =
            (s.steps j).1 * (-(s.steps a).1) * ((s.steps j).2 / (s.steps j).1 - s.negSlope a) := by
          simp only [det2, negSlope]
          field_simp [hxj.ne', hxa.ne]; ring
        rw [heq]
        exact mul_pos (mul_pos hxj (by linarith)) (sub_pos.mpr ha_sl)
      have hdet_ab : 0 < det2 (s.steps a) (s.steps b) := by
        have heq : det2 (s.steps a) (s.steps b) =
            (-(s.steps a).1) * (-(s.steps b).1) * (s.negSlope b - s.negSlope a) := by
          simp only [det2, negSlope]
          field_simp [hxa.ne, hxb.ne]
        rw [heq]
        exact mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr (lt_trans ha_sl hb_sl))
      have hdet_bj : 0 < det2 (s.steps b) (s.steps j) := by
        have heq : det2 (s.steps b) (s.steps j) =
            (s.steps j).1 * (-(s.steps b).1) * (s.negSlope b - (s.steps j).2 / (s.steps j).1) := by
          simp only [det2, negSlope]
          field_simp [hxj.ne', hxb.ne]; ring
        rw [heq]
        exact mul_pos (mul_pos hxj (by linarith)) (sub_pos.mpr hb_sl)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩,
        hcard3, Or.inr ⟨j, by simp, a, by simp, b, by simp, hdet_ja, hdet_ab, hdet_bj⟩⟩
    have hdisj_T : Set.PairwiseDisjoint (J : Set (Fin n)) T_of := by
      intro j₁ hj₁ j₂ hj₂ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
      rcases Finset.mem_image.mp hu₁ with ⟨⟨a₁, b₁⟩, hab₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨⟨a₂, b₂⟩, hab₂, heq⟩
      have hj₁_in : j₁ ∈ ({j₂, a₂, b₂} : Finset (Fin n)) := heq ▸ by simp
      have hxj₁ : 0 < (s.steps j₁).1 := (hj_props j₁ hj₁).1
      rcases Finset.mem_insert.mp hj₁_in with rfl | hrest
      · exact hne rfl
      · rcases Finset.mem_insert.mp hrest with rfl | hlast
        · have := hdown j₁ (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_product.mp hab₂).1).1).2
          linarith
        · have hjb₂ : j₁ = b₂ := Finset.mem_singleton.mp hlast
          subst hjb₂
          have := hdown j₁ (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_product.mp hab₂).2).1).2
          linarith
    have hcard_T : ∀ j ∈ J, t * (n - d - t) ≤ (T_of j).card := by
      intro j hjJ
      have hinj_T : Set.InjOn (fun ab : Fin n × Fin n => ({j, ab.1, ab.2} : Finset (Fin n)))
          ↑(NegLo j ×ˢ NegHi j) := by
        rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
        have hxj : 0 < (s.steps j).1 := (hj_props j hjJ).1
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hab₁) with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hab₂) with ⟨ha₂, hb₂⟩
        have hxa₁ : (s.steps a₁).1 < 0 :=
          hdown a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have hxb₁ : (s.steps b₁).1 < 0 :=
          hdown b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
        have ha₁_sl : s.negSlope a₁ < (s.steps j).2 / (s.steps j).1 := (Finset.mem_filter.mp ha₁).2
        have hb₁_sl : (s.steps j).2 / (s.steps j).1 < s.negSlope b₁ := (Finset.mem_filter.mp hb₁).2
        have ha₂_sl : s.negSlope a₂ < (s.steps j).2 / (s.steps j).1 := (Finset.mem_filter.mp ha₂).2
        have hb₂_sl : (s.steps j).2 / (s.steps j).1 < s.negSlope b₂ := (Finset.mem_filter.mp hb₂).2
        have heq' : ({j, a₁, b₁} : Finset (Fin n)) = {j, a₂, b₂} := heq
        have ha₁_in : a₁ ∈ ({j, a₂, b₂} : Finset (Fin n)) := heq' ▸ by simp
        have ha_eq : a₁ = a₂ := by
          rcases Finset.mem_insert.mp ha₁_in with rfl | hrest
          · linarith
          · rcases Finset.mem_insert.mp hrest with h | hlast
            · exact h
            · have := Finset.mem_singleton.mp hlast; subst this; linarith
        have hb₁_in : b₁ ∈ ({j, a₂, b₂} : Finset (Fin n)) := heq' ▸ by simp
        have hb_eq : b₁ = b₂ := by
          rcases Finset.mem_insert.mp hb₁_in with rfl | hrest
          · linarith
          · rcases Finset.mem_insert.mp hrest with h | hlast
            · subst h; linarith
            · exact Finset.mem_singleton.mp hlast
        exact Prod.ext ha_eq hb_eq
      rw [Finset.card_image_of_injOn hinj_T, Finset.card_product]
      -- `|NegLo j| ≥ t`, `|NegHi j| ≥ t`, and `|NegLo j| + |NegHi j| = n - d`.
      have hlo_ge : t ≤ (NegLo j).card := by
        rw [← s.card_botTrim (t := t) (by omega) hdn (by omega) hgp hdown]
        refine Finset.card_le_card fun a ha => ?_
        rcases Finset.mem_filter.mp ha with ⟨haN, hra⟩
        have hsl : s.negSlope a < s.negSlope i_lo := (hiff a haN i_lo hi_loN).mp (by omega)
        exact Finset.mem_filter.mpr ⟨haN, lt_trans hsl (hj_props j hjJ).2.1⟩
      have hhi_ge : t ≤ (NegHi j).card := by
        rw [← s.card_topTrim (t := t) (by omega) hdn (by omega) hgp hdown]
        refine Finset.card_le_card fun b hb => ?_
        rcases Finset.mem_filter.mp hb with ⟨hbN, hrb⟩
        have hsl : s.negSlope i_hi < s.negSlope b := (hiff i_hi hi_hiN b hbN).mp (by omega)
        exact Finset.mem_filter.mpr ⟨hbN, lt_trans (hj_props j hjJ).2.2 hsl⟩
      have hsum_neg : (NegLo j).card + (NegHi j).card = n - d := by
        have hdisj : Disjoint (NegLo j) (NegHi j) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
        have hunion : NegLo j ∪ NegHi j = negIndices n d := by
          ext a
          simp only [NegLo, NegHi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro haN
            have hxa : (s.steps a).1 < 0 := hdown a (Finset.mem_filter.mp haN).2
            have hxj : 0 < (s.steps j).1 := (hj_props j hjJ).1
            have hne_sl : s.negSlope a ≠ (s.steps j).2 / (s.steps j).1 := by
              intro hEq
              have hdet0 : det2 (s.steps a) (s.steps j) = 0 := by
                simp only [negSlope] at hEq
                rw [div_eq_div_iff hxa.ne hxj.ne'] at hEq
                simp only [det2]; linarith
              have haj : a ≠ j := fun h => by subst h; linarith
              have hne_u : ({a} : Finset (Fin n)) ∪ {j} ≠ Finset.univ := by
                intro hu
                have hc := congrArg Finset.card hu
                rw [Finset.card_univ, Fintype.card_fin] at hc
                have hle : (({a} : Finset (Fin n)) ∪ {j}).card ≤ 2 :=
                  le_trans (Finset.card_union_le _ _) (by simp)
                omega
              have hne := hgp.2 {a} {j} (Finset.disjoint_singleton.mpr haj)
                (Finset.singleton_nonempty a) (Finset.singleton_nonempty j) hne_u
              simp only [Finset.sum_singleton] at hne
              exact hne hdet0
            rcases lt_or_gt_of_ne hne_sl with hlt | hgt
            · exact Or.inl ⟨haN, hlt⟩
            · exact Or.inr ⟨haN, hgt⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_negIndices hdn]
      -- `a ≥ t`, `b ≥ t`, `a + b = M` implies `t * (M - t) ≤ a * b`.
      have hquad : t * (n - d - t) ≤ (NegLo j).card * (NegHi j).card := by
        have h1 : ((NegLo j).card - t) * ((NegHi j).card - t) ≥ 0 := Nat.zero_le _
        have h2 : (t : ℤ) * ((n - d - t : ℕ) : ℤ) ≤
            ((NegLo j).card : ℤ) * ((NegHi j).card : ℤ) := by
          have hca : (t : ℤ) ≤ ((NegLo j).card : ℤ) := by exact_mod_cast hlo_ge
          have hcb : (t : ℤ) ≤ ((NegHi j).card : ℤ) := by exact_mod_cast hhi_ge
          have hcs : ((NegLo j).card : ℤ) + ((NegHi j).card : ℤ) = ((n - d : ℕ) : ℤ) := by
            exact_mod_cast hsum_neg
          have hsub : ((n - d - t : ℕ) : ℤ) = ((n - d : ℕ) : ℤ) - (t : ℤ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hsub]
          nlinarith
        exact_mod_cast h2
      exact hquad
    calc J.card * (t * (n - d - t))
        = ∑ _j ∈ J, t * (n - d - t) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, (T_of j).card := Finset.sum_le_sum hcard_T
      _ = (J.biUnion T_of).card := (Finset.card_biUnion hdisj_T).symm
      _ ≤ Bset.card := Finset.card_le_card hT_sub

end StepList

/-! ### Section 3: Angular-sweep dichotomy (supporting chord vs. protected exposed corner) -/

namespace StepList

/-- A permutation `π` has a *protected exposed counterclockwise corner* with respect to boundary
rays `b₀, b₁` if there exist a vertex `k : Fin n` and an interior direction `d`
(`0 < det2 b₀ d ∧ 0 < det2 d b₁`) such that `k` strictly minimizes `det2 d (s.waypoint π ·)`,
the incoming step `u = π ((finRotate n)⁻¹ k)` satisfies `det2 b₀ u < 0 ∧ det2 b₁ u < 0`,
the outgoing step `v = π k` satisfies `0 < det2 b₀ v ∧ 0 < det2 b₁ v`, and `0 < det2 u v`. -/
def IsProtectedExposedCorner {n : ℕ} (s : StepList n) (b₀ b₁ : Plane)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (k : Fin n) (d : Plane),
    0 < det2 b₀ d ∧ 0 < det2 d b₁ ∧
    det2 b₀ (s.steps (π ((finRotate n)⁻¹ k))) < 0 ∧
    det2 b₁ (s.steps (π ((finRotate n)⁻¹ k))) < 0 ∧
    0 < det2 b₀ (s.steps (π k)) ∧
    0 < det2 b₁ (s.steps (π k)) ∧
    0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) ∧
    ∀ j : Fin n, j ≠ k → det2 d (s.waypoint π k.val) < det2 d (s.waypoint π j.val)

/-- Orientation-preserving `GL₂(ℝ)` map sending `b₀ ↦ (1, 0)` and `b₁ ↦ (0, 1)` when
`det2 b₀ b₁ > 0`. -/
private noncomputable def coneEquiv {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁) :
    Plane ≃ₗ[ℝ] Plane where
  toFun p := (det2 p b₁ / det2 b₀ b₁, det2 b₀ p / det2 b₀ b₁)
  invFun q := q.1 • b₀ + q.2 • b₁
  map_add' p₁ p₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> field_simp [hD.ne'] <;>
      simp only [det2, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      field_simp [hD.ne'] <;> simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  left_inv p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hD.ne'] <;> simp only [det2] <;> ring
  right_inv q := by
    ext <;> field_simp [hD.ne'] <;> simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

private lemma det2_coneEquiv {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁) (p q : Plane) :
    det2 (coneEquiv hD p) (coneEquiv hD q) = det2 p q / det2 b₀ b₁ := by
  change (det2 p b₁ / det2 b₀ b₁) * (det2 b₀ q / det2 b₀ b₁) -
      (det2 b₀ p / det2 b₀ b₁) * (det2 q b₁ / det2 b₀ b₁) = det2 p q / det2 b₀ b₁
  field_simp [hD.ne']
  simp only [det2]
  ring

/-- Algebraic quadrant sign lemma: in coordinates where `b₀ = (1, 0)` and `b₁ = (0, 1)`, if
`d = (1, c)` (`c > 0`) separates `u` and `v` (`det2 d u < 0 < det2 d v`), neither `u` nor `v`
lies in the closed first quadrant `{x ≥ 0, y ≥ 0}` (excluding `{0}`), and `det2 u v > 0`, then
`u ∈ Q₄` (`u.1 > 0, u.2 < 0`) and `v ∈ Q₂` (`v.1 < 0, v.2 > 0`). -/
private lemma quadrant_of_ccw_exposed {c : ℝ} (hc : 0 < c) {u v : Plane}
    (hu_sep : u.2 - c * u.1 < 0) (hv_sep : 0 < v.2 - c * v.1)
    (hu_notQ1 : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2)) (hv_notQ1 : ¬ (0 ≤ v.1 ∧ 0 ≤ v.2))
    (huv : 0 < det2 u v) :
    (0 < u.1 ∧ u.2 < 0) ∧ (v.1 < 0 ∧ 0 < v.2) := by
  have hv1_neg : v.1 < 0 := by
    by_contra h
    push Not at h
    have hv2_nn : 0 ≤ v.2 := by nlinarith
    exact hv_notQ1 ⟨h, hv2_nn⟩
  have hu1_pos : 0 < u.1 := by
    by_contra h
    push Not at h
    -- If `u.1 ≤ 0` and `v.1 < 0`, then `det2 u v = u.1 * v.2 - u.2 * v.1 ≤ 0`.
    have h1 : u.1 * v.2 ≤ u.1 * (c * v.1) := mul_le_mul_of_nonpos_left (by linarith) h
    have h2 : (-v.1) * u.2 ≤ (-v.1) * (c * u.1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    simp only [det2] at huv
    nlinarith
  have hu2_neg : u.2 < 0 := by
    by_contra h
    push Not at h
    exact hu_notQ1 ⟨hu1_pos.le, h⟩
  have hv2_pos : 0 < v.2 := by
    by_contra h
    push Not at h
    simp only [det2] at huv
    nlinarith
  exact ⟨⟨hu1_pos, hu2_neg⟩, ⟨hv1_neg, hv2_pos⟩⟩

private lemma finRotate_val_of_ne_last {m : ℕ} {k : Fin (m + 1)} (hlast : k ≠ Fin.last m) :
    (finRotate (m + 1) k).val = k.val + 1 := by
  have hlt : k.val < m := by
    have := k.isLt
    have hne : k.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
    omega
  rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast)]

private lemma finRotate_ne_self_of_ge_two {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    finRotate n k ≠ k := by
  rcases n with _ | m
  · omega
  · intro h
    by_cases hlast : k = Fin.last m
    · have := congrArg Fin.val h
      rw [hlast, finRotate_last, Fin.val_zero, Fin.val_last] at this
      omega
    · have := congrArg Fin.val h
      rw [finRotate_val_of_ne_last hlast] at this
      omega

/-- Helper: step relation `V k - V (finRotate⁻¹ k) = s.steps (π (finRotate⁻¹ k))`. -/
private lemma waypoint_sub_prev {n : ℕ} (hn : 2 ≤ n) (s : StepList n) (π : Equiv.Perm (Fin n))
    (k : Fin n) :
    s.waypoint π k.val - s.waypoint π ((finRotate n)⁻¹ k).val =
      s.steps (π ((finRotate n)⁻¹ k)) := by
  let prev : Fin n := (finRotate n)⁻¹ k
  have hrot : finRotate n prev = k := Equiv.apply_symm_apply _ k
  have hsucc : s.waypoint π (prev.val + 1) = s.waypoint π k.val := by
    rcases n with _ | m
    · omega
    · rw [← hrot]
      by_cases hlast : prev = Fin.last m
      · rw [hlast, finRotate_last, Fin.val_zero, Fin.val_last, s.waypoint_self, s.waypoint_zero]
      · rw [finRotate_val_of_ne_last hlast]
  rw [← hsucc]
  exact s.waypoint_succ_sub π prev

private lemma waypoint_next_sub {n : ℕ} (hn : 2 ≤ n) (s : StepList n) (π : Equiv.Perm (Fin n))
    (k : Fin n) :
    s.waypoint π (finRotate n k).val - s.waypoint π k.val = s.steps (π k) := by
  rcases n with _ | m
  · omega
  · by_cases hlast : k = Fin.last m
    · rw [hlast, finRotate_last, Fin.val_zero, s.waypoint_zero, ← s.waypoint_self π]
      exact s.waypoint_succ_sub π (Fin.last m)
    · rw [finRotate_val_of_ne_last hlast]
      exact s.waypoint_succ_sub π k

open Classical in
/-- **CCW Angular-Sweep Dichotomy**: if `s : StepList n` (`n ≥ 4`) is in general position,
`det2 b₀ b₁ > 0`, no step lies on the open boundary rays `ℝ_{>0} b₀` or `ℝ_{>0} b₁`, and `π` is a
counterclockwise simple walk, then `π` admits either a marked supporting chord for
`J = {j | 0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁}` or a protected exposed corner. -/
theorem exists_markedSupportingChord_or_protectedCorner_of_ccw {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁)
    (hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s.steps i) b₁ ∧ det2 b₀ (s.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s.steps i) ∧ det2 (s.steps i) b₁ = 0))
    (π : Equiv.Perm (Fin n))
    (hccw : ∀ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
      (∀ j : Fin n, j ≠ k → ℓ (s.waypoint π j.val) < ℓ (s.waypoint π k.val)) →
      0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))) :
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁
    s.HasMarkedSupportingChord J π ∨ s.IsProtectedExposedCorner b₀ b₁ π := by
  intro J
  let A : Plane ≃ₗ[ℝ] Plane := coneEquiv hD
  let V : Fin n → Plane := fun j => A (s.waypoint π j.val)
  let U : Fin n → Plane := fun j => A (s.steps (π j))
  -- Distinct vertices and no three collinear in `A`-coordinates.
  have hV_ne : ∀ j k : Fin n, j ≠ k → V j ≠ V k := by
    intro j k hjk heq
    have hwp : s.waypoint π j.val = s.waypoint π k.val := A.injective heq
    -- `waypoint j - waypoint k` is a nonempty proper subset sum of `s.steps`.
    have hsub0 : s.waypoint π j.val - s.waypoint π k.val = 0 := sub_eq_zero.mpr hwp
    have hsum_ne : ∀ a b : Fin n, a.val < b.val → s.waypoint π b.val - s.waypoint π a.val ≠ 0 := by
      intro a b hab
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a.val ≤ i.val ∧ i.val < b.val
      have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩⟩
      have hSu : S ≠ Finset.univ := by
        intro hu
        have hmem : b ∈ S := hu ▸ Finset.mem_univ b
        have := (Finset.mem_filter.mp hmem).2.2
        omega
      have hdiff : s.waypoint π b.val - s.waypoint π a.val = ∑ i ∈ S.image π, s.steps i := by
        rw [Finset.sum_image (fun x _ y _ h => π.injective h)]
        unfold waypoint
        have hsub : (Finset.univ.filter fun i : Fin n => i.val < a.val) ⊆
            (Finset.univ.filter fun i : Fin n => i.val < b.val) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hab⟩
        have hsdiff :
            (Finset.univ.filter fun i : Fin n => i.val < b.val) \
              (Finset.univ.filter fun i : Fin n => i.val < a.val) = S := by
          ext i; simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
      rw [hdiff]
      have hIm_ne : (S.image π).Nonempty := hSne.image π
      have hIm_u : S.image π ≠ Finset.univ := by
        intro hu
        have hc := congrArg Finset.card hu
        rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, Fintype.card_fin] at hc
        exact hSu (Finset.eq_univ_of_card S (by simpa using hc))
      intro h0
      have hne1 := (hgp.1 (S.image π) hIm_ne hIm_u).1
      rw [h0] at hne1
      exact hne1 rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · exact hsum_ne j k hlt (by rw [hwp, sub_self])
    · exact hsum_ne k j hgt (by rw [hwp, sub_self])
  have hV_ncol : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      det2 (V b - V a) (V c - V a) ≠ 0 := by
    intro a b c hab hbc hac h0
    have hdet0 : det2 (s.waypoint π b.val - s.waypoint π a.val)
        (s.waypoint π c.val - s.waypoint π a.val) = 0 := by
      have h1 : V b - V a = A (s.waypoint π b.val - s.waypoint π a.val) := (map_sub A _ _).symm
      have h2 : V c - V a = A (s.waypoint π c.val - s.waypoint π a.val) := (map_sub A _ _).symm
      rw [h1, h2, det2_coneEquiv hD] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hD.ne'
    -- WLOG order `a, b, c` as `x < y < z` in `Fin n` to get two disjoint nonempty arcs with
    -- proper union (since `x.val < y.val < z.val < n`, the arc `[x, y)` and `[y, z)` miss `z`).
    have hord : ∀ x y z : Fin n, x.val < y.val → y.val < z.val →
        det2 (s.waypoint π y.val - s.waypoint π x.val)
          (s.waypoint π z.val - s.waypoint π y.val) ≠ 0 := by
      intro x y z hxy hyz
      let S₁ : Finset (Fin n) := Finset.univ.filter fun i => x.val ≤ i.val ∧ i.val < y.val
      let S₂ : Finset (Fin n) := Finset.univ.filter fun i => y.val ≤ i.val ∧ i.val < z.val
      have h1_eq : s.waypoint π y.val - s.waypoint π x.val = ∑ i ∈ S₁.image π, s.steps i := by
        rw [Finset.sum_image (fun p _ q _ h => π.injective h)]
        unfold waypoint
        have hsub : (Finset.univ.filter fun i : Fin n => i.val < x.val) ⊆
            (Finset.univ.filter fun i : Fin n => i.val < y.val) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hxy⟩
        have hsdiff : (Finset.univ.filter fun i : Fin n => i.val < y.val) \
            (Finset.univ.filter fun i : Fin n => i.val < x.val) = S₁ := by
          ext i; simp only [S₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
      have h2_eq : s.waypoint π z.val - s.waypoint π y.val = ∑ i ∈ S₂.image π, s.steps i := by
        rw [Finset.sum_image (fun p _ q _ h => π.injective h)]
        unfold waypoint
        have hsub : (Finset.univ.filter fun i : Fin n => i.val < y.val) ⊆
            (Finset.univ.filter fun i : Fin n => i.val < z.val) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hyz⟩
        have hsdiff : (Finset.univ.filter fun i : Fin n => i.val < z.val) \
            (Finset.univ.filter fun i : Fin n => i.val < y.val) = S₂ := by
          ext i; simp only [S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
      rw [h1_eq, h2_eq]
      have hdisj : Disjoint (S₁.image π) (S₂.image π) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨i₂, hi₂, heq⟩
        have := π.injective heq; subst this
        have := (Finset.mem_filter.mp hi₁).2
        have := (Finset.mem_filter.mp hi₂).2
        omega
      have hne1 : (S₁.image π).Nonempty :=
        ⟨π x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩, rfl⟩⟩
      have hne2 : (S₂.image π).Nonempty :=
        ⟨π y, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hyz⟩, rfl⟩⟩
      have hu : S₁.image π ∪ S₂.image π ≠ Finset.univ := by
        intro huniv
        have hmem : π z ∈ S₁.image π ∪ S₂.image π := huniv ▸ Finset.mem_univ (π z)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
          have := π.injective heq; subst this
          have := (Finset.mem_filter.mp hi).2; omega
        · rcases Finset.mem_image.mp h2 with ⟨i, hi, heq⟩
          have := π.injective heq; subst this
          have := (Finset.mem_filter.mp hi).2; omega
      exact hgp.2 _ _ hdisj hne1 hne2 hu
    -- Reduce `det2 (Vb - Va) (Vc - Va) = 0` to `det2 (Vy - Vx) (Vz - Vy) = 0` for the sorted order.
    have hsymm : ∀ p q r : Plane, det2 (q - p) (r - p) = 0 →
        det2 (q - p) (r - q) = 0 ∧ det2 (r - p) (q - r) = 0 ∧
        det2 (p - r) (q - p) = 0 ∧ det2 (p - q) (r - p) = 0 ∧
        det2 (r - q) (p - r) = 0 ∧ det2 (q - r) (p - q) = 0 := by
      intro p q r h
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hs := hsymm _ _ _ hdet0
    have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
    have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
    have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
    rcases lt_or_gt_of_ne hab' with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac' with h3 | h3
    · exact hord a b c h1 h2 hs.1
    · omega
    · exact hord a c b h3 h2 hs.2.1
    · exact hord c a b h3 h1 hs.2.2.1
    · exact hord b a c h1 h3 hs.2.2.2.1
    · exact hord b c a h2 h3 hs.2.2.2.2.1
    · omega
    · exact hord c b a h2 h1 hs.2.2.2.2.2
  -- Helper: `j ∈ J` iff `0 < (A (s.steps j)).1 ∧ 0 < (A (s.steps j)).2`.
  have hmemJ : ∀ j : Fin n, j ∈ J ↔ 0 < (A (s.steps j)).1 ∧ 0 < (A (s.steps j)).2 := by
    intro j
    simp only [J, A, coneEquiv, Finset.mem_filter, Finset.mem_univ, true_and,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [div_pos_iff_of_pos_right hD, div_pos_iff_of_pos_right hD, and_comm]
  -- Helper: `j ∉ J` implies `¬ (0 ≤ (A (s.steps j)).1 ∧ 0 ≤ (A (s.steps j)).2)`.
  have hnotQ1 : ∀ j : Fin n, j ∉ J → ¬ (0 ≤ (A (s.steps j)).1 ∧ 0 ≤ (A (s.steps j)).2) := by
    intro j hj ⟨h1, h2⟩
    have h1' : 0 ≤ det2 (s.steps j) b₁ := by
      have : 0 ≤ det2 (s.steps j) b₁ / det2 b₀ b₁ := h1
      exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith) |>.1
    have h2' : 0 ≤ det2 b₀ (s.steps j) := by
      have : 0 ≤ det2 b₀ (s.steps j) / det2 b₀ b₁ := h2
      exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith) |>.1
    rcases eq_or_lt_of_le h1' with he1 | hl1
    · exact (hno_ray j).2 ⟨h2', he1.symm⟩
    · rcases eq_or_lt_of_le h2' with he2 | hl2
      · exact (hno_ray j).1 ⟨h1', he2.symm⟩
      · exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl2, hl1⟩)
  -- Linear functional `ℓ_c(p) = c * (A p).1 - (A p).2 = -det2 (b₀ + c • b₁) p / det2 b₀ b₁`.
  let ℓOf : ℝ → (Plane →ₗ[ℝ] ℝ) := fun c =>
    { toFun := fun p => c * (A p).1 - (A p).2
      map_add' := fun p q => by rw [map_add]; simp; ring
      map_smul' := fun r p => by rw [map_smul]; simp; ring }
  have hℓOf_det2 : ∀ c : ℝ, ∀ p : Plane,
      ℓOf c p = -det2 (b₀ + c • b₁) p / det2 b₀ b₁ := by
    intro c p
    have hD' : b₀.1 * b₁.2 - b₀.2 * b₁.1 ≠ 0 := hD.ne'
    simp only [ℓOf, A, coneEquiv, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, det2,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hD']
    ring
  -- Helper: if `k` strictly maximizes `ℓOf c (s.waypoint π ·)` for `c > 0`, and neither incident
  -- step lies in `J`, then `s.IsProtectedExposedCorner b₀ b₁ π`.
  have hprotected_of_exposed : ∀ (k : Fin n) (c : ℝ), 0 < c →
      (∀ j : Fin n, j ≠ k → ℓOf c (s.waypoint π j.val) < ℓOf c (s.waypoint π k.val)) →
      π ((finRotate n)⁻¹ k) ∉ J → π k ∉ J → s.IsProtectedExposedCorner b₀ b₁ π := by
    intro k c hc hexp huJ hvJ
    have hturn : 0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) :=
      hccw k (ℓOf c) hexp
    have hturnA : 0 < det2 (U ((finRotate n)⁻¹ k)) (U k) := by
      dsimp only [U]
      rw [det2_coneEquiv hD]
      exact div_pos hturn hD
    have hprev_ne : (finRotate n)⁻¹ k ≠ k := fun h =>
      finRotate_ne_self_of_ge_two (by omega) k ((congrArg (finRotate n) h).symm.trans
        (Equiv.apply_symm_apply _ k))
    have hnext_ne : finRotate n k ≠ k := finRotate_ne_self_of_ge_two (by omega) k
    have hu_sep : (U ((finRotate n)⁻¹ k)).2 - c * (U ((finRotate n)⁻¹ k)).1 < 0 := by
      have hlt := hexp ((finRotate n)⁻¹ k) hprev_ne
      have hdiff : ℓOf c (s.steps (π ((finRotate n)⁻¹ k))) =
          ℓOf c (s.waypoint π k.val) - ℓOf c (s.waypoint π ((finRotate n)⁻¹ k).val) := by
        rw [← s.waypoint_sub_prev (by omega) π k, map_sub]
      change c * (U ((finRotate n)⁻¹ k)).1 - (U ((finRotate n)⁻¹ k)).2 = _ at hdiff
      linarith
    have hv_sep : 0 < (U k).2 - c * (U k).1 := by
      have hlt := hexp (finRotate n k) hnext_ne
      have hwp_next : s.waypoint π (finRotate n k).val - s.waypoint π k.val = s.steps (π k) :=
        s.waypoint_next_sub (by omega) π k
      have hdiff : ℓOf c (s.steps (π k)) =
          ℓOf c (s.waypoint π (finRotate n k).val) - ℓOf c (s.waypoint π k.val) := by
        rw [← hwp_next, map_sub]
      change c * (U k).1 - (U k).2 = _ at hdiff
      linarith
    obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ :=
      quadrant_of_ccw_exposed hc hu_sep hv_sep (hnotQ1 _ huJ) (hnotQ1 _ hvJ) hturnA
    refine ⟨k, b₀ + c • b₁, ?_, ?_, ?_, ?_, ?_, ?_, hturn, ?_⟩
    · simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : b₀.1 * (b₀.2 + c * b₁.2) - b₀.2 * (b₀.1 + c * b₁.1) = c * det2 b₀ b₁ := by
        simp only [det2]; ring
      rw [this]; exact mul_pos hc hD
    · simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : (b₀.1 + c * b₁.1) * b₁.2 - (b₀.2 + c * b₁.2) * b₁.1 = det2 b₀ b₁ := by
        simp only [det2]; ring
      rw [this]; exact hD
    · exact (div_neg_iff.mp hu2).resolve_left (fun h => by linarith) |>.1
    · have : 0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) b₁ :=
        (div_pos_iff.mp hu1).resolve_right (fun h => by linarith) |>.1
      simp only [det2] at this ⊢; linarith
    · exact (div_pos_iff.mp hv2).resolve_right (fun h => by linarith) |>.1
    · have : det2 (s.steps (π k)) b₁ < 0 :=
        (div_neg_iff.mp hv1).resolve_left (fun h => by linarith) |>.1
      simp only [det2] at this ⊢; linarith
    · intro j hjk
      have hlt := hexp j hjk
      rw [hℓOf_det2, hℓOf_det2] at hlt
      have hlt' := (div_lt_div_iff_of_pos_right hD).mp hlt
      linarith
  -- Choose `c₀ > 0` below all `J`-slopes and positive vertex-pair slopes (with strict max `k₀`),
  -- and `c₁ > c₀` above all `J`-slopes and all vertex-pair slopes (with strict max `k₁`).
  let pairSlopes : Finset ℝ :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image fun pq =>
      ((V pq.2).2 - (V pq.1).2) / ((V pq.2).1 - (V pq.1).1)
  let posSlopes : Finset ℝ :=
    (pairSlopes.filter fun r => 0 < r) ∪
      (J.image fun j => (A (s.steps j)).2 / (A (s.steps j)).1)
  -- Pick `c₀ > 0` strictly below every element of `posSlopes`.
  have hex_c₀ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r ∈ posSlopes, c₀ < r := by
    by_cases hne : posSlopes.Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image posSlopes id hne
      have hm_pos : 0 < m := by
        rcases Finset.mem_union.mp hm_mem with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · rcases Finset.mem_image.mp h2 with ⟨j, hjJ, rfl⟩
          have h := (hmemJ j).mp hjJ
          exact div_pos h.2 h.1
      refine ⟨m / 2, by linarith, fun r hr =>
        lt_of_lt_of_le (by linarith) (show m ≤ r from hm_min r hr)⟩
    · refine ⟨1, by norm_num, fun r hr => False.elim (hne ⟨r, hr⟩)⟩
  obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ := hex_c₀
  -- Pick `c₁ > c₀` strictly above every element of `pairSlopes ∪ J-slopes`.
  have hex_c₁ : ∃ c₁ : ℝ, c₀ < c₁ ∧
      (∀ r ∈ pairSlopes, r < c₁) ∧
      (∀ j ∈ J, (A (s.steps j)).2 / (A (s.steps j)).1 < c₁) := by
    let allS : Finset ℝ := insert c₀ (pairSlopes ∪
      J.image fun j => (A (s.steps j)).2 / (A (s.steps j)).1)
    obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image allS id ⟨c₀, Finset.mem_insert_self _ _⟩
    refine ⟨M + 1, lt_of_le_of_lt (show c₀ ≤ M from hM_max c₀ (Finset.mem_insert_self _ _))
        (by linarith),
      fun r hr => lt_of_le_of_lt
        (show r ≤ M from hM_max r (Finset.mem_insert_of_mem (Finset.mem_union_left _ hr)))
        (by linarith),
      fun j hj => lt_of_le_of_lt
        (show (A (s.steps j)).2 / (A (s.steps j)).1 ≤ M from
          hM_max _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))) (by linarith)⟩
  obtain ⟨c₁, hc₀_lt_c₁, hc₁_pair, hc₁_J⟩ := hex_c₁
  -- Note: `ℓOf c` is injective on `Fin n` whenever `c ∉ pairSlopes` and `c ≠ 0`!
  -- Wait: if `(V j).1 = (V k).1` (`j ≠ k`), then `ℓOf c V j = ℓOf c V k` iff `(V j).2 = (V k).2`,
  -- impossible since `V j ≠ V k`!
  have hℓ_inj : ∀ c : ℝ, c ∉ pairSlopes →
      ∀ j k : Fin n, j ≠ k → ℓOf c (s.waypoint π j.val) ≠ ℓOf c (s.waypoint π k.val) := by
    intro c hc j k hjk heq
    change c * (V j).1 - (V j).2 = c * (V k).1 - (V k).2 at heq
    by_cases hx : (V j).1 = (V k).1
    · rw [hx] at heq
      have hy : (V j).2 = (V k).2 := by linarith
      exact hV_ne j k hjk (Prod.ext hx hy)
    · have hne : (V k).1 - (V j).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have hc_eq : c = ((V k).2 - (V j).2) / ((V k).1 - (V j).1) := by
        rw [eq_div_iff hne]; linarith
      exact hc (hc_eq ▸ Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩)
  have hc₀_not : c₀ ∉ pairSlopes := fun h =>
    lt_irrefl c₀ (hc₀_lt c₀ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hc₀_pos⟩)))
  have hc₁_not : c₁ ∉ pairSlopes := fun h => lt_irrefl c₁ (hc₁_pair c₁ h)
  -- Maximizers `k₀` for `c₀` and `k₁` for `c₁`.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin n => ℓOf c₀ (s.waypoint π j.val)) huniv_ne
  obtain ⟨k₁, -, hk₁_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin n => ℓOf c₁ (s.waypoint π j.val)) huniv_ne
  have hk₀_strict : ∀ j : Fin n, j ≠ k₀ →
      ℓOf c₀ (s.waypoint π j.val) < ℓOf c₀ (s.waypoint π k₀.val) := fun j hjk =>
    lt_of_le_of_ne (hk₀_max j (Finset.mem_univ _)) (hℓ_inj c₀ hc₀_not j k₀ hjk)
  have hk₁_strict : ∀ j : Fin n, j ≠ k₁ →
      ℓOf c₁ (s.waypoint π j.val) < ℓOf c₁ (s.waypoint π k₁.val) := fun j hjk =>
    lt_of_le_of_ne (hk₁_max j (Finset.mem_univ _)) (hℓ_inj c₁ hc₁_not j k₁ hjk)
  -- Incoming step at `k₀` is not in `J`.
  have hu₀_notJ : π ((finRotate n)⁻¹ k₀) ∉ J := by
    intro hmem
    have hprev_ne : (finRotate n)⁻¹ k₀ ≠ k₀ := fun h =>
      finRotate_ne_self_of_ge_two (by omega) k₀ ((congrArg (finRotate n) h).symm.trans
        (Equiv.apply_symm_apply _ k₀))
    have hlt := hk₀_strict ((finRotate n)⁻¹ k₀) hprev_ne
    have hdiff : ℓOf c₀ (s.steps (π ((finRotate n)⁻¹ k₀))) =
        ℓOf c₀ (s.waypoint π k₀.val) - ℓOf c₀ (s.waypoint π ((finRotate n)⁻¹ k₀).val) := by
      rw [← s.waypoint_sub_prev (by omega) π k₀, map_sub]
    have hpos_diff : 0 < c₀ * (A (s.steps (π ((finRotate n)⁻¹ k₀)))).1 -
        (A (s.steps (π ((finRotate n)⁻¹ k₀)))).2 := by
      change ℓOf c₀ (s.steps (π ((finRotate n)⁻¹ k₀))) > 0; linarith
    have hq := (hmemJ _).mp hmem
    have hlt_sl : c₀ < (A (s.steps (π ((finRotate n)⁻¹ k₀)))).2 /
        (A (s.steps (π ((finRotate n)⁻¹ k₀)))).1 :=
      hc₀_lt _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
    rw [lt_div_iff₀ hq.1] at hlt_sl
    linarith
  -- Outgoing step at `k₁` is not in `J`.
  have hv₁_notJ : π k₁ ∉ J := by
    intro hmem
    have hnext_ne : finRotate n k₁ ≠ k₁ := finRotate_ne_self_of_ge_two (by omega) k₁
    have hlt := hk₁_strict (finRotate n k₁) hnext_ne
    have hwp_next : s.waypoint π (finRotate n k₁).val - s.waypoint π k₁.val = s.steps (π k₁) :=
      s.waypoint_next_sub (by omega) π k₁
    have hdiff : ℓOf c₁ (s.steps (π k₁)) =
        ℓOf c₁ (s.waypoint π (finRotate n k₁).val) - ℓOf c₁ (s.waypoint π k₁.val) := by
      rw [← hwp_next, map_sub]
    have hneg_diff : c₁ * (A (s.steps (π k₁))).1 - (A (s.steps (π k₁))).2 < 0 := by
      change ℓOf c₁ (s.steps (π k₁)) < 0; linarith
    have hq := (hmemJ _).mp hmem
    have hlt_sl := hc₁_J _ hmem
    rw [div_lt_iff₀ hq.1] at hlt_sl
    linarith
  -- Jarvis-march induction on `|(Finset.univ.filter fun j => (V k).1 < (V j).1)|`.
  let Right : Fin n → Finset (Fin n) := fun k =>
    Finset.univ.filter fun j : Fin n => (V k).1 < (V j).1
  have hmarch : ∀ m : ℕ, ∀ (k : Fin n) (c : ℝ), (Right k).card ≤ m →
      0 < c → c < c₁ →
      (∀ j : Fin n, j ≠ k → ℓOf c (s.waypoint π j.val) < ℓOf c (s.waypoint π k.val)) →
      π ((finRotate n)⁻¹ k) ∉ J →
      s.HasMarkedSupportingChord J π ∨ s.IsProtectedExposedCorner b₀ b₁ π := by
    intro m
    induction m with
    | zero =>
      intro k c hm hc hc_lt hexp huJ
      -- If `Right k = ∅`, then `k = k₁`, so `π k ∉ J`, giving a protected exposed corner!
      have hkk₁ : k = k₁ := by
        by_contra hne
        have h1 := hexp k₁ (Ne.symm hne)
        have h2 := hk₁_strict k hne
        change c * (V k₁).1 - (V k₁).2 < c * (V k).1 - (V k).2 at h1
        change c₁ * (V k).1 - (V k).2 < c₁ * (V k₁).1 - (V k₁).2 at h2
        have hx_lt : (V k).1 < (V k₁).1 := by nlinarith
        have hk₁_in : k₁ ∈ Right k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
        have hpos : 0 < (Right k).card := Finset.card_pos.mpr ⟨k₁, hk₁_in⟩
        omega
      rw [hkk₁] at hexp huJ
      exact Or.inr (hprotected_of_exposed k₁ c hc hexp huJ hv₁_notJ)
    | succ m ih =>
      intro k c hm hc hc_lt hexp huJ
      by_cases hvJ : π k ∈ J
      · -- `k ≠ k₁` since `π k₁ ∉ J`, so `k₁ ∈ Right k`.
        have hkk₁ : k ≠ k₁ := fun h => hv₁_notJ (h ▸ hvJ)
        have hk₁_in : k₁ ∈ Right k := by
          have h1 := hexp k₁ (Ne.symm hkk₁)
          have h2 := hk₁_strict k hkk₁
          change c * (V k₁).1 - (V k₁).2 < c * (V k).1 - (V k).2 at h1
          change c₁ * (V k).1 - (V k).2 < c₁ * (V k₁).1 - (V k₁).2 at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith⟩
        -- Pick `k' ∈ Right k` minimizing slope `((V j).2 - (V k).2) / ((V j).1 - (V k).1)`.
        obtain ⟨k', hk'_mem, hk'_min⟩ := Finset.exists_min_image (Right k)
          (fun j : Fin n => ((V j).2 - (V k).2) / ((V j).1 - (V k).1)) ⟨k₁, hk₁_in⟩
        have hxk' : (V k).1 < (V k').1 := (Finset.mem_filter.mp hk'_mem).2
        have hkk' : k ≠ k' := fun h => lt_irrefl _ (h ▸ hxk')
        let cstar : ℝ := ((V k').2 - (V k).2) / ((V k').1 - (V k).1)
        have hc_lt_cstar : c < cstar := by
          have h1 := hexp k' (Ne.symm hkk')
          change c * (V k').1 - (V k').2 < c * (V k).1 - (V k).2 at h1
          dsimp only [cstar]
          rw [lt_div_iff₀ (sub_pos.mpr hxk')]
          linarith
        have hcstar_lt_c₁ : cstar < c₁ :=
          hc₁_pair cstar (Finset.mem_image.mpr ⟨(k, k'), Finset.mem_univ _, rfl⟩)
        -- All `j ≠ k, k'` satisfy `0 < det2 (V k' - V k) (V j - V k)`.
        have hsuppV : ∀ j : Fin n, j ≠ k → j ≠ k' →
            0 < det2 (V k' - V k) (V j - V k) := by
          intro j hjk hjk'
          have hdet_eq : det2 (V k' - V k) (V j - V k) =
              ((V k').1 - (V k).1) * ((V j).2 - (V k).2 - cstar * ((V j).1 - (V k).1)) := by
            simp only [det2, Prod.fst_sub, Prod.snd_sub, cstar]
            field_simp [(sub_pos.mpr hxk').ne']
          rw [hdet_eq]
          apply mul_pos (sub_pos.mpr hxk')
          by_cases hxj : (V k).1 < (V j).1
          · have hj_in : j ∈ Right k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
            have hle := hk'_min j hj_in
            have hne_sl : cstar ≠ ((V j).2 - (V k).2) / ((V j).1 - (V k).1) := by
              intro hEq
              have h0 : det2 (V k' - V k) (V j - V k) = 0 := by
                rw [hdet_eq, hEq]
                have hpos : (V j).1 - (V k).1 ≠ 0 := (sub_pos.mpr hxj).ne'
                field_simp [hpos]; ring
              exact hV_ncol k k' j hkk' (Ne.symm hjk') (Ne.symm hjk) h0
            have hlt_sl : cstar < ((V j).2 - (V k).2) / ((V j).1 - (V k).1) :=
              lt_of_le_of_ne hle hne_sl
            rw [lt_div_iff₀ (sub_pos.mpr hxj)] at hlt_sl
            linarith
          · push Not at hxj
            have h1 := hexp j hjk
            change c * (V j).1 - (V j).2 < c * (V k).1 - (V k).2 at h1
            nlinarith
        by_cases hu'J : π ((finRotate n)⁻¹ k') ∈ J
        · -- Marked supporting chord `(k, k')`!
          refine Or.inl ⟨k, k', hkk', hvJ, hu'J, Or.inr fun j hjk hjk' => ?_⟩
          have h := hsuppV j hjk hjk'
          have h1 : V k' - V k = A (s.waypoint π k'.val - s.waypoint π k.val) :=
            (map_sub A _ _).symm
          have h2 : V j - V k = A (s.waypoint π j.val - s.waypoint π k.val) := (map_sub A _ _).symm
          rw [h1, h2, det2_coneEquiv hD] at h
          exact (div_pos_iff.mp h).resolve_right (fun hc' => by linarith) |>.1
        · -- Recurse on `k'` with `c' = cstar + δ < c₁`!
          -- Note `ℓOf cstar (V k') = ℓOf cstar (V k)` and `ℓOf cstar (V j) < ℓOf cstar (V k')`
          -- for all `j ≠ k, k'`.
          have htie : ℓOf cstar (s.waypoint π k'.val) = ℓOf cstar (s.waypoint π k.val) := by
            change cstar * (V k').1 - (V k').2 = cstar * (V k).1 - (V k).2
            dsimp only [cstar]
            have hpos : (V k').1 - (V k).1 ≠ 0 := (sub_pos.mpr hxk').ne'
            field_simp [hpos]; ring
          have hgap : ∀ j : Fin n, j ≠ k → j ≠ k' →
              0 < ℓOf cstar (s.waypoint π k'.val) - ℓOf cstar (s.waypoint π j.val) := by
            intro j hjk hjk'
            rw [htie]
            have h := hsuppV j hjk hjk'
            have hdet_eq : det2 (V k' - V k) (V j - V k) =
                ((V k').1 - (V k).1) *
                  (ℓOf cstar (s.waypoint π k.val) - ℓOf cstar (s.waypoint π j.val)) := by
              change _ = ((V k').1 - (V k).1) *
                ((cstar * (V k).1 - (V k).2) - (cstar * (V j).1 - (V j).2))
              simp only [det2, Prod.fst_sub, Prod.snd_sub, cstar]
              field_simp [(sub_pos.mpr hxk').ne']
              ring
            rw [hdet_eq] at h
            exact pos_of_mul_pos_right h (sub_pos.mpr hxk').le
          -- Pick small `δ > 0` so `c' = cstar + δ < c₁` and `k'` strictly maximizes `ℓOf c'`.
          let others : Finset (Fin n) := Finset.univ.filter fun j => j ≠ k ∧ j ≠ k'
          have hex_δ : ∃ δ : ℝ, 0 < δ ∧ cstar + δ < c₁ ∧
              ∀ j ∈ others, δ * |(V j).1 - (V k').1| <
                ℓOf cstar (s.waypoint π k'.val) - ℓOf cstar (s.waypoint π j.val) := by
            let caps : Finset ℝ := insert (c₁ - cstar) (others.image fun j =>
              (ℓOf cstar (s.waypoint π k'.val) - ℓOf cstar (s.waypoint π j.val)) /
                (|(V j).1 - (V k').1| + 1))
            obtain ⟨μ, hμ_mem, hμ_min⟩ :=
              Finset.exists_min_image caps id ⟨c₁ - cstar, Finset.mem_insert_self _ _⟩
            have hμ_pos : 0 < μ := by
              rcases Finset.mem_insert.mp hμ_mem with rfl | him
              · linarith
              · rcases Finset.mem_image.mp him with ⟨j, hj, rfl⟩
                rcases (Finset.mem_filter.mp hj).2 with ⟨hjk, hjk'⟩
                exact div_pos (hgap j hjk hjk') (by positivity)
            refine ⟨μ / 2, by linarith, ?_, ?_⟩
            · have hle : μ ≤ c₁ - cstar := hμ_min _ (Finset.mem_insert_self _ _)
              linarith
            · intro j hj
              have hle : μ ≤ (ℓOf cstar (s.waypoint π k'.val) - ℓOf cstar (s.waypoint π j.val)) /
                  (|(V j).1 - (V k').1| + 1) :=
                hμ_min _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
              have h1 : μ / 2 < (ℓOf cstar (s.waypoint π k'.val) - ℓOf cstar (s.waypoint π j.val)) /
                  (|(V j).1 - (V k').1| + 1) := by linarith
              rw [lt_div_iff₀ (by positivity)] at h1
              have h2 : (μ / 2) * |(V j).1 - (V k').1| ≤ (μ / 2) * (|(V j).1 - (V k').1| + 1) := by
                nlinarith
              linarith
          obtain ⟨δ, hδ_pos, hc'_lt, hδ_gap⟩ := hex_δ
          have hk'_strict : ∀ j : Fin n, j ≠ k' →
              ℓOf (cstar + δ) (s.waypoint π j.val) < ℓOf (cstar + δ) (s.waypoint π k'.val) := by
            intro j hjk'
            change (cstar + δ) * (V j).1 - (V j).2 < (cstar + δ) * (V k').1 - (V k').2
            by_cases hjk : j = k
            · subst hjk
              have htie' : cstar * (V k').1 - (V k').2 = cstar * (V j).1 - (V j).2 := htie
              nlinarith
            · have hgj := hδ_gap j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hjk'⟩)
              have habs : (V j).1 - (V k').1 ≤ |(V j).1 - (V k').1| := le_abs_self _
              have hmul : δ * ((V j).1 - (V k').1) ≤ δ * |(V j).1 - (V k').1| :=
                mul_le_mul_of_nonneg_left habs hδ_pos.le
              change δ * |(V j).1 - (V k').1| <
                (cstar * (V k').1 - (V k').2) - (cstar * (V j).1 - (V j).2) at hgj
              linarith
          have hRight_lt : (Right k').card < (Right k).card := by
            refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans hxk' (Finset.mem_filter.mp hj).2⟩
            · exact lt_irrefl _ (Finset.mem_filter.mp (hsub hk'_mem)).2
          exact ih k' (cstar + δ) (by omega) (by linarith) hc'_lt hk'_strict hu'J
      · -- Neither incident step at `k` is in `J`: protected exposed corner!
        exact Or.inr (hprotected_of_exposed k c hc hexp huJ hvJ)
  exact hmarch (Right k₀).card k₀ c₀ le_rfl hc₀_pos hc₀_lt_c₁ hk₀_strict hu₀_notJ


/-- Vertex reflection `k ↦ -k` on `Fin n` matching `s.waypoint (π * reversePerm n) k.val =
-s.waypoint π (negFin k).val`. -/
private def negVertex {n : ℕ} [NeZero n] (k : Fin n) : Fin n := -k

private lemma waypoint_comp_reversePerm_fin {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.waypoint (π * reversePerm n) k.val = -s.waypoint π (-k).val := by
  rw [s.waypoint_comp_reversePerm π k.val k.isLt.le]
  by_cases hk0 : k = 0
  · subst hk0
    simp [s.waypoint_zero]
  · have hval : (-k).val = n - k.val := by
      rw [Fin.val_neg']
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval]

private lemma reversePerm_finRotate_inv {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) :
    reversePerm n ((finRotate n)⁻¹ k) = -k := by
  have h1 : (finRotate n)⁻¹ k = k - 1 := by
    apply (finRotate n).injective
    change (finRotate n) ((finRotate n).symm k) = _
    rw [Equiv.apply_symm_apply]
    rcases n with _ | m
    · omega
    · by_cases hk0 : k = 0
      · subst hk0
        have hsub : (0 - 1 : Fin (m + 1)) = Fin.last m := by
          apply Fin.ext
          rw [zero_sub, Fin.val_neg', Fin.val_last]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, finRotate_last]
      · have hne : k - 1 ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_last, Fin.val_sub] at hv
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          have hkp : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk0 (Fin.ext h0))
          rw [h1v] at hv
          have hmod : (m + 1 - 1 + k.val) % (m + 1) = k.val - 1 := by
            have : m + 1 - 1 + k.val = (m + 1) + (k.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hv; omega
        apply Fin.ext
        rw [finRotate_val_of_ne_last hne, Fin.val_sub]
        have h1v : (1 : Fin (m + 1)).val = 1 := by
          change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
        have hkp : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk0 (Fin.ext h0))
        rw [h1v]
        have hmod : (m + 1 - 1 + k.val) % (m + 1) = k.val - 1 := by
          have : m + 1 - 1 + k.val = (m + 1) + (k.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
  rw [h1, reversePerm_apply]
  apply Fin.ext
  rw [Fin.val_rev, Fin.val_sub, Fin.val_neg']
  have h1v : (1 : Fin n).val = 1 := by
    change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1v]
  by_cases hk0 : k.val = 0
  · rw [hk0, add_zero, Nat.mod_eq_of_lt (by omega), Nat.sub_zero, Nat.mod_self]
    omega
  · have hmod : (n - 1 + k.val) % n = k.val - 1 := by
      have : n - 1 + k.val = n + (k.val - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma reversePerm_eq_finRotate_inv_neg {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) :
    reversePerm n k = (finRotate n)⁻¹ (-k) := by
  have h := reversePerm_finRotate_inv hn (-k)
  rw [neg_neg] at h
  have hinv : reversePerm n (reversePerm n ((finRotate n)⁻¹ (-k))) = reversePerm n k :=
    congrArg (reversePerm n) h
  simpa [reversePerm_apply, Fin.rev_rev] using hinv.symm

private lemma hasMarkedSupportingChord_of_rev {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : StepList n)
    (J : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (h : s.HasMarkedSupportingChord J (π * reversePerm n)) :
    s.HasMarkedSupportingChord J π := by
  rcases h with ⟨p', q', hpq', hp'J, hq'J, hsupp⟩
  refine ⟨-q', -p', fun heq => hpq' (neg_inj.mp heq).symm, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.coe_mul, Function.comp_apply, reversePerm_finRotate_inv hn q'] at hq'J
    exact hq'J
  · rw [Equiv.Perm.coe_mul, Function.comp_apply, reversePerm_eq_finRotate_inv_neg hn p'] at hp'J
    exact hp'J
  · have hdet_eq : ∀ j : Fin n,
        det2 (s.waypoint π (-p').val - s.waypoint π (-q').val)
          (s.waypoint π j.val - s.waypoint π (-q').val) =
        -det2 (s.waypoint (π * reversePerm n) q'.val - s.waypoint (π * reversePerm n) p'.val)
          (s.waypoint (π * reversePerm n) (-j).val - s.waypoint (π * reversePerm n) p'.val) := by
      intro j
      rw [s.waypoint_comp_reversePerm_fin π q', s.waypoint_comp_reversePerm_fin π p',
        s.waypoint_comp_reversePerm_fin π (-j), neg_neg]
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
      ring
    rcases hsupp with hneg | hpos
    · refine Or.inr fun j hjq hjp => ?_
      rw [hdet_eq j]
      linarith [hneg (-j) (fun heq => hjp (by rw [← neg_neg j, heq]))
        (fun heq => hjq (by rw [← neg_neg j, heq]))]
    · refine Or.inl fun j hjq hjp => ?_
      rw [hdet_eq j]
      linarith [hpos (-j) (fun heq => hjp (by rw [← neg_neg j, heq]))
        (fun heq => hjq (by rw [← neg_neg j, heq]))]

open Classical in
/-- **Unoriented Angular-Sweep Dichotomy**: for every general-position simple walk `π` of length
`n ≥ 4` and boundary rays `b₀, b₁` with `det2 b₀ b₁ > 0` (no step on `ℝ_{>0} b₀` or `ℝ_{>0} b₁`),
either `π` admits a marked supporting chord for
`J = {j | 0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁}`, or `π` admits a protected exposed
counterclockwise corner, or `π * reversePerm n` admits a protected exposed counterclockwise
corner. -/
theorem exists_markedSupportingChord_or_protectedCorner {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁)
    (hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s.steps i) b₁ ∧ det2 b₀ (s.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s.steps i) ∧ det2 (s.steps i) b₁ = 0))
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁
    s.HasMarkedSupportingChord J π ∨
      s.IsProtectedExposedCorner b₀ b₁ π ∨
      s.IsProtectedExposedCorner b₀ b₁ (π * reversePerm n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ccw, hccw⟩ := s.exists_orient_exposed_turn (by omega) hgp π hsimp
  cases ccw
  · -- Clockwise: apply the CCW dichotomy to `π * reversePerm n`.
    have hccw_rev : ∀ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
        (∀ j : Fin n, j ≠ k →
          ℓ (s.waypoint (π * reversePerm n) j.val) < ℓ (s.waypoint (π * reversePerm n) k.val)) →
        0 < det2 (s.steps ((π * reversePerm n) ((finRotate n)⁻¹ k)))
          (s.steps ((π * reversePerm n) k)) := by
      intro k ℓ hexp
      have hneg_exp : ∀ j : Fin n, j ≠ -k →
          (-ℓ) (s.waypoint π j.val) < (-ℓ) (s.waypoint π (-k).val) := by
        intro j hjk
        have hlt := hexp (-j) (fun heq => hjk (by rw [← neg_neg j, heq]))
        rw [s.waypoint_comp_reversePerm_fin π (-j), neg_neg,
          s.waypoint_comp_reversePerm_fin π k, map_neg, map_neg] at hlt
        simpa using hlt
      have hturn := hccw (-k) (-ℓ) hneg_exp
      simp only [Bool.false_eq_true, ↓reduceIte] at hturn
      simp only [Equiv.Perm.coe_mul, Function.comp_apply,
        reversePerm_finRotate_inv (by omega) k, reversePerm_eq_finRotate_inv_neg (by omega) k]
      simp only [det2] at hturn ⊢
      linarith
    rcases s.exists_markedSupportingChord_or_protectedCorner_of_ccw hn hgp hD hno_ray
        (π * reversePerm n) hccw_rev with hchord | hprot
    · exact Or.inl (s.hasMarkedSupportingChord_of_rev (by omega) _ π hchord)
    · exact Or.inr (Or.inr hprot)
  · -- Counterclockwise: apply the CCW dichotomy directly to `π`.
    have hccw' : ∀ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
        (∀ j : Fin n, j ≠ k → ℓ (s.waypoint π j.val) < ℓ (s.waypoint π k.val)) →
        0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) := fun k ℓ hexp => by
      simpa using hccw k ℓ hexp
    rcases s.exists_markedSupportingChord_or_protectedCorner_of_ccw hn hgp hD hno_ray π hccw' with
      hchord | hprot
    · exact Or.inl hchord
    · exact Or.inr (Or.inl hprot)


open Classical in
/-- **Angular-Alternative Probability Reduction**: for every general-position step list
`s : StepList n` (`n ≥ 4`) and boundary rays `b₀, b₁` with `det2 b₀ b₁ > 0` (no step on
`ℝ_{>0} b₀` or `ℝ_{>0} b₁`), letting `J = {j | 0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁}`,
`s.treatProb` is bounded by the supporting-chord cost `(2 |J| + 4 |J| H_{n - 2}) / (n - 1)` plus
twice the probability of a simple walk having a protected exposed counterclockwise corner. -/
theorem treatProb_le_supportingChord_add_two_protectedCorner {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {b₀ b₁ : Plane} (hD : 0 < det2 b₀ b₁)
    (hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s.steps i) b₁ ∧ det2 b₀ (s.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s.steps i) ∧ det2 (s.steps i) b₁ = 0)) :
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      0 < det2 b₀ (s.steps j) ∧ 0 < det2 (s.steps j) b₁
    s.treatProb ≤
      (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) +
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) / (n.factorial : ℝ) := by
  intro J
  let S_chord : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => s.HasMarkedSupportingChord J π
  let S_prot : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π
  let S_prot_rev : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π =>
      s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ (π * reversePerm n)
  have hsub : (Finset.univ.filter s.IsSimpleWalk) ⊆ S_chord ∪ S_prot ∪ S_prot_rev := by
    intro π hπ
    have hsimp : s.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
    rcases s.exists_markedSupportingChord_or_protectedCorner hn hgp hD hno_ray π hsimp with
      h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h3⟩)
  have hrev_card : S_prot_rev.card = S_prot.card := by
    refine Finset.card_bij (fun π _ => π * reversePerm n) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hs, hp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (s.isSimpleWalk_comp_reversePerm π).mpr hs, hp⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hs, hp⟩
      refine ⟨σ * (reversePerm n)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
      · exact (s.isSimpleWalk_comp_reversePerm _).mp (by rwa [mul_assoc, inv_mul_cancel, mul_one])
      · rwa [mul_assoc, inv_mul_cancel, mul_one]
  have hcard_le : (Finset.univ.filter s.IsSimpleWalk).card ≤ S_chord.card + 2 * S_prot.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S_chord ∪ S_prot) S_prot_rev
    have h3 := Finset.card_union_le S_chord S_prot
    omega
  have hprob_eq :
      s.treatProb = ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ) := by
    simp only [treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hchord_le : (S_chord.card : ℝ) ≤
      (n.factorial : ℝ) *
        ((2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1)) :=
    s.card_hasMarkedSupportingChord_le (by omega) J
  rw [hprob_eq]
  calc ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ)
      ≤ ((S_chord.card : ℝ) + 2 * (S_prot.card : ℝ)) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfac_pos.le
        exact_mod_cast hcard_le
    _ = (S_chord.card : ℝ) / (n.factorial : ℝ) + 2 * (S_prot.card : ℝ) / (n.factorial : ℝ) := by
        ring
    _ ≤ (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) +
        2 * (S_prot.card : ℝ) / (n.factorial : ℝ) := by
        have hchord_div : (S_chord.card : ℝ) / (n.factorial : ℝ) ≤
            (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) := by
          rw [div_le_iff₀ hfac_pos, mul_comm]
          exact hchord_le
        linarith

end StepList

end Rwd
