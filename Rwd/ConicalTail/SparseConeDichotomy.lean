/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.PosStepRankSpread
public import Rwd.ConicalTail.ThreeConeDepth

/-!
# General-Position Sparse-Cone 3-Cone Dichotomy

For any general-position step list `s : StepList n` (`n ≥ 4`, `d ≤ n`) separated by `x = 0`
(`x > 0` on `posIndices n d`, `x < 0` on `negIndices n d`) and any trim parameter `t`
(`1 ≤ t`, `2 * t < n - d`), we partition:
- `negIndices n d` by `negRank` into `negBot s d t`, `negMid s d t`, `negTop s d t`
  (sizes `t`, `n - d - 2 * t`, `t`);
- `posIndices n d` by `(negRight s d p).card` and `(negLeft s d p).card` into
  `posLow s d t`, `posMid s d t`, `posHigh s d t` (disjoint union of total size `d`).

Main results:
1. **`threeCone_posLow_posHigh_negMid`**: `(posLow, posHigh, negMid)` has cyclically positive
   determinants, giving `|posLow| * |posHigh| * (n - d - 2 * t) ≤ s.strictEnclosingTripleCount`.
2. **`threeCone_negBot_negTop_posMid`**: `(negBot, negTop, posMid)` has cyclically positive
   determinants, giving `t * t * |posMid| ≤ s.strictEnclosingTripleCount`.
3. **`treatProb_le_two_div_of_posLow_mul_posHigh`** &
   **`treatProb_le_two_div_of_posMid`**: Direct `2 / (n - 1)` closure whenever either 3-cone
   product exceeds `20 * (n - 1) * (n - 2) * log (12 * F(d))`.
4. **`sparse_cone_dichotomy_of_gt_two_div`**: At linear trim `t = (n - d) / 4`, every
   general-position hypothetical counterexample (`24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`,
   `s.HasClosedDepth d`, `2 / (n - 1) < s.treatProb`) satisfies BOTH
   `|posLow| * |posHigh| < 80 * n * log (12 * F(d))` AND
   `t^2 * |posMid| < 20 * (n - 1) * (n - 2) * log (12 * F(d))`
   with `|posLow| + |posMid| + |posHigh| = d`.
-/

@[expose] public section

namespace Rwd

namespace SparseConeDichotomy

open StepList PosStepRankEnergy ThreeConeClosure ThreeConeDepth

/-- Bottom `t` negative-`x` steps by `negRank`. -/
noncomputable def negBot {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (negIndices n d).filter fun u => s.negRank d u < t

/-- Middle `n - d - 2 * t` negative-`x` steps by `negRank`. -/
noncomputable def negMid {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (negIndices n d).filter fun u => t ≤ s.negRank d u ∧ s.negRank d u < n - d - t

/-- Top `t` negative-`x` steps by `negRank`. -/
noncomputable def negTop {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (negIndices n d).filter fun u => n - d - t ≤ s.negRank d u

/-- Positive-`x` steps with fewer than `t` negative-`x` steps in `negRight`. -/
noncomputable def posLow {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (posIndices n d).filter fun p => (negRight s d p).card < t

/-- Positive-`x` steps with fewer than `t` negative-`x` steps in `negLeft`. -/
noncomputable def posHigh {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (posIndices n d).filter fun p => (negLeft s d p).card < t

/-- Positive-`x` steps with at least `t` negative-`x` steps on both sides. -/
noncomputable def posMid {n : ℕ} (s : StepList n) (d t : ℕ) : Finset (Fin n) := by
  classical
  exact (posIndices n d).filter fun p =>
    t ≤ (negRight s d p).card ∧ t ≤ (negLeft s d p).card

/-- Local `negRank` bijection on `negIndices n d`. -/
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
    · exfalso; have hij := hinj hi hj heq; subst hij; exact lt_irrefl _ hr
    · exfalso; have := hmono j hj i hi hgt; omega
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
  exact Finset.mem_image.mp (him_eq.symm ▸ Finset.mem_range.mpr hr)

/-- Sign of `det2 (s.steps i) (s.steps j)` for two negative-`x` steps. -/
private lemma det2_neg_iff {n : ℕ} (s : StepList n) {i j : Fin n}
    (hxi : (s.steps i).1 < 0) (hxj : (s.steps j).1 < 0) :
    0 < det2 (s.steps i) (s.steps j) ↔ s.negSlope i < s.negSlope j := by
  have heq : det2 (s.steps i) (s.steps j) =
      (s.steps i).1 * (s.steps j).1 * (s.negSlope j - s.negSlope i) := by
    simp only [det2, negSlope]; field_simp [hxi.ne, hxj.ne]
  rw [heq]
  have hpos : 0 < (s.steps i).1 * (s.steps j).1 := mul_pos_of_neg_of_neg hxi hxj
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hpos (sub_pos.mpr h)

/-- Exact identity `det2 p u = x_p * (-x_u) * (y_p / x_p - negSlope u)` for `x_p > 0, x_u < 0`. -/
private lemma det2_pos_neg_eq {n : ℕ} (s : StepList n) {p u : Fin n}
    (hxp : 0 < (s.steps p).1) (hxu : (s.steps u).1 < 0) :
    det2 (s.steps p) (s.steps u) =
      (s.steps p).1 * (-(s.steps u).1) * ((s.steps p).2 / (s.steps p).1 - s.negSlope u) := by
  simp only [det2, negSlope]; field_simp [hxp.ne', hxu.ne]; ring

/-- `negRight s d p` is an initial segment in `negRank` of size `(negRight s d p).card`. -/
private lemma mem_negRight_iff_rank_lt {n d : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    {p u : Fin n} (hp : p ∈ posIndices n d) (hu : u ∈ negIndices n d) :
    u ∈ negRight s d p ↔ s.negRank d u < (negRight s d p).card := by
  classical
  have ⟨hlt, hiff, hsurj⟩ := negRank_bij (by omega) hdn hgp hdown
  have hxp : 0 < (s.steps p).1 := hup p (Finset.mem_filter.mp hp).2
  have hdown_mem : ∀ v ∈ negIndices n d,
      v ∈ negRight s d p ↔ s.negSlope v < (s.steps p).2 / (s.steps p).1 := by
    intro v hv
    have hxv : (s.steps v).1 < 0 := hdown v (Finset.mem_filter.mp hv).2
    have hprod : 0 < (s.steps p).1 * (-(s.steps v).1) := mul_pos hxp (neg_pos.mpr hxv)
    simp only [negRight, Finset.mem_filter, hv, true_and, det2_pos_neg_eq s hxp hxv]
    constructor
    · intro h; nlinarith
    · intro h; exact mul_pos hprod (sub_pos.mpr h)
  have hclosed : ∀ v ∈ negRight s d p, ∀ w ∈ negIndices n d,
      s.negRank d w < s.negRank d v → w ∈ negRight s d p := by
    intro v hv w hw hr
    have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hv).1
    have hsl : s.negSlope w < s.negSlope v := (hiff w hw v hvN).mp hr
    have hvsl := (hdown_mem v hvN).mp hv
    exact (hdown_mem w hw).mpr (lt_trans hsl hvsl)
  have him : (negRight s d p).image (s.negRank d) = Finset.range (negRight s d p).card := by
    have hinj : Set.InjOn (s.negRank d) (negRight s d p : Set (Fin n)) := by
      intro x hx y hy heq
      have hxN : x ∈ negIndices n d := (Finset.mem_filter.mp hx).1
      have hyN : y ∈ negIndices n d := (Finset.mem_filter.mp hy).1
      by_contra hne
      rcases lt_trichotomy (s.negSlope x) (s.negSlope y) with h1 | h2 | h3
      · have := (hiff x hxN y hyN).mpr h1; omega
      · exact hne (s.negSlope_injOn (by omega) hgp hdown hxN hyN h2)
      · have := (hiff y hyN x hxN).mpr h3; omega
    have hcard_im : ((negRight s d p).image (s.negRank d)).card = (negRight s d p).card :=
      Finset.card_image_of_injOn hinj
    -- Any `r ∈ image` has all `r' < r` in `image`, so `image` is a prefix `range k`.
    have hpref : ∀ r ∈ (negRight s d p).image (s.negRank d), ∀ r' < r,
        r' ∈ (negRight s d p).image (s.negRank d) := by
      intro r hr r' hr'
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
      have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hv).1
      obtain ⟨w, hwN, hwr'⟩ := hsurj r' (lt_trans hr' (hlt v hvN))
      exact Finset.mem_image.mpr ⟨w, hclosed v hv w hwN (by omega), hwr'⟩
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_range, hcard_im])
    intro r hr
    rw [Finset.mem_range]
    by_contra hge
    have hsub : Finset.range (r + 1) ⊆ (negRight s d p).image (s.negRank d) := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkr : k = r
      · rwa [hkr]
      · exact hpref r hr k (by omega)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, hcard_im] at hle
    omega
  constructor
  · intro huR
    have : s.negRank d u ∈ (negRight s d p).image (s.negRank d) :=
      Finset.mem_image.mpr ⟨u, huR, rfl⟩
    rw [him, Finset.mem_range] at this
    exact this
  · intro hltR
    have : s.negRank d u ∈ (negRight s d p).image (s.negRank d) := by
      rw [him, Finset.mem_range]; exact hltR
    rcases Finset.mem_image.mp this with ⟨v, hvR, hveq⟩
    have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hvR).1
    have huv : v = u := by
      by_contra hne
      rcases lt_trichotomy (s.negSlope v) (s.negSlope u) with h1 | h2 | h3
      · have := (hiff v hvN u hu).mpr h1; omega
      · exact hne (s.negSlope_injOn (by omega) hgp hdown hvN hu h2)
      · have := (hiff u hu v hvN).mpr h3; omega
    rwa [← huv]

/-- Exact cardinalities of `negBot`, `negMid`, and `negTop`. -/
lemma card_negBot_negMid_negTop {n d t : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) (ht : 2 * t ≤ n - d)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (negBot s d t).card = t ∧
    (negMid s d t).card = n - d - 2 * t ∧
    (negTop s d t).card = t := by
  classical
  have ⟨hlt, hiff, hsurj⟩ := negRank_bij hn hdn hgp hdown
  have hinj : Set.InjOn (s.negRank d) (negIndices n d : Set (Fin n)) := by
    intro x hx y hy heq
    by_contra hne
    rcases lt_trichotomy (s.negSlope x) (s.negSlope y) with h1 | h2 | h3
    · have := (hiff x hx y hy).mpr h1; omega
    · exact hne (s.negSlope_injOn hn hgp hdown hx hy h2)
    · have := (hiff y hy x hx).mpr h3; omega
  refine ⟨?_, ?_, ?_⟩
  · trans (Finset.range t).card
    · refine Finset.card_bij (fun u _ => s.negRank d u) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ hu₁ u₂ hu₂ heq
        exact hinj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq
      · intro r hr
        rw [Finset.mem_range] at hr
        obtain ⟨u, huN, hur⟩ := hsurj r (by omega)
        exact ⟨u, Finset.mem_filter.mpr ⟨huN, by omega⟩, hur⟩
    · exact Finset.card_range t
  · trans (Finset.Ico t (n - d - t)).card
    · refine Finset.card_bij (fun u _ => s.negRank d u) ?_ ?_ ?_
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_Ico.mpr h
      · intro u₁ hu₁ u₂ hu₂ heq
        exact hinj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq
      · intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
        obtain ⟨u, huN, hur⟩ := hsurj r (by omega)
        exact ⟨u, Finset.mem_filter.mpr ⟨huN, by omega, by omega⟩, hur⟩
    · rw [Nat.card_Ico]; omega
  · trans (Finset.Ico (n - d - t) (n - d)).card
    · refine Finset.card_bij (fun u _ => s.negRank d u) ?_ ?_ ?_
      · intro u hu
        have huN := (Finset.mem_filter.mp hu).1
        have hge := (Finset.mem_filter.mp hu).2
        exact Finset.mem_Ico.mpr ⟨hge, hlt u huN⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        exact hinj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq
      · intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
        obtain ⟨u, huN, hur⟩ := hsurj r h2
        exact ⟨u, Finset.mem_filter.mpr ⟨huN, by omega⟩, hur⟩
    · rw [Nat.card_Ico]; omega

/-- `posLow`, `posMid`, `posHigh` partition `posIndices n d` when `2 * t ≤ n - d`. -/
theorem card_posLow_add_posMid_add_posHigh {n d t : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (ht : 2 * t ≤ n - d) (s : StepList n) (hgp : s.IsGeneralPosition) :
    (posLow s d t).card + (posMid s d t).card + (posHigh s d t).card = d := by
  classical
  have hdisjLH : Disjoint (posLow s d t) (posHigh s d t) := by
    rw [Finset.disjoint_left]; intro p hpL hpH
    have hp := (Finset.mem_filter.mp hpL).1
    have h1 := (Finset.mem_filter.mp hpL).2
    have h2 := (Finset.mem_filter.mp hpH).2
    have hsum := card_negLeft_add_card_negRight hn hdn s hgp hp
    omega
  have hdisjLM : Disjoint (posLow s d t) (posMid s d t) := by
    rw [Finset.disjoint_left]; intro p hpL hpM
    have h1 := (Finset.mem_filter.mp hpL).2
    have h2 := (Finset.mem_filter.mp hpM).2.1
    omega
  have hdisjMH : Disjoint (posMid s d t) (posHigh s d t) := by
    rw [Finset.disjoint_left]; intro p hpM hpH
    have h1 := (Finset.mem_filter.mp hpM).2.2
    have h2 := (Finset.mem_filter.mp hpH).2
    omega
  have hunion : posLow s d t ∪ posMid s d t ∪ posHigh s d t = posIndices n d := by
    ext p
    simp only [Finset.mem_union, posLow, posMid, posHigh, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h1 : (negRight s d p).card < t
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : (negLeft s d p).card < t
        · exact Or.inr ⟨hp, h2⟩
        · exact Or.inl (Or.inr ⟨hp, by omega, by omega⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjLH, hdisjMH⟩),
    Finset.card_union_of_disjoint hdisjLM, card_posIndices hdn] at hcard
  exact hcard

/-- **3-Cone #1: `(posLow, posHigh, negMid)` has cyclically positive determinants**. -/
theorem threeCone_posLow_posHigh_negMid {n d t : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (ht : 2 * t < n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (∀ pL ∈ posLow s d t, ∀ pH ∈ posHigh s d t, 0 < det2 (s.steps pL) (s.steps pH)) ∧
    (∀ pH ∈ posHigh s d t, ∀ u ∈ negMid s d t, 0 < det2 (s.steps pH) (s.steps u)) ∧
    (∀ u ∈ negMid s d t, ∀ pL ∈ posLow s d t, 0 < det2 (s.steps u) (s.steps pL)) := by
  classical
  have ⟨_, _, hsurj⟩ := negRank_bij (by omega) hdn hgp hdown
  have hslope_low : ∀ pL ∈ posLow s d t, ∀ u ∈ negMid s d t,
      (s.steps pL).2 / (s.steps pL).1 < s.negSlope u := by
    intro pL hpL u huM
    have hpP : pL ∈ posIndices n d := (Finset.mem_filter.mp hpL).1
    have hltR : (negRight s d pL).card < t := (Finset.mem_filter.mp hpL).2
    have huN : u ∈ negIndices n d := (Finset.mem_filter.mp huM).1
    have hru : t ≤ s.negRank d u := (Finset.mem_filter.mp huM).2.1
    have hu_notR : u ∉ negRight s d pL := by
      rw [mem_negRight_iff_rank_lt hn hdn s hgp hup hdown hpP huN]; omega
    have hxp : 0 < (s.steps pL).1 := hup pL (Finset.mem_filter.mp hpP).2
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
    have hle : det2 (s.steps pL) (s.steps u) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hu_notR (Finset.mem_filter.mpr ⟨huN, hgt⟩)
    have hne : det2 (s.steps pL) (s.steps u) ≠ 0 := by
      have hp_lt : pL.val < d := (Finset.mem_filter.mp hpP).2
      have hu_ge : d ≤ u.val := (Finset.mem_filter.mp huN).2
      have hpu : pL ≠ u := fun h => by rw [h] at hp_lt; omega
      have hne_univ : ({pL} : Finset (Fin n)) ∪ {u} ≠ Finset.univ := by
        intro heq
        have h1 : (({pL} : Finset (Fin n)) ∪ {u}).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by simp)
        rw [heq, Finset.card_univ, Fintype.card_fin] at h1; omega
      simpa only [Finset.sum_singleton] using
        hgp.2 {pL} {u} (Finset.disjoint_singleton.mpr hpu)
          (Finset.singleton_nonempty pL) (Finset.singleton_nonempty u) hne_univ
    have hneg : det2 (s.steps pL) (s.steps u) < 0 := lt_of_le_of_ne hle hne
    rw [det2_pos_neg_eq s hxp hxu] at hneg
    have hprod : 0 < (s.steps pL).1 * (-(s.steps u).1) := mul_pos hxp (neg_pos.mpr hxu)
    nlinarith
  have hslope_high : ∀ pH ∈ posHigh s d t, ∀ u ∈ negMid s d t,
      s.negSlope u < (s.steps pH).2 / (s.steps pH).1 := by
    intro pH hpH u huM
    have hpP : pH ∈ posIndices n d := (Finset.mem_filter.mp hpH).1
    have hltL : (negLeft s d pH).card < t := (Finset.mem_filter.mp hpH).2
    have hsum := card_negLeft_add_card_negRight hn hdn s hgp hpP
    have huN : u ∈ negIndices n d := (Finset.mem_filter.mp huM).1
    have hru : s.negRank d u < n - d - t := (Finset.mem_filter.mp huM).2.2
    have huR : u ∈ negRight s d pH :=
      (mem_negRight_iff_rank_lt hn hdn s hgp hup hdown hpP huN).mpr (by omega)
    have hpos : 0 < det2 (s.steps pH) (s.steps u) := (Finset.mem_filter.mp huR).2
    have hxp : 0 < (s.steps pH).1 := hup pH (Finset.mem_filter.mp hpP).2
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
    rw [det2_pos_neg_eq s hxp hxu] at hpos
    have hprod : 0 < (s.steps pH).1 * (-(s.steps u).1) := mul_pos hxp (neg_pos.mpr hxu)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro pL hpL pH hpH
    obtain ⟨u₀, hu₀N, hr₀⟩ := hsurj t (by omega)
    have hu₀M : u₀ ∈ negMid s d t := Finset.mem_filter.mpr ⟨hu₀N, by omega, by omega⟩
    have h1 := hslope_low pL hpL u₀ hu₀M
    have h2 := hslope_high pH hpH u₀ hu₀M
    have hxpL : 0 < (s.steps pL).1 := hup pL (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).1).2
    have hxpH : 0 < (s.steps pH).1 := hup pH (Finset.mem_filter.mp (Finset.mem_filter.mp hpH).1).2
    have heq : det2 (s.steps pL) (s.steps pH) =
        (s.steps pL).1 * (s.steps pH).1 *
          ((s.steps pH).2 / (s.steps pH).1 - (s.steps pL).2 / (s.steps pL).1) := by
      simp only [det2]; field_simp [hxpL.ne', hxpH.ne']
    rw [heq]
    exact mul_pos (mul_pos hxpL hxpH) (by linarith)
  · intro pH hpH u huM
    have h2 := hslope_high pH hpH u huM
    have hxpH : 0 < (s.steps pH).1 := hup pH (Finset.mem_filter.mp (Finset.mem_filter.mp hpH).1).2
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2
    rw [det2_pos_neg_eq s hxpH hxu]
    exact mul_pos (mul_pos hxpH (neg_pos.mpr hxu)) (sub_pos.mpr h2)
  · intro u huM pL hpL
    have h1 := hslope_low pL hpL u huM
    have hxpL : 0 < (s.steps pL).1 := hup pL (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).1).2
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2
    have hanti : det2 (s.steps u) (s.steps pL) = -det2 (s.steps pL) (s.steps u) := by
      simp only [det2]; ring
    rw [hanti, det2_pos_neg_eq s hxpL hxu]
    have hprod : 0 < (s.steps pL).1 * (-(s.steps u).1) := mul_pos hxpL (neg_pos.mpr hxu)
    nlinarith

/-- **3-Cone #2: `(negBot, negTop, posMid)` has cyclically positive determinants**. -/
theorem threeCone_negBot_negTop_posMid {n d t : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (ht : 2 * t ≤ n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (∀ u ∈ negBot s d t, ∀ v ∈ negTop s d t, 0 < det2 (s.steps u) (s.steps v)) ∧
    (∀ v ∈ negTop s d t, ∀ p ∈ posMid s d t, 0 < det2 (s.steps v) (s.steps p)) ∧
    (∀ p ∈ posMid s d t, ∀ u ∈ negBot s d t, 0 < det2 (s.steps p) (s.steps u)) := by
  classical
  have ⟨_, hiff, _⟩ := negRank_bij (by omega) hdn hgp hdown
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    have huN : u ∈ negIndices n d := (Finset.mem_filter.mp hu).1
    have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hv).1
    have hru : s.negRank d u < t := (Finset.mem_filter.mp hu).2
    have hrv : n - d - t ≤ s.negRank d v := (Finset.mem_filter.mp hv).2
    have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
    have hxv : (s.steps v).1 < 0 := hdown v (Finset.mem_filter.mp hvN).2
    exact (det2_neg_iff s hxu hxv).mpr ((hiff u huN v hvN).mp (by omega))
  · intro v hv p hp
    have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hv).1
    have hpP : p ∈ posIndices n d := (Finset.mem_filter.mp hp).1
    have hrv : n - d - t ≤ s.negRank d v := (Finset.mem_filter.mp hv).2
    have hgeL : t ≤ (negLeft s d p).card := (Finset.mem_filter.mp hp).2.2
    have hsum := card_negLeft_add_card_negRight hn hdn s hgp hpP
    have hv_notR : v ∉ negRight s d p := by
      rw [mem_negRight_iff_rank_lt hn hdn s hgp hup hdown hpP hvN]; omega
    have hle : det2 (s.steps p) (s.steps v) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hv_notR (Finset.mem_filter.mpr ⟨hvN, hgt⟩)
    have hne : det2 (s.steps p) (s.steps v) ≠ 0 := by
      have hp_lt : p.val < d := (Finset.mem_filter.mp hpP).2
      have hv_ge : d ≤ v.val := (Finset.mem_filter.mp hvN).2
      have hpv : p ≠ v := fun h => by rw [h] at hp_lt; omega
      have hne_univ : ({p} : Finset (Fin n)) ∪ {v} ≠ Finset.univ := by
        intro heq
        have h1 : (({p} : Finset (Fin n)) ∪ {v}).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by simp)
        rw [heq, Finset.card_univ, Fintype.card_fin] at h1; omega
      simpa only [Finset.sum_singleton] using
        hgp.2 {p} {v} (Finset.disjoint_singleton.mpr hpv)
          (Finset.singleton_nonempty p) (Finset.singleton_nonempty v) hne_univ
    have hneg : det2 (s.steps p) (s.steps v) < 0 := lt_of_le_of_ne hle hne
    have hanti : det2 (s.steps v) (s.steps p) = -det2 (s.steps p) (s.steps v) := by
      simp only [det2]; ring
    linarith
  · intro p hp u hu
    have huN : u ∈ negIndices n d := (Finset.mem_filter.mp hu).1
    have hpP : p ∈ posIndices n d := (Finset.mem_filter.mp hp).1
    have hru : s.negRank d u < t := (Finset.mem_filter.mp hu).2
    have hgeR : t ≤ (negRight s d p).card := (Finset.mem_filter.mp hp).2.1
    have huR : u ∈ negRight s d p :=
      (mem_negRight_iff_rank_lt hn hdn s hgp hup hdown hpP huN).mpr (by omega)
    exact (Finset.mem_filter.mp huR).2

/-- **Strict-Triple Lower Bounds from Both 3-Cones**. -/
theorem strictEnclosingTripleCount_ge_both_threeCones {n d t : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (ht : 2 * t < n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (posLow s d t).card * (posHigh s d t).card * (n - d - 2 * t) ≤
      s.strictEnclosingTripleCount ∧
    t * t * (posMid s d t).card ≤ s.strictEnclosingTripleCount := by
  have ⟨hB, hM, hT⟩ :=
    card_negBot_negMid_negTop (t := t) (by omega) hdn (by omega) s hgp hdown
  have ⟨h1, h2, h3⟩ := threeCone_posLow_posHigh_negMid hn hdn ht s hgp hup hdown
  have ⟨g1, g2, g3⟩ := threeCone_negBot_negTop_posMid (t := t) hn hdn (by omega) s hgp hup hdown
  refine ⟨?_, ?_⟩
  · have hge := threeCone_strictEnclosingTripleCount_ge s (posLow s d t) (posHigh s d t)
      (negMid s d t) h1 h2 h3
    rwa [hM] at hge
  · have hge := threeCone_strictEnclosingTripleCount_ge s (negBot s d t) (negTop s d t)
      (posMid s d t) g1 g2 g3
    rwa [hB, hT] at hge

/-- **Direct `2 / (n - 1)` Closure via Balanced Positive-Step Split**:
If `20 * (n - 1) * (n - 2) * log (12 * F(d)) ≤ |posLow| * |posHigh| * (n - d - 2 * t)`,
then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_posLow_mul_posHigh {n d t : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (hdn : d ≤ n) (ht : 2 * t < n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hd : s.HasClosedDepth d)
    (hrich : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) * ((n - d - 2 * t : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have ⟨_, hM, _⟩ :=
    card_negBot_negMid_negTop (t := t) (by omega) hdn (by omega) s hgp hdown
  have ⟨h1, h2, h3⟩ := threeCone_posLow_posHigh_negMid (by omega) hdn ht s hgp hup hdown
  exact treatProb_le_two_div_of_contains_threeCone_rich hn hd3 s hd
    (posLow s d t) (posHigh s d t) (negMid s d t) h1 h2 h3 (by rw [hM]; exact hrich)

/-- **Quantitative Sparse-Cone Dichotomy for Hypothetical Counterexamples**:
At linear trim `t = (n - d) / 4`, every general-position hypothetical counterexample
(`24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`, `s.HasClosedDepth d`, `2 / (n - 1) < s.treatProb`) satisfies:
1. `|posLow| + |posMid| + |posHigh| = d`,
2. `|posLow| * |posHigh| < 80 * n * log (12 * F(d))`,
3. `t * t * |posMid| < 20 * (n - 1) * (n - 2) * log (12 * F(d))`. -/
theorem sparse_cone_dichotomy_of_gt_two_div {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (h2d : 2 * d ≤ n) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hd : s.HasClosedDepth d)
    (hgt : 2 / ((n : ℝ) - 1) < s.treatProb) :
    let t := (n - d) / 4
    let L := Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))
    (posLow s d t).card + (posMid s d t).card + (posHigh s d t).card = d ∧
    ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) < 80 * (n : ℝ) * L ∧
    ((t * t * (posMid s d t).card : ℕ) : ℝ) < 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * L := by
  intro t L
  have hdn : d ≤ n := by omega
  have ht : 2 * t < n - d := by omega
  have hpart := card_posLow_add_posMid_add_posHigh (t := t) (by omega) hdn (by omega) s hgp
  have ⟨hge1, hge2⟩ :=
    strictEnclosingTripleCount_ge_both_threeCones (by omega) hdn ht s hgp hup hdown
  have hB_lt : (s.strictEnclosingTripleCount : ℝ) <
      20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * L := by
    by_contra hle
    push Not at hle
    have hden : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hdiv : 20 * L ≤ (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [le_div_iff₀ hden]; linarith
    exact not_le_of_gt hgt (s.treatProb_le_two_div_of_strictEnclosingTriples hn hd3 hd hdiv)
  have hge1R : ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) * ((n - d - 2 * t : ℕ) : ℝ) ≤
      (s.strictEnclosingTripleCount : ℝ) := by exact_mod_cast hge1
  have hge2R : ((t * t * (posMid s d t).card : ℕ) : ℝ) ≤ (s.strictEnclosingTripleCount : ℝ) := by
    exact_mod_cast hge2
  refine ⟨hpart, ?_, lt_of_le_of_lt hge2R hB_lt⟩
  have hmid_ge : (n : ℝ) / 4 ≤ ((n - d - 2 * t : ℕ) : ℝ) := by
    have hnat : n ≤ 4 * (n - d - 2 * t) := by omega
    have hR : (n : ℝ) ≤ 4 * ((n - d - 2 * t : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hn_R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod_nn : 0 ≤ ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) := by positivity
  have hL_pos : 0 < L := by
    have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hlog_nn : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) :=
      Real.log_nonneg (by nlinarith)
    exact Real.log_pos (by nlinarith)
  have h1 : ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) * ((n : ℝ) / 4) ≤
      ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) * ((n - d - 2 * t : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hmid_ge hprod_nn
  have h2 : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * L < 20 * (n : ℝ) * (n : ℝ) * L := by
    have : ((n : ℝ) - 1) * ((n : ℝ) - 2) < (n : ℝ) * (n : ℝ) := by nlinarith
    nlinarith
  have h3 : ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) * ((n : ℝ) / 4) <
      20 * (n : ℝ) * (n : ℝ) * L := lt_trans (lt_of_le_of_lt (h1.trans hge1R) hB_lt) h2
  nlinarith

end SparseConeDichotomy

end Rwd
