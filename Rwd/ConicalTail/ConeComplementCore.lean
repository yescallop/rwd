/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.SubpermDisintegration
public import Rwd.ConicalTail.ConeGapSelection

/-!
# End-to-End Geometric Cone-Complement Core Bound on `StepList.treatProb` (Step 3)

Wires `SubpermDisintegration`, `ConeGapCrossing`, and `ConeGapSelection` directly to
`Rwd.StepList.treatProb`:

Given any `s : StepList n`, a core `H : Finset (Fin n)` of size `m ≥ 4`, disjoint flanking sets
`B, C ⊆ H` (`y ≥ y₀`, `x > α y` on `B`, `x < -α y` on `C`), and dust `Hᶜ` lying in the narrow
downward cone (`y < 0`, `|x| ≤ α (-y)`):
1. `goodLinearGaps`: the set of linear core-gap indices `j : Fin m` (`j + 1 < m`) whose dust gap
   between the `j`-th and `(j + 1)`-th core positions in `π` is nonempty and has downward `y`-drop
   at most `y₀`.
2. `goodLinearGaps_liftCorePerm`: exact invariance of `goodLinearGaps` under
   `π ↦ liftCorePerm H hH σ * π`.
3. `treatProb_le_coneComplement`: for any `k` with `2 * k ≤ min B.card C.card`,
   $$s.\mathrm{treatProb} \le \Pr_{\pi}\!\left(|\mathrm{goodLinearGaps}(\pi)| < 2k + 1\right)
     + \left(1 - \frac{2 (|B| - 2k)(|C| - 2k)}{m (m - 1)}\right)^k.$$
-/

@[expose] public section

namespace Rwd

namespace ConeComplementCore

open StepList SubpermDisintegration ConeGapCrossing ConeGapSelection

/-- Set of positions `i : Fin n` where `π i ∈ H`. -/
def corePositions {n : ℕ} (H : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => π i ∈ H

lemma card_corePositions {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) : (corePositions H π).card = m := by
  have hbij : (corePositions H π).card = H.card := by
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro x hx
      exact ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
        π.apply_symm_apply x⟩
  exact hbij.trans hH

lemma corePositions_liftCorePerm {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    corePositions H (liftCorePerm H hH σ * π) = corePositions H π := by
  ext i
  simp only [corePositions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact liftCorePerm_mul_mem_iff H hH σ π i

/-- The `j`-th core position (in increasing order) in `π`. -/
def corePos {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) (j : Fin m) : Fin n :=
  ((corePositions H π).orderIsoOfFin (card_corePositions H hH π) j).val

lemma corePos_mem {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) (j : Fin m) :
    π (corePos H hH π j) ∈ H :=
  (Finset.mem_filter.mp
    ((corePositions H π).orderIsoOfFin (card_corePositions H hH π) j).property).2

lemma corePos_strictMono {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) : StrictMono (corePos H hH π) := by
  intro j₁ j₂ hlt
  exact ((corePositions H π).orderIsoOfFin (card_corePositions H hH π)).strictMono hlt

lemma corePos_liftCorePerm {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (j : Fin m) :
    corePos H hH (liftCorePerm H hH σ * π) j = corePos H hH π j := by
  unfold corePos
  have hfun : ∀ (S₁ S₂ : Finset (Fin n)) (hS : S₁ = S₂) (h1 : S₁.card = m) (h2 : S₂.card = m),
      (S₁.orderIsoOfFin h1 j).val = (S₂.orderIsoOfFin h2 j).val := by
    intro S₁ S₂ hS h1 h2; subst hS; rfl
  exact hfun _ _ (corePositions_liftCorePerm H hH σ π) _ _

/-- Every position strictly between `corePos j` and `corePos (j + 1)` is a dust position (`∉ H`). -/
lemma notMem_H_between_corePos {n m : ℕ} (H : Finset (Fin n)) (hH : H.card = m)
    (π : Equiv.Perm (Fin n)) {j : Fin m} (hj : j.val + 1 < m) {t : Fin n}
    (hlo : (corePos H hH π j).val < t.val)
    (hhi : t.val < (corePos H hH π ⟨j.val + 1, hj⟩).val) :
    π t ∉ H := by
  intro htH
  have htmem : t ∈ corePositions H π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htH⟩
  let iso := (corePositions H π).orderIsoOfFin (card_corePositions H hH π)
  let r : Fin m := iso.symm ⟨t, htmem⟩
  have hr_val : (corePos H hH π r).val = t.val := by
    change (iso (iso.symm ⟨t, htmem⟩)).val.val = t.val
    simp
  have h1 : j < r := by
    by_contra hle
    push Not at hle
    have := (corePos_strictMono H hH π).monotone hle
    have : (corePos H hH π r).val ≤ (corePos H hH π j).val := this
    omega
  have h2 : r < ⟨j.val + 1, hj⟩ := by
    by_contra hle
    push Not at hle
    have := (corePos_strictMono H hH π).monotone hle
    have : (corePos H hH π ⟨j.val + 1, hj⟩).val ≤ (corePos H hH π r).val := this
    omega
  have h1' : j.val < r.val := h1
  have h2' : r.val < j.val + 1 := h2
  omega

/-- Waypoint difference `waypoint π b - waypoint π a` equals the sum of steps over `Ico a b`. -/
lemma waypoint_sub_eq_sum_Ico {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    s.waypoint π b - s.waypoint π a =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t : Fin n => a ≤ t.val ∧ t.val < b),
        s.steps (π t) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    symm
    refine Finset.sum_eq_zero fun t ht => ?_
    have := (Finset.mem_filter.mp ht).2
    omega
  | succ d ih =>
    have hlt : a + d < n := by omega
    let f : Fin n := ⟨a + d, hlt⟩
    have hsucc : s.waypoint π (a + d + 1) = s.waypoint π (a + d) + s.steps (π f) :=
      s.waypoint_succ π f
    have hset :
        (Finset.univ : Finset (Fin n)).filter (fun t : Fin n => a ≤ t.val ∧ t.val < a + d + 1) =
          insert f ((Finset.univ : Finset (Fin n)).filter
            (fun t : Fin n => a ≤ t.val ∧ t.val < a + d)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, f]
      omega
    have hfnot : f ∉ (Finset.univ : Finset (Fin n)).filter
        (fun t : Fin n => a ≤ t.val ∧ t.val < a + d) := by
      simp [f]
    rw [show a + (d + 1) = a + d + 1 by omega, hsucc, hset, Finset.sum_insert hfnot]
    have hih := ih (by omega) (by omega)
    rw [← hih]
    ext <;> simp <;> ring

/-- Exact invariance of every linear core-gap vector under `liftCorePerm H hH σ * π`. -/
lemma gapVec_liftCorePerm {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) {j : Fin m} (hj : j.val + 1 < m) :
    s.waypoint (liftCorePerm H hH σ * π)
        (corePos H hH (liftCorePerm H hH σ * π) ⟨j.val + 1, hj⟩).val -
      s.waypoint (liftCorePerm H hH σ * π)
        ((corePos H hH (liftCorePerm H hH σ * π) j).val + 1) =
    s.waypoint π (corePos H hH π ⟨j.val + 1, hj⟩).val -
      s.waypoint π ((corePos H hH π j).val + 1) := by
  rw [corePos_liftCorePerm, corePos_liftCorePerm]
  have hlt : (corePos H hH π j).val < (corePos H hH π ⟨j.val + 1, hj⟩).val :=
    corePos_strictMono H hH π (show j < ⟨j.val + 1, hj⟩ by simp [Fin.lt_def])
  rw [waypoint_sub_eq_sum_Ico s _ (by omega) (corePos H hH π ⟨j.val + 1, hj⟩).isLt.le,
      waypoint_sub_eq_sum_Ico s _ (by omega) (corePos H hH π ⟨j.val + 1, hj⟩).isLt.le]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hrange := (Finset.mem_filter.mp ht).2
  have hnotH : π t ∉ H := notMem_H_between_corePos H hH π hj (by omega) hrange.2
  rw [liftCorePerm_mul_apply_of_notMem H hH σ π hnotH]

/-- Set of good linear core-gap indices `j : Fin m` of `π`: `j + 1 < m`, the dust gap between
`corePos j` and `corePos (j + 1)` is nonempty, and its downward `y`-drop is at most `y₀`. -/
noncomputable def goodLinearGaps {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (y₀ : ℝ) (π : Equiv.Perm (Fin n)) : Finset (Fin m) :=
  letI := Classical.decPred (fun j : Fin m =>
    ∃ hj : j.val + 1 < m,
      (corePos H hH π j).val + 1 < (corePos H hH π ⟨j.val + 1, hj⟩).val ∧
      -(s.waypoint π (corePos H hH π ⟨j.val + 1, hj⟩).val -
          s.waypoint π ((corePos H hH π j).val + 1)).2 ≤ y₀)
  Finset.univ.filter fun j : Fin m =>
    ∃ hj : j.val + 1 < m,
      (corePos H hH π j).val + 1 < (corePos H hH π ⟨j.val + 1, hj⟩).val ∧
      -(s.waypoint π (corePos H hH π ⟨j.val + 1, hj⟩).val -
          s.waypoint π ((corePos H hH π j).val + 1)).2 ≤ y₀

lemma mem_goodLinearGaps_iff {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (y₀ : ℝ) (π : Equiv.Perm (Fin n)) (j : Fin m) :
    j ∈ goodLinearGaps s H hH y₀ π ↔
      ∃ hj : j.val + 1 < m,
        (corePos H hH π j).val + 1 < (corePos H hH π ⟨j.val + 1, hj⟩).val ∧
        -(s.waypoint π (corePos H hH π ⟨j.val + 1, hj⟩).val -
            s.waypoint π ((corePos H hH π j).val + 1)).2 ≤ y₀ := by
  unfold goodLinearGaps
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma goodLinearGaps_liftCorePerm {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (y₀ : ℝ) (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    goodLinearGaps s H hH y₀ (liftCorePerm H hH σ * π) = goodLinearGaps s H hH y₀ π := by
  ext j
  rw [mem_goodLinearGaps_iff, mem_goodLinearGaps_iff]
  constructor <;> rintro ⟨hj, hne, hdrop⟩ <;> refine ⟨hj, ?_, ?_⟩
  · rwa [corePos_liftCorePerm, corePos_liftCorePerm] at hne
  · rwa [gapVec_liftCorePerm] at hdrop
  · rwa [corePos_liftCorePerm, corePos_liftCorePerm]
  · rwa [gapVec_liftCorePerm]

/-- Sum of downward narrow-cone dust steps stays in the downward narrow cone. -/
lemma gapVec_in_narrowCone {n m : ℕ} (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    {α : ℝ} (hcone : ∀ a : Fin n, a ∉ H → (s.steps a).2 < 0 ∧ |(s.steps a).1| ≤ α * -(s.steps a).2)
    (π : Equiv.Perm (Fin n)) {j : Fin m} (hj : j.val + 1 < m)
    (hne : (corePos H hH π j).val + 1 < (corePos H hH π ⟨j.val + 1, hj⟩).val) :
    let w := s.waypoint π (corePos H hH π ⟨j.val + 1, hj⟩).val -
      s.waypoint π ((corePos H hH π j).val + 1)
    w.2 < 0 ∧ |w.1| ≤ α * -w.2 := by
  intro w
  let I : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
    (fun t : Fin n => (corePos H hH π j).val + 1 ≤ t.val ∧
      t.val < (corePos H hH π ⟨j.val + 1, hj⟩).val)
  have hw_eq : w = ∑ t ∈ I, s.steps (π t) :=
    waypoint_sub_eq_sum_Ico s π (by omega) (corePos H hH π ⟨j.val + 1, hj⟩).isLt.le
  have hI_nonempty : I.Nonempty := by
    refine ⟨⟨(corePos H hH π j).val + 1, by
      have := (corePos H hH π ⟨j.val + 1, hj⟩).isLt; omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩
  have hI_cone : ∀ t ∈ I, (s.steps (π t)).2 < 0 ∧
      |(s.steps (π t)).1| ≤ α * -(s.steps (π t)).2 := by
    intro t ht
    have hr := (Finset.mem_filter.mp ht).2
    exact hcone (π t) (notMem_H_between_corePos H hH π hj (by omega) hr.2)
  have hw2 : w.2 = ∑ t ∈ I, (s.steps (π t)).2 := by
    rw [hw_eq]; simp [Prod.snd_sum]
  have hw1 : w.1 = ∑ t ∈ I, (s.steps (π t)).1 := by
    rw [hw_eq]; simp [Prod.fst_sum]
  constructor
  · rw [hw2]
    exact Finset.sum_neg (fun t ht => (hI_cone t ht).1) hI_nonempty
  · rw [hw1, hw2]
    calc |∑ t ∈ I, (s.steps (π t)).1|
        ≤ ∑ t ∈ I, |(s.steps (π t)).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ I, α * -(s.steps (π t)).2 := Finset.sum_le_sum fun t ht => (hI_cone t ht).2
      _ = α * -(∑ t ∈ I, (s.steps (π t)).2) := by
          rw [← Finset.mul_sum, Finset.sum_neg_distrib]

/-- **End-to-End Geometric Cone-Complement Core Bound on `StepList.treatProb` (Step 3)**:
For any `s : StepList n`, core `H ⊆ Fin n` of size `m ≥ 4`, disjoint flanking sets `B, C ⊆ H`
(`y ≥ y₀`, `x > α y` on `B`, `x < -α y` on `C`), dust `Hᶜ` in the narrow downward cone
(`y < 0`, `|x| ≤ α (-y)`), and any `k` with `2 * k ≤ B.card` and `2 * k ≤ C.card`:
`s.treatProb ≤ Pr(goodLinearGaps.card < 2k + 1) + (1 - 2(|B|-2k)(|C|-2k)/(m(m-1)))^k`. -/
theorem treatProb_le_coneComplement {n m k : ℕ} (s : StepList n)
    (H B C : Finset (Fin n)) (hH : H.card = m) (hm : 4 ≤ m) [NeZero m]
    (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    (hBk : 2 * k ≤ B.card) (hCk : 2 * k ≤ C.card)
    {α y₀ : ℝ} (hα : 0 ≤ α) (hy₀ : 0 < y₀)
    (hB : ∀ x ∈ B, y₀ ≤ (s.steps x).2 ∧ α * (s.steps x).2 < (s.steps x).1)
    (hC : ∀ x ∈ C, y₀ ≤ (s.steps x).2 ∧ (s.steps x).1 < -(α * (s.steps x).2))
    (hcone : ∀ a : Fin n, a ∉ H → (s.steps a).2 < 0 ∧ |(s.steps a).1| ≤ α * -(s.steps a).2) :
    s.treatProb ≤
      (((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ) / (n.factorial : ℝ)) +
      (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
  classical
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  let Q : Equiv.Perm (Fin n) → Prop := fun π => 2 * k + 1 ≤ (goodLinearGaps s H hH y₀ π).card
  have hsplit :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card ≤
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ¬ Q π).card +
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π ∧ Q π).card := by
    have hsub :
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π) ⊆
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ¬ Q π) ∪
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π ∧ Q π) := by
      intro π hπ
      have hS := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_union]
      by_cases hq : Q π
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hq⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  let isoH := H.orderIsoOfFin hH
  let B' : Finset (Fin m) := Finset.univ.filter fun r : Fin m => (isoH r).val ∈ B
  let C' : Finset (Fin m) := Finset.univ.filter fun r : Fin m => (isoH r).val ∈ C
  have hB'_card : B'.card = B.card := by
    refine Finset.card_bij (fun r _ => (isoH r).val) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact isoH.injective (Subtype.ext h)
    · intro x hx
      refine ⟨isoH.symm ⟨x, hBH hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
        by simp⟩
  have hC'_card : C'.card = C.card := by
    refine Finset.card_bij (fun r _ => (isoH r).val) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact isoH.injective (Subtype.ext h)
    · intro x hx
      refine ⟨isoH.symm ⟨x, hCH hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
        by simp⟩
  have hB'C' : Disjoint B' C' := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact Finset.disjoint_left.mp hBC (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hQinv : ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)),
      Q (liftCorePerm H hH σ * π) ↔ Q π := fun σ π => by
    dsimp only [Q]; rw [goodLinearGaps_liftCorePerm]
  have hfiber : ∀ π : Equiv.Perm (Fin n), Q π →
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          s.IsSimpleWalk (liftCorePerm H hH σ * π)).card : ℝ) / (m.factorial : ℝ) ≤
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
    intro π hQπ
    let τ₀ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective (fun j : Fin m => isoH.symm ⟨π (corePos H hH π j), corePos_mem H hH π j⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
          have h1 : π (corePos H hH π j₁) = π (corePos H hH π j₂) := by
            have := congrArg (fun x => (isoH x).val) h
            simpa using this
          have h2 : corePos H hH π j₁ = corePos H hH π j₂ := π.injective h1
          exact (corePos_strictMono H hH π).injective h2, rfl⟩)
    have hcard_le :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            s.IsSimpleWalk (liftCorePerm H hH σ * π)).card ≤
          (Finset.univ.filter fun ρ : Equiv.Perm (Fin m) =>
            ∀ j ∈ goodLinearGaps s H hH y₀ π,
              ¬ ((ρ j ∈ B' ∧ ρ (j + 1) ∈ C') ∨ (ρ j ∈ C' ∧ ρ (j + 1) ∈ B'))).card := by
      refine Finset.card_le_card_of_injOn (fun σ => σ * τ₀) ?_ ?_
      · intro σ hσ
        have hsimp : s.IsSimpleWalk (liftCorePerm H hH σ * π) :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩)
        obtain ⟨hj_lt, hne, hdrop⟩ := (mem_goodLinearGaps_iff s H hH y₀ π j).mp hj
        have hj1_eq : j + 1 = ⟨j.val + 1, hj_lt⟩ := by
          ext
          cases m with
          | zero => omega
          | succ m' =>
            change (j.val + (1 : Fin (m' + 1)).val) % (m' + 1) = j.val + 1
            have h1 : (1 : Fin (m' + 1)).val = 1 % (m' + 1) := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega : 1 < m' + 1), Nat.mod_eq_of_lt hj_lt]
        rw [hj1_eq]
        have hstep_j : (liftCorePerm H hH σ * π) (corePos H hH π j) = (isoH ((σ * τ₀) j)).val := by
          rw [Equiv.Perm.mul_apply, liftCorePerm_apply_mem H hH σ (corePos_mem H hH π j)]
          rfl
        have hstep_j1 : (liftCorePerm H hH σ * π) (corePos H hH π ⟨j.val + 1, hj_lt⟩) =
            (isoH ((σ * τ₀) ⟨j.val + 1, hj_lt⟩)).val := by
          rw [Equiv.Perm.mul_apply,
            liftCorePerm_apply_mem H hH σ (corePos_mem H hH π ⟨j.val + 1, hj_lt⟩)]
          rfl
        have hnotwrap : ¬ ((corePos H hH π j).val = 0 ∧
            (corePos H hH π ⟨j.val + 1, hj_lt⟩).val = n - 1) := by
          rintro ⟨h0, hn1⟩
          have hj0 : j.val = 0 := by
            by_contra hne0
            have hlt0 : (⟨0, by omega⟩ : Fin m) < j := Fin.lt_def.mpr (show 0 < j.val by omega)
            have := corePos_strictMono H hH π hlt0
            have : (corePos H hH π ⟨0, by omega⟩).val < (corePos H hH π j).val := this
            omega
          have hlt2 : (⟨j.val + 1, hj_lt⟩ : Fin m) < ⟨m - 1, by omega⟩ :=
            Fin.mk_lt_mk.mpr (by omega)
          have := corePos_strictMono H hH π hlt2
          have hlt_val : (corePos H hH π ⟨j.val + 1, hj_lt⟩).val <
              (corePos H hH π ⟨m - 1, by omega⟩).val := this
          have hlt_n := (corePos H hH π ⟨m - 1, by omega⟩).isLt
          omega
        have hgap := gapVec_in_narrowCone s H hH hcone π hj_lt hne
        have hgap_eq := gapVec_liftCorePerm s H hH σ π hj_lt
        rw [corePos_liftCorePerm, corePos_liftCorePerm] at hgap_eq
        rintro (⟨hB1, hC2⟩ | ⟨hC1, hB2⟩)
        · have hB1' := hB _ (Finset.mem_filter.mp hB1).2
          have hC2' := hC _ (Finset.mem_filter.mp hC2).2
          have hnot := not_isSimpleWalk_of_coneGap_bc s (liftCorePerm H hH σ * π)
            hne (corePos H hH π ⟨j.val + 1, hj_lt⟩).isLt hnotwrap hα
            (by rw [Fin.eta, hstep_j]; linarith)
            (by rw [Fin.eta, hstep_j]; exact hB1'.2)
            (by rw [Fin.eta, hstep_j1]; linarith)
            (by rw [Fin.eta, hstep_j1]; exact hC2'.2)
            (by rw [hgap_eq]; exact hgap.1)
            (by rw [hgap_eq]; exact hgap.2)
            (by rw [hgap_eq, Fin.eta, hstep_j]; linarith)
            (by rw [hgap_eq, Fin.eta, hstep_j1]; linarith)
          exact hnot hsimp
        · have hC1' := hC _ (Finset.mem_filter.mp hC1).2
          have hB2' := hB _ (Finset.mem_filter.mp hB2).2
          have hnot := not_isSimpleWalk_of_coneGap_cb s (liftCorePerm H hH σ * π)
            hne (corePos H hH π ⟨j.val + 1, hj_lt⟩).isLt hnotwrap hα
            (by rw [Fin.eta, hstep_j]; linarith)
            (by rw [Fin.eta, hstep_j]; exact hC1'.2)
            (by rw [Fin.eta, hstep_j1]; linarith)
            (by rw [Fin.eta, hstep_j1]; exact hB2'.2)
            (by rw [hgap_eq]; exact hgap.1)
            (by rw [hgap_eq]; exact hgap.2)
            (by rw [hgap_eq, Fin.eta, hstep_j]; linarith)
            (by rw [hgap_eq, Fin.eta, hstep_j1]; linarith)
          exact hnot hsimp
      · intro σ₁ _ σ₂ _ hEq; exact mul_right_cancel hEq
    have havoid := card_perm_avoid_goodGaps_le hm B' C' (goodLinearGaps s H hH y₀ π)
      hB'C' (by omega) (by omega) hQπ
    rw [hB'_card, hC'_card] at havoid
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
    calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            s.IsSimpleWalk (liftCorePerm H hH σ * π)).card : ℝ)
        ≤ ((Finset.univ.filter fun ρ : Equiv.Perm (Fin m) =>
            ∀ j ∈ goodLinearGaps s H hH y₀ π,
              ¬ ((ρ j ∈ B' ∧ ρ (j + 1) ∈ C') ∨ (ρ j ∈ C' ∧ ρ (j + 1) ∈ B'))).card : ℝ) := by
            exact_mod_cast hcard_le
      _ ≤ (m.factorial : ℝ) *
            (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
              ((m * (m - 1) : ℕ) : ℝ)) ^ k := havoid
      _ = (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k * (m.factorial : ℝ) := by ring
  have hcond := card_le_of_liftCorePerm_cond_bound H hH (fun π => s.IsSimpleWalk π) Q hQinv
    ((1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
      ((m * (m - 1) : ℕ) : ℝ)) ^ k) hfiber
  have hQ_le_fact : ((Finset.univ.filter Q).card : ℝ) ≤ (n.factorial : ℝ) := by
    have hle : (Finset.univ.filter Q).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard] at hle
    exact_mod_cast hle
  have hbase_nonneg :
      0 ≤ 1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      have : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [sub_nonneg, div_le_one hden_pos]
    have hBC_sum : B.card + C.card ≤ m := by
      rw [← hH, ← Finset.card_union_of_disjoint hBC]
      exact Finset.card_le_card (Finset.union_subset hBH hCH)
    have h1 : 2 * ((B.card - 2 * k) * (C.card - 2 * k)) ≤ m * (m - 1) := by
      have hsub : (B.card - 2 * k) * (C.card - 2 * k) ≤ B.card * C.card :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have hbc : 2 * (B.card * C.card) ≤ m * (m - 1) := by
        cases hBc : B.card with
        | zero => simp
        | succ b' =>
          cases hCc : C.card with
          | zero => simp
          | succ c' =>
            have hle1 : 2 * ((b' + 1) * (c' + 1)) ≤ (b' + c' + 2) * (b' + c' + 1) := by nlinarith
            have hle2 : (b' + c' + 2) * (b' + c' + 1) ≤ m * (m - 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            exact hle1.trans hle2
      omega
    exact_mod_cast h1
  have hnotQ_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ¬ Q π) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1 := by
    ext π; simp [Q]
  rw [StepList.treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcast :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card : ℝ) ≤
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ) +
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k * (n.factorial : ℝ) := by
    have h1 : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card : ℝ) ≤
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ¬ Q π).card : ℝ) +
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π ∧ Q π).card : ℝ) := by
      exact_mod_cast hsplit
    rw [hnotQ_eq] at h1
    have h2 :
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k * ((Finset.univ.filter Q).card : ℝ) ≤
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hQ_le_fact (pow_nonneg hbase_nonneg k)
    linarith
  calc ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card : ℝ) /
        (n.factorial : ℝ)
      ≤ (((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ) +
          (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k * (n.factorial : ℝ)) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hcast hn_pos.le
    _ = ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ) / (n.factorial : ℝ) +
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
        rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne']

end ConeComplementCore

end Rwd
