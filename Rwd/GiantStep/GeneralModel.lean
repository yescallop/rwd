/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.Fiber
public import Rwd.HighDepth
public import Rwd.ConicalTail.GeneralConicalTailClosure

/-!
# General-Weight Giant-Step Three-Ray Family

Generalizes `Rwd.GiantStepModel` from uniform ray step lengths to **completely arbitrary positive
weights** `a : Fin m → ℝ`, `b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ` with one giant `B`-step
`b0 = (1 - δ) * M` (`∑ a = M`, `∑ c = M`, `∑ b = δ * M`, `0 < δ < 1`, `M > 0`):

- Index `0`: giant `B`-step `(-(1 - δ) * M, 0)`,
- Indices `1 .. d - 1`: `d - 1` small `B`-steps `(-b j, 0)`,
- Indices `d .. d + m - 1`: `m` `A`-steps `(0, a i)`,
- Indices `d + m .. m + 2 * d - 1`: `d` `C`-steps `(c k, -c k)`.

Proves:
1. `generalGiantStepList`: zero-sum admissible `StepList (m + 2 * d)`.
2. `generalGiantStep_waypoint_eq`: exact coordinate identity
   `waypoint π k = (tC_w - tB_w, tA_w - tC_w)` for any rooted permutation `π (n - 1) = 0`.
3. `generalGiantStep_waypoint_revRooted_snd`: exact reversal symmetry
   `y(revRooted π, k) = -y(π, n - 1 - k)`.
4. `generalGiantStep_avoid_giant_seg`: giant-segment avoidance on `[0, (1 - δ) * M] × {0}`.
5. `generalGiantStep_not_hasClosedDepth_pred_min`: closed Tukey depth at least `min d m`.
6. `generalGiantStep_treatProb_le_of_upper_delta`: upper-`δ` exact `2 / (n - 1)` closure via
   `GeneralConicalTailClosure` for arbitrary bounded-spread weights `(a, b, c)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepGeneralModel

open StepList GiantStepModel GiantStepFiber GeneralConicalTailClosure

/-- Raw step vector of the general-weight giant-step 3-ray list `s(m, d, a, b, c, b0)`. -/
def genGiantVec {m d : ℕ} (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (i : Fin (m + 2 * d)) : Plane :=
  if h0 : i.val = 0 then (-b0, 0)
  else if h1 : i.val < d then (-b ⟨i.val - 1, by omega⟩, 0)
  else if h2 : i.val < d + m then (0, a ⟨i.val - d, by omega⟩)
  else (c ⟨i.val - (d + m), by omega⟩, -c ⟨i.val - (d + m), by omega⟩)

/-- Admissible `StepList (m + 2 * d)` for the general-weight giant-step 3-ray family. -/
def generalGiantStepList {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k) :
    StepList (m + 2 * d) where
  steps := genGiantVec a b c b0
  nonzero := by
    intro i
    unfold genGiantVec
    split_ifs with h0 h1 h2
    · intro h; have := congrArg Prod.fst h; simp only [Prod.fst_zero] at this; linarith
    · intro h; have := congrArg Prod.fst h; simp only [Prod.fst_zero] at this
      linarith [hb ⟨i.val - 1, by omega⟩]
    · intro h; have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this
      linarith [ha ⟨i.val - d, by omega⟩]
    · intro h; have := congrArg Prod.fst h; simp only [Prod.fst_zero] at this
      linarith [hc ⟨i.val - (d + m), by omega⟩]
  sum_eq_zero := by
    let S0 : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => i.val = 0
    let SB : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => 0 < i.val ∧ i.val < d
    let SA : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => d ≤ i.val ∧ i.val < d + m
    let SC : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => d + m ≤ i.val
    have hdisj0B : Disjoint S0 SB := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj0BA : Disjoint (S0 ∪ SB) SA := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hA := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | hB
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp hB).2; omega
    have hdisj0BAC : Disjoint (S0 ∪ SB ∪ SA) SC := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hC := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0B | hA
      · rcases Finset.mem_union.mp h0B with h0 | hB
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp hB).2; omega
      · have := (Finset.mem_filter.mp hA).2; omega
    have hunion : S0 ∪ SB ∪ SA ∪ SC = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, S0, SB, SA, SC]
      by_cases h0 : i.val = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      · by_cases h1 : i.val < d
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, h1⟩))
        · by_cases h2 : i.val < d + m
          · exact Or.inl (Or.inr ⟨by omega, h2⟩)
          · exact Or.inr (by omega)
    rw [← hunion, Finset.sum_union hdisj0BAC, Finset.sum_union hdisj0BA,
      Finset.sum_union hdisj0B]
    have hsum0 : ∑ i ∈ S0, genGiantVec a b c b0 i = (-b0, 0) := by
      have hS0 : S0 = {⟨0, by omega⟩} := by
        ext i; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
      rw [hS0, Finset.sum_singleton]; simp [genGiantVec]
    have hsumB : ∑ i ∈ SB, genGiantVec a b c b0 i = (-∑ j : Fin (d - 1), b j, 0) := by
      have hbij : ∑ i ∈ SB, genGiantVec a b c b0 i = ∑ j : Fin (d - 1), (-b j, (0 : ℝ)) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
            have hv := Fin.mk.inj h; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            simp only [genGiantVec, show i.val ≠ 0 by omega, h2, ↓reduceDIte])
      rw [hbij]; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
    have hsumA : ∑ i ∈ SA, genGiantVec a b c b0 i = (0, ∑ i : Fin m, a i) := by
      have hbij : ∑ i ∈ SA, genGiantVec a b c b0 i = ∑ j : Fin m, ((0 : ℝ), a j) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - d, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
            have hv := Fin.mk.inj h; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨d + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            simp only [genGiantVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega, h2,
              ↓reduceDIte])
      rw [hbij]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    have hsumC : ∑ i ∈ SC, genGiantVec a b c b0 i =
        (∑ k : Fin d, c k, -∑ k : Fin d, c k) := by
      have hbij : ∑ i ∈ SC, genGiantVec a b c b0 i = ∑ k : Fin d, (c k, -c k) := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - (d + m), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
            have hv := Fin.mk.inj h; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨d + m + k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi => by
            have h1 := (Finset.mem_filter.mp hi).2
            simp only [genGiantVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega,
              show ¬ i.val < d + m by omega, ↓reduceDIte])
      rw [hbij]; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
    rw [hsum0, hsumB, hsumA, hsumC]
    ext
    · simp only [Prod.fst_add, Prod.fst_zero]; linarith
    · simp only [Prod.snd_add, Prod.snd_zero]; linarith

/-- Weighted cumulative `A`-length up to vertex `k`. -/
def tA_w {m d : ℕ} (a : Fin m → ℝ) (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m),
    if h : (π j).val - d < m then a ⟨(π j).val - d, h⟩ else 0

/-- Weighted cumulative small-`B`-length up to vertex `k`. -/
def tB_w {m d : ℕ} (b : Fin (d - 1) → ℝ) (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ 0 < (π j).val ∧ (π j).val < d),
    if h : (π j).val - 1 < d - 1 then b ⟨(π j).val - 1, h⟩ else 0

/-- Weighted cumulative `C`-drop up to vertex `k`. -/
def tC_w {m d : ℕ} (c : Fin d → ℝ) (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d + m ≤ (π j).val),
    if h : (π j).val - (d + m) < d then c ⟨(π j).val - (d + m), h⟩ else 0

/-- **Exact Waypoint Coordinate Identity (General Weights, Eq. 1)**:
For any rooted permutation `π (n - 1) = 0` and any `k ≤ m + 2 * d - 1`,
`s.waypoint π k = (tC_w c π k - tB_w b π k, tA_w a π k - tC_w c π k)`. -/
theorem generalGiantStep_waypoint_eq {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint π k =
      (tC_w c π k - tB_w b π k, tA_w a π k - tC_w c π k) := by
  let S := Finset.univ.filter fun j : Fin (m + 2 * d) => j.val < k
  let SB := S.filter fun j => 0 < (π j).val ∧ (π j).val < d
  let SA := S.filter fun j => d ≤ (π j).val ∧ (π j).val < d + m
  let SC := S.filter fun j => d + m ≤ (π j).val
  have hno0 : ∀ j ∈ S, (π j).val ≠ 0 := fun j hj h0 => by
    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
    have heq : π j = π ⟨m + 2 * d - 1, by omega⟩ := by rw [hroot]; exact Fin.ext h0
    have hjeq := congrArg Fin.val (π.injective heq); dsimp only at hjeq; omega
  have hdisjBA : Disjoint SB SA := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisjBAC : Disjoint (SB ∪ SA) SC := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have hC := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hB | hA
    · have := (Finset.mem_filter.mp hB).2; omega
    · have := (Finset.mem_filter.mp hA).2; omega
  have hun : SB ∪ SA ∪ SC = S := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, SB, SA, SC]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hj
      have hne := hno0 j hj
      by_cases h1 : (π j).val < d
      · exact Or.inl (Or.inl ⟨hj, by omega, h1⟩)
      · by_cases h2 : (π j).val < d + m
        · exact Or.inl (Or.inr ⟨hj, by omega, h2⟩)
        · exact Or.inr ⟨hj, by omega⟩
  change ∑ j ∈ S, genGiantVec a b c b0 (π j) = _
  rw [← hun, Finset.sum_union hdisjBAC, Finset.sum_union hdisjBA]
  have hsumB : ∑ j ∈ SB, genGiantVec a b c b0 (π j) = (-tB_w b π k, 0) := by
    have hfil : SB = Finset.univ.filter (fun j : Fin (m + 2 * d) =>
        j.val < k ∧ 0 < (π j).val ∧ (π j).val < d) := by
      ext j; simp [SB, S]
    rw [hfil]; unfold tB_w
    have hc' : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ 0 < (π j).val ∧ (π j).val < d), genGiantVec a b c b0 (π j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ 0 < (π j).val ∧ (π j).val < d),
          (-(if h : (π j).val - 1 < d - 1 then b ⟨(π j).val - 1, h⟩ else 0), (0 : ℝ)) :=
      Finset.sum_congr rfl fun j hj => by
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
        simp only [genGiantVec, show (π j).val ≠ 0 by omega, h2, 
          show (π j).val - 1 < d - 1 by omega,
          ↓reduceDIte]
    rw [hc']; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
  have hsumA : ∑ j ∈ SA, genGiantVec a b c b0 (π j) = (0, tA_w a π k) := by
    have hfil : SA = Finset.univ.filter (fun j : Fin (m + 2 * d) =>
        j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m) := by
      ext j; simp [SA, S]
    rw [hfil]; unfold tA_w
    have hc' : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m), genGiantVec a b c b0 (π j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m),
          ((0 : ℝ), if h : (π j).val - d < m then a ⟨(π j).val - d, h⟩ else 0) :=
      Finset.sum_congr rfl fun j hj => by
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
        simp only [genGiantVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega, h2,
          show (π j).val - d < m by omega, ↓reduceDIte]
    rw [hc']; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hsumC : ∑ j ∈ SC, genGiantVec a b c b0 (π j) = (tC_w c π k, -tC_w c π k) := by
    have hfil : SC = Finset.univ.filter (fun j : Fin (m + 2 * d) =>
        j.val < k ∧ d + m ≤ (π j).val) := by
      ext j; simp [SC, S]
    rw [hfil]; unfold tC_w
    have hc' : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d + m ≤ (π j).val), genGiantVec a b c b0 (π j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d + m ≤ (π j).val),
          (if h : (π j).val - (d + m) < d then c ⟨(π j).val - (d + m), h⟩ else 0,
           -(if h : (π j).val - (d + m) < d then c ⟨(π j).val - (d + m), h⟩ else 0)) :=
      Finset.sum_congr rfl fun j hj => by
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1⟩
        have hlt := (π j).isLt
        simp only [genGiantVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
          show ¬ (π j).val < d + m by omega, show (π j).val - (d + m) < d by omega, ↓reduceDIte]
    rw [hc']; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]
  rw [hsumB, hsumA, hsumC]
  ext <;> simp <;> ring

/-- Endpoint of the open walk `k = m + 2 * d - 1` is `(b0, 0)`. -/
theorem generalGiantStep_waypoint_last {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint π (m + 2 * d - 1) =
      (b0, 0) := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
  have hsucc := s.waypoint_succ π ⟨m + 2 * d - 1, by omega⟩
  rw [show m + 2 * d - 1 + 1 = m + 2 * d by omega, s.waypoint_self π] at hsucc
  have hstep : s.steps (π ⟨m + 2 * d - 1, by omega⟩) = (-b0, 0) := by
    rw [hroot]; change genGiantVec a b c b0 ⟨0, by omega⟩ = _; simp [genGiantVec]
  rw [hstep] at hsucc
  ext
  · have h1 := congrArg Prod.fst hsucc; simp only [Prod.fst_zero, Prod.fst_add] at h1; linarith
  · have h2 := congrArg Prod.snd hsucc; simp only [Prod.snd_zero, Prod.snd_add] at h2; linarith

/-- **Reversal `y`-Symmetry (General Weights)**:
`y(revRooted π, k) = -y(π, m + 2 * d - 1 - k)` for all `k ≤ m + 2 * d - 1`. -/
theorem generalGiantStep_waypoint_revRooted_snd {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k)
    (π : RootedPerm m d hd) {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint
      (revRooted hd π).val k).2 =
    -((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint
      π.val (m + 2 * d - 1 - k)).2 := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
  let n := m + 2 * d
  have : NeZero n := ⟨by omega⟩
  have h1val : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hrev_idx : ∀ i : Fin n, i.val < n - 1 →
      ((cyclicShift n).trans (reversePerm n)) i = ⟨n - 2 - i.val, by omega⟩ := fun i hi => by
    ext
    simp only [Equiv.trans_apply, cyclicShift_apply, reversePerm_apply, Fin.val_rev, Fin.val_add,
      h1val]
    rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]; omega
  have hsum_eq : s.waypoint (revRooted hd π).val k + s.waypoint π.val (n - 1 - k) =
      s.waypoint π.val (n - 1) := by
    unfold StepList.waypoint
    have hrev_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
        s.steps ((revRooted hd π).val i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - k ≤ j.val ∧ j.val < n - 1),
          s.steps (π.val j) := by
      refine Finset.sum_bij (fun i hi => ⟨n - 2 - i.val, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by dsimp only; omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j hj => by
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
          refine ⟨⟨n - 2 - j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          ext; dsimp only; omega)
        (fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          dsimp only [revRooted]
          rw [Equiv.trans_apply, hrev_idx i (by omega)])
    rw [hrev_sum, ← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hlast := generalGiantStep_waypoint_last hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
    π.val π.property
  have hy := congrArg Prod.snd hsum_eq
  rw [Prod.snd_add, hlast] at hy
  dsimp only at hy; linarith

/-- **Giant-Segment Avoidance (General Weights)**:
On any simple rooted walk (`π (n - 1) = 0`), whenever a point `P` on the open walk
`W \ {P_0, P_{n-1}}` has `P.2 = 0`, either `P.1 < 0` or `b0 < P.1`. -/
theorem generalGiantStep_avoid_giant_seg {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hj : j.val < m + 2 * d - 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hnot0 : j.val = 0 → 0 < θ) (hnotEnd : j.val + 1 = m + 2 * d - 1 → θ < 1)
    (hy0 : ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint π j.val +
      θ • (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).steps (π j)).2 = 0) :
    ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint π j.val +
      θ • (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).steps (π j)).1 < 0 ∨
    b0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).waypoint π j.val +
      θ • (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).steps (π j)).1 := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
  let P : Plane := s.waypoint π j.val + θ • s.steps (π j)
  change P.2 = 0 at hy0
  change P.1 < 0 ∨ b0 < P.1
  by_contra hmid; push Not at hmid
  have ⟨hx_lo, hx_hi⟩ := hmid
  let kLast : Fin (m + 2 * d) := ⟨m + 2 * d - 1, by omega⟩
  have hjk : j < kLast := by change j.val < m + 2 * d - 1; exact hj
  have hP_j : P ∈ s.closedStepSeg π j :=
    ⟨θ, ⟨hθ0, hθ1⟩, by simp only [P, s.waypoint_succ_sub]⟩
  have hP_last : P ∈ s.closedStepSeg π kLast := by
    let t : ℝ := 1 - P.1 / b0
    have ht0 : 0 ≤ t := by dsimp only [t]; rw [sub_nonneg, div_le_one hb0]; exact hx_hi
    have ht1 : t ≤ 1 := by
      dsimp only [t]; have : 0 ≤ P.1 / b0 := div_nonneg hx_lo hb0.le; linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have hlast_wp := generalGiantStep_waypoint_last hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
      π hroot
    have hlast_st : s.steps (π kLast) = (-b0, 0) := by
      change genGiantVec a b c b0 (π kLast) = _; rw [hroot]; simp [genGiantVec]
    change s.waypoint π (m + 2 * d - 1) + t • (s.waypoint π (kLast.val + 1) -
      s.waypoint π kLast.val) = P
    rw [s.waypoint_succ_sub, hlast_wp, hlast_st]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]; field_simp [hb0.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, hy0]
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) j kLast hjk
  have hmem : P ∈ s.closedStepSeg π j ∩ s.closedStepSeg π kLast := ⟨hP_j, hP_last⟩
  rw [hinter] at hmem
  have hstep_ne : s.steps (π j) ≠ 0 := s.nonzero (π j)
  by_cases h1 : kLast.val = j.val + 1
  · rw [ite_eq_left h1] at hmem
    have hP_eq : P = s.waypoint π kLast.val := Set.mem_singleton_iff.mp hmem
    have hwp_succ : s.waypoint π kLast.val = s.waypoint π j.val + s.steps (π j) := by
      rw [h1]; exact s.waypoint_succ π j
    rw [hwp_succ] at hP_eq
    have hdiff : (1 - θ) • s.steps (π j) = 0 := by
      have hsub : θ • s.steps (π j) = (1 : ℝ) • s.steps (π j) := by
        have := congrArg (fun q => q - s.waypoint π j.val) hP_eq
        simpa only [P, add_sub_cancel_left, one_smul] using this
      rw [sub_smul, one_smul, sub_eq_zero]; simpa only [one_smul] using hsub.symm
    rcases smul_eq_zero.mp hdiff with hθ_eq | hst0
    · have hlt := hnotEnd (by dsimp only [kLast] at h1; omega); linarith
    · exact hstep_ne hst0
  · rw [ite_eq_right h1] at hmem
    by_cases h2 : j.val = 0 ∧ kLast.val + 1 = m + 2 * d
    · rw [ite_eq_left h2] at hmem
      have hP_eq : P = 0 := Set.mem_singleton_iff.mp hmem
      have hwp0 : s.waypoint π j.val = 0 := by rw [h2.1]; exact s.waypoint_zero π
      have hθ_smul : θ • s.steps (π j) = 0 := by simpa only [P, hwp0, zero_add] using hP_eq
      rcases smul_eq_zero.mp hθ_smul with hθ0' | hst0
      · have hgt := hnot0 h2.1; linarith
      · exact hstep_ne hst0
    · rw [ite_eq_right h2] at hmem; exact Set.notMem_empty P hmem

/-- `generalGiantStepList` has closed Tukey depth at least `min d m`. -/
theorem generalGiantStep_not_hasClosedDepth_pred_min {m d : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k) :
    ¬ (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).HasClosedDepth
        (min d m - 1) := by
  rintro ⟨U, ℓ, hUcard, ⟨x, _, hx_pos⟩, hle⟩
  let eA : Plane := (0, 1)
  let eB : Plane := (-1, 0)
  let eC : Plane := (1, -1)
  have hpos_one : 0 < ℓ eA ∨ 0 < ℓ eB ∨ 0 < ℓ eC := by
    change 0 < ℓ (genGiantVec a b c b0 x) at hx_pos
    unfold genGiantVec at hx_pos
    split_ifs at hx_pos with h0 h1 h2
    · right; left
      have heq : (-b0, (0 : ℝ)) = b0 • eB := by ext <;> simp [eB]
      rw [heq, map_smul, smul_eq_mul] at hx_pos
      exact pos_of_mul_pos_right hx_pos hb0.le
    · right; left
      have heq : (-b ⟨x.val - 1, by omega⟩, (0 : ℝ)) = b ⟨x.val - 1, by omega⟩ • eB := by
        ext <;> simp [eB]
      rw [heq, map_smul, smul_eq_mul] at hx_pos
      exact pos_of_mul_pos_right hx_pos (hb _).le
    · left
      have heq : ((0 : ℝ), a ⟨x.val - d, by omega⟩) = a ⟨x.val - d, by omega⟩ • eA := by
        ext <;> simp [eA]
      rw [heq, map_smul, smul_eq_mul] at hx_pos
      exact pos_of_mul_pos_right hx_pos (ha _).le
    · right; right
      have heq : (c ⟨x.val - (d + m), by omega⟩, -c ⟨x.val - (d + m), by omega⟩) =
          c ⟨x.val - (d + m), by omega⟩ • eC := by ext <;> simp [eC]
      rw [heq, map_smul, smul_eq_mul] at hx_pos
      exact pos_of_mul_pos_right hx_pos (hc _).le
  have hU_ge : min d m ≤ U.card := by
    rcases hpos_one with hA | hB | hC
    · refine le_trans (min_le_right d m) ?_
      have hsub : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
          d ≤ i.val ∧ i.val < d + m) ⊆ U := by
        intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        by_contra hnot; have h0 := hle i hnot; change ℓ (genGiantVec a b c b0 i) ≤ 0 at h0
        simp only [genGiantVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega, h2,
          ↓reduceDIte] at h0
        have heq : ((0 : ℝ), a ⟨i.val - d, by omega⟩) = a ⟨i.val - d, by omega⟩ • eA := by
          ext <;> simp [eA]
        rw [heq, map_smul, smul_eq_mul] at h0
        linarith [mul_pos (ha ⟨i.val - d, by omega⟩) hA]
      have hcard :
          (Finset.univ.filter fun i : Fin (m + 2 * d) => d ≤ i.val ∧ i.val < d + m).card = m := by
        trans (Finset.Ico d (d + m)).card
        · refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
              exact ⟨⟨k, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
        · rw [Nat.card_Ico]; omega
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
    · refine le_trans (min_le_left d m) ?_
      have hsub : (Finset.univ.filter fun i : Fin (m + 2 * d) => i.val < d) ⊆ U := by
        intro i hi; have hlt : i.val < d := (Finset.mem_filter.mp hi).2
        by_contra hnot; have h0 := hle i hnot; change ℓ (genGiantVec a b c b0 i) ≤ 0 at h0
        unfold genGiantVec at h0
        split_ifs at h0 with h0'
        · have heq : (-b0, (0 : ℝ)) = b0 • eB := by ext <;> simp [eB]
          rw [heq, map_smul, smul_eq_mul] at h0; linarith [mul_pos hb0 hB]
        · have heq : (-b ⟨i.val - 1, by omega⟩, (0 : ℝ)) = b ⟨i.val - 1, by omega⟩ • eB := by
            ext <;> simp [eB]
          rw [heq, map_smul, smul_eq_mul] at h0
          linarith [mul_pos (hb ⟨i.val - 1, by omega⟩) hB]
      have hcard : (Finset.univ.filter fun i : Fin (m + 2 * d) => i.val < d).card = d := by
        trans (Finset.range d).card
        · refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        · exact Finset.card_range d
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
    · refine le_trans (min_le_left d m) ?_
      have hsub : (Finset.univ.filter fun i : Fin (m + 2 * d) => d + m ≤ i.val) ⊆ U := by
        intro i hi; have hge : d + m ≤ i.val := (Finset.mem_filter.mp hi).2
        by_contra hnot; have h0 := hle i hnot; change ℓ (genGiantVec a b c b0 i) ≤ 0 at h0
        simp only [genGiantVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega,
          show ¬ i.val < d + m by omega, ↓reduceDIte] at h0
        have heq : (c ⟨i.val - (d + m), by omega⟩, -c ⟨i.val - (d + m), by omega⟩) =
            c ⟨i.val - (d + m), by omega⟩ • eC := by ext <;> simp [eC]
        rw [heq, map_smul, smul_eq_mul] at h0
        linarith [mul_pos (hc ⟨i.val - (d + m), by omega⟩) hC]
      have hcard : (Finset.univ.filter fun i : Fin (m + 2 * d) => d + m ≤ i.val).card = d := by
        trans (Finset.Ico (d + m) (m + 2 * d)).card
        · refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
              exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
        · rw [Nat.card_Ico]; omega
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
  omega

/-- Explicit `GL₂(ℝ)` map `(x, y) ↦ (x, -x - 2 * y)`. -/
private noncomputable def upperConeMap : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (p.1, -p.1 - 2 * p.2)
      map_add' := fun _ _ => by ext <;> simp; ring
      map_smul' := fun _ _ => by ext <;> simp; ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => (q.1, (-q.1 - q.2) / 2)
      map_add' := fun _ _ => by ext <;> simp; ring
      map_smul' := fun _ _ => by ext <;> simp; ring }
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun _ => by ext <;> simp [f, g]; ring)
    (LinearMap.ext fun _ => by ext <;> simp [f, g])

/-- **Upper-`δ` Exact `2 / (n - 1)` Closure (General Weights)** via `GeneralConicalTailClosure`:
Closes `generalGiantStepList` whenever `a i ≤ a_max`, `b_min ≤ b j`, `c_min ≤ c k`, `b_min ≤ c_min`,
`m * a_max ≤ R^2 * d * b_min`, `d ≤ m`, `16 * (2 * R^2 + 1) ≤ d - 1`, and
`1080 * (2 * R^2 + 1) * log (m + 2 * d + 2) ≤ d - 1`. -/
theorem generalGiantStep_treatProb_le_of_upper_delta {m d R : ℕ}
    (hm : 1 ≤ m) (hd : 3 ≤ d) (hdm : d ≤ m) (hR1 : 1 ≤ R)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumAC : ∑ i : Fin m, a i = ∑ k : Fin d, c k)
    (hsumBC : b0 + ∑ j : Fin (d - 1), b j = ∑ k : Fin d, c k)
    {a_max b_min c_min : ℝ} (hbmin : 0 < b_min) (hbc_le : b_min ≤ c_min)
    (ha_le : ∀ i, a i ≤ a_max) (hb_ge : ∀ j, b_min ≤ b j) (hc_ge : ∀ k, c_min ≤ c k)
    (hscale_ab : (m : ℝ) * a_max ≤ (R : ℝ) ^ 2 * (d : ℝ) * b_min)
    (hd_min : 16 * (2 * R ^ 2 + 1) ≤ d - 1)
    (hd_log : 1080 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤
      ((d - 1 : ℕ) : ℝ)) :
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC).treatProb ≤
      2 / (((m + 2 * d : ℕ) : ℝ) - 1) := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumAC hsumBC
  let H : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => i.val < d ∨ d + m ≤ i.val
  let B : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => d + m ≤ i.val
  let C : Finset (Fin (m + 2 * d)) := Finset.univ.filter fun i => 0 < i.val ∧ i.val < d
  have hBH : B ⊆ H := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hi).2⟩
  have hCH : C ⊆ H := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hi).2.2⟩
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hC_card : C.card = d - 1 := by
    trans (Finset.Ico 1 d).card
    · refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
    · rw [Nat.card_Ico]
  have hB_card : B.card = d := by
    trans (Finset.Ico (d + m) (m + 2 * d)).card
    · refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    · rw [Nat.card_Ico]; omega
  have hA_eq : Finset.univ \ H = Finset.univ.filter (fun i : Fin (m + 2 * d) =>
      d ≤ i.val ∧ i.val < d + m) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, H]; omega
  have hA_card : (Finset.univ \ H).card = m := by
    rw [hA_eq]
    trans (Finset.Ico d (d + m)).card
    · refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
    · rw [Nat.card_Ico]; omega
  have hH_card : H.card = 2 * d := by
    have hu : (Finset.univ \ H) ∪ H = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ H)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint disjoint_sdiff_self_left, hA_card,
      Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hdepth : s.HasClosedDepth d := by
    refine ⟨B, { toFun := fun p => p.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      by rw [hB_card], ?_, ?_⟩
    · refine ⟨⟨d + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      change 0 < (genGiantVec a b c b0 ⟨d + m, by omega⟩).1
      simp only [genGiantVec, show d + m ≠ 0 by omega, show ¬ (d + m < d) by omega,
        show ¬ (d + m < d + m) by omega, ↓reduceDIte]
      exact hc _
    · intro i hi
      have hlt : i.val < d + m := by
        by_contra hge; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      change (genGiantVec a b c b0 i).1 ≤ 0
      unfold genGiantVec; split_ifs
      · linarith
      · linarith [hb ⟨i.val - 1, by omega⟩]
      · norm_num
  have hamax_nn : 0 ≤ 2 * a_max := by
    have := ha ⟨0, by omega⟩; have := ha_le ⟨0, by omega⟩; linarith
  have hscale : ((Finset.univ \ H).card : ℝ) * (2 * a_max) ≤
      (R : ℝ) ^ 2 * (H.card : ℝ) * b_min := by
    rw [hA_card, hH_card]; push_cast; linarith
  have hres := treatProb_le_two_div_of_conicalTail_boundedRatio (K := 2) (R := R)
    hd (by omega) hR1 (by omega) s hdepth upperConeMap (α := 1 / 2) (by norm_num)
    hbmin hamax_nn H B C hBH hCH hBC_disj (by omega) (by rw [hH_card, hC_card]; omega)
    (by rw [hH_card, hA_card]; omega) (by rw [hC_card]; exact hd_min)
    (by
      rw [hC_card]
      have h1080 : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (((2 + 1) ^ 2 : ℕ) : ℝ) =
          1080 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1080]; exact hd_log) hscale
    (fun k hk => by
      have hge := (Finset.mem_filter.mp hk).2
      have hvec : s.steps k =
          (c ⟨k.val - (d + m), by omega⟩, -c ⟨k.val - (d + m), by omega⟩) := by
        change genGiantVec a b c b0 k = _
        simp only [genGiantVec, show k.val ≠ 0 by omega, show ¬ k.val < d by omega,
          show ¬ k.val < d + m by omega, ↓reduceDIte]
      change b_min ≤ (upperConeMap (s.steps k)).2 ∧
        (1 / 2 : ℝ) * (upperConeMap (s.steps k)).2 < (upperConeMap (s.steps k)).1
      rw [hvec]
      change b_min ≤ -c ⟨k.val - (d + m), by omega⟩ - 2 * (-c ⟨k.val - (d + m), by omega⟩) ∧
        (1 / 2 : ℝ) * (-c ⟨k.val - (d + m), by omega⟩ - 2 * (-c ⟨k.val - (d + m), by omega⟩)) <
          c ⟨k.val - (d + m), by omega⟩
      have hck := hc_ge ⟨k.val - (d + m), by omega⟩
      have hpos := hc ⟨k.val - (d + m), by omega⟩
      constructor <;> linarith)
    (fun j hj => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have hvec : s.steps j = (-b ⟨j.val - 1, by omega⟩, 0) := by
        change genGiantVec a b c b0 j = _
        simp only [genGiantVec, show j.val ≠ 0 by omega, h2, ↓reduceDIte]
      change b_min ≤ (upperConeMap (s.steps j)).2 ∧
        (upperConeMap (s.steps j)).1 < -(1 / 2 : ℝ) * (upperConeMap (s.steps j)).2
      rw [hvec]
      change b_min ≤ -(-b ⟨j.val - 1, by omega⟩) - 2 * 0 ∧
        -b ⟨j.val - 1, by omega⟩ < -(1 / 2 : ℝ) * (-(-b ⟨j.val - 1, by omega⟩) - 2 * 0)
      have hbj := hb_ge ⟨j.val - 1, by omega⟩
      have hpos := hb ⟨j.val - 1, by omega⟩
      constructor <;> linarith)
    (fun i hi_not => by
      have hiA : d ≤ i.val ∧ i.val < d + m := by
        have : i ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not⟩
        rw [hA_eq] at this; exact (Finset.mem_filter.mp this).2
      have hvec : s.steps i = (0, a ⟨i.val - d, by omega⟩) := by
        change genGiantVec a b c b0 i = _
        simp only [genGiantVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega, hiA.2,
          ↓reduceDIte]
      change 0 < -(upperConeMap (s.steps i)).2 ∧ -(upperConeMap (s.steps i)).2 ≤ 2 * a_max ∧
        |(upperConeMap (s.steps i)).1| ≤ (1 / 2 : ℝ) * (-(upperConeMap (s.steps i)).2)
      rw [hvec]
      change 0 < -(-0 - 2 * a ⟨i.val - d, by omega⟩) ∧
        -(-0 - 2 * a ⟨i.val - d, by omega⟩) ≤ 2 * a_max ∧
        |(0 : ℝ)| ≤ (1 / 2 : ℝ) * (-(-0 - 2 * a ⟨i.val - d, by omega⟩))
      have hai := ha ⟨i.val - d, by omega⟩
      have hale := ha_le ⟨i.val - d, by omega⟩
      rw [abs_zero]
      exact ⟨by linarith, by linarith, by linarith⟩)
  exact hres

end GiantStepGeneralModel

end Rwd
