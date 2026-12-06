/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Equivalences
public import Rwd.ConicalTail.GeneralConicalTailClosure

/-!
# Three-Ray Giant-Step Family: Model, Exact Coordinates, and Upper-`δ` Closure

Defines the critical-depth multi-scale three-ray giant-step family `s(m, d, δ)` (`d ≥ 3`, `m ≥ 1`,
`0 < δ < 1`, `n = m + 2 * d`) from `notes/2026-12-04/022-three-ray-giant-step-joint-count.md` in
normalized linear coordinates `e_B = (-1, 0)`, `e_A = (0, 1)`, `e_C = (1, -1)`:
- index `0`: giant `B`-step `(-(1 - δ) * m, 0)`,
- indices `1 .. d - 1`: `r = d - 1` small `B`-steps `(-δ * m / (d - 1), 0)`,
- indices `d .. d + m - 1`: `m` unit `A`-steps `(0, 1)`,
- indices `d + m .. m + 2 * d - 1`: `d` equal `C`-steps `(m / d, -m / d)`.

Main results:
1. **`giantStepList`**: Admissible zero-sum `StepList (m + 2 * d)`.
2. **`giantStep_waypoint_eq`**: Exact cumulative coordinate identity
   `s.waypoint π k = (tC π k - tB π k, tA π k - tC π k)` for every rooted permutation `π` with
   `π (n - 1) = 0` and every `k ≤ n - 1`.
3. **`giantStep_avoid_giant_seg`**: On any simple rooted walk (`π (n - 1) = 0`), every point `P`
   on the open walk `W \ {P_0, P_{n-1}}` with `P.2 = 0` satisfies `P.1 < 0 ∨ (1 - δ) * m < P.1`.
4. **`giantStep_treatProb_le_of_upper_delta`**: Direct closure `s.treatProb ≤ 2 / (n - 1)` for
   the entire upper window `δ ≥ 1 / R^2` with `16 (2 R^2 + 1) ≤ d - 1` and
   `1080 (2 R^2 + 1) log (n + 2) ≤ d - 1` via `GeneralConicalTailClosure` (routing the single giant
   `B`-step into unconstrained core noise `H \ (B_small ∪ C)`).
-/

@[expose] public section

namespace Rwd

namespace GiantStepModel

open StepList GeneralConicalTailClosure

/-- Step vector of index `i : Fin (m + 2 * d)` in `s(m, d, δ)` in coordinates
`e_B = (-1, 0)`, `e_A = (0, 1)`, `e_C = (1, -1)`. -/
noncomputable def giantStepVec (m d : ℕ) (δ : ℝ) (i : Fin (m + 2 * d)) : Plane :=
  if i.val = 0 then (-(1 - δ) * (m : ℝ), 0)
  else if i.val < d then (-(δ * (m : ℝ) / ((d : ℝ) - 1)), 0)
  else if i.val < d + m then (0, 1)
  else ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ))

/-- The three-ray giant-step `StepList (m + 2 * d)` for `1 ≤ m`, `3 ≤ d`, `0 < δ < 1`. -/
noncomputable def giantStepList (m d : ℕ) (δ : ℝ) (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : StepList (m + 2 * d) where
  steps := giantStepVec m d δ
  nonzero i := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    unfold giantStepVec
    split_ifs
    · intro h; have hx := congrArg Prod.fst h; simp only [Prod.fst_zero] at hx; nlinarith
    · intro h; have hx := congrArg Prod.fst h; simp only [Prod.fst_zero] at hx
      have hpos : 0 < δ * (m : ℝ) / ((d : ℝ) - 1) := by positivity
      linarith
    · intro h; have hy := congrArg Prod.snd h; norm_num at hy
    · intro h; have hx := congrArg Prod.fst h; simp only [Prod.fst_zero] at hx
      have hpos : 0 < (m : ℝ) / (d : ℝ) := by positivity
      linarith
  sum_eq_zero := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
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
    have hdisj_all : Disjoint (S0 ∪ SB ∪ SA) SC := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hC := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0B | hA
      · rcases Finset.mem_union.mp h0B with h0 | hB
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp hB).2; omega
      · have := (Finset.mem_filter.mp hA).2; omega
    have hunion : S0 ∪ SB ∪ SA ∪ SC = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S0, SB, SA, SC]
      omega
    have hcard0 : S0.card = 1 := by
      have : S0 = {⟨0, by omega⟩} := by
        ext i; simp [S0, Fin.ext_iff]
      rw [this, Finset.card_singleton]
    have hcardB : SB.card = d - 1 := by
      trans (Finset.Ico 1 d).card
      · refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => by
            rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
      · rw [Nat.card_Ico]
    have hcardA : SA.card = m := by
      trans (Finset.Ico d (d + m)).card
      · refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => by
            rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
      · rw [Nat.card_Ico]; omega
    have hcardC : SC.card = d := by
      trans (Finset.Ico (d + m) (m + 2 * d)).card
      · refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => by
            rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
            exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      · rw [Nat.card_Ico]; omega
    rw [← hunion, Finset.sum_union hdisj_all, Finset.sum_union hdisj0BA,
      Finset.sum_union hdisj0B]
    have hsum0 : ∑ i ∈ S0, giantStepVec m d δ i = (-(1 - δ) * (m : ℝ), 0) := by
      have hc : ∑ i ∈ S0, giantStepVec m d δ i = ∑ _i ∈ S0, (-(1 - δ) * (m : ℝ), 0) :=
        Finset.sum_congr rfl fun i hi => by
          have h := (Finset.mem_filter.mp hi).2; simp [giantStepVec, h]
      rw [hc, Finset.sum_const, hcard0, one_nsmul]
    have hsumB : ∑ i ∈ SB, giantStepVec m d δ i = (-(δ * (m : ℝ)), 0) := by
      have hc : ∑ i ∈ SB, giantStepVec m d δ i =
          ∑ _i ∈ SB, (-(δ * (m : ℝ) / ((d : ℝ) - 1)), 0) :=
        Finset.sum_congr rfl fun i hi => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          simp [giantStepVec, show i.val ≠ 0 by omega, h2]
      rw [hc, Finset.sum_const, hcardB]
      ext
      · simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
        rw [hcast]; field_simp [hd1_ne]
      · simp
    have hsumA : ∑ i ∈ SA, giantStepVec m d δ i = (0, (m : ℝ)) := by
      have hc : ∑ i ∈ SA, giantStepVec m d δ i = ∑ _i ∈ SA, ((0 : ℝ), (1 : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          simp [giantStepVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega, h2]
      rw [hc, Finset.sum_const, hcardA]
      ext <;> simp
    have hsumC : ∑ i ∈ SC, giantStepVec m d δ i = ((m : ℝ), -(m : ℝ)) := by
      have hc : ∑ i ∈ SC, giantStepVec m d δ i =
          ∑ _i ∈ SC, ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          have h1 := (Finset.mem_filter.mp hi).2
          simp [giantStepVec, show i.val ≠ 0 by omega, show ¬ i.val < d by omega,
            show ¬ i.val < d + m by omega]
      rw [hc, Finset.sum_const, hcardC]
      ext
      · simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast]
        field_simp [hd_ne]
      · simp only [nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast]
        field_simp [hd_ne]
    rw [hsum0, hsumB, hsumA, hsumC]
    ext <;> simp; ring

/-- Number of `A`-steps among the first `k` steps of `π`. -/
def countA {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m).card

/-- Number of small `B`-steps among the first `k` steps of `π`. -/
def countB {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + 2 * d) =>
    j.val < k ∧ 0 < (π j).val ∧ (π j).val < d).card

/-- Number of `C`-steps among the first `k` steps of `π`. -/
def countC {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d + m ≤ (π j).val).card

/-- Cumulative `A`-length up to vertex `k`. -/
noncomputable def tA {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  (countA π k : ℝ)

/-- Cumulative small-`B`-length up to vertex `k`. -/
noncomputable def tB {m d : ℕ} (δ : ℝ) (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  (countB π k : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1))

/-- Cumulative `C`-drop up to vertex `k`. -/
noncomputable def tC {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) : ℝ :=
  (countC π k : ℝ) * ((m : ℝ) / (d : ℝ))

/-- **Exact Waypoint Coordinate Identity (Eq. 1)**:
For any rooted permutation `π` with giant step `0` placed last (`π (n - 1) = 0`) and any
`k ≤ m + 2 * d - 1`, `s.waypoint π k = (tC π k - tB π k, tA π k - tC π k)`. -/
theorem giantStep_waypoint_eq {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    (giantStepList m d δ hm hd hδ0 hδ1).waypoint π k =
      (tC π k - tB δ π k, tA π k - tC π k) := by
  let S := Finset.univ.filter fun j : Fin (m + 2 * d) => j.val < k
  let SB := S.filter fun j => 0 < (π j).val ∧ (π j).val < d
  let SA := S.filter fun j => d ≤ (π j).val ∧ (π j).val < d + m
  let SC := S.filter fun j => d + m ≤ (π j).val
  have hno0 : ∀ j ∈ S, (π j).val ≠ 0 := fun j hj h0 => by
    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
    have heq : π j = π ⟨m + 2 * d - 1, by omega⟩ := by
      rw [hroot]; exact Fin.ext h0
    have hjeq := congrArg Fin.val (π.injective heq)
    dsimp only at hjeq; omega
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
  have hSB_eq : SB.card = countB π k := by
    unfold countB; congr 1; ext j; simp [SB, S]
  have hSA_eq : SA.card = countA π k := by
    unfold countA; congr 1; ext j; simp [SA, S]
  have hSC_eq : SC.card = countC π k := by
    unfold countC; congr 1; ext j; simp [SC, S]
  change ∑ j ∈ S, giantStepVec m d δ (π j) = _
  rw [← hun, Finset.sum_union hdisjBAC, Finset.sum_union hdisjBA]
  have hsumB : ∑ j ∈ SB, giantStepVec m d δ (π j) = (-tB δ π k, 0) := by
    have hc : ∑ j ∈ SB, giantStepVec m d δ (π j) =
        ∑ _j ∈ SB, (-(δ * (m : ℝ) / ((d : ℝ) - 1)), 0) :=
      Finset.sum_congr rfl fun j hj => by
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        simp [giantStepVec, show (π j).val ≠ 0 by omega, h2]
    rw [hc, Finset.sum_const, hSB_eq]
    ext <;> simp [tB, nsmul_eq_mul]
  have hsumA : ∑ j ∈ SA, giantStepVec m d δ (π j) = (0, tA π k) := by
    have hc : ∑ j ∈ SA, giantStepVec m d δ (π j) = ∑ _j ∈ SA, ((0 : ℝ), (1 : ℝ)) :=
      Finset.sum_congr rfl fun j hj => by
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        simp [giantStepVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega, h2]
    rw [hc, Finset.sum_const, hSA_eq]
    ext <;> simp [tA, nsmul_eq_mul]
  have hsumC : ∑ j ∈ SC, giantStepVec m d δ (π j) = (tC π k, -tC π k) := by
    have hc : ∑ j ∈ SC, giantStepVec m d δ (π j) =
        ∑ _j ∈ SC, ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) :=
      Finset.sum_congr rfl fun j hj => by
        have h1 := (Finset.mem_filter.mp hj).2
        simp [giantStepVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
          show ¬ (π j).val < d + m by omega]
    rw [hc, Finset.sum_const, hSC_eq]
    ext
    · simp [tC, nsmul_eq_mul]
    · simp only [nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast, tC]; ring
  rw [hsumB, hsumA, hsumC]
  ext <;> simp <;> ring

/-- The penultimate vertex `P_{n-1}` of any rooted walk (`π (n - 1) = 0`) is `((1 - δ) * m, 0)`. -/
lemma giantStep_waypoint_last {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    (giantStepList m d δ hm hd hδ0 hδ1).waypoint π (m + 2 * d - 1) =
      ((1 - δ) * (m : ℝ), 0) := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
  have hsucc := s.waypoint_succ π ⟨m + 2 * d - 1, by omega⟩
  have hself : s.waypoint π (m + 2 * d - 1 + 1) = 0 := by
    rw [show m + 2 * d - 1 + 1 = m + 2 * d by omega]; exact s.waypoint_self π
  rw [hself, hroot] at hsucc
  have hstep : s.steps ⟨0, by omega⟩ = (-(1 - δ) * (m : ℝ), 0) := by
    change giantStepVec m d δ ⟨0, by omega⟩ = _; simp [giantStepVec]
  rw [hstep] at hsucc
  ext
  · have h1 := congrArg Prod.fst hsucc; simp only [Prod.fst_zero, Prod.fst_add] at h1; linarith
  · have h2 := congrArg Prod.snd hsucc; simp only [Prod.snd_zero, Prod.snd_add] at h2; linarith

/-- **Giant-Segment Avoidance Lemma**:
On any simple rooted walk (`π (n - 1) = 0`) of `s(m, d, δ)`, no point `P` on the open walk
`W \ {P_0, P_{n-1}}` can lie on `[0, (1 - δ) * m] × {0}`. Hence whenever `P.2 = 0`, either
`P.1 < 0` or `(1 - δ) * m < P.1`. -/
theorem giantStep_avoid_giant_seg {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (giantStepList m d δ hm hd hδ0 hδ1).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hj : j.val < m + 2 * d - 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hnot0 : j.val = 0 → 0 < θ) (hnotEnd : j.val + 1 = m + 2 * d - 1 → θ < 1)
    (hy0 : ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π j.val +
      θ • (giantStepList m d δ hm hd hδ0 hδ1).steps (π j)).2 = 0) :
    ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π j.val +
      θ • (giantStepList m d δ hm hd hδ0 hδ1).steps (π j)).1 < 0 ∨
    (1 - δ) * (m : ℝ) < ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π j.val +
      θ • (giantStepList m d δ hm hd hδ0 hδ1).steps (π j)).1 := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let P : Plane := s.waypoint π j.val + θ • s.steps (π j)
  change P.2 = 0 at hy0
  change P.1 < 0 ∨ (1 - δ) * (m : ℝ) < P.1
  by_contra hmid
  push Not at hmid
  have ⟨hx_lo, hx_hi⟩ := hmid
  let kLast : Fin (m + 2 * d) := ⟨m + 2 * d - 1, by omega⟩
  have hjk : j < kLast := by change j.val < m + 2 * d - 1; exact hj
  have hP_j : P ∈ s.closedStepSeg π j :=
    ⟨θ, ⟨hθ0, hθ1⟩, by simp only [P, s.waypoint_succ_sub]⟩
  have hP_last : P ∈ s.closedStepSeg π kLast := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hL_pos : 0 < (1 - δ) * (m : ℝ) := mul_pos (by linarith) hm_pos
    let t : ℝ := 1 - P.1 / ((1 - δ) * (m : ℝ))
    have ht0 : 0 ≤ t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one hL_pos]; exact hx_hi
    have ht1 : t ≤ 1 := by
      dsimp only [t]; have : 0 ≤ P.1 / ((1 - δ) * (m : ℝ)) := div_nonneg hx_lo hL_pos.le; linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have hlast_wp := giantStep_waypoint_last hm hd hδ0 hδ1 π hroot
    have hlast_st : s.steps (π kLast) = (-(1 - δ) * (m : ℝ), 0) := by
      change giantStepVec m d δ (π kLast) = _; rw [hroot]; simp [giantStepVec]
    change s.waypoint π (m + 2 * d - 1) + t • (s.waypoint π (kLast.val + 1) -
      s.waypoint π kLast.val) = P
    rw [s.waypoint_succ_sub, hlast_wp, hlast_st]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
      field_simp [hL_pos.ne']; ring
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
      have hθ_smul : θ • s.steps (π j) = 0 := by
        simpa only [P, hwp0, zero_add] using hP_eq
      rcases smul_eq_zero.mp hθ_smul with hθ0' | hst0
      · have hgt := hnot0 h2.1; linarith
      · exact hstep_ne hst0
    · rw [ite_eq_right h2] at hmem
      exact Set.notMem_empty P hmem

/-- Explicit `GL₂(ℝ)` map sending `e_A = (0, 1) ↦ (0, -2)`, `e_C = (1, -1) ↦ (1, 1)`,
and `e_B = (-1, 0) ↦ (-1, 1)`. -/
private noncomputable def upperDeltaConeMap : Plane ≃ₗ[ℝ] Plane :=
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

/-- **Upper-`δ` Exact `2 / (n - 1)` Closure for `giantStepList`** (via `GeneralConicalTailClosure`):
Routes the single giant `B`-step into unconstrained core noise `H \ (B_small ∪ C)` and closes
`s.treatProb ≤ 2 / ((m + 2 * d : ℝ) - 1)` whenever `1 ≤ R`, `1 ≤ R^2 * δ`, `d ≤ m`,
`16 * (2 * R^2 + 1) ≤ d - 1`, and `1080 * (2 * R^2 + 1) * log (m + 2 * d + 2) ≤ d - 1`. -/
theorem giantStep_treatProb_le_of_upper_delta {m d R : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d) (hdm : d ≤ m) (hR1 : 1 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδR : 1 ≤ (R : ℝ) ^ 2 * δ)
    (hd_min : 16 * (2 * R ^ 2 + 1) ≤ d - 1)
    (hd_log : 1080 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤
      ((d - 1 : ℕ) : ℝ)) :
    (giantStepList m d δ hm hd hδ0 hδ1).treatProb ≤ 2 / ((m + 2 * d : ℝ) - 1) := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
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
    rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint, hA_card, Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdepth : s.HasClosedDepth d := by
    let ℓ : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    refine ⟨B, ℓ, hB_card.le, ⟨⟨d + m, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩, fun i hi => ?_⟩
    · change (giantStepVec m d δ ⟨d + m, by omega⟩).1 > 0
      simp only [giantStepVec, show ¬ (d + m = 0) by omega, show ¬ (d + m < d) by omega,
        show ¬ (d + m < d + m) by omega, ↓reduceIte]
      exact div_pos hm_pos hd_pos
    · have hlt : i.val < d + m := by
        by_contra hge; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      change (giantStepVec m d δ i).1 ≤ 0
      unfold giantStepVec
      split_ifs
      · nlinarith
      · have : 0 < δ * (m : ℝ) / ((d : ℝ) - 1) := by positivity
        linarith
      · norm_num
  let y₀ : ℝ := δ * (m : ℝ) / (d : ℝ)
  let y_max : ℝ := 2
  have hy₀ : 0 < y₀ := by dsimp only [y₀]; positivity
  have hscale : ((Finset.univ \ H).card : ℝ) * y_max ≤ (R : ℝ) ^ 2 * (H.card : ℝ) * y₀ := by
    rw [hA_card, hH_card]
    dsimp only [y₀, y_max]
    have h2 : (R : ℝ) ^ 2 * ((2 * d : ℕ) : ℝ) * (δ * (m : ℝ) / (d : ℝ)) =
        ((R : ℝ) ^ 2 * δ) * (2 * (m : ℝ)) := by
      push_cast; field_simp [hd_pos.ne']
    rw [h2]
    nlinarith
  have hres := treatProb_le_two_div_of_conicalTail_boundedRatio (K := 2) (R := R)
    hd (by omega) hR1 (by omega) s hdepth upperDeltaConeMap (α := 1 / 2) (by norm_num)
    hy₀ (by norm_num) H B C hBH hCH hBC_disj (by omega) (by rw [hH_card, hC_card]; omega)
    (by rw [hH_card, hA_card]; omega) (by rw [hC_card]; exact hd_min)
    (by
      rw [hC_card]
      have h1080 : 120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * (((2 + 1) ^ 2 : ℕ) : ℝ) =
          1080 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1080]; exact hd_log) hscale
    (fun b hb => by
      have hge := (Finset.mem_filter.mp hb).2
      have hvec : s.steps b = ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
        change giantStepVec m d δ b = _
        simp [giantStepVec, show b.val ≠ 0 by omega, show ¬ b.val < d by omega,
          show ¬ b.val < d + m by omega]
      change y₀ ≤ (upperDeltaConeMap (s.steps b)).2 ∧
        (1 / 2 : ℝ) * (upperDeltaConeMap (s.steps b)).2 < (upperDeltaConeMap (s.steps b)).1
      rw [hvec]
      change y₀ ≤ -((m : ℝ) / (d : ℝ)) - 2 * (-(m : ℝ) / (d : ℝ)) ∧
        (1 / 2 : ℝ) * (-((m : ℝ) / (d : ℝ)) - 2 * (-(m : ℝ) / (d : ℝ))) < (m : ℝ) / (d : ℝ)
      have hval : -((m : ℝ) / (d : ℝ)) - 2 * (-(m : ℝ) / (d : ℝ)) = (m : ℝ) / (d : ℝ) := by ring
      rw [hval]
      have hmd_pos : 0 < (m : ℝ) / (d : ℝ) := div_pos hm_pos hd_pos
      refine ⟨?_, by linarith⟩
      dsimp only [y₀]
      rw [div_le_div_iff_of_pos_right hd_pos]; nlinarith)
    (fun c hc => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hc).2
      have hvec : s.steps c = (-(δ * (m : ℝ) / ((d : ℝ) - 1)), 0) := by
        change giantStepVec m d δ c = _
        simp [giantStepVec, show c.val ≠ 0 by omega, h2]
      change y₀ ≤ (upperDeltaConeMap (s.steps c)).2 ∧
        (upperDeltaConeMap (s.steps c)).1 < -(1 / 2 : ℝ) * (upperDeltaConeMap (s.steps c)).2
      rw [hvec]
      change y₀ ≤ -(-(δ * (m : ℝ) / ((d : ℝ) - 1))) - 2 * 0 ∧
        -(δ * (m : ℝ) / ((d : ℝ) - 1)) < -(1 / 2 : ℝ) * (-(-(δ * (m : ℝ) / ((d : ℝ) - 1))) - 2 * 0)
      have hpos_c : 0 < δ * (m : ℝ) / ((d : ℝ) - 1) := by positivity
      refine ⟨?_, by linarith⟩
      dsimp only [y₀]
      have hle : δ * (m : ℝ) / (d : ℝ) ≤ δ * (m : ℝ) / ((d : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hd1_pos (by linarith)
      linarith)
    (fun a ha_not => by
      have haA : d ≤ a.val ∧ a.val < d + m := by
        have : a ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
        rw [hA_eq] at this; exact (Finset.mem_filter.mp this).2
      have hvec : s.steps a = (0, 1) := by
        change giantStepVec m d δ a = _
        simp [giantStepVec, show a.val ≠ 0 by omega, show ¬ a.val < d by omega, haA.2]
      change 0 < -(upperDeltaConeMap (s.steps a)).2 ∧ -(upperDeltaConeMap (s.steps a)).2 ≤ y_max ∧
        |(upperDeltaConeMap (s.steps a)).1| ≤ (1 / 2 : ℝ) * (-(upperDeltaConeMap (s.steps a)).2)
      rw [hvec]
      change 0 < -(-0 - 2 * 1) ∧ -(-0 - 2 * 1) ≤ (2 : ℝ) ∧ |(0 : ℝ)| ≤ (1 / 2 : ℝ) * (-(-0 - 2 * 1))
      norm_num)
  simpa [Nat.cast_add] using hres

end GiantStepModel

end Rwd
