/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.GeneralCrossing
public import Rwd.GiantStep.RunExp

/-!
# General-Weight Case A+ Probability Bounds: Lemma C (`L_lo ≥ 1` & Unified Small-`δ`) and End-Spill

Generalizes `Rwd.GiantStepCaseABounds` to arbitrary positive ray weights `a : Fin m → ℝ`,
`b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ` with one giant `B`-step `b0 > 0`:

1. **`generalGiantStep_caseA_pos_s0_L_ge_1_prob_le` (Lemma C, `L_lo ≥ 1`)**:
   Whenever `1 ≤ L_lo ≤ m` satisfies `L_lo * a_max ≤ c_min` and `L_lo * a_max ≤ b_min`,
   `Pr(Simple ∧ Case A+ ∧ s = 0) ≤ (1 / (m + d)) * (1 - Saved(L_lo))`.
2. **`generalGiantStep_caseA_pos_s0_small_prob_le` (Unified Small-`δ` + Transition Band Lemma C)**:
   Whenever `a_max ≤ c_min`, `b_max ≤ c_min`, and `2 * (d - 1) ≤ m + d + 1` (with NO assumption
   comparing `b_min` vs `a_max`, covering both `L = 0` and the entire transition band where
   `b_min < a_max` and `b_max ≥ a_min`!), a fixed-point-free involution swapping `(1, 0) ↔ (0, 1)`
   at the first `C-A` gap pair with `g(k+1) + g(k+2) = 1` combined with Paley-Zygmund yields:
   `Pr(Simple ∧ Case A+ ∧ s = 0) ≤ (1 / (m + d)) * (1 - Saved_small)`.
3. **`generalGiantStep_caseA_pos_spill_prob_le` (General-Weight End-Spill, `s ≥ 1`)**:
   Whenever `c_max ≤ b0`, with `L_up := ⌊b_max / a_min⌋₊` and
   `ρ := ((L_up + 1) * (d - 1)) / (m + d + 1) < 1`:
   `Pr(Simple ∧ Case A+ ∧ s ≥ 1) ≤ (1 / (m + d)) * (Spill_low + Spill_high)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepGeneralBounds

open StepList GiantStepModel GiantStepGeneralModel GiantStepCrossing GiantStepCombinatorics
open GiantStepFiber GiantStepCaseA GiantStepRunExp GiantStepGeneralCrossing

/-- General-weight Case A+ predicate on a rooted permutation `π : RootedPerm m d hd`. -/
def IsCaseAPos_w {m d : ℕ} {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : RootedPerm m d hd) : Prop :=
  ∀ k : ℕ, (cFirst hd π.val).val + 1 ≤ k → k ≤ (cLast hd π.val).val →
    0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π.val k).2

/-! ### Shared Fiber & Double-Counting Helpers -/

private lemma sum_perm_shift_eq_w {m d : ℕ} (hd : 3 ≤ d) (f : Equiv.Perm (Fin (m + d)) → ℝ) :
    ((m + d : ℕ) : ℝ) * ∑ σ : Equiv.Perm (Fin (m + d)), f σ =
      ∑ σ : Equiv.Perm (Fin (m + d)), ∑ r : Fin (m + d), f (shiftAC hd r σ) := by
  have : NeZero (m + d) := ⟨by omega⟩
  have hconst : ∀ r : Fin (m + d),
      ∑ σ : Equiv.Perm (Fin (m + d)), f (shiftAC hd r σ) =
        ∑ σ : Equiv.Perm (Fin (m + d)), f σ := fun r =>
    Finset.sum_bij (fun σ _ => shiftAC hd r σ)
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun k => by
        have := Equiv.congr_fun h (k - r)
        simpa [shiftAC, sub_add_cancel] using this)
      (fun τ _ => ⟨shiftAC hd (-r) τ, Finset.mem_univ _, by ext k; simp [shiftAC, add_assoc]⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_comm]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma factorial_fiber_eq_w (m d : ℕ) (hd : 3 ≤ d) :
    (Nat.factorial (m + 2 * d - 1) : ℝ) =
      (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
        (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
  have hnat : Nat.factorial (m + 2 * d - 1) =
      Nat.factorial (m + d) * Nat.factorial (d - 1) *
        Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega),
      show (d - 1) + (m + d + 1) - 1 = m + 2 * d - 1 by omega]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : d - 1 ≤ m + 2 * d - 1)
    rw [show m + 2 * d - 1 - (d - 1) = m + d by omega] at hch
    linarith
  exact_mod_cast hnat

open Classical in
/-- `g ∈ WeakComp` yielding a simple Case A+ walk with `s_post = 0` for fixed `(σ, τ)`. -/
private noncomputable def goodW_s0_pair {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (σ : Equiv.Perm (Fin (m + d))) (τ : Equiv.Perm (Fin (d - 1))) :
    Finset (WeakComp (m + d + 1) (d - 1)) :=
  Finset.univ.filter fun g =>
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
      (buildRootedPerm hd (σ, g, τ)).val ∧
    IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB (buildRootedPerm hd (σ, g, τ)) ∧
    m - countA (buildRootedPerm hd (σ, g, τ)).val
      ((cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1) = 0

open Classical in
/-- Exact fiber identity for `s_post = 0` summed over `(σ, τ)` via `rootedFiberEquiv`. -/
private lemma goodW_s0_pair_global_eq {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k) :
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
      m - countA π.val ((cLast hd π.val).val + 1) = 0).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) =
    (∑ τ : Equiv.Perm (Fin (d - 1)),
      ∑ σ : Equiv.Perm (Fin (m + d)),
        ((goodW_s0_pair hm hd ha hb hc hb0 hsumA hsumB σ τ).card : ℝ) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) /
      ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) := by
  have hW_pos_R : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
  let Q : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
      Equiv.Perm (Fin (d - 1)) → Prop := fun x =>
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
      (buildRootedPerm hd x).val ∧
    IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB (buildRootedPerm hd x) ∧
    m - countA (buildRootedPerm hd x).val ((cLast hd (buildRootedPerm hd x).val).val + 1) = 0
  have hcard_eq :
      (Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        m - countA π.val ((cLast hd π.val).val + 1) = 0).card =
      (Finset.univ.filter Q).card := by
    refine Finset.card_bij (fun π _ => (rootedFiberEquiv hd).symm π)
      (fun π hπ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hπ_eq : π = buildRootedPerm hd ((rootedFiberEquiv hd).symm π) :=
          ((rootedFiberEquiv hd).apply_symm_apply π).symm
        have hc := (Finset.mem_filter.mp hπ).2
        rwa [hπ_eq] at hc)
      (fun _ _ _ _ h => (rootedFiberEquiv hd).symm.injective h)
      (fun x hx => ⟨buildRootedPerm hd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2⟩, (rootedFiberEquiv hd).symm_apply_apply x⟩)
  have hsum_nat : (Finset.univ.filter Q).card =
      ∑ τ : Equiv.Perm (Fin (d - 1)), ∑ σ : Equiv.Perm (Fin (m + d)),
        (goodW_s0_pair hm hd ha hb hc hb0 hsumA hsumB σ τ).card := by
    rw [Finset.card_filter]
    have hprod : (∑ x : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
        Equiv.Perm (Fin (d - 1)), if Q x then 1 else 0) =
        ∑ σ : Equiv.Perm (Fin (m + d)), ∑ g : WeakComp (m + d + 1) (d - 1),
          ∑ τ : Equiv.Perm (Fin (d - 1)), if Q (σ, g, τ) then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => Fintype.sum_prod_type _
    rw [hprod]
    trans ∑ σ : Equiv.Perm (Fin (m + d)), ∑ τ : Equiv.Perm (Fin (d - 1)),
        ∑ g : WeakComp (m + d + 1) (d - 1), if Q (σ, g, τ) then 1 else 0
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.card_filter]; rfl
  rw [hcard_eq, hsum_nat, factorial_fiber_eq_w m d hd]
  push_cast
  simp_rw [← Finset.sum_div]
  rw [div_div]
  ring

/-! ### Part 1: General-Weight Lemma C (`s = 0`, `L_lo ≥ 1`) -/

private lemma not_simple_of_shortGapCapture_w {m d L : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_max b_min c_min : ℝ}
    (ha_le : ∀ i, a i ≤ a_max) (hb_ge : ∀ j, b_min ≤ b j) (hc_ge : ∀ k, c_min ≤ c k)
    (_hL1 : 1 ≤ L) (hLc : (L : ℝ) * a_max ≤ c_min) (hLb : (L : ℝ) * a_max ≤ b_min)
    (σ : Equiv.Perm (Fin (m + d))) (hs0 : sPostAC hd σ = 0)
    (g : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1)))
    (k : Fin (m + d)) (hkC : k ∈ acCPosSet σ) (hk_lt : k.val < m + d - 1)
    (hgap0 : g.val ⟨k.val + 1, by omega⟩ = 0)
    (hcap : ∃ q : Fin (m + d + 1), k.val + 1 < q.val ∧
      q.val ≤ k.val + 1 + min (acRunAfterC hd σ k) L ∧ 1 ≤ g.val q) :
    ¬ (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
      (buildRootedPerm hd (σ, g, τ)).val := by
  intro hsimp
  have hamax_nn : 0 ≤ a_max := by
    have := ha ⟨0, by omega⟩; have := ha_le ⟨0, by omega⟩; linarith
  have hlastC : m ≤ (σ ⟨m + d - 1, by omega⟩).val := by
    have hcl_eq : acCLast hd σ = ⟨m + d - 1, by omega⟩ := by
      unfold sPostAC at hs0; ext; have := (acCLast hd σ).isLt; dsimp only; omega
    have hmem : acCLast hd σ ∈ acCPosSet σ := Finset.max'_mem _ _
    rw [hcl_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
  have ⟨hrun_A, _⟩ := acRunAfterC_internal_spec hd σ hlastC k hk_lt
  let S_cap : Finset (Fin (m + d + 1)) :=
    Finset.univ.filter fun q => k.val + 1 < q.val ∧
      q.val ≤ k.val + 1 + min (acRunAfterC hd σ k) L ∧ 1 ≤ g.val q
  have hS_ne : S_cap.Nonempty := by
    rcases hcap with ⟨q, h1, h2, h3⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  let gStar := S_cap.min' hS_ne
  rcases (Finset.mem_filter.mp (Finset.min'_mem S_cap hS_ne)).2 with ⟨hg_gt, hg_le, hg_pos⟩
  have hg_pos' : 1 ≤ g.val gStar := hg_pos
  let b_len : ℕ := gStar.val - (k.val + 1)
  have hb1 : 1 ≤ b_len := by omega
  have hb_le_run : b_len ≤ acRunAfterC hd σ k := by omega
  have hb_le_L : b_len ≤ L := by omega
  have hbc : (b_len : ℝ) * a_max ≤ c_min :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le_L) hamax_nn) hLc
  have hbb : (b_len : ℝ) * a_max ≤ b_min :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le_L) hamax_nn) hLb
  have hzero_between : ∀ q : Fin (m + d + 1), k.val + 1 ≤ q.val → q.val < gStar.val →
      g.val q = 0 := fun q h1 h2 => by
    by_cases heq : q.val = k.val + 1
    · have : q = ⟨k.val + 1, by omega⟩ := Fin.ext heq; rw [this]; exact hgap0
    · by_contra hne
      have hmem : q ∈ S_cap :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
      have hle := Finset.min'_le S_cap q hmem
      change gStar.val ≤ q.val at hle; omega
  have hgs_eq : ∀ r : ℕ, r < b_len → gapSum g (k.val + 1 + r) = gapSum g k.val := fun r hr => by
    unfold gapSum; symm
    refine Finset.sum_subset (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_filter.mp hq).2; omega⟩) fun q hq hnot => ?_
    have h1 := (Finset.mem_filter.mp hq).2
    have h2 : ¬ q.val ≤ k.val := fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact hzero_between q (by omega) (by omega)
  have hsum_lt_gStar :
      (∑ q ∈ Finset.univ.filter (fun q : Fin (m + d + 1) => q.val < gStar.val), g.val q) =
        gapSum g k.val := by
    have hfil : Finset.univ.filter (fun q : Fin (m + d + 1) => q.val < gStar.val) =
        Finset.univ.filter (fun q : Fin (m + d + 1) => q.val ≤ k.val + 1 + (b_len - 1)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfil]; exact hgs_eq (b_len - 1) (by omega)
  have hgs_lt_d1 : gapSum g k.val < d - 1 := by
    have hsucc := gapSum_succ g gStar
    have hle := gapSum_le_total g gStar.val
    rw [hsum_lt_gStar] at hsucc; omega
  let jStar : Fin (d - 1) := ⟨gapSum g k.val, hgs_lt_d1⟩
  have hgapOf_jStar : gapOf g jStar = gStar := by
    rw [gapOf_eq_iff, hsum_lt_gStar, gapSum_succ g gStar, hsum_lt_gStar]
    dsimp only [jStar]; omega
  let π := (buildRootedPerm hd (σ, g, τ)).val
  let j : Fin (m + 2 * d) := ⟨(posAC hd g k).val, by have := (posAC hd g k).isLt; omega⟩
  have hposB_eq : (posB hd g jStar).val = j.val + 1 + b_len := by
    dsimp only [posB, j, posAC, jStar]; rw [hgapOf_jStar]; omega
  have hjB_lt : j.val + 1 + b_len < m + 2 * d - 1 := by
    rw [← hposB_eq]; exact (posB hd g jStar).isLt
  refine generalGiantStep_not_shortGapCapture hm hd ha hb hc hb0 hsumA hsumB
    ha_le hb_ge hc_ge hb1 hbc hbb π hsimp j hjB_lt ?_ ?_ ?_
  · have hAC := buildRootedPerm_posAC hd σ g τ k
    change π j = _ at hAC
    have hC := (Finset.mem_filter.mp hkC).2
    rw [hAC]; dsimp only; omega
  · intro r hr
    let kr : Fin (m + d) := ⟨k.val + 1 + r, by omega⟩
    have hpos_kr : (posAC hd g kr).val = j.val + 1 + r := by
      dsimp only [posAC, j, kr]; rw [hgs_eq r hr]; omega
    have hAC := buildRootedPerm_posAC hd σ g τ kr
    have hfin : (⟨j.val + 1 + r, by omega⟩ : Fin (m + 2 * d)) =
        ⟨(posAC hd g kr).val, by have := (posAC hd g kr).isLt; omega⟩ := Fin.ext hpos_kr.symm
    rw [hfin]
    change d ≤ ((buildRootedPerm hd (σ, g, τ)).val _).val ∧
      ((buildRootedPerm hd (σ, g, τ)).val _).val < d + m
    rw [hAC]; dsimp only
    have hA : (σ kr).val < m := hrun_A r (by omega)
    omega
  · have hB := buildRootedPerm_posB hd σ g τ jStar
    have hfin : (⟨j.val + 1 + b_len, by omega⟩ : Fin (m + 2 * d)) =
        ⟨(posB hd g jStar).val, by have := (posB hd g jStar).isLt; omega⟩ := Fin.ext hposB_eq.symm
    rw [hfin]
    change 0 < ((buildRootedPerm hd (σ, g, τ)).val _).val ∧
      ((buildRootedPerm hd (σ, g, τ)).val _).val < d
    rw [hB]; dsimp only; omega

open Classical in
/-- **General-Weight Lemma C (`s = 0`, `L ≥ 1`)**:
For any `1 ≤ L ≤ m` with `L * a_max ≤ c_min` and `L * a_max ≤ b_min`:
`Pr(Simple ∧ Case A+ ∧ s = 0) ≤ (1 / (m + d)) * (1 - Saved_L)`. -/
theorem generalGiantStep_caseA_pos_s0_L_ge_1_prob_le {m d L : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_max b_min c_min : ℝ}
    (ha_le : ∀ i, a i ≤ a_max) (hb_ge : ∀ j, b_min ≤ b j) (hc_ge : ∀ k, c_min ≤ c k)
    (hL1 : 1 ≤ L) (hLm : L ≤ m)
    (hLc : (L : ℝ) * a_max ≤ c_min) (hLb : (L : ℝ) * a_max ≤ b_min) :
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let c₁ : ℝ := (1 - r / N) / (1 + r * (L : ℝ) / N)
    let B : ℝ := (d : ℝ) * r * (L : ℝ) / N
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
      m - countA π.val ((cLast hd π.val).val + 1) = 0).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
    (1 / ((m + d : ℕ) : ℝ)) *
      (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
        (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
          (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := by
  intro r N c₁ B
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < m + 2 * d - 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_lt_N : r < N := by
    dsimp only [r, N]
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast (by omega : d - 1 < m + 2 * d - 1)
  have hc1_pos : 0 < c₁ := by
    dsimp only [c₁]
    exact div_pos (by rw [sub_pos, div_lt_one hN_pos]; exact hr_lt_N) (by positivity)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hW_pos_R : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
  have hN_eq : ((d - 1 + (m + d + 1) - 1 : ℕ) : ℝ) = N := by
    dsimp only [N]; congr 1; omega
  have hr_eq : ((d - 1 : ℕ) : ℝ) = r := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  let GoodW := goodW_s0_pair hm hd ha hb hc hb0 hsumA hsumB
  -- Per-(σ, τ) Paley-Zygmund bound
  have hper_sigma : ∀ (σ : Equiv.Perm (Fin (m + d))) (τ : Equiv.Perm (Fin (d - 1))),
      IsCaseAPosAC_w hd a c σ → sPostAC hd σ = 0 →
      ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        1 - (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ)) := by
    intro σ τ _ hs0
    let I : Finset (Fin (m + d)) := (acCPosSet σ).filter fun k => k.val < m + d - 1
    let T_of : Fin (m + d) → Finset (Fin (m + d + 1)) := fun k =>
      Finset.univ.filter fun q => k.val + 1 < q.val ∧
        q.val ≤ k.val + 1 + min (acRunAfterC hd σ k) L
    let E_of : Fin (m + d) → Finset (WeakComp (m + d + 1) (d - 1)) := fun k =>
      Finset.univ.filter fun g =>
        g.val ⟨k.val + 1, by omega⟩ = 0 ∧ ∃ q ∈ T_of k, 1 ≤ g.val q
    have hdisj_bad : Disjoint (GoodW σ τ) (I.biUnion E_of) := by
      rw [Finset.disjoint_left]
      intro g hg_good hg_bad
      rcases Finset.mem_biUnion.mp hg_bad with ⟨k, hkI, hgE⟩
      rcases Finset.mem_filter.mp hkI with ⟨hkC, hk_lt⟩
      rcases (Finset.mem_filter.mp hgE).2 with ⟨hgap0, q, hqT, hq_pos⟩
      rcases (Finset.mem_filter.mp hqT).2 with ⟨hq1, hq2⟩
      exact not_simple_of_shortGapCapture_w hm hd ha hb hc hb0 hsumA hsumB
        ha_le hb_ge hc_ge hL1 hLc hLb σ hs0 g τ k hkC hk_lt hgap0 ⟨q, hq1, hq2, hq_pos⟩
        (Finset.mem_filter.mp hg_good).2.1
    have hcard_le : ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        1 - ((I.biUnion E_of).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      have hsum_le : (GoodW σ τ).card + (I.biUnion E_of).card ≤
          Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
        rw [← Finset.card_union_of_disjoint hdisj_bad]
        exact Finset.card_le_univ _
      have hR : ((GoodW σ τ).card : ℝ) + ((I.biUnion E_of).card : ℝ) ≤
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by exact_mod_cast hsum_le
      rw [le_sub_iff_add_le, ← add_div, div_le_one hW_pos_R]; exact hR
    have hlastC : m ≤ (σ ⟨m + d - 1, by omega⟩).val := by
      have hcl_eq : acCLast hd σ = ⟨m + d - 1, by omega⟩ := by
        unfold sPostAC at hs0; ext; have := (acCLast hd σ).isLt; dsimp only; omega
      have hmem : acCLast hd σ ∈ acCPosSet σ := Finset.max'_mem _ _
      rw [hcl_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
    have hT_card : ∀ k ∈ I, (T_of k).card = min (acRunAfterC hd σ k) L := fun k hkI => by
      have hk_lt := (Finset.mem_filter.mp hkI).2
      have hrun_le : k.val + 1 + acRunAfterC hd σ k < m + d := by
        have hspec := acRunAfterC_internal_spec hd σ hlastC k hk_lt
        by_contra hge; push Not at hge
        have hlt : (m + d - 1) - (k.val + 1) < acRunAfterC hd σ k := by omega
        have hA := hspec.1 ((m + d - 1) - (k.val + 1)) hlt
        have heq : (⟨k.val + 1 + ((m + d - 1) - (k.val + 1)), by omega⟩ : Fin (m + d)) =
            ⟨m + d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at hA; omega
      trans (Finset.Ioc (k.val + 1) (k.val + 1 + min (acRunAfterC hd σ k) L)).card
      · refine Finset.card_bij (fun q _ => q.val)
          (fun q hq => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hq).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => by
            rcases Finset.mem_Ioc.mp ha with ⟨h1, h2⟩
            exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
      · rw [Nat.card_Ioc]; omega
    have hT_disj : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ → Disjoint (T_of k₁) (T_of k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rcases Finset.mem_filter.mp hk₁ with ⟨hk₁C, hk₁_lt⟩
      rcases Finset.mem_filter.mp hk₂ with ⟨hk₂C, hk₂_lt⟩
      have hC1 : m ≤ (σ k₁).val := (Finset.mem_filter.mp hk₁C).2
      have hC2 : m ≤ (σ k₂).val := (Finset.mem_filter.mp hk₂C).2
      have hrun_lt : ∀ a b : Fin (m + d), a.val < b.val → a.val < m + d - 1 →
          m ≤ (σ b).val → a.val + 1 + acRunAfterC hd σ a ≤ b.val := fun a b hab ha_lt hbC => by
        by_contra hgt; push Not at hgt
        have hA := (acRunAfterC_internal_spec hd σ hlastC a ha_lt).1
          (b.val - (a.val + 1)) (by omega)
        have heq : (⟨a.val + 1 + (b.val - (a.val + 1)), by omega⟩ : Fin (m + d)) = b :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at hA; omega
      rw [Finset.disjoint_left]; intro q hq1 hq2
      rcases (Finset.mem_filter.mp hq1).2 with ⟨h1a, h1b⟩
      rcases (Finset.mem_filter.mp hq2).2 with ⟨h2a, h2b⟩
      rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
      · have := hrun_lt k₁ k₂ hlt hk₁_lt hC2; omega
      · have := hrun_lt k₂ k₁ hgt hk₂_lt hC1; omega
    have hsum_T : (H_all hd σ L : ℝ) - (L : ℝ) ≤ ∑ k ∈ I, ((T_of k).card : ℝ) := by
      have hH_le : H_all hd σ L ≤ (∑ k ∈ I, min (acRunAfterC hd σ k) L) + L := by
        unfold H_all
        have hsub : acCPosSet σ ⊆ insert ⟨m + d - 1, by omega⟩ I := fun k hk => by
          rw [Finset.mem_insert]
          by_cases hlt : k.val < m + d - 1
          · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hlt⟩)
          · exact Or.inl (Fin.ext (by have := k.isLt; dsimp only; omega))
        calc ∑ k ∈ acCPosSet σ, min (acRunAfterC hd σ k) L
            ≤ ∑ k ∈ insert ⟨m + d - 1, by omega⟩ I, min (acRunAfterC hd σ k) L :=
              Finset.sum_le_sum_of_subset hsub
          _ = min (acRunAfterC hd σ ⟨m + d - 1, by omega⟩) L +
                ∑ k ∈ I, min (acRunAfterC hd σ k) L :=
              Finset.sum_insert (by simp [I])
          _ ≤ (∑ k ∈ I, min (acRunAfterC hd σ k) L) + L := by
              have := Nat.min_le_right (acRunAfterC hd σ ⟨m + d - 1, by omega⟩) L; omega
      have hR : (H_all hd σ L : ℝ) ≤ (∑ k ∈ I, ((T_of k).card : ℝ)) + (L : ℝ) := by
        have hsum_eq : ∑ k ∈ I, (T_of k).card = ∑ k ∈ I, min (acRunAfterC hd σ k) L :=
          Finset.sum_congr rfl hT_card
        have : H_all hd σ L ≤ (∑ k ∈ I, (T_of k).card) + L := by rw [hsum_eq]; exact hH_le
        exact_mod_cast this
      linarith
    have hmarg : ∀ k ∈ I,
        c₁ * ((r / N) * ((T_of k).card : ℝ)) ≤
          ((E_of k).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      intro k hkI
      by_cases hT0 : (T_of k).card = 0
      · rw [hT0]; simp only [CharP.cast_eq_zero, mul_zero]; positivity
      · have hnot : (⟨k.val + 1, by omega⟩ : Fin (m + d + 1)) ∉ T_of k := by simp [T_of]
        have hT_pos : 1 ≤ (T_of k).card := by omega
        have hT_le_L : (T_of k).card ≤ L := by rw [hT_card k hkI]; exact Nat.min_le_right _ _
        have hT_lt_M : 1 + (T_of k).card < m + d + 1 := by omega
        have hgap := weakComp_gap0_capture_lower (M := m + d + 1) (r := d - 1) (L := L)
          (by omega) (by omega) ⟨k.val + 1, by omega⟩ (T_of k) hnot hT_pos hT_le_L hT_lt_M
        dsimp only at hgap; rw [hN_eq, hr_eq] at hgap
        have heq : c₁ * (r * ((T_of k).card : ℝ) / N) = c₁ * ((r / N) * ((T_of k).card : ℝ)) := by
          ring
        rw [heq] at hgap; exact hgap
    have hpair : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ →
        (((E_of k₁ ∩ E_of k₂).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) ≤
          ((T_of k₁).card : ℝ) * ((T_of k₂).card : ℝ) * (r / N) ^ 2 := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hdisj := hT_disj k₁ hk₁ k₂ hk₂ hne
      have hsub : E_of k₁ ∩ E_of k₂ ⊆
          (T_of k₁ ×ˢ T_of k₂).biUnion fun p =>
            Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
              1 ≤ g.val p.1 ∧ 1 ≤ g.val p.2 := by
        intro g hg
        rcases Finset.mem_inter.mp hg with ⟨h1, h2⟩
        rcases (Finset.mem_filter.mp h1).2.2 with ⟨q₁, hq₁, hp₁⟩
        rcases (Finset.mem_filter.mp h2).2.2 with ⟨q₂, hq₂, hp₂⟩
        exact Finset.mem_biUnion.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁, hp₂⟩⟩
      have hcard_le_u : ((E_of k₁ ∩ E_of k₂).card : ℝ) ≤
          ∑ p ∈ T_of k₁ ×ˢ T_of k₂,
            ((Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
              1 ≤ g.val p.1 ∧ 1 ≤ g.val p.2).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((E_of k₁ ∩ E_of k₂).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)
          ≤ (∑ p ∈ T_of k₁ ×ˢ T_of k₂,
              ((Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
                1 ≤ g.val p.1 ∧ 1 ≤ g.val p.2).card : ℝ)) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
            div_le_div_of_nonneg_right hcard_le_u hW_pos_R.le
        _ = ∑ p ∈ T_of k₁ ×ˢ T_of k₂,
              ((Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
                1 ≤ g.val p.1 ∧ 1 ≤ g.val p.2).card : ℝ) /
                (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _p ∈ T_of k₁ ×ˢ T_of k₂, (r / N) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            have hp_ne : p.1 ≠ p.2 := fun heq =>
              Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
            have hpw := weakComp_pair_pos_prob_le (M := m + d + 1) (r := d - 1)
              (g₁ := p.1) (g₂ := p.2) (by omega) hp_ne
            rw [hN_eq, hr_eq] at hpw; exact hpw
        _ = ((T_of k₁).card : ℝ) * ((T_of k₂).card : ℝ) * (r / N) ^ 2 := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    let S_raw : ℝ := ∑ k ∈ I, ((T_of k).card : ℝ)
    let S_pz : ℝ := S_raw * (r / N)
    have hS_nn : 0 ≤ S_pz :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (div_nonneg hr_pos.le hN_pos.le)
    have hS_le_dL : S_raw ≤ (d : ℝ) * (L : ℝ) := by
      calc S_raw ≤ ∑ _k ∈ I, (L : ℝ) := Finset.sum_le_sum fun k hk => by
              rw [hT_card k hk]; exact_mod_cast Nat.min_le_right _ _
        _ = (I.card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (L : ℝ) := by
            have hI_le : I.card ≤ d :=
              le_trans (Finset.card_le_card (Finset.filter_subset _ _))
                (le_of_eq (card_acCPosSet σ))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI_le) (Nat.cast_nonneg L)
    have hSB : S_pz ≤ B := by
      have : S_raw * (r / N) ≤ ((d : ℝ) * (L : ℝ)) * (r / N) :=
        mul_le_mul_of_nonneg_right hS_le_dL (div_nonneg hr_pos.le hN_pos.le)
      have hB_eq : ((d : ℝ) * (L : ℝ)) * (r / N) = B := by dsimp only [B]; ring
      linarith
    let eI : Fin I.card ≃ I := I.equivFin.symm
    let E_fin : Fin I.card → Finset (WeakComp (m + d + 1) (d - 1)) := fun i => E_of (eI i).val
    have hbiUnion_eq : Finset.univ.biUnion E_fin = I.biUnion E_of := by
      ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E_fin]
      constructor
      · rintro ⟨i, hg⟩; exact ⟨(eI i).val, (eI i).property, hg⟩
      · rintro ⟨k, hk, hg⟩; refine ⟨eI.symm ⟨k, hk⟩, ?_⟩; simpa using hg
    have hfirst : c₁ * S_pz ≤
        (∑ j : Fin I.card, ((E_fin j).card : ℝ)) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      rw [Finset.sum_div]
      have hsum_eq : ∑ j : Fin I.card, ((E_fin j).card : ℝ) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) =
          ∑ k ∈ I, ((E_of k).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
        rw [← Finset.sum_coe_sort I]
        exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
      rw [hsum_eq]
      calc c₁ * S_pz = ∑ k ∈ I, c₁ * ((r / N) * ((T_of k).card : ℝ)) := by
            dsimp only [S_pz, S_raw]; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := Finset.sum_le_sum hmarg
    have hpair_pz : (∑ j : Fin I.card, ∑ j' ∈ Finset.univ.erase j,
          ((E_fin j ∩ E_fin j').card : ℝ)) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤ S_pz ^ 2 := by
      rw [Finset.sum_div]
      calc ∑ j : Fin I.card, (∑ j' ∈ Finset.univ.erase j, ((E_fin j ∩ E_fin j').card : ℝ)) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)
          = ∑ j : Fin I.card, ∑ j' ∈ Finset.univ.erase j,
              ((E_fin j ∩ E_fin j').card : ℝ) /
                (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
        _ ≤ ∑ j : Fin I.card, ∑ j' ∈ Finset.univ.erase j,
              ((T_of (eI j).val).card : ℝ) * ((T_of (eI j').val).card : ℝ) * (r / N) ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' hj' =>
              hpair (eI j).val (eI j).property (eI j').val (eI j').property
                (fun heq => (Finset.ne_of_mem_erase hj').symm (eI.injective (Subtype.ext heq)))
        _ ≤ ∑ j : Fin I.card, ∑ j' : Fin I.card,
              ((T_of (eI j).val).card : ℝ) * ((T_of (eI j').val).card : ℝ) * (r / N) ^ 2 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
        _ = (∑ j : Fin I.card, ((T_of (eI j).val).card : ℝ) * (r / N)) ^ 2 := by
            symm; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
        _ = S_pz ^ 2 := by
            congr 1; dsimp only [S_pz, S_raw]; rw [Finset.sum_mul, ← Finset.sum_coe_sort I]
            exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
    have hW_pos_nat : 0 < Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
      rw [card_weakComp (m + d + 1) (d - 1) (by omega)]; exact Nat.choose_pos (by omega)
    have hPZ := paley_zygmund_union_lower hW_pos_nat E_fin hc1_pos hS_nn hSB hfirst hpair_pz
    rw [hbiUnion_eq] at hPZ
    have hS_ge : (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ)) ≤
        (c₁ ^ 2 / (c₁ + B)) * S_pz := by
      have hre : (c₁ ^ 2 / (c₁ + B)) * S_pz = (c₁ ^ 2 / (c₁ + B)) * (r / N) * S_raw := by
        dsimp only [S_pz]; ring
      rw [hre]; exact mul_le_mul_of_nonneg_left hsum_T (by positivity)
    linarith
  -- Average over `(σ, τ)` via `sum_perm_shift_eq_w` and `sum_H_all_lower`
  rw [goodW_s0_pair_global_eq hm hd ha hb hc hb0 hsumA hsumB]
  have hper_tau : ∀ τ : Equiv.Perm (Fin (d - 1)),
      ∑ σ : Equiv.Perm (Fin (m + d)),
        ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
      ((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
          (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := fun τ => by
    have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
    refine le_of_mul_le_mul_left ?_ hmd_pos
    have h1 : ((m + d : ℕ) : ℝ) * ∑ σ : Equiv.Perm (Fin (m + d)),
          ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) =
        ∑ σ : Equiv.Perm (Fin (m + d)), ∑ shift : Fin (m + d),
          ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
      sum_perm_shift_eq_w hd _
    rw [h1]
    have hshift_bound :
        ∑ σ : Equiv.Perm (Fin (m + d)), ∑ shift : Fin (m + d),
          ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin (m + d)),
          (1 - (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ))) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      let Aset : Finset (Fin (m + d)) := Finset.univ.filter fun shift =>
        IsCaseAPosAC_w hd a c (shiftAC hd shift σ) ∧ sPostAC hd (shiftAC hd shift σ) = 0
      have hcardA : Aset.card ≤ 1 := card_shift_caseA_pos_w_le_one hd ha hsumA σ 0
      have hzero_out : ∀ shift : Fin (m + d), shift ∉ Aset →
          ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) = 0 := fun shift hnot => by
        have hemp : GoodW (shiftAC hd shift σ) τ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg
          rcases (Finset.mem_filter.mp hg).2 with ⟨_, hpos, hs0⟩
          have hposAC := isCaseAPosAC_w_of_buildRootedPerm hm hd ha hb hc hb0 hsumA hsumB
            (shiftAC hd shift σ) g τ hpos
          have hs0AC : sPostAC hd (shiftAC hd shift σ) = 0 := by
            rw [← (buildRootedPerm_sPost_tPost hd (shiftAC hd shift σ) g τ).1]; exact hs0
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposAC, hs0AC⟩)
        simp [hemp]
      by_cases hne : Aset.Nonempty
      · rcases hne with ⟨r₀, hr₀⟩
        have hsum_eq : ∑ shift : Fin (m + d),
            ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) =
            ((GoodW (shiftAC hd r₀ σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
          refine Finset.sum_eq_single r₀ (fun r' _ hne' => hzero_out r' fun hmem =>
            hne' (Finset.card_le_one.mp hcardA r' hmem r₀ hr₀))
            (fun h => absurd (Finset.mem_univ _) h)
        rw [hsum_eq]
        rcases (Finset.mem_filter.mp hr₀).2 with ⟨hpos_r₀, hs0_r₀⟩
        have hbound := hper_sigma (shiftAC hd r₀ σ) τ hpos_r₀ hs0_r₀
        rwa [H_all_shiftAC hd r₀ σ L] at hbound
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsum0 : ∑ shift : Fin (m + d),
            ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) = 0 :=
          Finset.sum_eq_zero fun shift _ => hzero_out shift (by rw [hne]; simp)
        rw [hsum0]
        have hH_le_R : (H_all hd σ L : ℝ) ≤ (d : ℝ) * (L : ℝ) := by
          have hnat : H_all hd σ L ≤ d * L := by
            unfold H_all
            calc ∑ k ∈ acCPosSet σ, min (acRunAfterC hd σ k) L
                ≤ ∑ _k ∈ acCPosSet σ, L := Finset.sum_le_sum fun k _ => Nat.min_le_right _ _
              _ = d * L := by rw [Finset.sum_const, card_acCPosSet, smul_eq_mul]
          exact_mod_cast hnat
        have hfrac_le : (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ)) ≤ 1 := by
          have h1 : (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ)) ≤ B := by
            have : (H_all hd σ L : ℝ) - (L : ℝ) ≤ (d : ℝ) * (L : ℝ) := by linarith
            have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ r / N)
            have hBeq : (r / N) * ((d : ℝ) * (L : ℝ)) = B := by dsimp only [B]; ring
            linarith
          have hc1_le1 : c₁ ≤ 1 := by
            dsimp only [c₁]; rw [div_le_one (by positivity)]
            have : 0 ≤ r / N := by positivity
            have : 0 ≤ r * (L : ℝ) / N := by positivity
            linarith
          have h2 : (c₁ ^ 2 / (c₁ + B)) * B ≤ 1 := by
            rw [div_mul_eq_mul_div, div_le_one (by positivity)]
            have : c₁ ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c₁ ^ 2 / (c₁ + B))
          linarith
        linarith
    have hsum_eval :
        ∑ σ : Equiv.Perm (Fin (m + d)),
          (1 - (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ))) ≤
        (Nat.factorial (m + d) : ℝ) *
          (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := by
      have hH_exp := sum_H_all_lower hm hd hL1 hLm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hfactor : ∑ σ : Equiv.Perm (Fin (m + d)),
          (c₁ ^ 2 / (c₁ + B)) * (r / N) * ((H_all hd σ L : ℝ) - (L : ℝ)) =
          (c₁ ^ 2 / (c₁ + B)) * (r / N) *
            ((∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ L : ℝ)) -
              (Nat.factorial (m + d) : ℝ) * (L : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [hfactor]
      have hdiff_ge :
          (Nat.factorial (m + d) : ℝ) * (L : ℝ) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) ≤
          (∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ L : ℝ)) -
            (Nat.factorial (m + d) : ℝ) * (L : ℝ) := by
        have hrew : (Nat.factorial (m + d) : ℝ) * (d : ℝ) * (L : ℝ) *
            (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) -
            (Nat.factorial (m + d) : ℝ) * (L : ℝ) =
            (Nat.factorial (m + d) : ℝ) * (L : ℝ) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
                (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge
        (by positivity : 0 ≤ (c₁ ^ 2 / (c₁ + B)) * (r / N))
      have hrearr : (c₁ ^ 2 / (c₁ + B)) * (r / N) *
          ((Nat.factorial (m + d) : ℝ) * (L : ℝ) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) =
          (Nat.factorial (m + d) : ℝ) * ((c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := by ring
      linarith
    have htot := le_trans hshift_bound hsum_eval
    have hrearr2 : ((m + d : ℕ) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
          (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))))) =
        (Nat.factorial (m + d) : ℝ) *
          (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := by
      field_simp [hmd_pos.ne']
    linarith
  have hsum_tau :
      ∑ τ : Equiv.Perm (Fin (d - 1)), ∑ σ : Equiv.Perm (Fin (m + d)),
        ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
      (Nat.factorial (d - 1) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
          (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))))) := by
    calc _ ≤ ∑ _τ : Equiv.Perm (Fin (d - 1)), _ := Finset.sum_le_sum fun τ _ => hper_tau τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    positivity
  rw [div_le_iff₀ hfac_pos]
  have hrearr3 : (1 / ((m + d : ℕ) : ℝ)) *
      (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
        (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
          (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) *
      ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) =
      (Nat.factorial (d - 1) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - (c₁ ^ 2 / (c₁ + B)) * (r * (L : ℝ) / N) *
          (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))))) := by ring
  linarith

/-! ### Part 2: Unified Small-`δ` + Transition Band Lemma C (Merged-Pair 1-of-2 Elimination) -/

/-- Exact marginal lower bound for a disjoint pair of bins summing to `1`:
for `3 ≤ M`, `2 ≤ r`, `2 * r ≤ M`, and `g₁ ≠ g₂ : Fin M`,
`Pr(c g₁ + c g₂ = 1) ≥ (1 / 2) * (r / (r + M - 1))`. -/
lemma weakComp_pair_sum_one_lower {M r : ℕ} (hM : 3 ≤ M) (hr : 2 ≤ r) (h2r : 2 * r ≤ M)
    (g₁ g₂ : Fin M) (hne : g₁ ≠ g₂) :
    let N : ℝ := ((r + M - 1 : ℕ) : ℝ)
    (1 / 2 : ℝ) * ((r : ℝ) / N) ≤
      ((Finset.univ.filter fun c : WeakComp M r => c.val g₁ + c.val g₂ = 1).card : ℝ) /
        (Fintype.card (WeakComp M r) : ℝ) := by
  intro N
  let T : Finset (Fin M) := ({g₁, g₂} : Finset (Fin M))ᶜ
  have hT_card : T.card = M - 2 := by
    rw [Finset.card_compl, Finset.card_pair hne, Fintype.card_fin]
  let e : Fin (M - 2) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  have hcard_one : ∀ (a b : Fin M), a ≠ b →
      (Finset.univ.filter fun c : WeakComp M r => c.val a = 1 ∧ c.val b = 0).card =
        Nat.choose (r - 1 + (M - 2) - 1) (r - 1) := by
    intro a b hab
    let Tab : Finset (Fin M) := ({a, b} : Finset (Fin M))ᶜ
    have hTab_card : Tab.card = M - 2 := by
      rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
    let eab : Fin (M - 2) ≃ Tab :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTab_card])).symm
    rw [← card_weakComp (M - 2) (r - 1) (by omega), ← Finset.card_univ]
    refine Finset.card_bij
      (fun c hc => ⟨fun i => c.val (eab i).val, by
        have hsum : ∑ i : Fin (M - 2), c.val (eab i).val = ∑ q ∈ Tab, c.val q := by
          rw [← Finset.sum_coe_sort Tab c.val]
          exact Fintype.sum_equiv eab (fun i => c.val (eab i).val) (fun x => c.val x.val)
            (fun _ => rfl)
        rw [hsum]
        have hsplit := Finset.sum_add_sum_compl ({a, b} : Finset (Fin M)) c.val
        rw [Finset.sum_pair hab, (Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2,
          c.sum_eq] at hsplit
        change 1 + 0 + ∑ q ∈ Tab, c.val q = r at hsplit; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ h => by
        ext q
        by_cases hqa : q = a
        · subst hqa; rw [(Finset.mem_filter.mp hc₁).2.1, (Finset.mem_filter.mp hc₂).2.1]
        · by_cases hqb : q = b
          · subst hqb; rw [(Finset.mem_filter.mp hc₁).2.2, (Finset.mem_filter.mp hc₂).2.2]
          · have hqT : q ∈ Tab := by simp [Tab, hqa, hqb]
            let i := eab.symm ⟨q, hqT⟩
            have hi : (eab i).val = q := by simp [i]
            have := congrFun (congrArg WeakComp.val h) i
            simpa [hi] using this)
      (fun ⟨c', hc'⟩ _ => by
        let c : Fin M → ℕ := fun q =>
          if q = a then 1 else if q = b then 0
          else if hq : q ∈ Tab then c' (eab.symm ⟨q, hq⟩) else 0
        have hc_sum : ∑ q : Fin M, c q = r := by
          rw [← Finset.sum_add_sum_compl ({a, b} : Finset (Fin M)) c, Finset.sum_pair hab]
          have ha_val : c a = 1 := by simp [c]
          have hb_val : c b = 0 := by simp [c, hab.symm]
          have hT_sum : ∑ q ∈ Tab, c q = r - 1 := by
            rw [← hc', ← Finset.sum_coe_sort Tab c]
            symm
            refine Fintype.sum_equiv eab _ _ fun i => ?_
            have hmem : (eab i).val ∈ Tab := (eab i).property
            have hne_a : (eab i).val ≠ a := by intro h; simp [Tab, h] at hmem
            have hne_b : (eab i).val ≠ b := by intro h; simp [Tab, h] at hmem
            simp [c, hne_a, hne_b, hmem]
          change c a + c b + ∑ q ∈ Tab, c q = r
          rw [ha_val, hb_val, hT_sum]; omega
        refine ⟨⟨c, hc_sum⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c], by simp [c, hab.symm]⟩,
          ?_⟩
        ext i
        have hmem : (eab i).val ∈ Tab := (eab i).property
        have hne_a : (eab i).val ≠ a := by intro h; simp [Tab, h] at hmem
        have hne_b : (eab i).val ≠ b := by intro h; simp [Tab, h] at hmem
        simp [c, hne_a, hne_b, hmem])
  have hsplit : (Finset.univ.filter fun c : WeakComp M r => c.val g₁ + c.val g₂ = 1) =
      (Finset.univ.filter fun c : WeakComp M r => c.val g₁ = 1 ∧ c.val g₂ = 0) ∪
      (Finset.univ.filter fun c : WeakComp M r => c.val g₂ = 1 ∧ c.val g₁ = 0) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun c : WeakComp M r => c.val g₁ = 1 ∧ c.val g₂ = 0)
      (Finset.univ.filter fun c : WeakComp M r => c.val g₂ = 1 ∧ c.val g₁ = 0) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.2; omega
  have hcard_pair : (Finset.univ.filter fun c : WeakComp M r => c.val g₁ + c.val g₂ = 1).card =
      2 * Nat.choose (r + M - 4) (r - 1) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_one g₁ g₂ hne, hcard_one g₂ g₁ hne.symm,
      show r - 1 + (M - 2) - 1 = r + M - 4 by omega]
    ring
  rw [hcard_pair, card_weakComp M r (by omega)]
  -- Exact identity: `C(r+M-1, r) * r * (M-1) * (M-2) = C(r+M-4, r-1) * (r+M-1) * (r+M-2) * (r+M-3)`
  have hident : Nat.choose (r + M - 1) r * (r * (M - 1) * (M - 2)) =
      Nat.choose (r + M - 4) (r - 1) * ((r + M - 1) * (r + M - 2) * (r + M - 3)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r + M - 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ r + M - 4)
    rw [show r + M - 1 - r = M - 1 by omega] at h1
    rw [show r + M - 4 - (r - 1) = M - 3 by omega] at h2
    have hf1 : Nat.factorial (r + M - 1) =
        (r + M - 1) * (r + M - 2) * (r + M - 3) * Nat.factorial (r + M - 4) := by
      have s1 : r + M - 1 = (r + M - 2) + 1 := by omega
      have s2 : r + M - 2 = (r + M - 3) + 1 := by omega
      have s3 : r + M - 3 = (r + M - 4) + 1 := by omega
      rw [s1, Nat.factorial_succ, s2, Nat.factorial_succ, s3, Nat.factorial_succ]; ring
    have hf2 : Nat.factorial r = r * Nat.factorial (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1]
      rw [Nat.factorial_succ, ← hr1]
    have hf3 : Nat.factorial (M - 1) = (M - 1) * (M - 2) * Nat.factorial (M - 3) := by
      have s1 : M - 1 = (M - 2) + 1 := by omega
      have s2 : M - 2 = (M - 3) + 1 := by omega
      rw [s1, Nat.factorial_succ, s2, Nat.factorial_succ]; ring
    have hpos : 0 < Nat.factorial (r - 1) * Nat.factorial (M - 3) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc Nat.choose (r + M - 1) r * (r * (M - 1) * (M - 2)) *
            (Nat.factorial (r - 1) * Nat.factorial (M - 3))
        = Nat.choose (r + M - 1) r * (r * Nat.factorial (r - 1)) *
            ((M - 1) * (M - 2) * Nat.factorial (M - 3)) := by ring
      _ = Nat.choose (r + M - 1) r * Nat.factorial r * Nat.factorial (M - 1) := by rw [← hf2, ← hf3]
      _ = Nat.factorial (r + M - 1) := h1
      _ = (r + M - 1) * (r + M - 2) * (r + M - 3) * Nat.factorial (r + M - 4) := hf1
      _ = (r + M - 1) * (r + M - 2) * (r + M - 3) *
            (Nat.choose (r + M - 4) (r - 1) * Nat.factorial (r - 1) * Nat.factorial (M - 3)) := by
          rw [← h2]
      _ = _ := by ring
  have hident_R : (Nat.choose (r + M - 1) r : ℝ) *
      ((r : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ)) =
      (Nat.choose (r + M - 4) (r - 1) : ℝ) *
        (((r + M - 1 : ℕ) : ℝ) * ((r + M - 2 : ℕ) : ℝ) * ((r + M - 3 : ℕ) : ℝ)) := by
    exact_mod_cast hident
  have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < r + M - 1)
  have hN2_pos : (0 : ℝ) < ((r + M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + M - 2)
  have hN3_pos : (0 : ℝ) < ((r + M - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + M - 3)
  have hratio : ((2 * Nat.choose (r + M - 4) (r - 1) : ℕ) : ℝ) / (Nat.choose (r + M - 1) r : ℝ) =
      2 * ((r : ℝ) / ((r + M - 3 : ℕ) : ℝ)) *
        (((M - 1 : ℕ) : ℝ) / N) * (((M - 2 : ℕ) : ℝ) / ((r + M - 2 : ℕ) : ℝ)) := by
    push_cast
    dsimp only [N] at hN_pos ⊢
    rw [div_eq_iff hC_pos.ne']
    have hmul := congrArg (fun x => 2 * x) hident_R
    field_simp [hN_pos.ne', hN2_pos.ne', hN3_pos.ne']
    linarith [hmul]
  rw [hratio]
  have h1 : (r : ℝ) / N ≤ (r : ℝ) / ((r + M - 3 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg r) hN3_pos
      (by dsimp only [N]; exact_mod_cast (by omega : r + M - 3 ≤ r + M - 1))
  have h2 : (1 / 2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / N := by
    rw [le_div_iff₀ hN_pos]; dsimp only [N]
    have : r + M - 1 ≤ 2 * (M - 1) := by omega
    have hR : ((r + M - 1 : ℕ) : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (1 / 2 : ℝ) ≤ ((M - 2 : ℕ) : ℝ) / ((r + M - 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hN2_pos]
    have : r + M - 2 ≤ 2 * (M - 2) := by omega
    have hR : ((r + M - 2 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hm1 : (1 / 4 : ℝ) ≤ (((M - 1 : ℕ) : ℝ) / N) * (((M - 2 : ℕ) : ℝ) / ((r + M - 2 : ℕ) : ℝ)) :=
    by nlinarith
  have hm2 : (1 / 2 : ℝ) * ((r : ℝ) / N) ≤
      2 * ((r : ℝ) / ((r + M - 3 : ℕ) : ℝ)) * (1 / 4 : ℝ) := by linarith
  have hm3 : 2 * ((r : ℝ) / ((r + M - 3 : ℕ) : ℝ)) * (1 / 4 : ℝ) ≤
      2 * ((r : ℝ) / ((r + M - 3 : ℕ) : ℝ)) *
        ((((M - 1 : ℕ) : ℝ) / N) * (((M - 2 : ℕ) : ℝ) / ((r + M - 2 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hm1 (by positivity)
  linarith

/-- Pairwise upper bound for two disjoint pairs `{a₁, b₁}` and `{a₂, b₂}`:
`Pr(c a₁ + c b₁ = 1 ∧ c a₂ + c b₂ = 1) ≤ 4 * (r / (r + M - 1)) ^ 2`. -/
lemma weakComp_pair_sum_one_inter_le {M r : ℕ} (hM : 4 ≤ M) (hr : 1 ≤ r)
    (a₁ b₁ a₂ b₂ : Fin M) (h1 : a₁ ≠ a₂) (h2 : a₁ ≠ b₂) (h3 : b₁ ≠ a₂) (h4 : b₁ ≠ b₂) :
    let N : ℝ := ((r + M - 1 : ℕ) : ℝ)
    (((Finset.univ.filter fun c : WeakComp M r => c.val a₁ + c.val b₁ = 1) ∩
      (Finset.univ.filter fun c : WeakComp M r => c.val a₂ + c.val b₂ = 1)).card : ℝ) /
        (Fintype.card (WeakComp M r) : ℝ) ≤
      4 * ((r : ℝ) / N) ^ 2 := by
  intro N
  have hW_pos : (0 : ℝ) < (Fintype.card (WeakComp M r) : ℝ) := by
    rw [card_weakComp M r (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  let F : Fin M → Fin M → Finset (WeakComp M r) := fun u v =>
    Finset.univ.filter fun c => 1 ≤ c.val u ∧ 1 ≤ c.val v
  have hsub : (Finset.univ.filter fun c : WeakComp M r => c.val a₁ + c.val b₁ = 1) ∩
      (Finset.univ.filter fun c : WeakComp M r => c.val a₂ + c.val b₂ = 1) ⊆
      ((F a₁ a₂ ∪ F a₁ b₂) ∪ (F b₁ a₂ ∪ F b₁ b₂)) := by
    intro c hc
    rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
    have s1 := (Finset.mem_filter.mp hc1).2
    have s2 := (Finset.mem_filter.mp hc2).2
    simp only [Finset.mem_union, F, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard : (((Finset.univ.filter fun c : WeakComp M r => c.val a₁ + c.val b₁ = 1) ∩
      (Finset.univ.filter fun c : WeakComp M r => c.val a₂ + c.val b₂ = 1)).card : ℝ) ≤
      ((F a₁ a₂).card : ℝ) + ((F a₁ b₂).card : ℝ) +
      ((F b₁ a₂).card : ℝ) + ((F b₁ b₂).card : ℝ) := by
    have hnat : ((Finset.univ.filter fun c : WeakComp M r => c.val a₁ + c.val b₁ = 1) ∩
        (Finset.univ.filter fun c : WeakComp M r => c.val a₂ + c.val b₂ = 1)).card ≤
        (F a₁ a₂).card + (F a₁ b₂).card + (F b₁ a₂).card + (F b₁ b₂).card := by
      calc _ ≤ ((F a₁ a₂ ∪ F a₁ b₂) ∪ (F b₁ a₂ ∪ F b₁ b₂)).card := Finset.card_le_card hsub
        _ ≤ (F a₁ a₂ ∪ F a₁ b₂).card + (F b₁ a₂ ∪ F b₁ b₂).card := Finset.card_union_le _ _
        _ ≤ (F a₁ a₂).card + (F a₁ b₂).card + ((F b₁ a₂).card + (F b₁ b₂).card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ = _ := by ring
    exact_mod_cast hnat
  have hb1 := weakComp_pair_pos_prob_le (M := M) (r := r) (g₁ := a₁) (g₂ := a₂) (by omega) h1
  have hb2 := weakComp_pair_pos_prob_le (M := M) (r := r) (g₁ := a₁) (g₂ := b₂) (by omega) h2
  have hb3 := weakComp_pair_pos_prob_le (M := M) (r := r) (g₁ := b₁) (g₂ := a₂) (by omega) h3
  have hb4 := weakComp_pair_pos_prob_le (M := M) (r := r) (g₁ := b₁) (g₂ := b₂) (by omega) h4
  calc _ ≤ (((F a₁ a₂).card : ℝ) + ((F a₁ b₂).card : ℝ) +
            ((F b₁ a₂).card : ℝ) + ((F b₁ b₂).card : ℝ)) /
            (Fintype.card (WeakComp M r) : ℝ) := div_le_div_of_nonneg_right hcard hW_pos.le
    _ = ((F a₁ a₂).card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) +
        ((F a₁ b₂).card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) +
        ((F b₁ a₂).card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) +
        ((F b₁ b₂).card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) := by ring
    _ ≤ 4 * ((r : ℝ) / N) ^ 2 := by dsimp only [F] at *; linarith

/-- Swap two coordinates `i, j : Fin M` of a `WeakComp M r`. -/
private def swapWeakComp {M r : ℕ} (i j : Fin M) (g : WeakComp M r) : WeakComp M r :=
  ⟨fun q => g.val (Equiv.swap i j q), by
    rw [Equiv.sum_comp (Equiv.swap i j) g.val]; exact g.sum_eq⟩

private lemma swapWeakComp_involutive {M r : ℕ} (i j : Fin M) (g : WeakComp M r) :
    swapWeakComp i j (swapWeakComp i j g) = g := by
  ext q; simp [swapWeakComp]

/-- At a `C-A` transition `k` in `σ` (with `sPostAC σ = 0`), swapping `(1, 0) ↔ (0, 1)` at
`(k + 1, k + 2)` cannot leave BOTH `g` and `swapWeakComp (k+1) (k+2) g` simple when
`a_max ≤ c_min` and `b_max ≤ c_min`. -/
private lemma not_both_simple_swap_CA {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_max b_max c_min : ℝ}
    (ha_le : ∀ i, a i ≤ a_max) (hb_le : ∀ j, b j ≤ b_max) (hc_ge : ∀ k, c_min ≤ c k)
    (hac : a_max ≤ c_min) (hbc : b_max ≤ c_min)
    (σ : Equiv.Perm (Fin (m + d))) (_hs0 : sPostAC hd σ = 0)
    (τ : Equiv.Perm (Fin (d - 1))) (g : WeakComp (m + d + 1) (d - 1))
    (k : Fin (m + d)) (hk_lt : k.val + 1 < m + d - 1)
    (hkC : m ≤ (σ k).val) (hkA : (σ ⟨k.val + 1, by omega⟩).val < m)
    (hsum1 : g.val ⟨k.val + 1, by omega⟩ + g.val ⟨k.val + 2, by omega⟩ = 1) :
    let g' := swapWeakComp ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ g
    ¬ ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd (σ, g, τ)).val ∧
       (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd (σ, g', τ)).val) := by
  intro g' ⟨hsimp1, hsimp2⟩
  -- Helper: from `g10` (`(1, 0)`) and `g01` (`(0, 1)`) with equal `gapSum · k`, derive `False`
  have hcore : ∀ (g10 g01 : WeakComp (m + d + 1) (d - 1)),
      gapSum g10 k.val = gapSum g01 k.val →
      g10.val ⟨k.val + 1, by omega⟩ = 1 → g10.val ⟨k.val + 2, by omega⟩ = 0 →
      g01.val ⟨k.val + 1, by omega⟩ = 0 → g01.val ⟨k.val + 2, by omega⟩ = 1 →
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd (σ, g10, τ)).val →
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd (σ, g01, τ)).val → False := by
    intro g10 g01 hgs_eq h10a h10b h01a h01b hs10 hs01
    let q_val : ℕ := gapSum g10 k.val
    have hsum_lt_10 :
        (∑ q ∈ Finset.univ.filter (fun q : Fin (m + d + 1) => q.val < k.val + 1), g10.val q) =
          q_val := by
      unfold q_val gapSum
      exact Finset.sum_congr
        (by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) (fun _ _ => rfl)
    have hgs10_succ : gapSum g10 (k.val + 1) = q_val + 1 := by
      have h := gapSum_succ g10 ⟨k.val + 1, by omega⟩
      dsimp only at h; rw [hsum_lt_10, h10a] at h; exact h
    have hq_lt : q_val < d - 1 := by have := gapSum_le_total g10 (k.val + 1); omega
    let jStar : Fin (d - 1) := ⟨q_val, hq_lt⟩
    let c_idx : Fin d := ⟨(σ k).val - m, by have := (σ k).isLt; omega⟩
    let a_idx : Fin m := ⟨(σ ⟨k.val + 1, by omega⟩).val, hkA⟩
    let b_idx : Fin (d - 1) := τ jStar
    rcases le_or_gt (b b_idx) (a a_idx) with hba | hab
    · -- `b b_idx ≤ a a_idx` forbids `(C, B, A)` in `g10`
      let π := (buildRootedPerm hd (σ, g10, τ)).val
      have hgapOf : gapOf g10 jStar = ⟨k.val + 1, by omega⟩ := by
        rw [gapOf_eq_iff, hsum_lt_10, gapSum_succ g10 ⟨k.val + 1, by omega⟩, hsum_lt_10, h10a]
        dsimp only [jStar]; omega
      let jB : Fin (m + 2 * d) :=
        ⟨(posB hd g10 jStar).val, by have := (posB hd g10 jStar).isLt; omega⟩
      have hjB_val : jB.val = k.val + 1 + q_val := by
        dsimp only [jB, posB, jStar]; rw [hgapOf]
      have hposC : (posAC hd g10 k).val = jB.val - 1 := by
        dsimp only [posAC]; change k.val + q_val = jB.val - 1; omega
      have hposA : (posAC hd g10 ⟨k.val + 1, by omega⟩).val = jB.val + 1 := by
        dsimp only [posAC]; rw [hgs10_succ]; omega
      have hπC : π ⟨jB.val - 1, by omega⟩ = ⟨d + (σ k).val, by have := (σ k).isLt; omega⟩ := by
        have hfin : (⟨jB.val - 1, by omega⟩ : Fin (m + 2 * d)) =
            ⟨(posAC hd g10 k).val, by have := (posAC hd g10 k).isLt; omega⟩ := Fin.ext hposC.symm
        rw [hfin]; exact buildRootedPerm_posAC hd σ g10 τ k
      have hπB : π jB = ⟨1 + (τ jStar).val, by have := (τ jStar).isLt; omega⟩ :=
        buildRootedPerm_posB hd σ g10 τ jStar
      have hπA : π ⟨jB.val + 1, by omega⟩ =
          ⟨d + (σ ⟨k.val + 1, by omega⟩).val,
            by have := (σ ⟨k.val + 1, by omega⟩).isLt; omega⟩ := by
        have hfin : (⟨jB.val + 1, by omega⟩ : Fin (m + 2 * d)) =
            ⟨(posAC hd g10 ⟨k.val + 1, by omega⟩).val,
              by have := (posAC hd g10 ⟨k.val + 1, by omega⟩).isLt; omega⟩ := Fin.ext hposA.symm
        rw [hfin]; exact buildRootedPerm_posAC hd σ g10 τ ⟨k.val + 1, by omega⟩
      have hjB2 : jB.val + 1 < m + 2 * d - 1 := by
        rw [← hposA]; exact (posAC hd g10 ⟨k.val + 1, by omega⟩).isLt
      refine generalGiantStep_not_singletonB_CA hm hd ha hb hc hb0 hsumA hsumB π hs10
        jB (by omega) hjB2 (by rw [hπC]; dsimp; omega) (by rw [hπB]; dsimp; omega)
        (by rw [hπA]; dsimp; omega) ?_ ?_
      · have eb : (⟨(π jB).val - 1, by rw [hπB]; dsimp; omega⟩ : Fin (d - 1)) = b_idx := by
          ext; dsimp only [b_idx]; have := congrArg Fin.val hπB; dsimp only at this; omega
        have ea : (⟨(π ⟨jB.val + 1, by omega⟩).val - d, by rw [hπA]; dsimp; omega⟩ : Fin m) =
            a_idx := by
          ext; dsimp only [a_idx]; have := congrArg Fin.val hπA; dsimp only at this; omega
        rw [eb, ea]; exact hba
      · exact le_trans (hb_le _) (le_trans hbc (hc_ge _))
    · -- `a a_idx < b b_idx` forbids `(C, A, B)` in `g01`
      let π := (buildRootedPerm hd (σ, g01, τ)).val
      have hsum_lt_01 :
          (∑ q ∈ Finset.univ.filter (fun q : Fin (m + d + 1) => q.val < k.val + 1),
            g01.val q) =
            q_val := by
        rw [show q_val = gapSum g01 k.val from hgs_eq]; unfold gapSum
        exact Finset.sum_congr
          (by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun _ _ => rfl)
      have hgs01_succ : gapSum g01 (k.val + 1) = q_val := by
        have h := gapSum_succ g01 ⟨k.val + 1, by omega⟩
        dsimp only at h; rw [hsum_lt_01, h01a] at h; omega
      have hsum_lt2_01 :
          (∑ q ∈ Finset.univ.filter (fun q : Fin (m + d + 1) => q.val < k.val + 2),
            g01.val q) =
            q_val := by
        rw [← hgs01_succ]; unfold gapSum
        exact Finset.sum_congr
          (by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun _ _ => rfl)
      have hgapOf : gapOf g01 jStar = ⟨k.val + 2, by omega⟩ := by
        rw [gapOf_eq_iff, hsum_lt2_01, gapSum_succ g01 ⟨k.val + 2, by omega⟩, hsum_lt2_01, h01b]
        dsimp only [jStar]; omega
      let jC : Fin (m + 2 * d) :=
        ⟨(posAC hd g01 k).val, by have := (posAC hd g01 k).isLt; omega⟩
      have hjC_val : jC.val = k.val + q_val := by dsimp only [jC, posAC]; rw [← hgs_eq]
      have hposA : (posAC hd g01 ⟨k.val + 1, by omega⟩).val = jC.val + 1 := by
        dsimp only [posAC]; rw [hgs01_succ]; omega
      have hposB : (posB hd g01 jStar).val = jC.val + 2 := by
        dsimp only [posB, jStar]; rw [hgapOf]; dsimp only; omega
      have hπC : π jC = ⟨d + (σ k).val, by have := (σ k).isLt; omega⟩ :=
        buildRootedPerm_posAC hd σ g01 τ k
      have hπA : π ⟨jC.val + 1, by omega⟩ =
          ⟨d + (σ ⟨k.val + 1, by omega⟩).val,
            by have := (σ ⟨k.val + 1, by omega⟩).isLt; omega⟩ := by
        have hfin : (⟨jC.val + 1, by omega⟩ : Fin (m + 2 * d)) =
            ⟨(posAC hd g01 ⟨k.val + 1, by omega⟩).val,
              by have := (posAC hd g01 ⟨k.val + 1, by omega⟩).isLt; omega⟩ := Fin.ext hposA.symm
        rw [hfin]; exact buildRootedPerm_posAC hd σ g01 τ ⟨k.val + 1, by omega⟩
      have hπB : π ⟨jC.val + 2, by omega⟩ =
          ⟨1 + (τ jStar).val, by have := (τ jStar).isLt; omega⟩ := by
        have hfin : (⟨jC.val + 2, by omega⟩ : Fin (m + 2 * d)) =
            ⟨(posB hd g01 jStar).val,
              by have := (posB hd g01 jStar).isLt; omega⟩ := Fin.ext hposB.symm
        rw [hfin]; exact buildRootedPerm_posB hd σ g01 τ jStar
      have hjB_lt : jC.val + 2 < m + 2 * d - 1 := by
        rw [← hposB]; exact (posB hd g01 jStar).isLt
      refine generalGiantStep_not_CA_B_of_le hm hd ha hb hc hb0 hsumA hsumB π hs01
        jC hjB_lt (by rw [hπC]; dsimp; omega) (by rw [hπA]; dsimp; omega)
        (by rw [hπB]; dsimp; omega) ?_ ?_
      · have ea : (⟨(π ⟨jC.val + 1, by omega⟩).val - d, by rw [hπA]; dsimp; omega⟩ : Fin m) =
            a_idx := by
          ext; dsimp only [a_idx]; have := congrArg Fin.val hπA; dsimp only at this; omega
        have eb : (⟨(π ⟨jC.val + 2, by omega⟩).val - 1, by rw [hπB]; dsimp; omega⟩ : Fin (d - 1)) =
            b_idx := by
          ext; dsimp only [b_idx]; have := congrArg Fin.val hπB; dsimp only at this; omega
        rw [ea, eb]; exact hab.le
      · exact le_trans (ha_le _) (le_trans hac (hc_ge _))
  -- Check `gapSum g' k = gapSum g k`
  have hgs_eq : gapSum g k.val = gapSum g' k.val := by
    unfold gapSum
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_le := (Finset.mem_filter.mp hq).2
    have hne1 : q ≠ ⟨k.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : q ≠ ⟨k.val + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [g', swapWeakComp, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hg'1 : g'.val ⟨k.val + 1, by omega⟩ = g.val ⟨k.val + 2, by omega⟩ := by
    simp [g', swapWeakComp]
  have hg'2 : g'.val ⟨k.val + 2, by omega⟩ = g.val ⟨k.val + 1, by omega⟩ := by
    simp [g', swapWeakComp]
  rcases (by omega : (g.val ⟨k.val + 1, by omega⟩ = 1 ∧ g.val ⟨k.val + 2, by omega⟩ = 0) ∨
      (g.val ⟨k.val + 1, by omega⟩ = 0 ∧ g.val ⟨k.val + 2, by omega⟩ = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcore g g' hgs_eq h1 h2 (by rw [hg'1, h2]) (by rw [hg'2, h1]) hsimp1 hsimp2
  · exact hcore g' g hgs_eq.symm (by rw [hg'1, h2]) (by rw [hg'2, h1]) h1 h2 hsimp2 hsimp1

open Classical in
/-- **General-Weight Unified Small-`δ` + Transition Band Lemma C (`s = 0`)**:
For ANY weights satisfying `a_max ≤ c_min`, `b_max ≤ c_min`, and `2 * (d - 1) ≤ m + d + 1`
(with NO comparison between `b_min` and `a_max`!):
`Pr(Simple ∧ Case A+ ∧ s = 0) ≤ (1 / (m + d)) * (1 - Saved_small)`. -/
theorem generalGiantStep_caseA_pos_s0_small_prob_le {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d) (h2d : 2 * (d - 1) ≤ m + d + 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_max b_max c_min : ℝ}
    (ha_le : ∀ i, a i ≤ a_max) (hb_le : ∀ j, b j ≤ b_max) (hc_ge : ∀ k, c_min ≤ c k)
    (hac : a_max ≤ c_min) (hbc : b_max ≤ c_min) :
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let coef : ℝ := (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N)
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
      m - countA π.val ((cLast hd π.val).val + 1) = 0).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
    (1 / ((m + d : ℕ) : ℝ)) *
      (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1))) := by
  intro r N coef
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < m + 2 * d - 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hW_pos_R : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
  have hN_eq : ((d - 1 + (m + d + 1) - 1 : ℕ) : ℝ) = N := by
    dsimp only [N]; congr 1; omega
  have hr_eq : ((d - 1 : ℕ) : ℝ) = r := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  let GoodW := goodW_s0_pair hm hd ha hb hc hb0 hsumA hsumB
  -- Per-(σ, τ) bound via Fixed-Point-Free Involution `Φ` + Paley-Zygmund
  have hper_sigma : ∀ (σ : Equiv.Perm (Fin (m + d))) (τ : Equiv.Perm (Fin (d - 1))),
      IsCaseAPosAC_w hd a c σ → sPostAC hd σ = 0 →
      ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        1 - coef * ((H_all hd σ 1 : ℝ) - 1) := by
    intro σ τ _ hs0
    have hlastC : m ≤ (σ ⟨m + d - 1, by omega⟩).val := by
      have hcl_eq : acCLast hd σ = ⟨m + d - 1, by omega⟩ := by
        unfold sPostAC at hs0; ext; have := (acCLast hd σ).isLt; dsimp only; omega
      have hmem : acCLast hd σ ∈ acCPosSet σ := Finset.max'_mem _ _
      rw [hcl_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
    -- `I`: all `C-A` transition positions `k` (note `k + 1 < m + d - 1` since `m + d - 1` is `C`)
    let I : Finset (Fin (m + d)) := (acCPosSet σ).filter fun k =>
      k.val < m + d - 1 ∧ 1 ≤ acRunAfterC hd σ k
    have hI_spec : ∀ (k : Fin (m + d)) (hk : k ∈ I), k.val + 1 < m + d - 1 ∧ m ≤ (σ k).val ∧
        (σ ⟨k.val + 1, by have := (Finset.mem_filter.mp hk).2.1; omega⟩).val < m := fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkC, hk_lt, hrun1⟩
      have hC : m ≤ (σ k).val := (Finset.mem_filter.mp hkC).2
      have hA := (acRunAfterC_internal_spec hd σ hlastC k hk_lt).1 0 (by omega)
      have hA' : (σ ⟨k.val + 1, by omega⟩).val < m := by simpa using hA
      have hne_last : k.val + 1 ≠ m + d - 1 := fun heq => by
        have hfin : (⟨k.val + 1, by omega⟩ : Fin (m + d)) = ⟨m + d - 1, by omega⟩ := Fin.ext heq
        rw [hfin] at hA'; omega
      exact ⟨by omega, hC, hA'⟩
    have hI_sep : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ →
        k₁.val + 2 < k₂.val + 1 ∨ k₂.val + 2 < k₁.val + 1 := fun k₁ hk₁ k₂ hk₂ hne => by
      rcases hI_spec k₁ hk₁ with ⟨_, hC1, hA1⟩
      rcases hI_spec k₂ hk₂ with ⟨_, hC2, hA2⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · left
        have hne1 : k₁.val + 1 ≠ k₂.val := fun heq => by
          have hfin : (⟨k₁.val + 1, by omega⟩ : Fin (m + d)) = k₂ := Fin.ext heq
          rw [hfin] at hA1; omega
        omega
      · right
        have hne2 : k₂.val + 1 ≠ k₁.val := fun heq => by
          have hfin : (⟨k₂.val + 1, by omega⟩ : Fin (m + d)) = k₁ := Fin.ext heq
          rw [hfin] at hA2; omega
        omega
    let E_of : Fin (m + d) → Finset (WeakComp (m + d + 1) (d - 1)) := fun k =>
      Finset.univ.filter fun g =>
        g.val ⟨k.val + 1, by omega⟩ + g.val ⟨min (k.val + 2) (m + d), by omega⟩ = 1
    let E_union : Finset (WeakComp (m + d + 1) (d - 1)) := I.biUnion E_of
    -- Fixed-point-free involution `Φ` on `E_union` showing `2 * |GoodW ∩ E_union| ≤ |E_union|`
    have hhalf : 2 * (GoodW σ τ ∩ E_union).card ≤ E_union.card := by
      -- For `g ∈ E_union`, pick minimum `k ∈ I` with `g ∈ E_of k`
      have hne_k : ∀ g ∈ E_union, (I.filter fun k => g ∈ E_of k).Nonempty := fun g hg => by
        rcases Finset.mem_biUnion.mp hg with ⟨k, hkI, hgE⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨hkI, hgE⟩⟩
      let kStar : ∀ g : WeakComp (m + d + 1) (d - 1), g ∈ E_union → Fin (m + d) :=
        fun g hg => (I.filter fun k => g ∈ E_of k).min' (hne_k g hg)
      let Φ : ∀ g : WeakComp (m + d + 1) (d - 1), g ∈ E_union → WeakComp (m + d + 1) (d - 1) :=
        fun g hg => swapWeakComp ⟨(kStar g hg).val + 1, by omega⟩
          ⟨min ((kStar g hg).val + 2) (m + d), by omega⟩ g
      have hΦ_pres : ∀ (g : WeakComp (m + d + 1) (d - 1)) (hg : g ∈ E_union) (k : Fin (m + d)),
          k ∈ I → (Φ g hg ∈ E_of k ↔ g ∈ E_of k) := fun g hg k hkI => by
        let ks := kStar g hg
        have hks_I : ks ∈ I := (Finset.mem_filter.mp (Finset.min'_mem _ (hne_k g hg))).1
        by_cases heq : k = ks
        · subst heq
          simp only [E_of, Φ, ks, Finset.mem_filter, Finset.mem_univ, true_and, swapWeakComp,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [add_comm]
        · have hsep := hI_sep k hkI ks hks_I heq
          have hks_lt := (hI_spec ks hks_I).1
          have hk_lt := (hI_spec k hkI).1
          have hn1 : (⟨k.val + 1, by omega⟩ : Fin (m + d + 1)) ≠ ⟨ks.val + 1, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn2 : (⟨k.val + 1, by omega⟩ : Fin (m + d + 1)) ≠
              ⟨min (ks.val + 2) (m + d), by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn3 : (⟨min (k.val + 2) (m + d), by omega⟩ : Fin (m + d + 1)) ≠
              ⟨ks.val + 1, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn4 : (⟨min (k.val + 2) (m + d), by omega⟩ : Fin (m + d + 1)) ≠
              ⟨min (ks.val + 2) (m + d), by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [E_of, Φ, ks, Finset.mem_filter, Finset.mem_univ, true_and, swapWeakComp,
            Equiv.swap_apply_of_ne_of_ne hn1 hn2, Equiv.swap_apply_of_ne_of_ne hn3 hn4]
      have hΦ_mem : ∀ (g : WeakComp (m + d + 1) (d - 1)) (hg : g ∈ E_union),
          Φ g hg ∈ E_union := fun g hg => by
        have hks_mem := Finset.mem_filter.mp (Finset.min'_mem _ (hne_k g hg))
        exact Finset.mem_biUnion.mpr
          ⟨kStar g hg, hks_mem.1, (hΦ_pres g hg _ hks_mem.1).mpr hks_mem.2⟩
      have hkStar_eq : ∀ (g : WeakComp (m + d + 1) (d - 1)) (hg : g ∈ E_union),
          kStar (Φ g hg) (hΦ_mem g hg) = kStar g hg := fun g hg => by
        dsimp only [kStar]; congr 1; ext k
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hΦ_pres g hg k h1).mp h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, (hΦ_pres g hg k h1).mpr h2⟩⟩
      have hΦ_not_good : ∀ (g : WeakComp (m + d + 1) (d - 1)) (hg : g ∈ GoodW σ τ ∩ E_union),
          Φ g (Finset.mem_inter.mp hg).2 ∈ E_union \ GoodW σ τ := fun g hg => by
        rcases Finset.mem_inter.mp hg with ⟨hgG, hgE⟩
        refine Finset.mem_sdiff.mpr ⟨hΦ_mem g hgE, fun hΦG => ?_⟩
        have hks_mem := Finset.mem_filter.mp (Finset.min'_mem _ (hne_k g hgE))
        rcases hI_spec (kStar g hgE) hks_mem.1 with ⟨hk_lt, hkC, hkA⟩
        have hmin_eq : (⟨min ((kStar g hgE).val + 2) (m + d), by omega⟩ : Fin (m + d + 1)) =
            ⟨(kStar g hgE).val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsum1 : g.val ⟨(kStar g hgE).val + 1, by omega⟩ +
            g.val ⟨(kStar g hgE).val + 2, by omega⟩ = 1 := by
          have h := (Finset.mem_filter.mp hks_mem.2).2
          rwa [hmin_eq] at h
        have hΦ_eq : Φ g hgE = swapWeakComp ⟨(kStar g hgE).val + 1, by omega⟩
            ⟨(kStar g hgE).val + 2, by omega⟩ g := by dsimp only [Φ]; rw [hmin_eq]
        exact not_both_simple_swap_CA hm hd ha hb hc hb0 hsumA hsumB ha_le hb_le hc_ge hac hbc
          σ hs0 τ g (kStar g hgE) hk_lt hkC hkA hsum1
          ⟨(Finset.mem_filter.mp hgG).2.1, by rw [← hΦ_eq]; exact (Finset.mem_filter.mp hΦG).2.1⟩
      have hinj : (GoodW σ τ ∩ E_union).card ≤ (E_union \ GoodW σ τ).card := by
        refine Finset.card_le_card_of_injOn (fun g => if hg : g ∈ E_union then Φ g hg else g)
          (fun g hg => by
            have hgE := (Finset.mem_inter.mp hg).2
            dsimp only; rw [dite_eq_left hgE]; exact hΦ_not_good g hg)
          (fun g₁ hg₁ g₂ hg₂ heq => by
            have h1E := (Finset.mem_inter.mp hg₁).2
            have h2E := (Finset.mem_inter.mp hg₂).2
            dsimp only at heq; rw [dite_eq_left h1E, dite_eq_left h2E] at heq
            have hk12 : kStar g₁ h1E = kStar g₂ h2E := by
              have e1 := hkStar_eq g₁ h1E
              have e2 := hkStar_eq g₂ h2E
              have hks : kStar (Φ g₁ h1E) (hΦ_mem g₁ h1E) = kStar (Φ g₂ h2E) (hΦ_mem g₂ h2E) := by
                simp only [heq]
              exact e1.symm.trans (hks.trans e2)
            have hinv : swapWeakComp ⟨(kStar g₁ h1E).val + 1, by omega⟩
                ⟨min ((kStar g₁ h1E).val + 2) (m + d), by omega⟩ (Φ g₁ h1E) =
                swapWeakComp ⟨(kStar g₂ h2E).val + 1, by omega⟩
                ⟨min ((kStar g₂ h2E).val + 2) (m + d), by omega⟩ (Φ g₂ h2E) := by
              have hi1 : (⟨(kStar g₁ h1E).val + 1, by omega⟩ : Fin (m + d + 1)) =
                  ⟨(kStar g₂ h2E).val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [hk12])
              have hi2 : (⟨min ((kStar g₁ h1E).val + 2) (m + d), by omega⟩ : Fin (m + d + 1)) =
                  ⟨min ((kStar g₂ h2E).val + 2) (m + d), by omega⟩ :=
                Fin.ext (by dsimp only; rw [hk12])
              rw [heq, hi1, hi2]
            simpa [Φ, swapWeakComp_involutive] using hinv)
      have hsplit_E : (E_union \ GoodW σ τ).card + (GoodW σ τ ∩ E_union).card = E_union.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter E_union (GoodW σ τ)
      omega
    have hcard_le : ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        1 - (1 / 2 : ℝ) * ((E_union.card : ℝ) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) := by
      have hsplit_G : (GoodW σ τ).card =
          (GoodW σ τ \ E_union).card + (GoodW σ τ ∩ E_union).card :=
        (Finset.card_sdiff_add_card_inter (GoodW σ τ) E_union).symm
      have hcompl : (GoodW σ τ \ E_union).card + E_union.card ≤
          Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
        exact Finset.card_le_univ _
      have h2G : 2 * (GoodW σ τ).card + E_union.card ≤
          2 * Fintype.card (WeakComp (m + d + 1) (d - 1)) := by omega
      have hR : 2 * ((GoodW σ τ).card : ℝ) + (E_union.card : ℝ) ≤
          2 * (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by exact_mod_cast h2G
      rw [le_sub_iff_add_le]
      have hmul : ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) +
          (1 / 2 : ℝ) * ((E_union.card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) =
          (2 * ((GoodW σ τ).card : ℝ) + (E_union.card : ℝ)) /
            (2 * (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) := by
        field_simp [hW_pos_R.ne']
      rw [hmul, div_le_one (by positivity)]; exact hR
    -- Lower bound `|I| ≥ H_all σ 1 - 1`
    have hI_ge : (H_all hd σ 1 : ℝ) - 1 ≤ (I.card : ℝ) := by
      have hnat : H_all hd σ 1 ≤ I.card + 1 := by
        unfold H_all
        have hsub : acCPosSet σ ⊆
            insert ⟨m + d - 1, by omega⟩ ((acCPosSet σ).filter fun k => k.val < m + d - 1) :=
          fun k hk => by
            rw [Finset.mem_insert]
            by_cases hlt : k.val < m + d - 1
            · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hlt⟩)
            · exact Or.inl (Fin.ext (by have := k.isLt; dsimp only; omega))
        calc ∑ k ∈ acCPosSet σ, min (acRunAfterC hd σ k) 1
            ≤ ∑ k ∈ insert ⟨m + d - 1, by omega⟩
                ((acCPosSet σ).filter fun k => k.val < m + d - 1),
                min (acRunAfterC hd σ k) 1 := Finset.sum_le_sum_of_subset hsub
          _ = min (acRunAfterC hd σ ⟨m + d - 1, by omega⟩) 1 +
                ∑ k ∈ (acCPosSet σ).filter (fun k => k.val < m + d - 1),
                  min (acRunAfterC hd σ k) 1 := Finset.sum_insert (by simp)
          _ ≤ 1 + I.card := by
              have h1 : min (acRunAfterC hd σ ⟨m + d - 1, by omega⟩) 1 ≤ 1 := Nat.min_le_right _ _
              have h2 : ∑ k ∈ (acCPosSet σ).filter (fun k => k.val < m + d - 1),
                  min (acRunAfterC hd σ k) 1 = I.card := by
                have hI_eq : I = ((acCPosSet σ).filter (fun k => k.val < m + d - 1)).filter
                    (fun k => 1 ≤ acRunAfterC hd σ k) := by
                  ext k; simp only [I, Finset.mem_filter]; tauto
                rw [hI_eq, Finset.card_filter]
                refine Finset.sum_congr rfl fun k _ => by split_ifs with h <;> omega
              omega
          _ = I.card + 1 := by ring
      have hR : (H_all hd σ 1 : ℝ) ≤ (I.card : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    -- Paley-Zygmund on `E_union = I.biUnion E_of`
    have hI_le_d : (I.card : ℝ) ≤ (d : ℝ) := by
      have : I.card ≤ d :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq (card_acCPosSet σ))
      exact_mod_cast this
    let S_pz : ℝ := 2 * (I.card : ℝ) * (r / N)
    let B_pz : ℝ := 2 * (d : ℝ) * (r / N)
    have hS_nn : 0 ≤ S_pz := by dsimp only [S_pz]; positivity
    have hSB : S_pz ≤ B_pz := by
      dsimp only [S_pz, B_pz]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hI_le_d (by norm_num)) (by positivity)
    let eI : Fin I.card ≃ I := I.equivFin.symm
    let E_fin : Fin I.card → Finset (WeakComp (m + d + 1) (d - 1)) := fun i => E_of (eI i).val
    have hbiUnion_eq : Finset.univ.biUnion E_fin = E_union := by
      ext g; simp only [E_union, Finset.mem_biUnion, Finset.mem_univ, true_and, E_fin]
      constructor
      · rintro ⟨i, hg⟩; exact ⟨(eI i).val, (eI i).property, hg⟩
      · rintro ⟨k, hk, hg⟩; refine ⟨eI.symm ⟨k, hk⟩, ?_⟩; simpa using hg
    have hfirst : (1 / 4 : ℝ) * S_pz ≤
        (∑ j : Fin I.card, ((E_fin j).card : ℝ)) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      rw [Finset.sum_div]
      have hsum_eq : ∑ j : Fin I.card, ((E_fin j).card : ℝ) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) =
          ∑ k ∈ I, ((E_of k).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
        rw [← Finset.sum_coe_sort I]; exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
      rw [hsum_eq]
      calc (1 / 4 : ℝ) * S_pz = ∑ _k ∈ I, (1 / 2 : ℝ) * (r / N) := by
            dsimp only [S_pz]; rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun k hk => by
            have hk_lt := (hI_spec k hk).1
            have h := weakComp_pair_sum_one_lower (M := m + d + 1) (r := d - 1)
              (by omega) (by omega) h2d ⟨k.val + 1, by omega⟩ ⟨min (k.val + 2) (m + d), by omega⟩
              (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
            dsimp only at h; rw [hN_eq, hr_eq] at h; exact h
    have hpair_pz : (∑ j : Fin I.card, ∑ j' ∈ Finset.univ.erase j,
          ((E_fin j ∩ E_fin j').card : ℝ)) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤ S_pz ^ 2 := by
      rw [Finset.sum_div]
      calc ∑ j : Fin I.card, (∑ j' ∈ Finset.univ.erase j, ((E_fin j ∩ E_fin j').card : ℝ)) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)
          = ∑ j : Fin I.card, ∑ j' ∈ Finset.univ.erase j,
              ((E_fin j ∩ E_fin j').card : ℝ) /
                (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
        _ ≤ ∑ j : Fin I.card, ∑ _j' ∈ Finset.univ.erase j, 4 * (r / N) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' hj' => ?_
            have hne : (eI j).val ≠ (eI j').val := fun heq =>
              (Finset.ne_of_mem_erase hj').symm (eI.injective (Subtype.ext heq))
            have hsep := hI_sep (eI j).val (eI j).property (eI j').val (eI j').property hne
            have hk1_lt := (hI_spec (eI j).val (eI j).property).1
            have hk2_lt := (hI_spec (eI j').val (eI j').property).1
            have h := weakComp_pair_sum_one_inter_le (M := m + d + 1) (r := d - 1)
              (by omega) (by omega)
              ⟨(eI j).val.val + 1, by omega⟩ ⟨min ((eI j).val.val + 2) (m + d), by omega⟩
              ⟨(eI j').val.val + 1, by omega⟩ ⟨min ((eI j').val.val + 2) (m + d), by omega⟩
              (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
              (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
              (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
              (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
            dsimp only at h; rw [hN_eq, hr_eq] at h; exact h
        _ ≤ ∑ _j : Fin I.card, ∑ _j' : Fin I.card, 4 * (r / N) ^ 2 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
        _ = S_pz ^ 2 := by
            dsimp only [S_pz]; simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hW_pos_nat : 0 < Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
      rw [card_weakComp (m + d + 1) (d - 1) (by omega)]; exact Nat.choose_pos (by omega)
    have hPZ := paley_zygmund_union_lower hW_pos_nat E_fin (by norm_num : (0 : ℝ) < 1 / 4)
      hS_nn hSB hfirst hpair_pz
    rw [hbiUnion_eq] at hPZ
    have hEq_pz : (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ 2 / (1 / 4 + B_pz)) * S_pz) =
        coef * (I.card : ℝ) := by
      dsimp only [coef, S_pz, B_pz]
      have hd1 : (1 / 4 : ℝ) + 2 * (d : ℝ) * (r / N) ≠ 0 := by positivity
      have hd2 : 4 + 32 * (d : ℝ) * (r / N) ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hI_lin : coef * ((H_all hd σ 1 : ℝ) - 1) ≤ coef * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_left hI_ge (by dsimp only [coef]; positivity)
    linarith
  -- Average over `(σ, τ)` via `sum_perm_shift_eq_w` and `sum_H_all_lower` (with `L = 1`)
  rw [goodW_s0_pair_global_eq hm hd ha hb hc hb0 hsumA hsumB]
  have hper_tau : ∀ τ : Equiv.Perm (Fin (d - 1)),
      ∑ σ : Equiv.Perm (Fin (m + d)),
        ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
      ((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1))) :=
      fun τ => by
    have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
    refine le_of_mul_le_mul_left ?_ hmd_pos
    rw [sum_perm_shift_eq_w hd _]
    have hshift_bound :
        ∑ σ : Equiv.Perm (Fin (m + d)), ∑ shift : Fin (m + d),
          ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin (m + d)), (1 - coef * ((H_all hd σ 1 : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      let Aset : Finset (Fin (m + d)) := Finset.univ.filter fun shift =>
        IsCaseAPosAC_w hd a c (shiftAC hd shift σ) ∧ sPostAC hd (shiftAC hd shift σ) = 0
      have hcardA : Aset.card ≤ 1 := card_shift_caseA_pos_w_le_one hd ha hsumA σ 0
      have hzero_out : ∀ shift : Fin (m + d), shift ∉ Aset →
          ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) = 0 := fun shift hnot => by
        have hemp : GoodW (shiftAC hd shift σ) τ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg
          rcases (Finset.mem_filter.mp hg).2 with ⟨_, hpos, hs0⟩
          have hposAC := isCaseAPosAC_w_of_buildRootedPerm hm hd ha hb hc hb0 hsumA hsumB
            (shiftAC hd shift σ) g τ hpos
          have hs0AC : sPostAC hd (shiftAC hd shift σ) = 0 := by
            rw [← (buildRootedPerm_sPost_tPost hd (shiftAC hd shift σ) g τ).1]; exact hs0
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposAC, hs0AC⟩)
        simp [hemp]
      by_cases hne : Aset.Nonempty
      · rcases hne with ⟨r₀, hr₀⟩
        have hsum_eq : ∑ shift : Fin (m + d),
            ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) =
            ((GoodW (shiftAC hd r₀ σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
          Finset.sum_eq_single r₀ (fun r' _ hne' => hzero_out r' fun hmem =>
            hne' (Finset.card_le_one.mp hcardA r' hmem r₀ hr₀))
            (fun h => absurd (Finset.mem_univ _) h)
        rw [hsum_eq]
        rcases (Finset.mem_filter.mp hr₀).2 with ⟨hpos_r₀, hs0_r₀⟩
        have hbound := hper_sigma (shiftAC hd r₀ σ) τ hpos_r₀ hs0_r₀
        rwa [H_all_shiftAC hd r₀ σ 1] at hbound
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsum0 : ∑ shift : Fin (m + d),
            ((GoodW (shiftAC hd shift σ) τ).card : ℝ) /
              (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) = 0 :=
          Finset.sum_eq_zero fun shift _ => hzero_out shift (by rw [hne]; simp)
        rw [hsum0]
        have hH_le_R : (H_all hd σ 1 : ℝ) ≤ (d : ℝ) := by
          have hnat : H_all hd σ 1 ≤ d := by
            unfold H_all
            calc ∑ k ∈ acCPosSet σ, min (acRunAfterC hd σ k) 1
                ≤ ∑ _k ∈ acCPosSet σ, 1 := Finset.sum_le_sum fun k _ => Nat.min_le_right _ _
              _ = d := by rw [Finset.sum_const, card_acCPosSet, smul_eq_mul, mul_one]
          exact_mod_cast hnat
        have hle1 : coef * ((H_all hd σ 1 : ℝ) - 1) ≤ 1 := by
          have h1 : coef * ((H_all hd σ 1 : ℝ) - 1) ≤ coef * (d : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [coef]; positivity)
          have h2 : coef * (d : ℝ) ≤ 1 := by
            dsimp only [coef]
            rw [mul_assoc, one_div_mul_eq_div, div_le_one (by positivity)]
            have : 0 ≤ (d : ℝ) * (r / N) := by positivity
            linarith
          linarith
        linarith
    have hsum_eval :
        ∑ σ : Equiv.Perm (Fin (m + d)), (1 - coef * ((H_all hd σ 1 : ℝ) - 1)) ≤
        (Nat.factorial (m + d) : ℝ) *
          (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1))) := by
      have hH_exp := sum_H_all_lower hm hd le_rfl hm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hfactor : ∑ σ : Equiv.Perm (Fin (m + d)), coef * ((H_all hd σ 1 : ℝ) - 1) =
          coef * ((∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ 1 : ℝ)) -
            (Nat.factorial (m + d) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hfactor]
      have hdiff_ge :
          (Nat.factorial (m + d) : ℝ) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) ≤
          (∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ 1 : ℝ)) -
            (Nat.factorial (m + d) : ℝ) := by
        have hden : (m : ℝ) + (d : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hrew : (Nat.factorial (m + d) : ℝ) * (d : ℝ) * (1 : ℕ) *
            (1 - ((d : ℝ) - 1) * ((1 : ℕ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (1 : ℕ)))) -
            (Nat.factorial (m + d) : ℝ) =
            (Nat.factorial (m + d) : ℝ) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) := by
          push_cast; field_simp [hden]; ring
        linarith
      have hcoef_nn : 0 ≤ coef := by dsimp only [coef]; positivity
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge hcoef_nn
      linarith
    have htot := le_trans hshift_bound hsum_eval
    have hrearr2 : ((m + d : ℕ) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)))) =
        (Nat.factorial (m + d) : ℝ) *
          (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1))) := by
      field_simp [hmd_pos.ne']
    linarith
  have hsum_tau :
      ∑ τ : Equiv.Perm (Fin (d - 1)), ∑ σ : Equiv.Perm (Fin (m + d)),
        ((GoodW σ τ).card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
      (Nat.factorial (d - 1) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)))) := by
    calc _ ≤ ∑ _τ : Equiv.Perm (Fin (d - 1)), _ := Finset.sum_le_sum fun τ _ => hper_tau τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    positivity
  rw [div_le_iff₀ hfac_pos]
  have hrearr3 : (1 / ((m + d : ℕ) : ℝ)) *
      (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1))) *
      ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) =
      (Nat.factorial (d - 1) : ℝ) * (((Nat.factorial (m + d) : ℝ) / ((m + d : ℕ) : ℝ)) *
        (1 - coef * (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)))) := by
    ring
  linarith

/-! ### Part 3: General-Weight End-Spill (`s ≥ 1`) -/

open Classical in
/-- **General-Weight End-Spill (`s ≥ 1`)**:
Whenever `c_max ≤ b0`, with `L_up := ⌊b_max / a_min⌋₊` and
`ρ := ((L_up + 1) * (d - 1)) / (m + d + 1) < 1`:
`Pr(Simple ∧ Case A+ ∧ s ≥ 1) ≤ (1 / (m + d)) * (Spill_low + Spill_high)`. -/
theorem generalGiantStep_caseA_pos_spill_prob_le {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_min b_max c_max : ℝ} (hamin : 0 < a_min) (hbmax : 0 < b_max)
    (ha_ge : ∀ i, a_min ≤ a i) (hb_le : ∀ j, b j ≤ b_max) (hc_le : ∀ k, c k ≤ c_max)
    (hcmax_b0 : c_max ≤ b0)
    (hρ_lt1 : Real.exp 1 * ((Nat.floor (b_max / a_min) : ℝ) + 2) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) < 1) :
    let L : ℕ := Nat.floor (b_max / a_min)
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let ρ : ℝ := Real.exp 1 * ((L : ℝ) + 2) * (r / N)
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
      1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
    (1 / ((m + d : ℕ) : ℝ)) *
      (((L : ℝ) * ((L : ℝ) + 3) / 2) * (r / N) + ((L : ℝ) + 1) * ρ ^ 2 / (1 - ρ)) := by
  intro L r N ρ
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < m + 2 * d - 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hM_pos : (0 : ℝ) < ((m + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d + 1)
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hW_pos_R : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
  have hN_eq : ((d - 1 + (m + d + 1) - 1 : ℕ) : ℝ) = N := by dsimp only [N]; congr 1; omega
  have hr_eq : ((d - 1 : ℕ) : ℝ) = r := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  let pSpill : ℕ → ℝ := fun s =>
    if s ≤ L then ((s : ℝ) + 1) * (r / N) else ρ ^ (s / (L + 1) + 1)
  -- Per-slice bound for each `s ∈ [1, m]`
  have hslice : ∀ s ∈ Finset.Icc 1 m,
      ((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
      (1 / ((m + d : ℕ) : ℝ)) * pSpill s := by
    intro s hsIcc
    rcases Finset.mem_Icc.mp hsIcc with ⟨hs1, hsm⟩
    let G_s : Finset (Fin (m + d + 1)) :=
      Finset.univ.filter fun g => m + d - s ≤ g.val
    have hGs_card : G_s.card = s + 1 := by
      trans (Finset.Ico (m + d - s) (m + d + 1)).card
      · refine Finset.card_bij (fun g _ => g.val)
          (fun g hg => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hg).2, g.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => by
            rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
            exact ⟨⟨a, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      · rw [Nat.card_Ico]; omega
    let t_s : ℕ := Nat.floor (((s : ℝ) * a_min) / b_max) + 1
    let BadW_s : Finset (WeakComp (m + d + 1) (d - 1)) :=
      Finset.univ.filter fun g => t_s ≤ ∑ q ∈ G_s, g.val q
    -- Every valid `(σ, g, τ)` with `s_post = s` has `σ ∈ CaseA_s` and `g ∈ BadW_s`
    let Qs : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
        Equiv.Perm (Fin (d - 1)) → Prop := fun x =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd x).val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB (buildRootedPerm hd x) ∧
      m - countA (buildRootedPerm hd x).val ((cLast hd (buildRootedPerm hd x).val).val + 1) = s
    have hcard_eq :
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card =
        (Finset.univ.filter Qs).card := by
      refine Finset.card_bij (fun π _ => (rootedFiberEquiv hd).symm π)
        (fun π hπ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hπ_eq : π = buildRootedPerm hd ((rootedFiberEquiv hd).symm π) :=
            ((rootedFiberEquiv hd).apply_symm_apply π).symm
          have hc := (Finset.mem_filter.mp hπ).2; rwa [hπ_eq] at hc)
        (fun _ _ _ _ h => (rootedFiberEquiv hd).symm.injective h)
        (fun x hx => ⟨buildRootedPerm hd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2⟩, (rootedFiberEquiv hd).symm_apply_apply x⟩)
    let CaseA_s : Finset (Equiv.Perm (Fin (m + d))) :=
      Finset.univ.filter fun σ => IsCaseAPosAC_w hd a c σ ∧ sPostAC hd σ = s
    have hsub : Finset.univ.filter Qs ⊆
        CaseA_s ×ˢ (BadW_s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1))))) := by
      intro ⟨σ, g, τ⟩ hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hsimp, hpos, hs_eq⟩
      have hposAC := isCaseAPosAC_w_of_buildRootedPerm hm hd ha hb hc hb0 hsumA hsumB σ g τ hpos
      have hsAC : sPostAC hd σ = s := by
        rw [← (buildRootedPerm_sPost_tPost hd σ g τ).1]; exact hs_eq
      have hy_last : 0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint
          (buildRootedPerm hd (σ, g, τ)).val (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val).2 :=
        hpos (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val
          (le_of_lt (cFirst_lt_cLast hd _)) le_rfl
      have hspill := generalGiantStep_caseA_pos_endSpill hm hd ha hb hc hb0 hsumA hsumB
        hamin hbmax ha_ge hb_le hc_le hcmax_b0 _ (buildRootedPerm hd (σ, g, τ)).property
        hsimp hy_last (by omega)
      rw [hs_eq] at hspill
      have htailB : (d - 1) - countB (buildRootedPerm hd (σ, g, τ)).val
          (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val = ∑ q ∈ G_s, g.val q := by
        rw [(buildRootedPerm_sPost_tPost hd σ g τ).2]
        have hcl_val : (acCLast hd σ).val = m + d - 1 - s := by
          unfold sPostAC at hsAC; have := (acCLast hd σ).isLt; omega
        congr 1; ext q; simp only [G_s, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [htailB] at hspill
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposAC, hsAC⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspill⟩, Finset.mem_univ _⟩⟩
    have hcard_le : (Finset.univ.filter Qs).card ≤
        CaseA_s.card * BadW_s.card * Nat.factorial (d - 1) := by
      calc (Finset.univ.filter Qs).card
          ≤ (CaseA_s ×ˢ (BadW_s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1)))))).card :=
            Finset.card_le_card hsub
        _ = CaseA_s.card * BadW_s.card * Nat.factorial (d - 1) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin]; ring
    have hCaseA_le : (CaseA_s.card : ℝ) / (Nat.factorial (m + d) : ℝ) ≤
        1 / ((m + d : ℕ) : ℝ) := by
      have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
      have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) := by positivity
      rw [div_le_div_iff₀ hfac_pos hmd_pos, one_mul]
      exact_mod_cast card_perm_caseA_pos_w_le hd ha hsumA s
    -- Bound `|BadW_s| / |WeakComp| ≤ pSpill s`
    have hBad_le : (BadW_s.card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        pSpill s := by
      dsimp only [pSpill]
      split_ifs with hsL
      · have hsub1 : BadW_s ⊆ Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
            1 ≤ ∑ q ∈ G_s, g.val q := fun g hg =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (by omega : 1 ≤ t_s)
            (Finset.mem_filter.mp hg).2⟩
        have htail1 := weakComp_subset_ge_prob_le (M := m + d + 1) (r := d - 1) (t := 1)
          (by omega) G_s (by rw [hGs_card]; omega) (by omega)
        rw [hGs_card, hN_eq, hr_eq] at htail1
        have hch1 : Nat.choose (1 + (s + 1) - 1) 1 = s + 1 := by
          rw [show 1 + (s + 1) - 1 = s + 1 by omega, Nat.choose_one_right]
        rw [hch1, pow_one] at htail1; push_cast at htail1
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1)
          hW_pos_R.le) htail1
      · let q_s : ℕ := s / (L + 1) + 1
        have hq_le_ts : q_s ≤ t_s := by
          dsimp only [q_s, t_s]
          have hL_gt : b_max / a_min < (L : ℝ) + 1 := Nat.lt_floor_add_one _
          have h1 : (s / (L + 1) : ℕ) * (L + 1) ≤ s := Nat.div_mul_le_self s (L + 1)
          have h1_R : ((s / (L + 1) : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (s : ℝ) := by
            exact_mod_cast h1
          have h2 : ((s / (L + 1) : ℕ) : ℝ) ≤ ((s : ℝ) * a_min) / b_max := by
            rw [le_div_iff₀ hbmax]
            have h3 : b_max < ((L : ℝ) + 1) * a_min := by rwa [div_lt_iff₀ hamin] at hL_gt
            nlinarith [Nat.cast_nonneg (α := ℝ) (s / (L + 1))]
          have h3 : s / (L + 1) ≤ Nat.floor (((s : ℝ) * a_min) / b_max) := Nat.le_floor h2
          omega
        by_cases hq_gt : d - 1 < q_s
        · have hemp : BadW_s = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
            have h1 := (Finset.mem_filter.mp hg).2
            have h2 : ∑ q ∈ G_s, g.val q ≤ d - 1 := by
              calc ∑ q ∈ G_s, g.val q ≤ ∑ q : Fin (m + d + 1), g.val q :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
                _ = d - 1 := g.sum_eq
            omega
          rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div]; positivity
        · have hsub_q : BadW_s ⊆ Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
              q_s ≤ ∑ q ∈ G_s, g.val q := fun g hg =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hq_le_ts (Finset.mem_filter.mp hg).2⟩
          have htail_q := weakComp_subset_ge_prob_le (M := m + d + 1) (r := d - 1) (t := q_s)
            (by omega) G_s (by rw [hGs_card]; omega) (by omega)
          rw [hGs_card, hN_eq, hr_eq] at htail_q
          have hch_le : (Nat.choose (q_s + (s + 1) - 1) q_s : ℝ) ≤
              (Real.exp 1 * ((L : ℝ) + 2)) ^ q_s := by
            have hq1 : 1 ≤ q_s := Nat.succ_le_succ (Nat.zero_le _)
            have hexp := choose_add_sub_one_le_exp_pow hq1 (by omega : 1 ≤ s + 1)
            have hdiv_le : ((s + 1 : ℕ) : ℝ) / (q_s : ℝ) ≤ (L : ℝ) + 1 := by
              have hq_pos : (0 : ℝ) < (q_s : ℝ) := by exact_mod_cast (Nat.succ_pos _ : 0 < q_s)
              rw [div_le_iff₀ hq_pos]
              have hlt : s < q_s * (L + 1) := by
                dsimp only [q_s]
                have := Nat.lt_div_mul_add (a := s) (b := L + 1) (by omega)
                linarith
              have hle_nat : s + 1 ≤ q_s * (L + 1) := by omega
              have hle_R : ((s + 1 : ℕ) : ℝ) ≤ ((q_s * (L + 1) : ℕ) : ℝ) := by
                exact_mod_cast hle_nat
              push_cast at hle_R ⊢; linarith
            have hbase_le : Real.exp 1 * (1 + ((s + 1 : ℕ) : ℝ) / (q_s : ℝ)) ≤
                Real.exp 1 * ((L : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
            exact le_trans hexp (pow_le_pow_left₀ (by positivity) hbase_le q_s)
          have hmul_le : (Nat.choose (q_s + (s + 1) - 1) q_s : ℝ) * (r / N) ^ q_s ≤ ρ ^ q_s := by
            calc _ ≤ (Real.exp 1 * ((L : ℝ) + 2)) ^ q_s * (r / N) ^ q_s :=
                  mul_le_mul_of_nonneg_right hch_le (by positivity)
              _ = ρ ^ q_s := by dsimp only [ρ]; rw [← mul_pow]
          exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_q)
            hW_pos_R.le) (le_trans htail_q hmul_le)
    rw [hcard_eq, factorial_fiber_eq_w m d hd]
    have hR : ((Finset.univ.filter Qs).card : ℝ) ≤
        (CaseA_s.card : ℝ) * (BadW_s.card : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
      exact_mod_cast hcard_le
    have hfac_d1 : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := by positivity
    calc ((Finset.univ.filter Qs).card : ℝ) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ))
        ≤ ((CaseA_s.card : ℝ) * (BadW_s.card : ℝ) * (Nat.factorial (d - 1) : ℝ)) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = ((CaseA_s.card : ℝ) / (Nat.factorial (m + d) : ℝ)) *
          ((BadW_s.card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) := by
          field_simp [hfac_d1.ne', hW_pos_R.ne']
      _ ≤ (1 / ((m + d : ℕ) : ℝ)) * pSpill s :=
          mul_le_mul hCaseA_le hBad_le (by positivity) (by positivity)
  -- Partition `s ≥ 1` into `s ∈ Finset.Icc 1 m` and sum `pSpill s`
  have hpart :
      (Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card ≤
      ∑ s ∈ Finset.Icc 1 m,
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card := by
    have hsub : (Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)) ⊆
        (Finset.Icc 1 m).biUnion fun s =>
          Finset.univ.filter fun π : RootedPerm m d hd =>
            (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
            IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
            m - countA π.val ((cLast hd π.val).val + 1) = s := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_biUnion.mpr ⟨m - countA π.val ((cLast hd π.val).val + 1),
        Finset.mem_Icc.mpr ⟨h3, Nat.sub_le _ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsum_pSpill : ∑ s ∈ Finset.Icc 1 m, pSpill s ≤
      ((L : ℝ) * ((L : ℝ) + 3) / 2) * (r / N) + ((L : ℝ) + 1) * ρ ^ 2 / (1 - ρ) := by
    have hsplit : ∑ s ∈ Finset.Icc 1 m, pSpill s =
        (∑ s ∈ (Finset.Icc 1 m).filter (fun s => s ≤ L), ((s : ℝ) + 1) * (r / N)) +
        (∑ s ∈ (Finset.Icc 1 m).filter (fun s => ¬ s ≤ L), ρ ^ (s / (L + 1) + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun s => s ≤ L)]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => by
          dsimp only [pSpill]; rw [ite_eq_left (Finset.mem_filter.mp hs).2]
      · refine Finset.sum_congr rfl fun s hs => by
          dsimp only [pSpill]; rw [ite_eq_right (Finset.mem_filter.mp hs).2]
    rw [hsplit]
    have hlow : ∑ s ∈ (Finset.Icc 1 m).filter (fun s => s ≤ L), ((s : ℝ) + 1) * (r / N) ≤
        ((L : ℝ) * ((L : ℝ) + 3) / 2) * (r / N) := by
      have hsub : (Finset.Icc 1 m).filter (fun s => s ≤ L) ⊆ Finset.Icc 1 L := fun s hs => by
        rcases Finset.mem_filter.mp hs with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
      have hsum_Icc : ∑ s ∈ Finset.Icc 1 L, ((s : ℝ) + 1) = (L : ℝ) * ((L : ℝ) + 3) / 2 := by
        induction L with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]; push_cast; ring
      calc ∑ s ∈ (Finset.Icc 1 m).filter (fun s => s ≤ L), ((s : ℝ) + 1) * (r / N)
          ≤ ∑ s ∈ Finset.Icc 1 L, ((s : ℝ) + 1) * (r / N) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ s ∈ Finset.Icc 1 L, ((s : ℝ) + 1)) * (r / N) := (Finset.sum_mul _ _ _).symm
        _ = ((L : ℝ) * ((L : ℝ) + 3) / 2) * (r / N) := by rw [hsum_Icc]
    have hhigh : ∑ s ∈ (Finset.Icc 1 m).filter (fun s => ¬ s ≤ L), ρ ^ (s / (L + 1) + 1) ≤
        ((L : ℝ) + 1) * ρ ^ 2 / (1 - ρ) := by
      have hmaps : ∀ s ∈ (Finset.Icc 1 m).filter (fun s => ¬ s ≤ L),
          s / (L + 1) ∈ Finset.Icc 1 m := fun s hs => by
        rcases Finset.mem_filter.mp hs with ⟨hsI, hsgt⟩
        rcases Finset.mem_Icc.mp hsI with ⟨_, hsm⟩
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (by omega) (by omega), le_trans (Nat.div_le_self _ _) hsm⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ q ∈ Finset.Icc 1 m,
          ∑ s ∈ ((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter (fun s => s / (L + 1) = q),
            ρ ^ (s / (L + 1) + 1) ≤ ((L : ℝ) + 1) * ρ ^ (q + 1) := fun q _ => by
        have hconst : ∑ s ∈ ((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter
              (fun s => s / (L + 1) = q), ρ ^ (s / (L + 1) + 1) =
            ((((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter
              (fun s => s / (L + 1) = q)).card : ℝ) * ρ ^ (q + 1) := by
          rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hcard_le : (((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter
            (fun s => s / (L + 1) = q)).card ≤ L + 1 := by
          have hsub : (((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter
              (fun s => s / (L + 1) = q)) ⊆ Finset.Ico (q * (L + 1)) ((q + 1) * (L + 1)) := by
            intro s hs
            have hdiv := (Finset.mem_filter.mp hs).2
            have h1 : q * (L + 1) ≤ s := by
              rw [← hdiv, mul_comm]; exact Nat.mul_div_le s (L + 1)
            have h2 : s < (q + 1) * (L + 1) := by
              have := Nat.lt_div_mul_add (a := s) (b := L + 1) (by omega)
              rw [hdiv] at this; linarith
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          calc _ ≤ (Finset.Ico (q * (L + 1)) ((q + 1) * (L + 1))).card := Finset.card_le_card hsub
            _ = (q + 1) * (L + 1) - q * (L + 1) := Nat.card_Ico _ _
            _ = L + 1 := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg hρ_nn _)
      have hgeom : ∑ q ∈ Finset.Icc 1 m, ρ ^ (q + 1) ≤ ρ ^ 2 / (1 - ρ) := by
        have hsum_eq : ∑ q ∈ Finset.Icc 1 m, ρ ^ (q + 1) = ρ ^ 2 * ∑ j ∈ Finset.range m, ρ ^ j := by
          rw [Finset.mul_sum]; symm
          refine Finset.sum_bij (fun j _ => j + 1)
            (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun q hq => ⟨q - 1,
              Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hq with ⟨h1, h2⟩; omega),
              by rcases Finset.mem_Icc.mp hq with ⟨h1, _⟩; omega⟩)
            (fun j _ => by rw [← pow_add, show 2 + j = j + 1 + 1 by omega])
        rw [hsum_eq, geom_sum_eq (ne_of_lt hρ_lt1)]
        have h1 : (ρ ^ m - 1) / (ρ - 1) = (1 - ρ ^ m) / (1 - ρ) := by
          field_simp [show ρ - 1 ≠ 0 by linarith, h1ρ_pos.ne']; ring
        rw [h1]
        have hle1 : (1 - ρ ^ m) / (1 - ρ) ≤ 1 / (1 - ρ) :=
          div_le_div_of_nonneg_right
            (by have : 0 ≤ ρ ^ m := pow_nonneg hρ_nn m; linarith) h1ρ_pos.le
        have hmul := mul_le_mul_of_nonneg_left hle1 (sq_nonneg ρ)
        rw [mul_one_div] at hmul; exact hmul
      calc ∑ q ∈ Finset.Icc 1 m,
            ∑ s ∈ ((Finset.Icc 1 m).filter fun s => ¬ s ≤ L).filter (fun s => s / (L + 1) = q),
              ρ ^ (s / (L + 1) + 1)
          ≤ ∑ q ∈ Finset.Icc 1 m, ((L : ℝ) + 1) * ρ ^ (q + 1) := Finset.sum_le_sum hfib
        _ = ((L : ℝ) + 1) * ∑ q ∈ Finset.Icc 1 m, ρ ^ (q + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((L : ℝ) + 1) * (ρ ^ 2 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ((L : ℝ) + 1) * ρ ^ 2 / (1 - ρ) := by ring
    linarith
  have hpart_R :
      ((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 m,
        ((Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ) := by exact_mod_cast hpart
  calc ((Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ)
      ≤ (∑ s ∈ Finset.Icc 1 m,
          ((Finset.univ.filter fun π : RootedPerm m d hd =>
            (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
            IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
            m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ)) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) :=
        div_le_div_of_nonneg_right hpart_R (by positivity)
    _ = ∑ s ∈ Finset.Icc 1 m,
        ((Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ s ∈ Finset.Icc 1 m, (1 / ((m + d : ℕ) : ℝ)) * pSpill s := Finset.sum_le_sum hslice
    _ = (1 / ((m + d : ℕ) : ℝ)) * ∑ s ∈ Finset.Icc 1 m, pSpill s := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / ((m + d : ℕ) : ℝ)) *
          (((L : ℝ) * ((L : ℝ) + 3) / 2) * (r / N) + ((L : ℝ) + 1) * ρ ^ 2 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hsum_pSpill (by positivity)

end GiantStepGeneralBounds

end Rwd
