/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.UniqueCut
public import Rwd.TwoThirds.ProtectedCorner
public import Rwd.TwoThirds.Assembly
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Thirds Tail Estimates: Flagged Flanks, Empty-Gap Tails, and Size-Bias Coupling

This module formalizes three core probabilistic and combinatorial ingredients needed to assemble
the unconditional `O(n^(-2/3) (1 + log n)^3)` bound from `Rwd.UniqueCut`, `Rwd.ProtectedCorner`,
and `Rwd.TwoThirdsAssembly`:

1. **Flagged-flank `O(h / n)` bound (`card_flaggedIncomingCorner_le`,
   `card_flaggedOutgoingCorner_le`, `card_flaggedFlank_le`)**: for any general-position closed
   step list `s : StepList (m + 1)` (`m ≥ 2`) and deterministic flagged subset `F`, the fraction
   of permutations admitting a simple walk with an incoming or outgoing flagged flank `u ∈ F`
   adjacent to a step `z` with `-z ∈ cone°(u, v)` is at most `4 |F| / m`. The proof reduces
   outgoing flanks to incoming flanks via `reversePerm` and applies
   `Rwd.StepList.card_goodCut_le_two` directly (covering both supporting and nonsupporting cuts).
2. **Empty-gap stars-and-bars tail bound (`card_weakComp_many_zeros_le`,
   `weakComp_many_zeros_prob_le_inv_sq`)**: in a uniform weak composition of `n - k` into `k`
   nonnegative parts, the probability that at least `j` parts vanish is at most
   `C(k, j) * ((k - 1) / (n - 1))^j`, which is at most `1 / n^2` whenever
   `j ≥ ⌈6 k^2 / n + 6 (1 + log n)⌉`.
3. **Captured nonempty-word obstruction and size-bias 2-swap coupling
   (`not_isSimpleWalk_of_captured_nonempty_between`, `prob_zero_hits_le_exp`)**: a captured
   nonempty word placed between its capturing flanks forces a self-intersection, and for any
   adjacent-pair hit predicate on `Equiv.Perm (Fin k)` (`k ≥ 4`) with mean hit count `D`,
   the probability of zero hits is at most `exp(-D / 8)` via a 2-swap size-bias coupling on the
   Laplace transform `L(s) = E[exp(-s X)]`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Flagged-flank `O(h / n)` bound via `UniqueCut` -/

namespace StepList

/-- A permutation `π` has a *flagged incoming corner* at `u` if `s.IsSimpleWalk π` and, at the
unique cyclic position `p` with `π p = u`, the predecessor `z = π (p - 1)` and successor
`v = π (p + 1)` satisfy `-z ∈ cone°(u, v)`. -/
def IsFlaggedIncomingCorner {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) : Prop :=
  s.IsSimpleWalk π ∧
    ∃ p : Fin (m + 1), π p = u ∧
      InOpenCone (s.steps (π (p - 1))) (s.steps u) (s.steps (π (p + 1)))

/-- A permutation `π` has a *flagged outgoing corner* at `v` if `s.IsSimpleWalk π` and, at the
unique cyclic position `p` with `π p = v`, the predecessor `u = π (p - 1)` and successor
`z = π (p + 1)` satisfy `-z ∈ cone°(u, v)`. -/
def IsFlaggedOutgoingCorner {m : ℕ} [NeZero m] (s : StepList (m + 1)) (v : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) : Prop :=
  s.IsSimpleWalk π ∧
    ∃ p : Fin (m + 1), π p = v ∧
      InOpenCone (s.steps (π (p + 1))) (s.steps (π (p - 1))) (s.steps v)

private lemma inOpenCone_comm {z u v : Plane} (h : InOpenCone z u v) : InOpenCone z v u := by
  rcases h with ⟨a, b, ha, hb, heq⟩
  refine ⟨b, a, hb, ha, ?_⟩
  rw [heq]
  abel

private lemma cyclicShift_pow_apply {n : ℕ} [NeZero n] (d : ℕ) (i : Fin n) :
    ((cyclicShift n) ^ d) i = i + Fin.ofNat n d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
    have h1 : Fin.ofNat n (d + 1) = Fin.ofNat n d + 1 := by
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add]
    rw [h1]
    abel

private lemma isFlaggedIncomingCorner_comp_addRight {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)) :
    s.IsFlaggedIncomingCorner u (π * Equiv.addRight q) ↔ s.IsFlaggedIncomingCorner u π := by
  have hpow : π * Equiv.addRight q = π * (cyclicShift (m + 1)) ^ q.val := by
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight,
      cyclicShift_pow_apply]
    have hq : Fin.ofNat (m + 1) q.val = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
    rw [hq]
  have hsimp : s.IsSimpleWalk (π * Equiv.addRight q) ↔ s.IsSimpleWalk π := by
    rw [hpow]
    exact s.isSimpleWalk_comp_dihedral π
      (Subgroup.pow_mem (dihedralSubgroup (m + 1)) (cyclicShift_mem_dihedralSubgroup (m + 1)) _)
  constructor
  · rintro ⟨hs, p, hp, hcone⟩
    refine ⟨hsimp.mp hs, p + q, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Equiv.coe_addRight] using hp
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight] at hcone
      have h1 : p - 1 + q = p + q - 1 := by abel
      have h2 : p + 1 + q = p + q + 1 := by abel
      rwa [h1, h2] at hcone
  · rintro ⟨hs, p, hp, hcone⟩
    refine ⟨hsimp.mpr hs, p - q, ?_, ?_⟩
    · simp [Equiv.Perm.coe_mul, Equiv.coe_addRight, hp]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight]
      have h1 : p - q - 1 + q = p - 1 := by abel
      have h2 : p - q + 1 + q = p + 1 := by abel
      rwa [h1, h2]

private lemma fin_rev_add_one {n : ℕ} [NeZero n] (p : Fin n) :
    Fin.rev (p + 1) = Fin.rev p - 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases h1 : n = 1
  · subst h1; exact Subsingleton.elim _ _
  · have hn2 : 2 ≤ n := by omega
    have h1val : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    have hrev : ∀ x : Fin n, (Fin.rev x).val = n - 1 - x.val := fun x => by
      have := Fin.val_rev x; omega
    apply Fin.ext
    rw [hrev, Fin.val_add, Fin.val_sub, h1val, hrev]
    by_cases hp : p.val + 1 < n
    · rw [Nat.mod_eq_of_lt hp]
      have hge : 1 ≤ n - 1 - p.val := by omega
      have hmod : (n - 1 + (n - 1 - p.val)) % n = n - 1 - p.val - 1 := by
        have : n - 1 + (n - 1 - p.val) = n + (n - 1 - p.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · have hp_eq : p.val = n - 1 := by omega
      rw [hp_eq, Nat.sub_add_cancel hn, Nat.mod_self, Nat.sub_self, add_zero,
        Nat.mod_eq_of_lt (by omega)]
      omega

private lemma fin_rev_sub_one {n : ℕ} [NeZero n] (p : Fin n) :
    Fin.rev (p - 1) = Fin.rev p + 1 := by
  have h := fin_rev_add_one (p - 1)
  rw [sub_add_cancel] at h
  rw [h, sub_add_cancel]

private lemma isFlaggedOutgoingCorner_iff_incoming_rev {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (v : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    s.IsFlaggedOutgoingCorner v π ↔ s.IsFlaggedIncomingCorner v (π * reversePerm (m + 1)) := by
  have hsimp : s.IsSimpleWalk (π * reversePerm (m + 1)) ↔ s.IsSimpleWalk π :=
    s.isSimpleWalk_comp_reversePerm π
  constructor
  · rintro ⟨hs, p, hp, hcone⟩
    refine ⟨hsimp.mpr hs, Fin.rev p, ?_, ?_⟩
    · simp [Equiv.Perm.coe_mul, reversePerm_apply, hp]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, reversePerm_apply]
      have h1 : Fin.rev (Fin.rev p - 1) = p + 1 := by
        rw [← fin_rev_add_one, Fin.rev_rev]
      have h2 : Fin.rev (Fin.rev p + 1) = p - 1 := by
        rw [← fin_rev_sub_one, Fin.rev_rev]
      rw [h1, h2]
      exact inOpenCone_comm hcone
  · rintro ⟨hs, q, hq, hcone⟩
    refine ⟨hsimp.mp hs, Fin.rev q, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, reversePerm_apply] using hq
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, reversePerm_apply] at hcone
      have h1 : Fin.rev (q - 1) = Fin.rev q + 1 := fin_rev_sub_one q
      have h2 : Fin.rev (q + 1) = Fin.rev q - 1 := fin_rev_add_one q
      rw [h1, h2] at hcone
      exact inOpenCone_comm hcone

private def remEquivOfZero {m : ℕ} [NeZero m] {u : Fin (m + 1)}
    (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = u) (k : Fin m) :
    Fin m ≃ {i : Fin (m + 1) // i ≠ u} where
  toFun j := ⟨π (j - k).succ, fun heq =>
    Fin.succ_ne_zero _ (π.injective (heq.trans h0.symm))⟩
  invFun x :=
    (π.symm x.val).pred (fun hp0 =>
      x.property ((Equiv.apply_symm_apply π x.val).symm.trans (by rw [hp0, h0]))) + k
  left_inv j := by
    simp only [Equiv.symm_apply_apply, Fin.pred_succ, sub_add_cancel]
  right_inv x := by
    ext
    simp only [add_sub_cancel_right, Fin.succ_pred, Equiv.apply_symm_apply]

private lemma insertStepPerm_remEquivOfZero {m : ℕ} [NeZero m] {u : Fin (m + 1)}
    (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = u) (k : Fin m) :
    insertStepPerm u (remEquivOfZero π h0 k) k = π := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [insertStepPerm_zero, h0]
  · intro j
    rw [insertStepPerm_succ]
    simp [remEquivOfZero]

open Classical in
/-- **Single-flank incoming bound**: under `HasDistinctCutAbscissas u` (in particular, under
`IsGeneralPosition`), at most `2 * (m + 1)! / m` permutations of `Fin (m + 1)` (`m ≥ 2`) admit
a simple walk with a flagged incoming corner at `u`. -/
theorem card_flaggedIncomingCorner_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsFlaggedIncomingCorner u π).card : ℝ) ≤
      2 * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ) := by
  let S₀ : Finset (Equiv.Perm (Fin (m + 1))) :=
    Finset.univ.filter fun π => π 0 = u ∧ s.IsFlaggedIncomingCorner u π
  let S : Finset (Equiv.Perm (Fin (m + 1))) :=
    Finset.univ.filter fun π => s.IsFlaggedIncomingCorner u π
  -- Step 1: `|S| = (m + 1) * |S₀|` by cyclic shifting `u` to position `0`.
  have hcard_S : S.card = (m + 1) * S₀.card := by
    have hbij : S.card = (S₀ ×ˢ (Finset.univ : Finset (Fin (m + 1)))).card := by
      refine Finset.card_bij (fun π _ => (π * Equiv.addRight (π.symm u), π.symm u)) ?_ ?_ ?_
      · intro π hπ
        have hinc : s.IsFlaggedIncomingCorner u π := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · simp [Equiv.Perm.coe_mul, Equiv.coe_addRight]
        · exact (s.isFlaggedIncomingCorner_comp_addRight u π (π.symm u)).mpr hinc
      · intro π₁ _ π₂ _ h
        have h1 : π₁ * Equiv.addRight (π₁.symm u) = π₂ * Equiv.addRight (π₂.symm u) :=
          congrArg Prod.fst h
        have h2 : π₁.symm u = π₂.symm u := congrArg Prod.snd h
        rw [h2] at h1
        exact mul_right_cancel h1
      · rintro ⟨π₀, q⟩ hpq
        rcases Finset.mem_product.mp hpq with ⟨hπ₀, _⟩
        rcases (Finset.mem_filter.mp hπ₀).2 with ⟨h0, hinc₀⟩
        refine ⟨π₀ * Equiv.addRight (-q), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (s.isFlaggedIncomingCorner_comp_addRight u π₀ (-q)).mpr hinc₀
        · have hsymm : (π₀ * Equiv.addRight (-q)).symm u = q := by
            have happly : (π₀ * Equiv.addRight (-q)) q = u := by
              simp [Equiv.Perm.coe_mul, Equiv.coe_addRight, h0]
            exact (Equiv.symm_apply_eq _).mpr happly.symm
          refine Prod.ext ?_ hsymm
          rw [hsymm]
          ext i
          simp [Equiv.Perm.coe_mul, Equiv.coe_addRight]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Step 2: Double-count pairs `(r, k)` with `IsGoodCut s u r k`.
  let G : Finset ((Fin m ≃ {i : Fin (m + 1) // i ≠ u}) × Fin m) :=
    Finset.univ.filter fun rk => s.IsGoodCut u rk.1 rk.2
  have hdouble : m * S₀.card ≤ G.card := by
    have hattach : (S₀.attach ×ˢ (Finset.univ : Finset (Fin m))).card ≤ G.card := by
      refine Finset.card_le_card_of_injOn
        (fun pk =>
          let h0 : pk.1.val 0 = u := (Finset.mem_filter.mp pk.1.property).2.1
          (remEquivOfZero pk.1.val h0 pk.2, pk.2)) ?_ ?_
      · rintro ⟨⟨π, hπ⟩, k⟩ _
        rcases (Finset.mem_filter.mp hπ).2 with ⟨h0, hs, p, hp, hcone⟩
        have hp0 : p = 0 := π.injective (hp.trans h0.symm)
        subst hp0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rwa [insertStepPerm_remEquivOfZero π h0 k]
        · have hpred : (remEquivOfZero π h0 k (k - 1)).val = π (0 - 1) := by
            simp only [remEquivOfZero, Equiv.coe_fn_mk, sub_sub_cancel_left]
            congr 1
            apply Fin.ext
            rw [Fin.val_succ, zero_sub]
            have h1 : ((-1 : Fin m).val) = m - 1 := by
              rw [Fin.val_neg']
              have h1m : (1 : Fin m).val = 1 := by
                change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [h1m, Nat.mod_eq_of_lt (by omega)]
            have h2 : ((-1 : Fin (m + 1)).val) = m := by
              rw [Fin.val_neg']
              have h1m : (1 : Fin (m + 1)).val = 1 := by
                change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [h1m, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
          have hsucc : (remEquivOfZero π h0 k k).val = π (0 + 1) := by
            simp only [remEquivOfZero, Equiv.coe_fn_mk, sub_self]
            congr 1
            apply Fin.ext
            change 1 = (0 + 1 % (m + 1)) % (m + 1)
            rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
          rw [hpred, hsucc]
          exact hcone
      · rintro ⟨⟨π₁, hπ₁⟩, k₁⟩ _ ⟨⟨π₂, hπ₂⟩, k₂⟩ _ heq
        have hk : k₁ = k₂ := congrArg Prod.snd heq
        subst hk
        have hr : remEquivOfZero π₁ (Finset.mem_filter.mp hπ₁).2.1 k₁ =
            remEquivOfZero π₂ (Finset.mem_filter.mp hπ₂).2.1 k₁ := congrArg Prod.fst heq
        have hπ : π₁ = π₂ := by
          rw [← insertStepPerm_remEquivOfZero π₁ (Finset.mem_filter.mp hπ₁).2.1 k₁,
            ← insertStepPerm_remEquivOfZero π₂ (Finset.mem_filter.mp hπ₂).2.1 k₁, hr]
        exact Prod.ext (Subtype.ext hπ) rfl
    rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_fin,
      mul_comm] at hattach
    exact hattach
  -- Step 3: Upper-bound `G.card ≤ 2 * m!` via `card_goodCut_le_two`.
  have hG_le : G.card ≤ 2 * m.factorial := by
    have hsum : G.card = ∑ r : Fin m ≃ {i : Fin (m + 1) // i ≠ u},
        (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k).card := by
      have h1 : G.card = ∑ r : Fin m ≃ {i : Fin (m + 1) // i ≠ u},
          ∑ k : Fin m, if s.IsGoodCut u r k then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hcard_r : Fintype.card (Fin m ≃ {i : Fin (m + 1) // i ≠ u}) = m.factorial := by
      have hcard_sub : Fintype.card {i : Fin (m + 1) // i ≠ u} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        omega
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sub])),
        Fintype.card_fin]
    calc ∑ r : Fin m ≃ {i : Fin (m + 1) // i ≠ u},
            (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k).card
        ≤ ∑ _r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}, 2 :=
          Finset.sum_le_sum fun r _ => s.card_goodCut_le_two hm hgp r
      _ = 2 * m.factorial := by
          rw [Finset.sum_const, Finset.card_univ, hcard_r, smul_eq_mul, mul_comm]
  -- Step 4: Combine `|S| = (m + 1) * |S₀|` and `m * |S₀| ≤ 2 * m!`.
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hS₀_le : (m : ℝ) * (S₀.card : ℝ) ≤ 2 * (m.factorial : ℝ) := by
    exact_mod_cast le_trans hdouble hG_le
  change (S.card : ℝ) ≤ 2 * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ)
  rw [hcard_S]
  push_cast
  rw [le_div_iff₀ hm_pos, Nat.factorial_succ]
  push_cast
  nlinarith

open Classical in
/-- **Single-flank outgoing bound**: under `HasDistinctCutAbscissas v` (in particular, under
`IsGeneralPosition`), at most `2 * (m + 1)! / m` permutations of `Fin (m + 1)` (`m ≥ 2`) admit
a simple walk with a flagged outgoing corner at `v`. -/
theorem card_flaggedOutgoingCorner_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {v : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas v) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsFlaggedOutgoingCorner v π).card : ℝ) ≤
      2 * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ) := by
  have hbij :
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsFlaggedOutgoingCorner v π).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsFlaggedIncomingCorner v π).card := by
    refine Finset.card_bij (fun π _ => π * reversePerm (m + 1)) ?_ ?_ ?_
    · intro π hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (s.isFlaggedOutgoingCorner_iff_incoming_rev v π).mp (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * (reversePerm (m + 1))⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [s.isFlaggedOutgoingCorner_iff_incoming_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact (Finset.mem_filter.mp hσ).2
      · rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [hbij]
  exact s.card_flaggedIncomingCorner_le hm hgp

open Classical in
/-- **Flagged-flank `O(h / n)` bound**: for any deterministic flagged subset
`F : Finset (Fin (m + 1))` on a general-position closed step list `s : StepList (m + 1)` (`m ≥ 2`),
the number of permutations with an incoming or outgoing flagged corner at some `u ∈ F` is at most
`4 * |F| * (m + 1)! / m`. -/
theorem card_flaggedFlank_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} (hgp : s.IsGeneralPosition) (F : Finset (Fin (m + 1))) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      ∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π).card : ℝ) ≤
      4 * (F.card : ℝ) * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ) := by
  have hsub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        ∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π) ⊆
      F.biUnion fun u =>
        (Finset.univ.filter fun π => s.IsFlaggedIncomingCorner u π) ∪
        (Finset.univ.filter fun π => s.IsFlaggedOutgoingCorner u π) := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨u, huF, hinc | hout⟩
    · exact Finset.mem_biUnion.mpr ⟨u, huF,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨u, huF,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩)⟩
  have hcard :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        ∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π).card : ℝ) ≤
      ∑ u ∈ F,
        (((Finset.univ.filter fun π => s.IsFlaggedIncomingCorner u π).card : ℝ) +
         ((Finset.univ.filter fun π => s.IsFlaggedOutgoingCorner u π).card : ℝ)) := by
    have hnat :
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          ∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π).card ≤
        ∑ u ∈ F,
          ((Finset.univ.filter fun π => s.IsFlaggedIncomingCorner u π).card +
           (Finset.univ.filter fun π => s.IsFlaggedOutgoingCorner u π).card) := by
      refine le_trans (Finset.card_le_card hsub) ?_
      refine le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum fun u _ => Finset.card_union_le _ _
    exact_mod_cast hnat
  refine le_trans hcard ?_
  calc ∑ u ∈ F,
          (((Finset.univ.filter fun π => s.IsFlaggedIncomingCorner u π).card : ℝ) +
           ((Finset.univ.filter fun π => s.IsFlaggedOutgoingCorner u π).card : ℝ))
      ≤ ∑ _u ∈ F,
          (2 * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ) +
           2 * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum fun u _ => add_le_add
          (s.card_flaggedIncomingCorner_le hm (hgp.hasDistinctCutAbscissas u))
          (s.card_flaggedOutgoingCorner_le hm (hgp.hasDistinctCutAbscissas u))
    _ = 4 * (F.card : ℝ) * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end StepList

/-! ### Section 2: Stars-and-bars empty-gap tail bound -/

/-- The finite set of weak compositions of `N` into `k` nonnegative parts. -/
def weakComp (k N : ℕ) : Finset (Fin k → Fin (N + 1)) :=
  Finset.univ.filter fun c => ∑ i : Fin k, (c i).val = N

/-- The number of zero parts in a weak composition `c`. -/
def zeroCount {k N : ℕ} (c : Fin k → Fin (N + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (c i).val = 0).card

private lemma sum_choose_hockey (k N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), Nat.choose (a + k) k = Nat.choose (N + k + 1) (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + k = N + k + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (N + k + 1) k).symm

/-- Exact stars-and-bars count: `|weakComp k N| = C(N + k - 1, k - 1)` for `k ≥ 1`. -/
theorem card_weakComp {k N : ℕ} (hk : 1 ≤ k) :
    (weakComp k N).card = Nat.choose (N + k - 1) (k - 1) := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      have huniq : weakComp 1 N = {fun _ => ⟨N, Nat.lt_succ_self N⟩} := by
        ext c
        simp only [weakComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · intro hc
          ext i
          fin_cases i
          exact hc
        · intro hc; rw [hc]
      rw [huniq, Finset.card_singleton]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpart :
          (weakComp (k + 1) N).card =
            ∑ a ∈ Finset.range (N + 1), (weakComp k (N - a)).card := by
        have hbi :
            weakComp (k + 1) N =
              (Finset.range (N + 1)).biUnion fun a =>
                (weakComp (k + 1) N).filter fun c => (c 0).val = a := by
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hc
            refine ⟨(c 0).val, (c 0).isLt, hc, rfl⟩
          · rintro ⟨_, _, hc, _⟩; exact hc
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ)
            (fun a => (weakComp (k + 1) N).filter fun c => (c 0).val = a) := by
          intro a _ b _ hab
          exact Finset.disjoint_left.mpr fun c hca hcb =>
            hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2)
        rw [hbi, Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        refine Finset.card_bij
          (fun c hc => fun j : Fin k =>
            ⟨(c j.succ).val, by
              have hsum : ∑ i : Fin (k + 1), (c i).val = N :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
              have h0 : (c 0).val = a := (Finset.mem_filter.mp hc).2
              rw [Fin.sum_univ_succ, h0] at hsum
              have hle : (c j.succ).val ≤ ∑ i : Fin k, (c i.succ).val :=
                Finset.single_le_sum (f := fun i : Fin k => (c i.succ).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega⟩) ?_ ?_ ?_
        · intro c hc
          have hsum : ∑ i : Fin (k + 1), (c i).val = N :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have h0 : (c 0).val = a := (Finset.mem_filter.mp hc).2
          rw [Fin.sum_univ_succ, h0] at hsum
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change ∑ j : Fin k, (c j.succ).val = N - a
          omega
        · intro c₁ hc₁ c₂ hc₂ heq
          have h01 : (c₁ 0).val = a := (Finset.mem_filter.mp hc₁).2
          have h02 : (c₂ 0).val = a := (Finset.mem_filter.mp hc₂).2
          ext i
          refine Fin.cases ?_ ?_ i
          · rw [h01, h02]
          · intro j
            have hj := congrArg Fin.val (congrFun heq j)
            exact hj
        · intro d hd
          have hdsum : ∑ i : Fin k, (d i).val = N - a := (Finset.mem_filter.mp hd).2
          let c : Fin (k + 1) → Fin (N + 1) :=
            Fin.cases ⟨a, by omega⟩ (fun j => ⟨(d j).val, by have := (d j).isLt; omega⟩)
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
          · rw [Fin.sum_univ_succ]
            change a + ∑ j : Fin k, (d j).val = N
            omega
          · ext j; rfl
      rw [hpart]
      have hrew :
          ∑ a ∈ Finset.range (N + 1), (weakComp k (N - a)).card =
            ∑ b ∈ Finset.range (N + 1), Nat.choose (b + (k - 1)) (k - 1) := by
        refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_range] at ha₁ ha₂; omega
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨N - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro a _; rw [ih hk1]
          have : N - a + k - 1 = N - a + (k - 1) := by omega
          rw [this]
      rw [hrew, sum_choose_hockey]
      congr 1 <;> omega

/-- Number of weak compositions of `N` into `k` parts that vanish on a specified `j`-subset
`S ⊆ Fin k` (`j < k`) is `C(N + k - 1 - j, k - 1 - j)`. -/
private lemma card_weakComp_zero_on {k N : ℕ} (S : Finset (Fin k)) (hS : S.card < k) :
    ((weakComp k N).filter fun c => ∀ i ∈ S, (c i).val = 0).card =
      Nat.choose (N + k - 1 - S.card) (k - 1 - S.card) := by
  let r : ℕ := k - S.card
  have hr1 : 1 ≤ r := by omega
  have hcard_compl : (Sᶜ : Finset (Fin k)).card = r := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e : Fin r ≃ {i : Fin k // i ∉ S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      have : Fintype.card {i : Fin k // i ∉ S} = (Sᶜ : Finset (Fin k)).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext i; simp
      rw [this, hcard_compl])
  have hbij :
      ((weakComp k N).filter fun c => ∀ i ∈ S, (c i).val = 0).card = (weakComp r N).card := by
    refine Finset.card_bij (fun c _ => fun j : Fin r => c (e j).val) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcw, hzero⟩
      have hsum : ∑ i : Fin k, (c i).val = N := (Finset.mem_filter.mp hcw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsplit : ∑ i : Fin k, (c i).val =
          ∑ i ∈ S, (c i).val + ∑ i ∈ Sᶜ, (c i).val := (Finset.sum_add_sum_compl S _).symm
      have hS0 : ∑ i ∈ S, (c i).val = 0 := Finset.sum_eq_zero fun i hi => hzero i hi
      rw [hS0, zero_add] at hsplit
      have hbij_sum : ∑ j : Fin r, (c (e j).val).val = ∑ i ∈ Sᶜ, (c i).val := by
        refine Finset.sum_bij (fun j _ => (e j).val) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_compl.mpr (e j).property
        · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
        · intro i hi
          exact ⟨e.symm ⟨i, Finset.mem_compl.mp hi⟩, Finset.mem_univ _,
            congrArg Subtype.val (e.apply_symm_apply _)⟩
        · intro _ _; rfl
      change ∑ j : Fin r, (c (e j).val).val = N
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have hz₁ := (Finset.mem_filter.mp hc₁).2
      have hz₂ := (Finset.mem_filter.mp hc₂).2
      ext i
      by_cases hi : i ∈ S
      · rw [hz₁ i hi, hz₂ i hi]
      · have h := congrFun heq (e.symm ⟨i, hi⟩)
        simpa using congrArg Fin.val h
    · intro d hd
      have hdsum : ∑ j : Fin r, (d j).val = N := (Finset.mem_filter.mp hd).2
      let c : Fin k → Fin (N + 1) := fun i =>
        if hi : i ∈ S then ⟨0, Nat.zero_lt_succ N⟩ else d (e.symm ⟨i, hi⟩)
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · have hsplit : ∑ i : Fin k, (c i).val =
            ∑ i ∈ S, (c i).val + ∑ i ∈ Sᶜ, (c i).val := (Finset.sum_add_sum_compl S _).symm
        have hS0 : ∑ i ∈ S, (c i).val = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [c, hi]
        have hSc : ∑ j : Fin r, (d j).val = ∑ i ∈ Sᶜ, (c i).val := by
          refine Finset.sum_bij (fun j _ => (e j).val) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_compl.mpr (e j).property
          · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
          · intro i hi
            exact ⟨e.symm ⟨i, Finset.mem_compl.mp hi⟩, Finset.mem_univ _,
              congrArg Subtype.val (e.apply_symm_apply _)⟩
          · intro j _; simp [c, (e j).property]
        rw [hsplit, hS0, zero_add, ← hSc, hdsum]
      · intro i hi; simp [c, hi]
      · ext j; simp [c, (e j).property]
  rw [hbij, card_weakComp hr1]
  congr 1 <;> omega

/-- **Stars-and-bars empty-gap upper bound**: for `1 ≤ k`, `1 ≤ N`, and `j < k`, the number of
weak compositions of `N` into `k` parts with at least `j` zeros is at most
`C(k, j) * C(N + k - 1 - j, k - 1 - j)`. -/
theorem card_weakComp_many_zeros_le {k N j : ℕ} (hj : j < k) :
    ((weakComp k N).filter fun c => j ≤ zeroCount c).card ≤
      Nat.choose k j * Nat.choose (N + k - 1 - j) (k - 1 - j) := by
  have hsub :
      ((weakComp k N).filter fun c => j ≤ zeroCount c) ⊆
      (Finset.powersetCard j (Finset.univ : Finset (Fin k))).biUnion fun S =>
        (weakComp k N).filter fun c => ∀ i ∈ S, (c i).val = 0 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcw, hjc⟩
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hjc
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
      Finset.mem_filter.mpr ⟨hcw, fun i hi => (Finset.mem_filter.mp (hSsub hi)).2⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  refine le_of_eq ?_
  calc ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin k)),
          ((weakComp k N).filter fun c => ∀ i ∈ S, (c i).val = 0).card
      = ∑ _S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin k)),
          Nat.choose (N + k - 1 - j) (k - 1 - j) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
        rw [card_weakComp_zero_on S (by omega), hScard]
    _ = Nat.choose k j * Nat.choose (N + k - 1 - j) (k - 1 - j) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

private lemma succ_mul_choose_eq_succ (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
      rw [Nat.choose_succ_succ n k] at h2 ⊢
      linarith

private lemma choose_ratio_le_pow {n k j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hj : j < k) :
    (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ) ≤
      (((k : ℝ) - 1) / ((n : ℝ) - 1)) ^ j := by
  induction j with
  | zero =>
    have hpos : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    simp [div_self hpos.ne']
  | succ j ih =>
    have hj' : j < k := by omega
    have hih := ih hj'
    have hstep :
        (Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) : ℝ) /
          (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) ≤
        ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
      have hmul_nat :
          (n - 1 - j) * Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) =
            (k - 1 - j) * Nat.choose (n - 1 - j) (k - 1 - j) := by
        have h1 : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
        have h2 : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
        rw [h1, h2]
        exact succ_mul_choose_eq_succ (n - 1 - (j + 1)) (k - 1 - (j + 1))
      have hmul :
          ((n - 1 - j : ℕ) : ℝ) * (Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) : ℝ) =
            ((k - 1 - j : ℕ) : ℝ) * (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) := by
        exact_mod_cast hmul_nat
      have hc_pos : (0 : ℝ) < (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hden_pos : (0 : ℝ) < ((n - 1 - j : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - 1 - j by omega)
      have hdiv_eq :
          (Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) : ℝ) /
            (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) =
          ((k - 1 - j : ℕ) : ℝ) / ((n - 1 - j : ℕ) : ℝ) := by
        rw [div_eq_div_iff hc_pos.ne' hden_pos.ne']
        linarith
      rw [hdiv_eq]
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      rw [div_le_div_iff₀ hden_pos hn1_pos]
      have hcast1 : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hcast2 : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast1, hcast2]
      have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hc_pos : (0 : ℝ) < (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hsplit :
        (Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) : ℝ) /
          (Nat.choose (n - 1) (k - 1) : ℝ) =
        ((Nat.choose (n - 1 - (j + 1)) (k - 1 - (j + 1)) : ℝ) /
          (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ)) *
        ((Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) /
          (Nat.choose (n - 1) (k - 1) : ℝ)) := by
      field_simp [hc_pos.ne']
    rw [hsplit, pow_succ']
    exact mul_le_mul hstep hih (by positivity) (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact div_nonneg (by linarith) (by linarith))

/-- **Explicit `1 / n^2` empty-gap tail bound**: for `n ≥ 3`, `1 ≤ k < n`, and
`j ≥ ⌈6 k^2 / n + 6 (1 + log n)⌉`, the fraction of weak compositions of `n - k` into `k` parts
with at least `j` zeros is at most `1 / n^2`. -/
theorem weakComp_many_zeros_prob_le_inv_sq {n k j : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (hj_ge : 6 * (k : ℝ) ^ 2 / (n : ℝ) + 6 * (1 + Real.log (n : ℝ)) ≤ (j : ℝ)) :
    (((weakComp k (n - k)).filter fun c => j ≤ zeroCount c).card : ℝ) /
      ((weakComp k (n - k)).card : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
  have hN1 : 1 ≤ n - k := by omega
  have hcard_wc : (weakComp k (n - k)).card = Nat.choose (n - 1) (k - 1) := by
    rw [card_weakComp hk, show n - k + k - 1 = n - 1 by omega]
  by_cases hjk : k ≤ j
  · have hempty : ((weakComp k (n - k)).filter fun c => j ≤ zeroCount c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc
      have hsum : ∑ i : Fin k, (c i).val = n - k := (Finset.mem_filter.mp hc).2
      intro hjc
      have hcard_all : (Finset.univ.filter fun i : Fin k => (c i).val = 0).card = k := by
        refine le_antisymm ?_ (le_trans hjk hjc)
        exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
      have hall : ∀ i : Fin k, (c i).val = 0 := by
        have heq : Finset.univ.filter (fun i : Fin k => (c i).val = 0) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [hcard_all, Finset.card_univ, Fintype.card_fin])
        intro i
        have hi : i ∈ Finset.univ.filter (fun i : Fin k => (c i).val = 0) :=
          heq.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hsum0 : ∑ i : Fin k, (c i).val = 0 := Finset.sum_eq_zero fun i _ => hall i
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hjk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have hnn : 0 ≤ 6 * (k : ℝ) ^ 2 / (n : ℝ) := by positivity
      linarith
    have hden_pos : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hstep1 :
        (((weakComp k (n - k)).filter fun c => j ≤ zeroCount c).card : ℝ) /
          ((weakComp k (n - k)).card : ℝ) ≤
        (Nat.choose k j : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ^ j := by
      rw [hcard_wc]
      have hle := card_weakComp_many_zeros_le (N := n - k) hjk
      rw [show n - k + k - 1 - j = n - 1 - j by omega] at hle
      calc (((weakComp k (n - k)).filter fun c => j ≤ zeroCount c).card : ℝ) /
              (Nat.choose (n - 1) (k - 1) : ℝ)
          ≤ ((Nat.choose k j : ℝ) * (Nat.choose (n - 1 - j) (k - 1 - j) : ℝ)) /
              (Nat.choose (n - 1) (k - 1) : ℝ) := by
            gcongr; exact_mod_cast hle
        _ = (Nat.choose k j : ℝ) *
              ((Nat.choose (n - 1 - j) (k - 1 - j) : ℝ) / (Nat.choose (n - 1) (k - 1) : ℝ)) := by
            ring
        _ ≤ (Nat.choose k j : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ^ j := by
            gcongr
            exact choose_ratio_le_pow hk hkn hjk
    have hchoose_le : (Nat.choose k j : ℝ) ≤ (k : ℝ) ^ j / (j.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      rw [le_div_iff₀ hfac_pos]
      have hnat : Nat.choose k j * j.factorial ≤ k ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow k j
      exact_mod_cast hnat
    have hfrac_le : ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ (k : ℝ) / (n : ℝ) := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_le_div_iff₀ hn1_pos hn_pos]
      have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      nlinarith
    have hstep2 :
        (Nat.choose k j : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ^ j ≤
          ((Real.exp 1 * (k : ℝ) ^ 2) / ((n : ℝ) * (j : ℝ))) ^ j := by
      have hfrac_nn : 0 ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        exact div_nonneg (by linarith) (by linarith)
      have h1 :
          (Nat.choose k j : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ^ j ≤
            ((k : ℝ) ^ j / (j.factorial : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ j :=
        mul_le_mul hchoose_le (pow_le_pow_left₀ hfrac_nn hfrac_le j)
          (pow_nonneg hfrac_nn j) (by positivity)
      have hpow_fac : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
        Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
      have hexp_pow : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
        rw [← Real.exp_natCast_mul, mul_one]
      have h2 :
          ((k : ℝ) ^ j / (j.factorial : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ j =
            ((k : ℝ) ^ 2 / ((n : ℝ) * (j : ℝ))) ^ j * ((j : ℝ) ^ j / (j.factorial : ℝ)) := by
        have hjj : (j : ℝ) ^ j ≠ 0 := pow_ne_zero j hj_pos.ne'
        have hnn : (n : ℝ) ^ j ≠ 0 := pow_ne_zero j hn_pos.ne'
        have hkk : ((k : ℝ) ^ 2) ^ j = (k : ℝ) ^ j * (k : ℝ) ^ j := by
          rw [show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring, mul_pow]
        rw [div_pow, div_pow, mul_pow, hkk]
        field_simp [hjj, hnn]
      rw [h2] at h1
      refine le_trans h1 ?_
      calc ((k : ℝ) ^ 2 / ((n : ℝ) * (j : ℝ))) ^ j * ((j : ℝ) ^ j / (j.factorial : ℝ))
          ≤ ((k : ℝ) ^ 2 / ((n : ℝ) * (j : ℝ))) ^ j * (Real.exp 1) ^ j := by
            gcongr; rwa [← hexp_pow]
        _ = ((Real.exp 1 * (k : ℝ) ^ 2) / ((n : ℝ) * (j : ℝ))) ^ j := by
            rw [← mul_pow]; congr 1; ring
    have hbase : (Real.exp 1 * (k : ℝ) ^ 2) / ((n : ℝ) * (j : ℝ)) ≤ 1 / 2 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6 : 6 * (k : ℝ) ^ 2 / (n : ℝ) ≤ (j : ℝ) := by linarith
      have h6' : 6 * (k : ℝ) ^ 2 ≤ (n : ℝ) * (j : ℝ) := by
        rwa [div_le_iff₀ hn_pos, mul_comm (j : ℝ)] at h6
      nlinarith [sq_nonneg (k : ℝ)]
    have hpow_half : ((1 : ℝ) / 2) ^ j ≤ 1 / (n : ℝ) ^ 2 := by
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hrew : ((1 : ℝ) / 2) ^ j = Real.exp (-(j : ℝ) * Real.log 2) := by
        rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
          Real.log_pow, ← Real.exp_neg]
        congr 1; ring
      have hrhs : 1 / (n : ℝ) ^ 2 = Real.exp (-2 * Real.log (n : ℝ)) := by
        rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
          Real.log_pow, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [hrew, hrhs, Real.exp_le_exp]
      have hj6 : 6 * (1 + Real.log (n : ℝ)) ≤ (j : ℝ) := by
        have : 0 ≤ 6 * (k : ℝ) ^ 2 / (n : ℝ) := by positivity
        linarith
      nlinarith
    exact le_trans hstep1 (le_trans hstep2 (le_trans (pow_le_pow_left₀ (by positivity) hbase j)
      hpow_half))

/-! ### Section 3: Nonempty capture obstruction and size-bias 2-swap coupling -/

/-- **Captured nonempty-word obstruction**: in a walk `π` of length `n ≥ 4`, if step `u = π 0` is
followed by a nonempty word of length `L ≥ 1` (`L + 2 < n`) with total displacement `z` and then
step `v = π (L + 1)` such that `-z ∈ [0, 1] • u + [0, 1] • v`, then the closed step segments at
`0` and `L + 1` intersect, so `π` is not simple. -/
theorem not_isSimpleWalk_of_captured_nonempty_between {n L : ℕ} (hn : 4 ≤ n) (hL1 : 1 ≤ L)
    (hLn : L + 2 < n) (s : StepList n) (π : Equiv.Perm (Fin n))
    (hcap : IsCapturedInRect (s.steps (π ⟨0, by omega⟩)) (s.steps (π ⟨L + 1, by omega⟩))
      (∑ j : Fin L, s.steps (π ⟨j.val + 1, by omega⟩))) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  rcases hcap with ⟨a, b, ha0, ha1, hb0, hb1, heq⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let jv : Fin n := ⟨L + 1, by omega⟩
  have hlt : j0 < jv := show 0 < L + 1 by omega
  have hinter := (s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp j0 jv hlt
  have hnotadj : jv.val ≠ j0.val + 1 := by dsimp only [j0, jv]; omega
  have hnowrap : ¬ (j0.val = 0 ∧ jv.val + 1 = n) := by dsimp only [j0, jv]; omega
  simp only [hnotadj, hnowrap, ↓reduceIte] at hinter
  have hwp : s.waypoint π (L + 1) = s.waypoint π 0 + s.steps (π j0) +
      ∑ j : Fin L, s.steps (π ⟨j.val + 1, by omega⟩) := by
    have haux : ∀ m (hm : m ≤ L),
        s.waypoint π (m + 1) = s.waypoint π 0 + s.steps (π j0) +
          ∑ j : Fin m, s.steps (π ⟨j.val + 1, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact s.waypoint_succ π j0
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc, ← add_assoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (by omega)]
        exact s.waypoint_succ π ⟨m + 1, by omega⟩
    exact haux L le_rfl
  let p : Plane := s.waypoint π 0 + (1 - a) • s.steps (π j0)
  have hp0 : p ∈ s.closedStepSeg π j0 :=
    ⟨1 - a, ⟨by linarith, by linarith⟩, by dsimp only [p]; rw [s.waypoint_succ_sub π j0]⟩
  have hpv : p ∈ s.closedStepSeg π jv := by
    refine ⟨b, ⟨hb0, hb1⟩, ?_⟩
    dsimp only [p]
    rw [s.waypoint_succ_sub π jv]
    change s.waypoint π (L + 1) + b • s.steps (π jv) = s.waypoint π 0 + (1 - a) • s.steps (π j0)
    rw [hwp]
    have hz : ∑ j : Fin L, s.steps (π ⟨j.val + 1, by omega⟩) =
        -(a • s.steps (π j0) + b • s.steps (π jv)) :=
      neg_eq_iff_eq_neg.mp heq
    rw [hz]
    ext
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]; ring
  have hmem : p ∈ (∅ : Set Plane) := hinter ▸ ⟨hp0, hpv⟩
  exact hmem

open Classical in
/-- Number of cyclic adjacent-pair hits of `Hit` under permutation `σ : Equiv.Perm (Fin k)`. -/
noncomputable def adjHitCount {k : ℕ} [NeZero k] (Hit : Fin k → Fin k → Fin k → Prop)
    (σ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter fun i : Fin k => Hit i (σ i) (σ (i + 1))).card

open Classical in
/-- Mean number of adjacent-pair hits under a uniform permutation `σ : Equiv.Perm (Fin k)`. -/
noncomputable def adjMeanHits {k : ℕ} (Hit : Fin k → Fin k → Fin k → Prop) : ℝ :=
  (∑ i : Fin k, ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
    if Hit i u v then (1 : ℝ) else 0) / ((k : ℝ) * ((k : ℝ) - 1))

private lemma twoSwap_hitCount_le {k : ℕ} [NeZero k] (Hit : Fin k → Fin k → Fin k → Prop)
    (σ : Equiv.Perm (Fin k)) (i a b : Fin k) :
    let σ₂ := σ * Equiv.swap a i * Equiv.swap b (i + 1)
    adjHitCount Hit σ₂ ≤ adjHitCount Hit σ + 8 := by
  classical
  intro σ₂
  let T : Finset (Fin k) := {i, i + 1, a, b}
  let B : Finset (Fin k) := T ∪ T.image (fun x => x - 1)
  have hT_le : T.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    simp [Finset.card_singleton]
  have hB_le : B.card ≤ 8 := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have him : (T.image (fun x => x - 1)).card ≤ 4 := le_trans Finset.card_image_le hT_le
    omega
  have hagree : ∀ x : Fin k, x ∉ T → σ₂ x = σ x := by
    intro x hx
    have hxi : x ≠ i := fun h => hx (by simp [T, h])
    have hxi1 : x ≠ i + 1 := fun h => hx (by simp [T, h])
    have hxa : x ≠ a := fun h => hx (by simp [T, h])
    have hxb : x ≠ b := fun h => hx (by simp [T, h])
    change σ ((Equiv.swap a i) ((Equiv.swap b (i + 1)) x)) = σ x
    rw [Equiv.swap_apply_of_ne_of_ne hxb hxi1, Equiv.swap_apply_of_ne_of_ne hxa hxi]
  have hsub :
      (Finset.univ.filter fun j : Fin k => Hit j (σ₂ j) (σ₂ (j + 1))) ⊆
        (Finset.univ.filter fun j : Fin k => Hit j (σ j) (σ (j + 1))) ∪ B := by
    intro j hj
    by_cases hjB : j ∈ B
    · exact Finset.mem_union_right _ hjB
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hjT : j ∉ T := fun h => hjB (Finset.mem_union_left _ h)
      have hj1T : j + 1 ∉ T := fun h =>
        hjB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, h, add_sub_cancel_right j 1⟩))
      have hhit := (Finset.mem_filter.mp hj).2
      rwa [hagree j hjT, hagree (j + 1) hj1T] at hhit
  have h1 : adjHitCount Hit σ₂ ≤
      ((Finset.univ.filter fun j : Fin k => Hit j (σ j) (σ (j + 1))) ∪ B).card := by
    unfold adjHitCount
    rw [Finset.filter_congr_decidable]
    exact Finset.card_le_card hsub
  have h2 : ((Finset.univ.filter fun j : Fin k => Hit j (σ j) (σ (j + 1))) ∪ B).card ≤
      adjHitCount Hit σ + B.card := by
    unfold adjHitCount
    rw [Finset.filter_congr_decidable]
    exact Finset.card_union_le _ _
  omega

open Classical in
/-- **Size-bias 2-swap coupling**: for `k ≥ 4` and any adjacent-pair hit predicate `Hit` on
`Equiv.Perm (Fin k)` with mean hit count `D = adjMeanHits Hit`, the probability of zero hits is
at most `exp(-D / 8)`. -/
theorem prob_zero_hits_le_exp {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (Hit : Fin k → Fin k → Fin k → Prop) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0).card : ℝ) /
      (k.factorial : ℝ) ≤ Real.exp (-(adjMeanHits Hit) / 8) := by
  let D : ℝ := adjMeanHits Hit
  let L : ℝ → ℝ := fun t =>
    (∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ))) / (k.factorial : ℝ)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hL_pos : ∀ t : ℝ, 0 < L t := fun t => by
    apply div_pos _ hfac_pos
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨1, Finset.mem_univ _⟩
  have hL0 : L 0 = 1 := by
    simp [L, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, div_self hfac_pos.ne']
  -- Step 1: Derivative of `L`.
  have hL_deriv : ∀ t : ℝ, HasDerivAt L
      (-(∑ σ : Equiv.Perm (Fin k),
          (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ))) /
        (k.factorial : ℝ)) t := fun t => by
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ σ : Equiv.Perm (Fin k), Real.exp (-x * (adjHitCount Hit σ : ℝ)))
        (∑ σ : Equiv.Perm (Fin k),
          -(adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ))) t := by
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have hlin : HasDerivAt (fun x : ℝ => -x * (adjHitCount Hit σ : ℝ))
          (-(adjHitCount Hit σ : ℝ)) t := by
        simpa using (hasDerivAt_id t).neg.mul_const (adjHitCount Hit σ : ℝ)
      simpa [mul_comm] using hlin.exp
    have hdiv := hsum.div_const (k.factorial : ℝ)
    convert hdiv using 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  -- Step 2: 2-swap lower bound for each `(i, u, v)` with `u ≠ v` and `t ≥ 0`.
  have hswap_bound : ∀ (t : ℝ), 0 ≤ t → ∀ (i u v : Fin k), v ≠ u →
      Real.exp (-8 * t) *
        (∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ))) ≤
      (k : ℝ) * ((k : ℝ) - 1) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ i = u ∧ σ (i + 1) = v),
          Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
    intro t ht i u v hvu
    have hi_ne : i + 1 ≠ i := by
      intro h
      have h1 : (1 : Fin k) = 0 := by
        have := congrArg (fun x => x - i) h
        simpa using this
      have := congrArg Fin.val h1
      change 1 % k = 0 at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    let S_iuv : Finset (Equiv.Perm (Fin k)) :=
      Finset.univ.filter fun σ => σ i = u ∧ σ (i + 1) = v
    let Φ : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) := fun σ =>
      let a := σ.symm u
      let σ₁ := σ * Equiv.swap a i
      let b := σ₁.symm v
      σ₁ * Equiv.swap b (i + 1)
    have hΦ_mem : ∀ σ : Equiv.Perm (Fin k), Φ σ ∈ S_iuv := by
      intro σ
      let a := σ.symm u
      let σ₁ := σ * Equiv.swap a i
      let b := σ₁.symm v
      have hσ₁i : σ₁ i = u := by
        simp [σ₁, a, Equiv.Perm.coe_mul, Equiv.swap_apply_right]
      have hbi : b ≠ i := fun h => hvu (by rw [← hσ₁i, ← h]; simp [b])
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (σ₁ * Equiv.swap b (i + 1)) i = u
        rw [Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hbi.symm hi_ne.symm, hσ₁i]
      · change (σ₁ * Equiv.swap b (i + 1)) (i + 1) = v
        simp [b, Equiv.Perm.coe_mul, Equiv.swap_apply_right]
    have hsum_eq :
        ∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit (Φ σ) : ℝ)) =
          (k : ℝ) * ((k : ℝ) - 1) *
            ∑ σ₂ ∈ S_iuv, Real.exp (-t * (adjHitCount Hit σ₂ : ℝ)) := by
      have hbij_sum :
          ∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit (Φ σ) : ℝ)) =
            ∑ p ∈ S_iuv ×ˢ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.erase i : Finset (Fin k)),
              Real.exp (-t * (adjHitCount Hit p.1 : ℝ)) := by
        refine Finset.sum_bij
          (fun σ _ => (Φ σ, σ.symm u, (σ * Equiv.swap (σ.symm u) i).symm v)) ?_ ?_ ?_ ?_
        · intro σ _
          let a := σ.symm u
          let σ₁ := σ * Equiv.swap a i
          have hσ₁i : σ₁ i = u := by simp [σ₁, a, Equiv.Perm.coe_mul, Equiv.swap_apply_right]
          have hbi : σ₁.symm v ≠ i := fun h => hvu (by rw [← hσ₁i, ← h]; simp)
          exact Finset.mem_product.mpr ⟨hΦ_mem σ, Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ _⟩⟩⟩
        · intro σ₁ _ σ₂ _ h
          have hΦ : Φ σ₁ = Φ σ₂ := congrArg Prod.fst h
          have ha : σ₁.symm u = σ₂.symm u := congrArg (fun p => p.2.1) h
          have hb : (σ₁ * Equiv.swap (σ₁.symm u) i).symm v =
              (σ₂ * Equiv.swap (σ₂.symm u) i).symm v := congrArg (fun p => p.2.2) h
          dsimp only [Φ] at hΦ
          rw [hb] at hΦ
          have hmid := mul_right_cancel hΦ
          rw [ha] at hmid
          exact mul_right_cancel hmid
        · rintro ⟨σ₂, a, b⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hσ₂, hab⟩
          rcases Finset.mem_product.mp hab with ⟨_, hb⟩
          have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
          rcases (Finset.mem_filter.mp hσ₂).2 with ⟨hσ₂i, hσ₂i1⟩
          let τ₁ := σ₂ * Equiv.swap b (i + 1)
          let τ := τ₁ * Equiv.swap a i
          have hτ₁i : τ₁ i = u := by
            simp only [τ₁, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne hbi.symm hi_ne.symm, hσ₂i]
          have hτ_a : τ.symm u = a :=
            (Equiv.symm_apply_eq _).mpr (by
              simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, hτ₁i])
          have hτ₁_eq : τ * Equiv.swap (τ.symm u) i = τ₁ := by
            rw [hτ_a]; simp [τ, mul_assoc]
          have hτ₁_b : τ₁.symm v = b :=
            (Equiv.symm_apply_eq _).mpr (by
              simp only [τ₁, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, hσ₂i1])
          refine ⟨τ, Finset.mem_univ _, ?_⟩
          refine Prod.ext ?_ (Prod.ext hτ_a ?_)
          · change (τ * Equiv.swap (τ.symm u) i) *
              Equiv.swap ((τ * Equiv.swap (τ.symm u) i).symm v) (i + 1) = σ₂
            rw [hτ₁_eq, hτ₁_b]
            simp [τ₁, mul_assoc]
          · rw [hτ₁_eq, hτ₁_b]
        · intro _ _; rfl
      rw [hbij_sum, Finset.sum_product]
      simp_rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hpull :
          ∑ x ∈ S_iuv, (k : ℝ) * (((k : ℝ) - 1) * Real.exp (-t * (adjHitCount Hit x : ℝ))) =
            (k : ℝ) * ((k : ℝ) - 1) * ∑ x ∈ S_iuv, Real.exp (-t * (adjHitCount Hit x : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      exact hpull
    rw [← hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hle : (adjHitCount Hit (Φ σ) : ℝ) ≤ (adjHitCount Hit σ : ℝ) + 8 := by
      have hnat := twoSwap_hitCount_le Hit σ i (σ.symm u)
        ((σ * Equiv.swap (σ.symm u) i).symm v)
      exact_mod_cast hnat
    nlinarith
  -- Step 3: Sum over all `(i, u, v)` with `Hit i u v` to get `-L'(t) ≥ D * exp(-8 t) * L(t)`.
  have hdiff_ineq : ∀ t : ℝ, 0 ≤ t →
      D * Real.exp (-8 * t) * L t ≤
        (∑ σ : Equiv.Perm (Fin k),
          (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ))) /
        (k.factorial : ℝ) := by
    intro t ht
    have hk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hsum_id :
        ∑ σ : Equiv.Perm (Fin k),
            (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ)) =
          ∑ i : Fin k, ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
            (if Hit i u v then (1 : ℝ) else 0) *
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ i = u ∧ σ (i + 1) = v),
                Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
      have h1 :
          ∑ σ : Equiv.Perm (Fin k),
              (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ)) =
            ∑ i : Fin k, ∑ σ : Equiv.Perm (Fin k),
              (if Hit i (σ i) (σ (i + 1)) then (1 : ℝ) else 0) *
                Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        unfold adjHitCount
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_ne : i + 1 ≠ i := by
        intro h
        have h1 : (1 : Fin k) = 0 := by
          have := congrArg (fun x => x - i) h; simpa using this
        have := congrArg Fin.val h1
        change 1 % k = 0 at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hpart :
          ∑ σ : Equiv.Perm (Fin k),
              (if Hit i (σ i) (σ (i + 1)) then (1 : ℝ) else 0) *
                Real.exp (-t * (adjHitCount Hit σ : ℝ)) =
            ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ i = u ∧ σ (i + 1) = v),
                (if Hit i (σ i) (σ (i + 1)) then (1 : ℝ) else 0) *
                  Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
        have hunion :
            (Finset.univ : Finset (Equiv.Perm (Fin k))) =
              (Finset.univ : Finset (Fin k)).biUnion fun u =>
                (Finset.univ.erase u).biUnion fun v =>
                  Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ i = u ∧ σ (i + 1) = v) := by
          ext σ
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
            true_and, true_iff]
          exact ⟨σ i, σ (i + 1), ⟨fun h => hi_ne (σ.injective h), trivial⟩, rfl, rfl⟩
        conv_lhs => rw [hunion]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_biUnion]
          intro v₁ _ v₂ _ hv12
          exact Finset.disjoint_left.mpr fun σ h1 h2 =>
            hv12 ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        · intro u₁ _ u₂ _ hu12
          refine Finset.disjoint_left.mpr fun σ h1 h2 => ?_
          rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
          exact hu12 ((Finset.mem_filter.mp h1').2.1.symm.trans (Finset.mem_filter.mp h2').2.1)
      rw [hpart]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hσi, hσi1⟩
      rw [hσi, hσi1]
    have hmul_sum :
        (∑ i : Fin k, ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
            if Hit i u v then (1 : ℝ) else 0) *
          Real.exp (-8 * t) *
          (∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ))) ≤
        (k : ℝ) * ((k : ℝ) - 1) *
          ∑ σ : Equiv.Perm (Fin k),
            (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
      rw [hsum_id, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      split_ifs
      · simp only [one_mul]
        exact hswap_bound t ht i u v hvu
      · simp
    dsimp only [D, adjMeanHits, L]
    have hrew :
        (∑ i : Fin k, ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
          if Hit i u v then (1 : ℝ) else 0) / ((k : ℝ) * ((k : ℝ) - 1)) *
          Real.exp (-8 * t) *
          ((∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ))) /
            (k.factorial : ℝ)) =
        ((∑ i : Fin k, ∑ u : Fin k, ∑ v ∈ Finset.univ.erase u,
            if Hit i u v then (1 : ℝ) else 0) * Real.exp (-8 * t) *
          (∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ)))) /
          (((k : ℝ) * ((k : ℝ) - 1)) * (k.factorial : ℝ)) := by
      field_simp [hk1_pos.ne', hfac_pos.ne']
    rw [hrew, div_le_div_iff₀ (mul_pos hk1_pos hfac_pos) hfac_pos]
    nlinarith
  -- Step 4: `g(t) = log (L t) + (D / 8) * (1 - exp (-8 t))` is antitone on `[0, ∞)`.
  let g : ℝ → ℝ := fun t => Real.log (L t) + (D / 8) * (1 - Real.exp (-8 * t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((-(∑ σ : Equiv.Perm (Fin k),
            (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ))) /
          (k.factorial : ℝ)) / L t + D * Real.exp (-8 * t)) t := fun t => by
    have h1 : HasDerivAt (fun x => Real.log (L x))
        ((-(∑ σ : Equiv.Perm (Fin k),
              (adjHitCount Hit σ : ℝ) * Real.exp (-t * (adjHitCount Hit σ : ℝ))) /
            (k.factorial : ℝ)) / L t) t :=
      (hL_deriv t).log (hL_pos t).ne'
    have h2 : HasDerivAt (fun x => (D / 8) * (1 - Real.exp (-8 * x)))
        (D * Real.exp (-8 * t)) t := by
      have hlin : HasDerivAt (fun x : ℝ => -8 * x) (-8) t := by
        simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-8 * x)) (Real.exp (-8 * t) * (-8)) t :=
        hlin.exp
      have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-8 * x))
          (-(Real.exp (-8 * t) * (-8))) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
      convert hsub.const_mul (D / 8) using 1; ring
    exact h1.add h2
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have hle := hdiff_ineq t ht.le
    have hLpos := hL_pos t
    rw [neg_div, neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ hLpos]
    exact hle
  -- Step 5: For every `t ≥ 0`, `P(X = 0) ≤ L t ≤ exp(-(D / 8) * (1 - exp (-8 t)))`.
  have hP_le : ∀ t : ℝ, 0 ≤ t →
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0).card : ℝ) /
        (k.factorial : ℝ) ≤
      Real.exp (-(D / 8) * (1 - Real.exp (-8 * t))) := by
    intro t ht
    have hP_L :
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0).card : ℝ) /
          (k.factorial : ℝ) ≤ L t := by
      apply div_le_div_of_nonneg_right _ hfac_pos.le
      calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0).card : ℝ)
          = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0),
              Real.exp (-t * (adjHitCount Hit σ : ℝ)) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have h0 : adjHitCount Hit σ = 0 := (Finset.mem_filter.mp hσ).2
            simp [h0]
        _ ≤ ∑ σ : Equiv.Perm (Fin k), Real.exp (-t * (adjHitCount Hit σ : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun σ => (Real.exp_pos _).le
    refine le_trans hP_L ?_
    have hg0 : g 0 = 0 := by simp [g, hL0]
    have hgt : g t ≤ 0 := hg0 ▸ hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hlog_le : Real.log (L t) ≤ -(D / 8) * (1 - Real.exp (-8 * t)) := by
      dsimp only [g] at hgt; linarith
    calc L t = Real.exp (Real.log (L t)) := (Real.exp_log (hL_pos t)).symm
      _ ≤ Real.exp (-(D / 8) * (1 - Real.exp (-8 * t))) := Real.exp_le_exp.mpr hlog_le
  -- Step 6: Take `t → ∞`.
  have htend :
      Filter.Tendsto (fun t : ℝ => Real.exp (-(D / 8) * (1 - Real.exp (-8 * t))))
        Filter.atTop (nhds (Real.exp (-D / 8))) := by
    have hneg : Filter.Tendsto (fun t : ℝ => -8 * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-8 : ℝ) < 0) Filter.tendsto_id
    have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-8 * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have h1 : Filter.Tendsto (fun t : ℝ => -(D / 8) * (1 - Real.exp (-8 * t)))
        Filter.atTop (nhds (-(D / 8) * (1 - 0))) :=
      (tendsto_const_nhds.sub hexp0).const_mul (-(D / 8))
    have h2 : -(D / 8) * (1 - (0 : ℝ)) = -D / 8 := by ring
    rw [h2] at h1
    exact (Real.continuous_exp.tendsto _).comp h1
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, hP_le⟩)

end Rwd
