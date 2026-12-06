/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.HullSpitzer
public import Rwd.TwoThirds.AngularAlternative
public import Rwd.HighDepth

/-!
# Triple-Sparsity Angular Concentration and Multi-Direction Upper-Hull Exclusion

This module establishes two foundational geometric tools for the triple-sparse regime
(`enclosingTripleCount s ≤ 3 n² ln n`):

1. **Multi-Direction Upper-Hull Exclusion (`treatProb_le_two_mul_noRRVertex_finset`)**:
   A vertex `k` of a closed walk `γ_{s, π}` is an `(R, R)`-vertex for a direction `u : Plane`
   (`IsRRVertexAt s π u k`) if `k` strictly maximizes `dot2 w` for some outer normal `w` in the
   open upper half-plane of `u` (`0 < det2 u w`) while both incoming and outgoing steps have
   strictly positive `u`-projection (`0 < dot2 u v_in` and `0 < dot2 u v_out`). Every such vertex
   is a strict right turn (`det2 v_in v_out < 0`), so every all-hull-left permutation avoids
   `(R, R)`-vertices in *all* directions simultaneously. Consequently, for any finite set of
   directions `U : Finset Plane`,
   `s.treatProb ≤ 2 * P(∀ u ∈ U, IsNoRRVertex s π u)`.

2. **Triple-Sparsity Angular Concentration (`enclosingTripleCount_ge_sum_mul` and
   `card_mul_sum_min_le_two_mul_enclosingTripleCount`)**:
   For any direction `u : Plane`, letting `H₀ = {i | 0 < det2 u (s.steps i)}` and
   `C = {i | det2 u (s.steps i) < 0}`, and for each `w ∈ C` letting `L(w)` and `R(w)` count
   steps in `H₀` strictly to the CCW-left and CW-right of `-s.steps w`, every pair in
   `L(w) × R(w)` together with `w` forms a distinct origin-enclosing triple. Hence
   `∑ w ∈ C, L(w) * R(w) ≤ enclosingTripleCount s`, and under pairwise non-collinearity between `C`
   and `H₀`, `|H₀| * ∑ w ∈ C, min (L(w)) (R(w)) ≤ 2 * enclosingTripleCount s`.
-/

@[expose] public section

@[expose] public section

namespace Rwd

/-- Inner product on `Plane = ℝ × ℝ`. -/
def dot2 (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2

/-- Vertex `k : Fin n` is an `(R, R)` upper-hull vertex of `γ_{s, π}` for direction `u : Plane`
if some outer normal `w` in the open upper half-plane of `u` (`0 < det2 u w`) is uniquely
maximized at `k`, and both the incoming and outgoing steps at `k` have strictly positive
projection along `u`. -/
def StepList.IsRRVertexAt {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (u : Plane) (k : Fin n) : Prop :=
  (∃ w : Plane, 0 < det2 u w ∧
    ∀ j : Fin n, j ≠ k → dot2 w (s.waypoint π j.val) < dot2 w (s.waypoint π k.val)) ∧
  0 < dot2 u (s.steps (π ((finRotate n)⁻¹ k))) ∧
  0 < dot2 u (s.steps (π k))

/-- No vertex of `γ_{s, π}` is an `(R, R)` upper-hull vertex for direction `u`. -/
def StepList.IsNoRRVertex {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (u : Plane) : Prop :=
  ∀ k : Fin n, ¬ s.IsRRVertexAt π u k

/-- Coordinate-free `(R, R)` upper-hull lemma: every `(R, R)`-vertex for any direction `u` is a
strict right turn (`det2 v_in v_out < 0`). -/
lemma StepList.det2_neg_of_isRRVertexAt {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    {π : Equiv.Perm (Fin n)} {u : Plane} {k : Fin n}
    (hrr : s.IsRRVertexAt π u k) :
    det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0 := by
  rcases hrr with ⟨⟨w, huw, hmax⟩, hin, hout⟩
  let prev : Fin n := (finRotate n)⁻¹ k
  let next : Fin n := finRotate n k
  have hprev_ne : prev ≠ k := fun h => by
    have h1 : k = finRotate n k := (Equiv.symm_apply_eq (finRotate n)).mp h
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · rw [hk, finRotate_last] at h1
        have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
      · have hval := congrArg Fin.val h1
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
  have hnext_ne : next ≠ k := fun h => by
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · have h1 : finRotate (m + 1) k = k := h
        rw [hk, finRotate_last] at h1
        have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
      · have hval := congrArg Fin.val h
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
  have hprev_step : s.waypoint π k.val - s.waypoint π prev.val = s.steps (π prev) := by
    rcases n with _ | m
    · omega
    · have hrot : finRotate (m + 1) prev = k := Equiv.apply_symm_apply _ k
      by_cases hp : prev = Fin.last m
      · have hk0 : k = 0 := by rw [← hrot, hp, finRotate_last]
        have hsub := s.waypoint_succ_sub π prev
        rw [hk0, Fin.val_zero, s.waypoint_zero, hp, Fin.val_last]
        rw [hp, Fin.val_last, s.waypoint_self] at hsub
        exact hsub
      · have hval : k.val = prev.val + 1 := by
          have := congrArg Fin.val hrot.symm
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hp)] at this
          exact this
        rw [hval]; exact s.waypoint_succ_sub π prev
  have hnext_step : s.waypoint π next.val - s.waypoint π k.val = s.steps (π k) := by
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · have hn0 : next = 0 := by simp [next, hk]
        have hsub := s.waypoint_succ_sub π k
        rw [hn0, Fin.val_zero, s.waypoint_zero, hk, Fin.val_last]
        rw [hk, Fin.val_last, s.waypoint_self] at hsub
        exact hsub
      · have hval : next.val = k.val + 1 := by
          change (finRotate (m + 1) k).val = k.val + 1
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)]
        rw [hval]; exact s.waypoint_succ_sub π k
  have hdot_in : 0 < dot2 w (s.steps (π prev)) := by
    have hlt := hmax prev hprev_ne
    have hsub : dot2 w (s.steps (π prev)) =
        dot2 w (s.waypoint π k.val) - dot2 w (s.waypoint π prev.val) := by
      rw [← hprev_step]; simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hdot_out : dot2 w (s.steps (π k)) < 0 := by
    have hlt := hmax next hnext_ne
    have hsub : dot2 w (s.steps (π k)) =
        dot2 w (s.waypoint π next.val) - dot2 w (s.waypoint π k.val) := by
      rw [← hnext_step]; simp only [dot2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  -- Plücker / determinant identity:
  -- `det2 u w * det2 v_in v_out = dot2 u v_in * dot2 w v_out - dot2 u v_out * dot2 w v_in`.
  have hident : det2 u w * det2 (s.steps (π prev)) (s.steps (π k)) =
      dot2 u (s.steps (π prev)) * dot2 w (s.steps (π k)) -
      dot2 u (s.steps (π k)) * dot2 w (s.steps (π prev)) := by
    simp only [det2, dot2]; ring
  nlinarith

/-- Every all-hull-left permutation satisfies `IsNoRRVertex s π u` for EVERY direction `u`. -/
lemma StepList.isNoRRVertex_of_isAllHullLeft {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    {π : Equiv.Perm (Fin n)} (hL : s.IsAllHullLeft π) (u : Plane) :
    s.IsNoRRVertex π u := by
  intro k hrr
  have hneg := s.det2_neg_of_isRRVertexAt hn hrr
  obtain ⟨⟨w, _, hmax⟩, _, _⟩ := hrr
  let ℓ : Plane →ₗ[ℝ] ℝ :=
    { toFun := dot2 w
      map_add' := fun p q => by simp only [dot2, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p => by
        simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hexp : s.IsExposedVertex π k := ⟨ℓ, hmax⟩
  have hpos := hL k hexp
  linarith

/-- **Multi-Direction Upper-Hull Exclusion Bound**:
for any step list `s : StepList n` (`3 ≤ n`) with `s.IsGeneralPosition` and ANY finite set of
directions `U : Finset Plane`,
`s.treatProb ≤ 2 * P(∀ u ∈ U, s.IsNoRRVertex π u)`. -/
theorem StepList.treatProb_le_two_mul_noRRVertex_finset {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    (hgp : s.IsGeneralPosition) (U : Finset Plane) :
    letI := Classical.decPred (fun π : Equiv.Perm (Fin n) => ∀ u ∈ U, s.IsNoRRVertex π u)
    s.treatProb ≤
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ u ∈ U, s.IsNoRRVertex π u).card : ℝ) / (n.factorial : ℝ) := by
  classical
  have h1 := s.treatProb_le_two_mul_allHullLeft hn hgp
  have hsub : (Finset.univ.filter s.IsAllHullLeft) ⊆
      Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ U, s.IsNoRRVertex π u := by
    intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ =>
      s.isNoRRVertex_of_isAllHullLeft hn (Finset.mem_filter.mp hπ).2 u⟩
  have hcard : ((Finset.univ.filter s.IsAllHullLeft).card : ℝ) ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ u ∈ U, s.IsNoRRVertex π u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfac_pos : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  have hstep : 2 * ((Finset.univ.filter s.IsAllHullLeft).card : ℝ) / (n.factorial : ℝ) ≤
      2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ u ∈ U, s.IsNoRRVertex π u).card : ℝ) / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hfac_pos
  convert le_trans h1 hstep

/-! ### Section 2: Triple-Sparsity Angular Concentration -/

/-- A 3-element subset `T ⊆ Fin n` is an origin-enclosing (bad) triple of `s` if its three
step vectors positively span `ℝ²` (equivalently, some cyclic ordering `(a, b, c)` of `T` has
all three pairwise determinants strictly positive). -/
def StepList.IsOriginEnclosingTriple {n : ℕ} (s : StepList n) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
    0 < det2 (s.steps a) (s.steps b) ∧
    0 < det2 (s.steps b) (s.steps c) ∧
    0 < det2 (s.steps c) (s.steps a)

/-- Total number of unordered origin-enclosing triples in `s`. -/
noncomputable def StepList.enclosingTripleCount {n : ℕ} (s : StepList n) : ℕ := by
  classical
  exact (Finset.univ.filter (s.IsOriginEnclosingTriple)).card

/-- Number of steps in `H₀` strictly to the CCW-left of `-s.steps w`. -/
noncomputable def StepList.leftCount {n : ℕ} (s : StepList n) (H₀ : Finset (Fin n))
    (w : Fin n) : ℕ := by
  classical
  exact (H₀.filter fun i => 0 < det2 (-(s.steps w)) (s.steps i)).card

/-- Number of steps in `H₀` strictly to the CW-right of `-s.steps w`. -/
noncomputable def StepList.rightCount {n : ℕ} (s : StepList n) (H₀ : Finset (Fin n))
    (w : Fin n) : ℕ := by
  classical
  exact (H₀.filter fun i => det2 (-(s.steps w)) (s.steps i) < 0).card

/-- **Triple-Sparsity Product Lower Bound**:
for any direction `u : Plane`, letting `H₀ = {i | 0 < det2 u (s.steps i)}` and
`C = {i | det2 u (s.steps i) < 0}`,
`∑ w ∈ C, L(w) * R(w) ≤ enclosingTripleCount s`. -/
theorem StepList.sum_leftCount_mul_rightCount_le_enclosingTripleCount {n : ℕ} (s : StepList n)
    (u : Plane) :
    let H₀ := Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)
    let C  := Finset.univ.filter fun i : Fin n => det2 u (s.steps i) < 0
    ∑ w ∈ C, s.leftCount H₀ w * s.rightCount H₀ w ≤ s.enclosingTripleCount := by
  classical
  intro H₀ C
  let Lset (w : Fin n) := H₀.filter fun i => 0 < det2 (-(s.steps w)) (s.steps i)
  let Rset (w : Fin n) := H₀.filter fun i => det2 (-(s.steps w)) (s.steps i) < 0
  let P : Finset (Fin n × Fin n × Fin n) :=
    C.biUnion fun w => (Lset w ×ˢ Rset w).image fun p => (w, p.1, p.2)
  have hP_card : P.card = ∑ w ∈ C, s.leftCount H₀ w * s.rightCount H₀ w := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        have h2 := (Prod.mk.inj h).2; exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2)]
      exact Finset.card_product _ _
    · intro w₁ _ w₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').1.symm
  rw [← hP_card, StepList.enclosingTripleCount]
  refine Finset.card_le_card_of_injOn (fun x => ({x.1, x.2.1, x.2.2} : Finset (Fin n))) ?_ ?_
  · intro x hx
    obtain ⟨w, hwC, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨⟨v₁, v₂⟩, hp, rfl⟩ := Finset.mem_image.mp hx'
    have ⟨hv₁, hv₂⟩ := Finset.mem_product.mp hp
    have hw_neg : det2 u (s.steps w) < 0 := (Finset.mem_filter.mp hwC).2
    have hv₁_pos : 0 < det2 u (s.steps v₁) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
    have hv₂_pos : 0 < det2 u (s.steps v₂) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
    have hL : 0 < det2 (-(s.steps w)) (s.steps v₁) := (Finset.mem_filter.mp hv₁).2
    have hR : det2 (-(s.steps w)) (s.steps v₂) < 0 := (Finset.mem_filter.mp hv₂).2
    -- Algebraic Plücker identity gives `0 < det2 (s.steps v₂) (s.steps v₁)`:
    have hplucker : det2 u (-(s.steps w)) * det2 (s.steps v₂) (s.steps v₁) =
        det2 u (s.steps v₂) * det2 (-(s.steps w)) (s.steps v₁) -
        det2 u (s.steps v₁) * det2 (-(s.steps w)) (s.steps v₂) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
    have hu_negw : 0 < det2 u (-(s.steps w)) := by
      have : det2 u (-(s.steps w)) = -det2 u (s.steps w) := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have hdet21 : 0 < det2 (s.steps v₂) (s.steps v₁) := by nlinarith
    have hdet1w : 0 < det2 (s.steps v₁) (s.steps w) := by
      have : det2 (s.steps v₁) (s.steps w) = det2 (-(s.steps w)) (s.steps v₁) := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have hdetw2 : 0 < det2 (s.steps w) (s.steps v₂) := by
      have : det2 (s.steps w) (s.steps v₂) = -det2 (-(s.steps w)) (s.steps v₂) := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have hw_ne_v1 : w ≠ v₁ := fun h => by rw [h] at hw_neg; linarith
    have hw_ne_v2 : w ≠ v₂ := fun h => by rw [h] at hw_neg; linarith
    have hv1_ne_v2 : v₁ ≠ v₂ := fun h => by
      rw [h] at hdet21
      have : det2 (s.steps v₂) (s.steps v₂) = 0 := by simp only [det2]; ring
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, v₂, v₁, w, ?_, hdet21, hdet1w, hdetw2⟩
    · rw [Finset.card_insert_of_notMem (by simp [hw_ne_v1, hw_ne_v2]),
        Finset.card_insert_of_notMem (by simp [hv1_ne_v2]), Finset.card_singleton]
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨w₁, hw₁C, hx₁'⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨⟨v₁, u₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hx₁'
    obtain ⟨w₂, hw₂C, hx₂'⟩ := Finset.mem_biUnion.mp hx₂
    obtain ⟨⟨v₂, u₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hx₂'
    have ⟨hv₁, hu₁⟩ := Finset.mem_product.mp hp₁
    have ⟨hv₂, hu₂⟩ := Finset.mem_product.mp hp₂
    dsimp only at heq
    -- `w₁ = w₂` because each is the unique element with `det2 u (s.steps ·) < 0`:
    have hw_eq : w₁ = w₂ := by
      have hmem : w₁ ∈ ({w₂, v₂, u₂} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self w₁ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hw₁_neg : det2 u (s.steps w₁) < 0 := (Finset.mem_filter.mp hw₁C).2
      have hv₂_pos : 0 < det2 u (s.steps v₂) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
      have hu₂_pos : 0 < det2 u (s.steps u₂) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
      rcases hmem with rfl | rfl | rfl
      · rfl
      · linarith
      · linarith
    subst hw_eq
    -- `v₁ = v₂` because each is the unique element with `0 < det2 (-s.steps w₁) (s.steps ·)`:
    have hv_eq : v₁ = v₂ := by
      have hmem : v₁ ∈ ({w₁, v₂, u₂} : Finset (Fin n)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hv₁_L : 0 < det2 (-(s.steps w₁)) (s.steps v₁) := (Finset.mem_filter.mp hv₁).2
      have hu₂_R : det2 (-(s.steps w₁)) (s.steps u₂) < 0 := (Finset.mem_filter.mp hu₂).2
      rcases hmem with h | rfl | rfl
      · rw [h] at hv₁_L
        have : det2 (-(s.steps w₁)) (s.steps w₁) = 0 := by
          simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      · rfl
      · linarith
    -- `u₁ = u₂` because each is the unique element with `det2 (-s.steps w₁) (s.steps ·) < 0`:
    have hu_eq : u₁ = u₂ := by
      have hmem : u₁ ∈ ({w₁, v₂, u₂} : Finset (Fin n)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hu₁_R : det2 (-(s.steps w₁)) (s.steps u₁) < 0 := (Finset.mem_filter.mp hu₁).2
      have hv₂_L : 0 < det2 (-(s.steps w₁)) (s.steps v₂) := (Finset.mem_filter.mp hv₂).2
      rcases hmem with h | rfl | rfl
      · rw [h] at hu₁_R
        have : det2 (-(s.steps w₁)) (s.steps w₁) = 0 := by
          simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      · linarith
      · rfl
    exact Prod.ext rfl (Prod.ext hv_eq hu_eq)

/-- **Triple-Sparsity Angular Concentration (Lemma 2)**:
for any direction `u : Plane` such that no step in `C = {det2 u < 0}` is collinear with any step
in `H₀ = {det2 u > 0}`,
`|H₀| · ∑ w ∈ C, min (L(w)) (R(w)) ≤ 2 · enclosingTripleCount s`. -/
theorem StepList.card_mul_sum_min_le_two_mul_enclosingTripleCount {n : ℕ}
    (s : StepList n) (u : Plane)
    (hnc : ∀ w i : Fin n, det2 u (s.steps w) < 0 → 0 < det2 u (s.steps i) →
      det2 (s.steps w) (s.steps i) ≠ 0) :
    let H₀ := Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)
    let C  := Finset.univ.filter fun i : Fin n => det2 u (s.steps i) < 0
    H₀.card * (∑ w ∈ C, min (s.leftCount H₀ w) (s.rightCount H₀ w)) ≤
      2 * s.enclosingTripleCount := by
  classical
  intro H₀ C
  have hsum_eq : ∀ w ∈ C, s.leftCount H₀ w + s.rightCount H₀ w = H₀.card := by
    intro w hw
    have hw_neg : det2 u (s.steps w) < 0 := (Finset.mem_filter.mp hw).2
    let Lset := H₀.filter fun i => 0 < det2 (-(s.steps w)) (s.steps i)
    let Rset := H₀.filter fun i => det2 (-(s.steps w)) (s.steps i) < 0
    have hunion : Lset ∪ Rset = H₀ := by
      ext i; simp only [Lset, Rset, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        have hi_pos : 0 < det2 u (s.steps i) := (Finset.mem_filter.mp hi).2
        have hne : det2 (-(s.steps w)) (s.steps i) ≠ 0 := by
          have : det2 (-(s.steps w)) (s.steps i) = -det2 (s.steps w) (s.steps i) := by
            simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
          rw [this, neg_ne_zero]; exact hnc w i hw_neg hi_pos
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hi, hlt⟩
        · exact Or.inl ⟨hi, hgt⟩
    have hdisj : Disjoint Lset Rset := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    change Lset.card + Rset.card = H₀.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hterm : ∀ w ∈ C,
      H₀.card * min (s.leftCount H₀ w) (s.rightCount H₀ w) ≤
        2 * (s.leftCount H₀ w * s.rightCount H₀ w) := by
    intro w hw
    have hs := hsum_eq w hw
    rcases le_total (s.leftCount H₀ w) (s.rightCount H₀ w) with hle | hle
    · rw [min_eq_left hle]
      have : H₀.card ≤ 2 * s.rightCount H₀ w := by omega
      calc H₀.card * s.leftCount H₀ w
          ≤ (2 * s.rightCount H₀ w) * s.leftCount H₀ w := Nat.mul_le_mul_right _ this
        _ = 2 * (s.leftCount H₀ w * s.rightCount H₀ w) := by ring
    · rw [min_eq_right hle]
      have : H₀.card ≤ 2 * s.leftCount H₀ w := by omega
      calc H₀.card * s.rightCount H₀ w
          ≤ (2 * s.leftCount H₀ w) * s.rightCount H₀ w := Nat.mul_le_mul_right _ this
        _ = 2 * (s.leftCount H₀ w * s.rightCount H₀ w) := by ring
  calc H₀.card * (∑ w ∈ C, min (s.leftCount H₀ w) (s.rightCount H₀ w))
      = ∑ w ∈ C, H₀.card * min (s.leftCount H₀ w) (s.rightCount H₀ w) := Finset.mul_sum _ _ _
    _ ≤ ∑ w ∈ C, 2 * (s.leftCount H₀ w * s.rightCount H₀ w) := Finset.sum_le_sum hterm
    _ = 2 * ∑ w ∈ C, s.leftCount H₀ w * s.rightCount H₀ w := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * s.enclosingTripleCount :=
        Nat.mul_le_mul_left 2 (s.sum_leftCount_mul_rightCount_le_enclosingTripleCount u)

/-! ### Section 3: Extreme-Vertex Shielding & Triple-Sparse Quartile Middle Exclusion -/

/-- **Extreme-Vertex Shielding**:
if `s.IsNoRRVertex π u` and `k` uniquely maximizes `dot2 w (s.waypoint π ·)` for an outer normal
`w` in the open upper half-plane of `u` (`0 < det2 u w`), then at least one of the two steps
incident to `k` must lie in the closed negative half-plane `{v | dot2 u v ≤ 0}`. -/
lemma StepList.extreme_vertex_shielding_of_isNoRRVertex {n : ℕ} {s : StepList n}
    {π : Equiv.Perm (Fin n)} {u w : Plane} (huw : 0 < det2 u w)
    (hno : s.IsNoRRVertex π u) {k : Fin n}
    (hmax : ∀ j : Fin n, j ≠ k → dot2 w (s.waypoint π j.val) < dot2 w (s.waypoint π k.val)) :
    dot2 u (s.steps (π ((finRotate n)⁻¹ k))) ≤ 0 ∨ dot2 u (s.steps (π k)) ≤ 0 := by
  by_contra hboth
  push Not at hboth
  exact hno k ⟨⟨w, huw, hmax⟩, hboth.1, hboth.2⟩

/-- **Triple-Sparse Middle-Sector Exclusion (Quartile Lemma)**:
for any direction `u : Plane` and any two rays `e₁, e₃ : Plane` in the open upper half-plane
`{v | 0 < det2 u v}`, let `H₀ = {i | 0 < det2 u (s.steps i)}`, `C = {i | det2 u (s.steps i) < 0}`,
and `M = {w ∈ C | 0 < det2 e₁ (-s.steps w) ∧ 0 < det2 (-s.steps w) e₃}` (the minority steps
whose antipodes lie strictly in the open sector between `e₁` and `e₃`). If at least `q₁` steps of
`H₀` lie CW of `e₁` (`0 < det2 (s.steps i) e₁`) and at least `q₃` steps of `H₀` lie CCW of `e₃`
(`0 < det2 e₃ (s.steps i)`), then
`M.card * (q₁ * q₃) ≤ s.enclosingTripleCount`. -/
theorem StepList.card_middle_sector_mul_le_enclosingTripleCount {n : ℕ} (s : StepList n)
    (u e₁ e₃ : Plane) (he₁ : 0 < det2 u e₁) (he₃ : 0 < det2 u e₃)
    {q₁ q₃ : ℕ}
    (hq₁ : q₁ ≤ (Finset.univ.filter fun i : Fin n =>
      0 < det2 u (s.steps i) ∧ 0 < det2 (s.steps i) e₁).card)
    (hq₃ : q₃ ≤ (Finset.univ.filter fun i : Fin n =>
      0 < det2 u (s.steps i) ∧ 0 < det2 e₃ (s.steps i)).card) :
    let M := Finset.univ.filter fun w : Fin n =>
      det2 u (s.steps w) < 0 ∧
      0 < det2 e₁ (-(s.steps w)) ∧ 0 < det2 (-(s.steps w)) e₃
    M.card * (q₁ * q₃) ≤ s.enclosingTripleCount := by
  classical
  intro M
  let H₀ := Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)
  let C  := Finset.univ.filter fun i : Fin n => det2 u (s.steps i) < 0
  have hM_sub : M ⊆ C := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hterm : ∀ w ∈ M, q₁ * q₃ ≤ s.leftCount H₀ w * s.rightCount H₀ w := by
    intro w hw
    have ⟨hw_neg, hw_e1, hw_e3⟩ := (Finset.mem_filter.mp hw).2
    have hR : q₁ ≤ s.rightCount H₀ w := by
      refine le_trans hq₁ (Finset.card_le_card fun i hi => ?_)
      have ⟨hi_u, hi_e1⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_u⟩, ?_⟩
      -- Plücker identity:
      -- `det2 u e₁ * det2 (-s_w) s_i = det2 u (-s_w) * det2 e₁ s_i + det2 u s_i * det2 (-s_w) e₁`
      have hpl : det2 u e₁ * det2 (-(s.steps w)) (s.steps i) =
          det2 u (-(s.steps w)) * det2 e₁ (s.steps i) +
          det2 u (s.steps i) * det2 (-(s.steps w)) e₁ := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      have hu_negw : 0 < det2 u (-(s.steps w)) := by
        have : det2 u (-(s.steps w)) = -det2 u (s.steps w) := by
          simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      have hdet_e1_i : det2 e₁ (s.steps i) < 0 := by
        have : det2 e₁ (s.steps i) = -det2 (s.steps i) e₁ := by simp only [det2]; ring
        linarith
      have hdet_w_e1 : det2 (-(s.steps w)) e₁ < 0 := by
        have : det2 (-(s.steps w)) e₁ = -det2 e₁ (-(s.steps w)) := by simp only [det2]; ring
        linarith
      nlinarith
    have hL : q₃ ≤ s.leftCount H₀ w := by
      refine le_trans hq₃ (Finset.card_le_card fun i hi => ?_)
      have ⟨hi_u, hi_e3⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_u⟩, ?_⟩
      have hpl : det2 u e₃ * det2 (-(s.steps w)) (s.steps i) =
          det2 u (-(s.steps w)) * det2 e₃ (s.steps i) +
          det2 u (s.steps i) * det2 (-(s.steps w)) e₃ := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      have hu_negw : 0 < det2 u (-(s.steps w)) := by
        have : det2 u (-(s.steps w)) = -det2 u (s.steps w) := by
          simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      nlinarith
    calc q₁ * q₃ = q₃ * q₁ := mul_comm _ _
      _ ≤ s.leftCount H₀ w * s.rightCount H₀ w := Nat.mul_le_mul hL hR
  calc M.card * (q₁ * q₃)
      = ∑ _w ∈ M, (q₁ * q₃) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ M, s.leftCount H₀ w * s.rightCount H₀ w := Finset.sum_le_sum hterm
    _ ≤ ∑ w ∈ C, s.leftCount H₀ w * s.rightCount H₀ w :=
        Finset.sum_le_sum_of_subset hM_sub
    _ ≤ s.enclosingTripleCount := s.sum_leftCount_mul_rightCount_le_enclosingTripleCount u


/-! ### Section 4: Triple-Density Exponential Bound and Exact `2 / (n - 1)` Dichotomy -/

/-- Every origin-enclosing triple is a bad triple in the sense of `Rwd.HighDepth`. -/
lemma StepList.isBadTriple_of_isOriginEnclosingTriple {n : ℕ} {s : StepList n}
    {T : Finset (Fin n)} (hT : s.IsOriginEnclosingTriple T) :
    T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple T := by
  obtain ⟨hcard, a, b, c, rfl, hab, hbc, hca⟩ := hT
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcard, Or.inr ?_⟩
  exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hca⟩

/-- `s.enclosingTripleCount` is at most the number of `IsBadTriple` 3-subsets. -/
theorem StepList.enclosingTripleCount_le_card_badTriples {n : ℕ} (s : StepList n) :
    s.enclosingTripleCount ≤
      Nat.card {u : Finset (Fin n) //
        u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} := by
  classical
  rw [enclosingTripleCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_le_card fun T hT =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      s.isBadTriple_of_isOriginEnclosingTriple (Finset.mem_filter.mp hT).2⟩

/-- **Triple-Density Exponential Bound**: for every `n ≥ 4` and every zero-sum step list
`s : StepList n`,
`s.treatProb ≤ exp(-65 * enclosingTripleCount s / (162 * n * (n - 1)))`. -/
theorem StepList.treatProb_le_exp_enclosingTripleCount {n : ℕ} (hn : 4 ≤ n) (s : StepList n) :
    s.treatProb ≤
      Real.exp (-(65 : ℝ) * (s.enclosingTripleCount : ℝ) /
        (162 * (n : ℝ) * ((n : ℝ) - 1))) := by
  classical
  let t : ℕ := n / 3
  have ht : 3 * t ≤ n := Nat.mul_div_le n 3
  have ht_ge : (n : ℝ) - 2 ≤ 3 * (t : ℝ) := by
    have : n ≤ 3 * t + 2 := by dsimp only [t]; omega
    have hcast : (n : ℝ) ≤ 3 * (t : ℝ) + 2 := by exact_mod_cast this
    linarith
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
              if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 := by
              refine Finset.sum_congr rfl fun g _ => by rw [Finset.card_filter]
        _ = ∑ π : Equiv.Perm (Fin n), ∑ g : Fin t → Equiv.Perm (Fin 3),
              if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 := Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
                s.IsSimpleWalk (π * permBlock ht g)).card := by
              refine Finset.sum_congr rfl fun π _ => by rw [Finset.card_filter]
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
  have hprob_exp :
      s.treatProb ≤ Real.exp
        (-(65 : ℝ) * (t : ℝ) *
          (Nat.card {u : Finset (Fin n) //
            u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
    rw [hprob_eq, div_le_iff₀ hnfact_pos]
    simpa [mul_comm] using le_trans hcard_le hsum_le
  refine le_trans hprob_exp (Real.exp_le_exp.mpr ?_)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hden1 : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
  have hden2 : (0 : ℝ) < 162 * (n : ℝ) * ((n : ℝ) - 1) := by positivity
  have hB_le : (s.enclosingTripleCount : ℝ) ≤
      (Nat.card {u : Finset (Fin n) //
        u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) := by
    exact_mod_cast s.enclosingTripleCount_le_card_badTriples
  have hB_nn : (0 : ℝ) ≤ (s.enclosingTripleCount : ℝ) := by positivity
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
  rw [show -(65 : ℝ) * (t : ℝ) *
        (Nat.card {u : Finset (Fin n) //
          u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
      -(65 * (t : ℝ) *
        (Nat.card {u : Finset (Fin n) //
          u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) by ring,
    show -(65 : ℝ) * (s.enclosingTripleCount : ℝ) / (162 * (n : ℝ) * ((n : ℝ) - 1)) =
      -(65 * (s.enclosingTripleCount : ℝ) / (162 * (n : ℝ) * ((n : ℝ) - 1))) by ring,
    neg_le_neg_iff, div_le_div_iff₀ hden2 hden1]
  have h1 : 65 * (s.enclosingTripleCount : ℝ) *
      (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
      65 * (s.enclosingTripleCount : ℝ) *
      (54 * (n : ℝ) * ((n : ℝ) - 1) * (3 * (t : ℝ))) := by
    have hfac : 0 ≤ 65 * (s.enclosingTripleCount : ℝ) * (54 * (n : ℝ) * ((n : ℝ) - 1)) := by
      positivity
    nlinarith
  have h2 : 65 * (s.enclosingTripleCount : ℝ) *
      (54 * (n : ℝ) * ((n : ℝ) - 1) * (3 * (t : ℝ))) =
      65 * (t : ℝ) * (s.enclosingTripleCount : ℝ) * (162 * (n : ℝ) * ((n : ℝ) - 1)) := by ring
  have h3 : 65 * (t : ℝ) * (s.enclosingTripleCount : ℝ) * (162 * (n : ℝ) * ((n : ℝ) - 1)) ≤
      65 * (t : ℝ) *
        (Nat.card {u : Finset (Fin n) //
          u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) *
        (162 * (n : ℝ) * ((n : ℝ) - 1)) := by
    have hfac : 0 ≤ 65 * (t : ℝ) * (162 * (n : ℝ) * ((n : ℝ) - 1)) := by positivity
    nlinarith
  linarith

/-- **Triple-Sparsity Dichotomy (Exact `2 / (n - 1)` for Triple-Dense Step Lists)**:
for every `n ≥ 4` and every zero-sum step list `s : StepList n`, if
`(162 / 65) · n · (n - 1) · log n ≤ enclosingTripleCount s`
(in particular whenever `3 · n² · log n ≤ enclosingTripleCount s`), then
`s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem StepList.treatProb_le_two_div_of_enclosingTripleCount {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n)
    (hB : (162 : ℝ) / 65 * (n : ℝ) * ((n : ℝ) - 1) * Real.log (n : ℝ) ≤
      (s.enclosingTripleCount : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine le_trans (s.treatProb_le_exp_enclosingTripleCount hn) ?_
  have h2div : 2 / ((n : ℝ) - 1) = Real.exp (-Real.log (((n : ℝ) - 1) / 2)) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), inv_div]
  rw [h2div]
  apply Real.exp_le_exp.mpr
  have hlog_le : Real.log (((n : ℝ) - 1) / 2) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hden : (0 : ℝ) < 162 * (n : ℝ) * ((n : ℝ) - 1) := by positivity
  rw [show -(65 : ℝ) * (s.enclosingTripleCount : ℝ) / (162 * (n : ℝ) * ((n : ℝ) - 1)) =
      -(65 * (s.enclosingTripleCount : ℝ) / (162 * (n : ℝ) * ((n : ℝ) - 1))) by ring,
    neg_le_neg_iff, le_div_iff₀ hden]
  have hmul : 162 * (n : ℝ) * ((n : ℝ) - 1) * Real.log (n : ℝ) ≤
      65 * (s.enclosingTripleCount : ℝ) := by linarith
  have hstep : Real.log (((n : ℝ) - 1) / 2) * (162 * (n : ℝ) * ((n : ℝ) - 1)) ≤
      Real.log (n : ℝ) * (162 * (n : ℝ) * ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right hlog_le hden.le
  linarith


/-! ### Section 4: Angular Quantile Existence & Unconditional Log-Bound on Middle Sector -/

/-- Every strictly origin-enclosing triple is a bad triple (`IsBadTriple`), so
`s.enclosingTripleCount ≤ s.badTripleCount`. -/
theorem StepList.enclosingTripleCount_le_badTripleCount {n : ℕ} (s : StepList n) :
    s.enclosingTripleCount ≤ s.badTripleCount := by
  classical
  unfold StepList.enclosingTripleCount StepList.badTripleCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card fun T hT => ?_
  have ⟨hcard, a, b, c, hTeq, hab, hbc, hca⟩ := (Finset.mem_filter.mp hT).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  · refine ⟨hcard, Or.inr ⟨a, ?_, b, ?_, c, ?_, hab, hbc, hca⟩⟩ <;> simp [hTeq]

/-- If `1 / n < s.treatProb` (`n ≥ 4`), then `s.enclosingTripleCount ≤ 3 * n² * log n`. -/
theorem StepList.enclosingTripleCount_le_of_treatProb_gt_inv {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (hgt : 1 / (n : ℝ) < s.treatProb) :
    (s.enclosingTripleCount : ℝ) ≤ 3 * (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
  le_trans (by exact_mod_cast s.enclosingTripleCount_le_badTripleCount)
    (s.card_badTriples_le_of_treatProb_gt_inv hn hgt)

/-- **Angular Quantile Existence in an Open Semicircle**:
if no two distinct steps in `H₀ = {i | 0 < det2 u (s.steps i)}` are collinear, then for any
`q₁, q₃ : ℕ` with `q₁ + q₃ + 2 ≤ H₀.card`, there exist `i₁, i₃ ∈ H₀` with
`0 < det2 (s.steps i₁) (s.steps i₃)`, exactly `q₁` steps of `H₀` strictly CW of `s.steps i₁`,
and exactly `q₃` steps of `H₀` strictly CCW of `s.steps i₃`. -/
theorem StepList.exists_angular_quantiles {n : ℕ} (s : StepList n) (u : Plane)
    (hnocol : ∀ i j : Fin n,
      0 < det2 u (s.steps i) → 0 < det2 u (s.steps j) → i ≠ j →
      det2 (s.steps i) (s.steps j) ≠ 0)
    {q₁ q₃ : ℕ}
    (hq : q₁ + q₃ + 2 ≤ (Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)).card) :
    let H₀ := Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)
    ∃ i₁ ∈ H₀, ∃ i₃ ∈ H₀,
      0 < det2 (s.steps i₁) (s.steps i₃) ∧
      (H₀.filter fun i => 0 < det2 (s.steps i) (s.steps i₁)).card = q₁ ∧
      (H₀.filter fun i => 0 < det2 (s.steps i₃) (s.steps i)).card = q₃ := by
  classical
  intro H₀
  have hqH : q₁ + q₃ + 2 ≤ H₀.card := by convert hq
  -- Transitivity of `0 < det2 (s.steps a) (s.steps b)` on `H₀` via Plücker identity.
  have htrans : ∀ a ∈ H₀, ∀ b ∈ H₀, ∀ c ∈ H₀,
      0 < det2 (s.steps a) (s.steps b) → 0 < det2 (s.steps b) (s.steps c) →
      0 < det2 (s.steps a) (s.steps c) := by
    intro a ha b hb c hc hab hbc
    have hua : 0 < det2 u (s.steps a) := (Finset.mem_filter.mp ha).2
    have hub : 0 < det2 u (s.steps b) := (Finset.mem_filter.mp hb).2
    have huc : 0 < det2 u (s.steps c) := (Finset.mem_filter.mp hc).2
    have hpl : det2 u (s.steps b) * det2 (s.steps a) (s.steps c) =
        det2 u (s.steps c) * det2 (s.steps a) (s.steps b) +
        det2 u (s.steps a) * det2 (s.steps b) (s.steps c) := by
      simp only [det2]; ring
    nlinarith
  let cwRank (i : Fin n) : ℕ := (H₀.filter fun j => 0 < det2 (s.steps j) (s.steps i)).card
  have hmono : ∀ a ∈ H₀, ∀ b ∈ H₀, 0 < det2 (s.steps a) (s.steps b) → cwRank a < cwRank b := by
    intro a ha b hb hab
    refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
    · have ⟨hjH, hja⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjH, htrans j hjH a ha b hb hja hab⟩
    · intro hsub
      have ha_in : a ∈ H₀.filter fun j => 0 < det2 (s.steps j) (s.steps b) :=
        Finset.mem_filter.mpr ⟨ha, hab⟩
      have ha_self := (Finset.mem_filter.mp (hsub ha_in)).2
      have h0 : det2 (s.steps a) (s.steps a) = 0 := by simp only [det2]; ring
      linarith
  have hinj : Set.InjOn cwRank H₀ := by
    intro a ha b hb hEq
    by_contra hne
    have hdet := hnocol a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · have hba : 0 < det2 (s.steps b) (s.steps a) := by
        have : det2 (s.steps b) (s.steps a) = -det2 (s.steps a) (s.steps b) := by
          simp only [det2]; ring
        linarith
      exact (ne_of_lt (hmono b hb a ha hba)) hEq.symm
    · exact (ne_of_lt (hmono a ha b hb hgt)) hEq
  have himg_sub : H₀.image cwRank ⊆ Finset.range H₀.card := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
    intro hsub
    have hi_in := (Finset.mem_filter.mp (hsub hi)).2
    have h0 : det2 (s.steps i) (s.steps i) = 0 := by simp only [det2]; ring
    linarith
  have himg_eq : H₀.image cwRank = Finset.range H₀.card :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
  have hq1_mem : q₁ ∈ H₀.image cwRank := by
    rw [himg_eq, Finset.mem_range]; omega
  have hq3_mem : H₀.card - 1 - q₃ ∈ H₀.image cwRank := by
    rw [himg_eq, Finset.mem_range]; omega
  obtain ⟨i₁, hi₁, hrank1⟩ := Finset.mem_image.mp hq1_mem
  obtain ⟨i₃, hi₃, hrank3⟩ := Finset.mem_image.mp hq3_mem
  have hi1_lt_i3 : 0 < det2 (s.steps i₁) (s.steps i₃) := by
    have hne : i₁ ≠ i₃ := by intro h; subst h; omega
    have hdet := hnocol i₁ i₃ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₃).2 hne
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · have h31 : 0 < det2 (s.steps i₃) (s.steps i₁) := by
        have : det2 (s.steps i₃) (s.steps i₁) = -det2 (s.steps i₁) (s.steps i₃) := by
          simp only [det2]; ring
        linarith
      have := hmono i₃ hi₃ i₁ hi₁ h31; omega
    · exact hgt
  have hccw3 : (H₀.filter fun i => 0 < det2 (s.steps i₃) (s.steps i)).card = q₃ := by
    let L := H₀.filter fun i => 0 < det2 (s.steps i) (s.steps i₃)
    let R := H₀.filter fun i => 0 < det2 (s.steps i₃) (s.steps i)
    have hpart : L ∪ R = H₀.erase i₃ := by
      ext j; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, h1⟩ | ⟨hj, h2⟩)
        · refine ⟨fun heq => ?_, hj⟩
          subst heq; have h0 : det2 (s.steps j) (s.steps j) = 0 := by simp only [det2]; ring
          linarith
        · refine ⟨fun heq => ?_, hj⟩
          subst heq; have h0 : det2 (s.steps j) (s.steps j) = 0 := by simp only [det2]; ring
          linarith
      · rintro ⟨hne, hj⟩
        have hdet := hnocol j i₃ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi₃).2 hne
        rcases lt_or_gt_of_ne hdet with hlt | hgt
        · refine Or.inr ⟨hj, ?_⟩
          have : det2 (s.steps i₃) (s.steps j) = -det2 (s.steps j) (s.steps i₃) := by
            simp only [det2]; ring
          linarith
        · exact Or.inl ⟨hj, hgt⟩
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]; intro j hjL hjR
      have h1 := (Finset.mem_filter.mp hjL).2
      have h2 := (Finset.mem_filter.mp hjR).2
      have : det2 (s.steps i₃) (s.steps j) = -det2 (s.steps j) (s.steps i₃) := by
        simp only [det2]; ring
      linarith
    have hsum : L.card + R.card = H₀.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_erase_of_mem hi₃]
    have hL : L.card = H₀.card - 1 - q₃ := hrank3
    have hR : R.card = q₃ := by omega
    exact hR
  exact ⟨i₁, hi₁, i₃, hi₃, hi1_lt_i3, hrank1, hccw3⟩

/-- **Unconditional Triple-Sparse Middle-Sector Log-Bound**:
for any `n ≥ 4`, any step list `s : StepList n` with `1 / n < s.treatProb`, any direction
`u : Plane` such that `H₀ = {i | 0 < det2 u (s.steps i)}` has no two collinear steps, and any
`q₁, q₃ : ℕ` with `q₁ + q₃ + 2 ≤ H₀.card`, there exist `i₁, i₃ ∈ H₀` with
`0 < det2 (s.steps i₁) (s.steps i₃)` whose open middle minority sector `M` satisfies
`(M.card : ℝ) * (q₁ * q₃ : ℝ) ≤ 3 * n² * log n`. -/
theorem StepList.exists_quantile_middle_sector_le_log {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (hgt : 1 / (n : ℝ) < s.treatProb) (u : Plane)
    (hnocol : ∀ i j : Fin n,
      0 < det2 u (s.steps i) → 0 < det2 u (s.steps j) → i ≠ j →
      det2 (s.steps i) (s.steps j) ≠ 0)
    {q₁ q₃ : ℕ}
    (hq : q₁ + q₃ + 2 ≤ (Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)).card) :
    let H₀ := Finset.univ.filter fun i : Fin n => 0 < det2 u (s.steps i)
    ∃ i₁ ∈ H₀, ∃ i₃ ∈ H₀,
      0 < det2 (s.steps i₁) (s.steps i₃) ∧
      (H₀.filter fun i => 0 < det2 (s.steps i) (s.steps i₁)).card = q₁ ∧
      (H₀.filter fun i => 0 < det2 (s.steps i₃) (s.steps i)).card = q₃ ∧
      ((Finset.univ.filter fun w : Fin n =>
        det2 u (s.steps w) < 0 ∧
        0 < det2 (s.steps i₁) (-(s.steps w)) ∧
        0 < det2 (-(s.steps w)) (s.steps i₃)).card : ℝ) * ((q₁ : ℝ) * (q₃ : ℝ)) ≤
        3 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  classical
  intro H₀
  obtain ⟨i₁, hi₁, i₃, hi₃, h13, hq1, hq3⟩ := s.exists_angular_quantiles u hnocol hq
  refine ⟨i₁, hi₁, i₃, hi₃, h13, hq1, hq3, ?_⟩
  have he1 : 0 < det2 u (s.steps i₁) := (Finset.mem_filter.mp hi₁).2
  have he3 : 0 < det2 u (s.steps i₃) := (Finset.mem_filter.mp hi₃).2
  have hq1' : q₁ ≤ (Finset.univ.filter fun i : Fin n =>
      0 < det2 u (s.steps i) ∧ 0 < det2 (s.steps i) (s.steps i₁)).card := by
    rw [← hq1]; apply Finset.card_le_card; intro i hi
    have ⟨hiH, hi1⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiH).2, hi1⟩
  have hq3' : q₃ ≤ (Finset.univ.filter fun i : Fin n =>
      0 < det2 u (s.steps i) ∧ 0 < det2 (s.steps i₃) (s.steps i)).card := by
    rw [← hq3]; apply Finset.card_le_card; intro i hi
    have ⟨hiH, hi3⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiH).2, hi3⟩
  have hnat := s.card_middle_sector_mul_le_enclosingTripleCount u (s.steps i₁) (s.steps i₃)
    he1 he3 hq1' hq3'
  have hreal : ((Finset.univ.filter fun w : Fin n =>
      det2 u (s.steps w) < 0 ∧
      0 < det2 (s.steps i₁) (-(s.steps w)) ∧
      0 < det2 (-(s.steps w)) (s.steps i₃)).card : ℝ) * ((q₁ : ℝ) * (q₃ : ℝ)) ≤
      (s.enclosingTripleCount : ℝ) := by
    have : (((Finset.univ.filter fun w : Fin n =>
        det2 u (s.steps w) < 0 ∧
        0 < det2 (s.steps i₁) (-(s.steps w)) ∧
        0 < det2 (-(s.steps w)) (s.steps i₃)).card * (q₁ * q₃) : ℕ) : ℝ) ≤
        (s.enclosingTripleCount : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul] using this
  exact le_trans hreal (s.enclosingTripleCount_le_of_treatProb_gt_inv hn hgt)

end Rwd

end
