/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.LowDepth
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Location-selected flank exclusions

The transverse height of a label relative to a positive center is its determinant
with that center divided by the center's horizontal advance. Comparing absolute determinants
picks a fatal order even if contact occurs at an endpoint. The disjoint offset slots form
a Boolean cube after conditioning on the unordered pair at each flank and the remaining
slots. Averaging its exact survival fraction gives a finite bound on actual simplicity for
any set of designated labels without any independence assumption on the original edges.
An insertion estimate for the exponential moment of nonisolated centers then removes
the placement average, giving a deterministic bound in terms of background pair counts.
-/

@[expose] public section

namespace Rwd.FlankScan

open Finset Fin.NatCast

/-- An unordered flank pair passes the strict width and transverse straddling tests. -/
def Qualifies (p a b : Plane) : Prop :=
  0 < p.1 ∧ a.1 < 0 ∧ b.1 < 0 ∧ 0 < p.1 + a.1 + b.1 ∧ det2 p a * det2 p b < 0

private lemma qualifies_swap {p a b : Plane} (h : Qualifies p a b) : Qualifies p b a := by
  obtain ⟨hp, ha, hb, hw, hd⟩ := h
  exact ⟨hp, hb, ha, by linarith, by rwa [mul_comm]⟩

private lemma det_range {p a b : Plane} (hp : 0 < p.1) (ha : a.1 < 0) (hb : b.1 < 0)
    (hw : 0 < p.1 + a.1 + b.1) {u v z : ℝ}
    (hu : 0 < u) (hv : u ≤ v) (hz : p.1 * z = -b.1 * u + -a.1 * v) :
    0 < z ∧ z ≤ v := by
  have hv' : 0 < v := hu.trans_le hv
  have h1 : 0 < -b.1 * u := mul_pos (by linarith) hu
  have h2 : 0 < -a.1 * v := mul_pos (by linarith) hv'
  have h3 := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ -b.1)
  have h4 := mul_pos hw hv'
  constructor
  · exact pos_of_mul_pos_right (by linarith : 0 < p.1 * z) hp.le
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h3, h4, hz]

private lemma badOrder {n : ℕ} (s : StepList n) (p a b : Fin n)
    (h : Qualifies (s.steps p) (s.steps a) (s.steps b))
    (hle : |det2 (s.steps p) (s.steps a)| ≤ |det2 (s.steps p) (s.steps b)|) :
    s.IsBadTripleOrder p a b ∧ s.IsBadTripleOrder b a p := by
  let P := s.steps p
  let A := s.steps a
  let B := s.steps b
  obtain ⟨hp, ha, hb, hw, hd⟩ := h
  change det2 P A * det2 P B < 0 at hd
  change |det2 P A| ≤ |det2 P B| at hle
  change 0 < P.1 at hp
  change A.1 < 0 at ha
  change B.1 < 0 at hb
  change 0 < P.1 + A.1 + B.1 at hw
  change (_ ∨ _ ∨ (_ ∧ _ ∧ _ ∧ _ ∧ _) ∨ _) ∧ (_ ∨ _ ∨ _ ∨ _)
  rcases mul_neg_iff.mp hd with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [abs_of_pos hA, abs_of_neg hB] at hle
    obtain ⟨hz, hz'⟩ := det_range hp ha hb hw hA hle
      (z := det2 A B) (by simp only [det2]; ring)
    have hBP : det2 B P = -det2 P B := det2_swap P B
    constructor
    · exact Or.inr (Or.inr (Or.inr
        ⟨by change 0 < det2 B P; linarith, hA, hz, by change _ ≤ det2 B P; linarith,
          by change _ ≤ det2 B P; linarith⟩))
    · exact Or.inr (Or.inr (Or.inl
        ⟨by change 0 < det2 B P; linarith, hA, hz, by change _ ≤ det2 B P; linarith,
          by change _ ≤ det2 B P; linarith⟩))
  · rw [abs_of_neg hA, abs_of_pos hB] at hle
    obtain ⟨hz, hz'⟩ := det_range hp ha hb hw (neg_pos.mpr hA) hle
      (z := det2 B A) (by simp only [det2]; ring)
    have hAP : det2 A P = -det2 P A := det2_swap P A
    constructor
    · exact Or.inr (Or.inr (Or.inl
        ⟨hB, hz, by change 0 < det2 A P; linarith, hz',
          by change det2 A P ≤ _; linarith⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hB, hz, by change 0 < det2 A P; linarith, hz',
          by change det2 A P ≤ _; linarith⟩))

private lemma cyclic_bad {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : Fin n)
    (h : s.IsBadTripleOrder (π k) (π (k + 1)) (π (k + 2))) : ¬ s.IsSimpleWalk π := by
  let τ := π * Equiv.addRight k
  have hb : s.IsBadTripleOrder (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) (τ ⟨2, by omega⟩) := by
    have e1 : (⟨1, by omega⟩ : Fin n) = 1 := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    have e2 : (⟨2, by omega⟩ : Fin n) = 2 := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (show 2 < n by omega)]
    rw [show (⟨0, by omega⟩ : Fin n) = 0 by rfl, e1, e2]
    change s.IsBadTripleOrder (π (0 + k)) (π (1 + k)) (π (2 + k))
    simpa only [zero_add, add_comm k] using h
  exact fun hs => s.not_isSimpleWalk_of_isBadTripleOrder hn τ 0 (by omega) hb
    ((isSimpleWalk_comp_addRight s π k).mpr hs)


/-- Symmetrically encoded circular window: `k` is the slot two places before its center.
The first bit selects the side (false for left); the second is false for near, true for far. -/
def flankSlot {n : ℕ} [NeZero n] (k : Fin n) : Bool → Bool → Fin n
  | false, false => k + 1
  | false, true => k
  | true, false => k + 3
  | true, true => k + 4

private lemma bad_flank {n : ℕ} [NeZero n] (hn : 5 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (side : Bool)
    (h : Qualifies (s.steps (π (k + 2))) (s.steps (π (flankSlot k side false)))
      (s.steps (π (flankSlot k side true))))
    (hle : |det2 (s.steps (π (k + 2))) (s.steps (π (flankSlot k side false)))| ≤
      |det2 (s.steps (π (k + 2))) (s.steps (π (flankSlot k side true)))|) :
    ¬ s.IsSimpleWalk π := by
  have hb := badOrder s _ _ _ h hle
  cases side with
  | false => exact cyclic_bad (by omega) s π k hb.2
  | true =>
    apply cyclic_bad (by omega) s π (k + 2)
    have h₁ : (2 : Fin n) + 1 = 3 := by
      apply Fin.ext
      change (2 % n + 1 % n) % n = 3 % n
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    have h₂ : (2 : Fin n) + 2 = 4 := by
      apply Fin.ext
      change (2 % n + 2 % n) % n = 4 % n
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    simpa only [flankSlot, add_assoc, h₁, h₂] using hb.1

/-- Retain the windows disjoint from every other candidate window. A five-slot window is
indexed by its leftmost slot; its center sits two positions later, modulo `n`. -/
def isolated {n : ℕ} [NeZero n] (T : Finset (Fin n)) : Finset (Fin n) :=
  T.filter fun k => ∀ l ∈ T, l ≠ k → ∀ a b : Fin 5, k + (a.val : Fin n) ≠ l + (b.val : Fin n)

section
variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (T : Finset (Fin n))

private def offset : Bool → Bool → Fin 5
  | false, false => 1
  | false, true => 0
  | true, false => 3
  | true, true => 4

private lemma slot_eq (k : Fin n) (d b : Bool) :
    flankSlot k d b = k + ((offset d b).val : Fin n) := by
  cases d <;> cases b <;> simp [flankSlot, offset]

include hn in
private lemma coord_inj (i j : Fin 5) (h : (i.val : Fin n) = (j.val : Fin n)) : i = j := by
  have h' := congrArg Fin.val h
  apply Fin.ext
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt (show i.val < n by omega),
    Nat.mod_eq_of_lt (show j.val < n by omega)] using h'

/-- Injective enumeration of all selected near and far slots on both sides. -/
def slots (hn : 5 ≤ n) (T : Finset (Fin n)) : ((isolated T × Bool) × Bool) ↪ Fin n where
  toFun x := flankSlot x.1.1.val x.1.2 x.2
  inj' := by
    rintro ⟨⟨k, d⟩, b⟩ ⟨⟨l, e⟩, c⟩ h
    change flankSlot k.val d b = flankSlot l.val e c at h
    rw [slot_eq, slot_eq] at h
    have hk := (mem_filter.mp k.property).2
    have hkl : l.val = k.val := by
      by_contra hne
      exact hk l.val (mem_filter.mp l.property).1 hne _ _ h
    obtain rfl : l = k := Subtype.ext hkl
    have ho := coord_inj hn _ _ (add_left_cancel h)
    cases d <;> cases e <;> cases b <;> cases c <;> first | rfl | contradiction

private lemma center_else (k : Fin n) (hk : k ∈ T) :
    (k + 2 : Fin n) ∉ Set.range (slots hn T) := by
  rintro ⟨⟨⟨l, d⟩, b⟩, eq⟩
  change flankSlot l.val d b = k + 2 at eq
  rw [slot_eq] at eq
  have eq' : l.val + ((offset d b).val : Fin n) = k + (((2 : Fin 5).val : ℕ) : Fin n) := eq
  by_cases h : k = l.val
  · rw [← h] at eq'
    have ho := coord_inj hn _ _ (add_left_cancel eq')
    cases d <;> cases b <;> contradiction
  · exact (mem_filter.mp l.property).2 k hk h _ _ eq'


/-- An orientation fiber: fix all other slots and expose the unordered pairs of labels
separately on each selected flank. Nothing here conditions on simplicity. -/
def InFiber (π σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x ∉ Set.range (slots hn T), σ x = π x) ∧
    ∀ f, ∃ b : Bool, ∀ t : Bool, σ (slots hn T (f, t)) = π (slots hn T (f, b ^^ t))

/-- Independently reverse the pairs indexed by true bits. -/
def xorPerm {F : Type*} (z : F → Bool) : Equiv.Perm (F × Bool) where
  toFun x := (x.1, z x.1 ^^ x.2)
  invFun x := (x.1, z x.1 ^^ x.2)
  left_inv := by rintro ⟨f, b⟩; simp
  right_inv := by rintro ⟨f, b⟩; simp

/-- Apply the selected pair flips to the actual numbered slots. -/
noncomputable def assemble (π : Equiv.Perm (Fin n)) (z : isolated T × Bool → Bool) :
    Equiv.Perm (Fin n) := π * (xorPerm z).viaEmbedding (slots hn T)

private lemma assemble_slot (π : Equiv.Perm (Fin n)) (z : isolated T × Bool → Bool)
    (f : isolated T × Bool) (b : Bool) :
    assemble hn T π z (slots hn T (f, b)) = π (slots hn T (f, z f ^^ b)) := by
  simp only [assemble, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply, xorPerm,
    Equiv.coe_fn_mk]

private lemma assemble_else (π : Equiv.Perm (Fin n)) (z : isolated T × Bool → Bool)
    (x : Fin n) (hx : x ∉ Set.range (slots hn T)) : assemble hn T π z x = π x := by
  simp only [assemble, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]

private lemma assemble_inj (π : Equiv.Perm (Fin n)) : Function.Injective (assemble hn T π) := by
  intro u v eq
  funext f
  have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ (slots hn T (f, false))) eq
  simp only [assemble_slot, Bool.xor_false, π.injective.eq_iff, (slots hn T).injective.eq_iff,
    Prod.mk.injEq, true_and] at h
  exact h

private lemma fiber_iff (π σ : Equiv.Perm (Fin n)) :
    InFiber hn T π σ ↔ ∃ z, assemble hn T π z = σ := by
  constructor
  · rintro ⟨he, hf⟩
    choose z hz using hf
    refine ⟨z, Equiv.ext fun x => ?_⟩
    by_cases h : x ∈ Set.range (slots hn T)
    · obtain ⟨⟨f, b⟩, rfl⟩ := h
      rw [assemble_slot, hz]
    · rw [assemble_else hn T π z x h, he x h]
  · rintro ⟨z, rfl⟩
    exact ⟨assemble_else hn T π z, fun f => ⟨z f, assemble_slot hn T π z f⟩⟩

/-- The full fiber of all oriented realizations with these pairs and outside slots has exactly
four choices per isolated center. -/
theorem card_fiber (π : Equiv.Perm (Fin n)) :
    Nat.card {σ // InFiber hn T π σ} = 2 ^ (2 * (isolated T).card) := by
  classical
  let e : (isolated T × Bool → Bool) ≃ {σ // InFiber hn T π σ} :=
    Equiv.ofBijective (fun z => ⟨assemble hn T π z, (fiber_iff hn T π _).mpr ⟨z, rfl⟩⟩)
      ⟨fun _ _ h => assemble_inj hn T π (congrArg Subtype.val h), fun ⟨σ, h⟩ => by
        obtain ⟨z, rfl⟩ := (fiber_iff hn T π σ).mp h
        exact ⟨z, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [Nat.mul_comm]


/-- Flanks whose two exposed labels straddle their realized center and fit within its width. -/
noncomputable def qualifying (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Finset (isolated T × Bool) := by
  classical
  exact univ.filter fun f => Qualifies (s.steps (π (f.1.val + 2)))
    (s.steps (π (slots hn T (f, false)))) (s.steps (π (slots hn T (f, true))))

/-- Sole permitted bit on a qualifying pair in the designated-orientation relaxation. -/
noncomputable def allowedBit (s : StepList n) (π : Equiv.Perm (Fin n))
    (f : isolated T × Bool) : Bool := by
  classical
  let p := s.steps (π (f.1.val + 2))
  let h := fun b => |det2 p (s.steps (π (slots hn T (f, b))))|
  exact decide (h false ≤ h true)

/-- Product of allowed bit sets for a fixed exposure. -/
noncomputable def box (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Finset (isolated T × Bool → Bool) := by
  classical
  exact Fintype.piFinset fun f =>
    if f ∈ qualifying hn T s π then {allowedBit hn T s π f} else univ

private lemma simple_mem_box (s : StepList n) (π : Equiv.Perm (Fin n))
    (z : isolated T × Bool → Bool) (hs : s.IsSimpleWalk (assemble hn T π z)) :
    z ∈ box hn T s π := by
  classical
  rw [box, Fintype.mem_piFinset]
  intro f
  split_ifs with hf
  · rw [mem_singleton]
    by_contra hne
    have qual := (mem_filter.mp hf).2
    apply bad_flank hn s (assemble hn T π z) f.1.val f.2 _ _ hs
    · change Qualifies (s.steps (assemble hn T π z (f.1.val + 2)))
        (s.steps (assemble hn T π z (slots hn T (f, false))))
        (s.steps (assemble hn T π z (slots hn T (f, true))))
      rw [assemble_else hn T π z _ (center_else hn T _ (mem_filter.mp f.1.property).1),
        assemble_slot, assemble_slot]
      cases h : z f
      · exact qual
      · exact qualifies_swap qual
    · change |det2 (s.steps (assemble hn T π z (f.1.val + 2)))
          (s.steps (assemble hn T π z (slots hn T (f, false))))| ≤
        |det2 (s.steps (assemble hn T π z (f.1.val + 2)))
          (s.steps (assemble hn T π z (slots hn T (f, true))))|
      rw [assemble_else hn T π z _ (center_else hn T _ (mem_filter.mp f.1.property).1),
        assemble_slot, assemble_slot]
      cases h : z f <;> simp_all [allowedBit]; linarith
  · exact mem_univ _

/-- Realizations avoiding one designated fatal order on each qualifying flank. In case of an
absolute-height tie we forbid the orientation of the given reference permutation `π`; either
order actually forces closed-segment contact. -/
noncomputable def survivors (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := (box hn T s π).image (assemble hn T π)

/-- Exact conditional count for the relaxed two-sided scan. -/
theorem card_survivors (s : StepList n) (π : Equiv.Perm (Fin n)) :
    (survivors hn T s π).card =
      2 ^ (2 * (isolated T).card - (qualifying hn T s π).card) := by
  classical
  rw [survivors, card_image_of_injective _ (assemble_inj hn T π), box, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_singleton, card_univ, Fintype.card_bool]
  rw [prod_ite]
  have he : univ.filter (fun f => f ∉ qualifying hn T s π) = (qualifying hn T s π)ᶜ := by
    ext f
    simp
  simp [he, card_compl, Nat.mul_comm]

/-- Simplicity implies survival of the relaxed scan in the actual permutation fiber. -/
theorem mem_survivors_of_simple (s : StepList n) {π σ : Equiv.Perm (Fin n)}
    (hf : InFiber hn T π σ) (hs : s.IsSimpleWalk σ) : σ ∈ survivors hn T s π := by
  obtain ⟨z, rfl⟩ := (fiber_iff hn T π σ).mp hf
  exact mem_image.mpr ⟨z, simple_mem_box hn T s π z hs, rfl⟩


/-- With only pair orientations hidden, the simplicity fraction is at most `1 / 2^S`.
The denominator is the actual number of full permutations in this exposure. -/
theorem conditional_simple_le (s : StepList n) (π : Equiv.Perm (Fin n)) :
    (Nat.card {σ // InFiber hn T π σ ∧ s.IsSimpleWalk σ} : ℝ) /
      Nat.card {σ // InFiber hn T π σ} ≤ 1 / (2 : ℝ) ^ (qualifying hn T s π).card := by
  classical
  have h := Nat.card_le_card_of_injective
    (fun x : {σ // InFiber hn T π σ ∧ s.IsSimpleWalk σ} =>
      (⟨x.val, mem_survivors_of_simple hn T s x.property.1 x.property.2⟩ :
        survivors hn T s π))
    (fun _ _ e => Subtype.ext (congrArg (fun x : survivors hn T s π => x.val) e))
  rw [Nat.card_eq_fintype_card (α := survivors hn T s π), Fintype.card_coe, card_survivors] at h
  have hc := card_le_univ (qualifying hn T s π)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hc
  rw [card_fiber]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ) ^ (2 * (isolated T).card - (qualifying hn T s π).card) *
          2 ^ (qualifying hn T s π).card := by gcongr; exact_mod_cast h
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

/-- Window starts for a set of designated center labels, after exposing their positions. -/
def starts (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun k => π (k + 2) ∈ J

private lemma starts_eq {π σ : Equiv.Perm (Fin n)} (J : Finset (Fin n))
    (hf : InFiber hn (starts J π) π σ) : starts J σ = starts J π := by
  have hs : ∀ k ∈ starts J π, σ (k + 2) = π (k + 2) := fun k hk =>
    hf.1 _ (center_else hn (starts J π) k hk)
  ext k
  simp only [starts, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    let t := π.symm (σ (k + 2)) - 2
    have ht : t + 2 = π.symm (σ (k + 2)) := sub_add_cancel _ _
    have hm : t ∈ starts J π := by simpa [starts, ht] using h
    have he := hs t hm
    rw [ht, π.apply_symm_apply] at he
    have he' := σ.injective he
    rwa [← he', π.apply_symm_apply]
  · intro h
    rwa [hs k (by simpa [starts] using h)]

private lemma inFiber_symm {π σ : Equiv.Perm (Fin n)} (hf : InFiber hn T π σ) :
    InFiber hn T σ π := by
  refine ⟨fun x hx => (hf.1 x hx).symm, fun f => ?_⟩
  obtain ⟨b, hb⟩ := hf.2 f
  exact ⟨b, fun t => by simpa using (hb (b ^^ t)).symm⟩

/-- The row of the random-location exposure in the space of all permutations. -/
def SameExposure (J : Finset (Fin n)) (π σ : Equiv.Perm (Fin n)) : Prop :=
  InFiber hn (starts J π) π σ

private lemma sameExposure_comm (J : Finset (Fin n)) (π σ : Equiv.Perm (Fin n)) :
    SameExposure hn J π σ ↔ SameExposure hn J σ π := by
  suffices H : ∀ π σ, SameExposure hn J π σ → SameExposure hn J σ π from ⟨H π σ, H σ π⟩
  intro p q h
  unfold SameExposure at h ⊢
  rw [starts_eq hn J h]
  exact inFiber_symm hn _ h


private lemma sum_mask {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (w : ℝ) :
    (∑ x, if P x then w else 0) = (Nat.card {x // P x} : ℝ) * w := by
  rw [← sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_const, nsmul_eq_mul]

/-- Unconditional uniform-permutation bound for designated labels at random locations.
The summand uses the number of qualifying unordered pairs actually exposed on both sides
of the isolated centers in this permutation, not the independent-draw approximation. -/
theorem treatProb_le_scan (s : StepList n) (J : Finset (Fin n)) :
    s.treatProb ≤ (∑ π : Equiv.Perm (Fin n),
      1 / (2 : ℝ) ^ (qualifying hn (starts J π) s π).card) / n.factorial := by
  classical
  let E := SameExposure hn J
  let w := fun π : Equiv.Perm (Fin n) => 1 / (2 : ℝ) ^ (2 * (isolated (starts J π)).card)
  let K := fun π σ => if E π σ ∧ s.IsSimpleWalk σ then w π else 0
  have rows : ∀ π, ∑ σ, K π σ ≤ 1 / (2 : ℝ) ^ (qualifying hn (starts J π) s π).card := by
    intro π
    rw [show (∑ σ, K π σ) = _ from sum_mask _ (w π)]
    have h := conditional_simple_le hn (starts J π) s π
    rw [card_fiber] at h
    push_cast at h
    simpa only [K, E, SameExposure, w, one_div, div_eq_mul_inv, one_mul] using h
  have cols : ∀ σ, ∑ π, K π σ = if s.IsSimpleWalk σ then 1 else 0 := by
    intro σ
    by_cases hs : s.IsSimpleWalk σ
    · simp only [hs, ↓reduceIte]
      calc
        ∑ π, K π σ = ∑ π, if E σ π then w σ else 0 := by
          apply sum_congr rfl
          intro π _
          by_cases he : E π σ
          · have he' : E σ π := (sameExposure_comm hn J π σ).mp he
            simp only [K, he, hs, and_self, he', ↓reduceIte]
            simp only [w, starts_eq hn J he]
          · have he' : ¬ E σ π := (sameExposure_comm hn J π σ).not.mp he
            simp [K, he, he']
        _ = _ := by
          rw [sum_mask]
          change (Nat.card {π // InFiber hn (starts J σ) σ π} : ℝ) * _ = 1
          rw [card_fiber]
          simp [w]
    · simp [K, hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), if s.IsSimpleWalk σ then (1 : ℝ) else 0 := by
      rw [sum_mask, mul_one]
    _ = ∑ σ, ∑ π, K π σ := by simp_rw [cols]
    _ = ∑ π, ∑ σ, K π σ := sum_comm
    _ ≤ _ := sum_le_sum fun π _ => rows π


/-- All slots except the known center locations; permutations supported here give the exact
conditional law after revealing where every designated label occurs. -/
def background : Finset (Fin n) := univ.filter fun x => x - 2 ∉ T

/-- Designate the near/far order with smaller absolute transverse height first. At equality,
the smaller background slot in the reference numbering is chosen as the near one. -/
def Fatal (s : StepList n) (π : Equiv.Perm (Fin n)) (p : Fin n) (ab : Fin n × Fin n) : Prop :=
  let A := s.steps (π ab.1)
  let B := s.steps (π ab.2)
  let P := s.steps (π p)
  Qualifies P A B ∧
    (|det2 P A| < |det2 P B| ∨ (|det2 P A| = |det2 P B| ∧ ab.1 < ab.2))

/-- One designated order per unordered qualifying background pair. -/
noncomputable def badCount (s : StepList n) (π : Equiv.Perm (Fin n)) (p : Fin n) : ℕ := by
  classical
  exact (((background T) ×ˢ (background T)).filter (Fatal s π p)).card

private lemma slot_background (f : isolated T × Bool) (b : Bool) :
    slots hn T (f, b) ∈ background T := by
  rw [background, mem_filter]
  refine ⟨mem_univ _, fun h => ?_⟩
  apply center_else hn T _ h
  rw [sub_add_cancel]
  exact Set.mem_range_self _

omit [NeZero n] in
private lemma fixed_off {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)} (h : τ ∈ permsOfFinset B)
    (x : Fin n) (hx : x ∉ B) : τ x = x :=
  by_contra fun hn => hx (mem_perms_of_finset_iff.mp h hn)

omit [NeZero n] in
private lemma maps_bg {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)}
    (h : τ ∈ permsOfFinset B) {x : Fin n} (hx : x ∈ B) : τ x ∈ B := by
  by_contra hn
  have eq := τ.injective (fixed_off h _ hn)
  exact hn (eq.symm ▸ hx)

private def pairRead (τ : Equiv.Perm (Fin n)) (f : isolated T × Bool) : Fin n × Fin n :=
  (τ (slots hn T (f, false)), τ (slots hn T (f, true)))

private lemma center_fixed {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ permsOfFinset (background T))
    (k : Fin n) (hk : k ∈ T) : τ (k + 2) = k + 2 := fixed_off hτ _ (by simp [background, hk])

private lemma not_fatal_of_simple (s : StepList n) (π τ : Equiv.Perm (Fin n))
    (hτ : τ ∈ permsOfFinset (background T)) (hs : s.IsSimpleWalk (π * τ))
    (f : isolated T × Bool) : ¬ Fatal s π (f.1.val + 2) (pairRead hn T τ f) := by
  rintro ⟨hq, hl⟩
  have he := center_fixed T hτ f.1.val (mem_filter.mp f.1.property).1
  have hle := hl.elim le_of_lt (fun h => h.1.le)
  apply bad_flank hn s (π * τ) f.1.val f.2 _ _ hs
  · simpa only [Equiv.Perm.mul_apply, he, pairRead, slots, Function.Embedding.coeFn_mk] using hq
  · simpa only [Equiv.Perm.mul_apply, he, pairRead, slots, Function.Embedding.coeFn_mk] using hle

private lemma tuple_capacity (L : Finset (Equiv.Perm (Fin n)))
    (hL : L ⊆ permsOfFinset (background T)) (v : isolated T × Bool → Fin n × Fin n) :
    (L.filter fun τ => pairRead hn T τ = v).card ≤
      ((background T).card - 4 * (isolated T).card).factorial := by
  classical
  let S := univ.map (slots hn T)
  have hS : S ⊆ background T := by
    intro x hx
    obtain ⟨⟨f, b⟩, _, rfl⟩ := mem_map.mp hx
    exact slot_background hn T f b
  have hc : S.card = 4 * (isolated T).card := by simp [S]; omega
  rw [← hc, ← card_sdiff_of_subset hS, ← card_perms_of_finset]
  let F := L.filter fun τ => pairRead hn T τ = v
  by_cases hem : F.Nonempty
  · obtain ⟨ρ, hρ⟩ := hem
    obtain ⟨hρL, hρv⟩ := mem_filter.mp hρ
    apply card_le_card_of_injOn (fun τ => ρ⁻¹ * τ)
    · intro τ hτ
      obtain ⟨hτL, hτv⟩ := mem_filter.mp hτ
      apply mem_perms_of_finset_iff.mpr
      intro x hx
      rw [mem_sdiff]
      constructor
      · by_contra ho
        apply hx
        change ρ.symm (τ x) = x
        exact ρ.symm_apply_eq.mpr ((fixed_off (hL hτL) x ho).trans (fixed_off (hL hρL) x ho).symm)
      · intro hxS
        obtain ⟨⟨f, b⟩, _, rfl⟩ := mem_map.mp hxS
        have ee := congrFun (hτv.trans hρv.symm) f
        have ef : τ (slots hn T (f, b)) = ρ (slots hn T (f, b)) := by
          cases b
          · exact congrArg Prod.fst ee
          · exact congrArg Prod.snd ee
        exact hx (by simp [Equiv.Perm.mul_apply, ef])
    · exact (mul_right_injective _).injOn
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem]
    simp

include hn in
/-- Fixed center placement: an explicit factorial-capacity upper bound for simple walks.
The product ranges over both flanks of every isolated center and counts ordered samples
with replacement. The capacity factor restores sampling without replacement; the original
flanks need not be independent. -/
theorem fixed_placement_count (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Nat.card {τ // τ ∈ permsOfFinset (background T) ∧ s.IsSimpleWalk (π * τ)} ≤
      ((background T).card - 4 * (isolated T).card).factorial *
        ∏ f : isolated T × Bool, ((background T).card ^ 2 - badCount T s π (f.1.val + 2)) := by
  classical
  let L := (permsOfFinset (background T)).filter fun τ => s.IsSimpleWalk (π * τ)
  let A := fun f : isolated T × Bool =>
    ((background T) ×ˢ (background T)).filter fun ab => ¬ Fatal s π (f.1.val + 2) ab
  have h : ∀ τ ∈ L, pairRead hn T τ ∈ Fintype.piFinset A := by
    intro τ hτ
    obtain ⟨hτ, hs⟩ := mem_filter.mp hτ
    rw [Fintype.mem_piFinset]
    intro f
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨maps_bg hτ (slot_background hn T f false), maps_bg hτ (slot_background hn T f true)⟩,
      not_fatal_of_simple hn T s π τ hτ hs f⟩
  have hc := card_le_mul_card_image_of_maps_to h _
    (fun v _ => tuple_capacity hn T L (filter_subset _ _) v)
  have hA (f : isolated T × Bool) :
      (A f).card = (background T).card ^ 2 - badCount T s π (f.1.val + 2) := by
    have h' := card_filter_add_card_filter_not (s := background T ×ˢ background T)
      (Fatal s π (f.1.val + 2))
    rw [card_product, ← sq] at h'
    change _ = _ - (_ : Finset _).card
    dsimp only [A]
    omega
  rw [Fintype.card_piFinset] at hc
  simp_rw [hA] at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : univ.filter (fun τ => τ ∈ permsOfFinset (background T) ∧ s.IsSimpleWalk (π * τ)) =
      L := by ext τ; simp [L]
  rwa [he]


private lemma birthday (M k : ℕ) (hm : 0 < M) (hk : 2 * k ≤ M) :
    ((M - k).factorial : ℝ) * (M : ℝ) ^ k / M.factorial ≤
      Real.exp ((k : ℝ) ^ 2 / M) := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have hlt : k < M := by omega
    have hk' : 2 * k ≤ M := by omega
    have hstep : M - k = (M - (k + 1)) + 1 := by omega
    have hmk : 0 < (M : ℝ) - k := sub_pos.mpr ((Nat.cast_lt (α := ℝ)).mpr hlt)
    have hfac : ((M - k).factorial : ℝ) =
        ((M : ℝ) - k) * (M - (k + 1)).factorial := by
      have h := Nat.factorial_succ (M - (k + 1))
      rw [← hstep] at h
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast h
    have hlin : (M : ℝ) / (M - k) ≤ 1 + 2 * k / M := by
      rw [div_le_iff₀ hmk]
      field_simp
      have h₁ : 2 * (k : ℝ) ≤ M := by exact_mod_cast hk'
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr h₁)]
    have hratio := le_trans hlin (by linarith [Real.add_one_le_exp (2 * k / M)] :
      1 + 2 * (k : ℝ) / M ≤ Real.exp (2 * k / M))
    calc
      _ = (((M - k).factorial : ℝ) * (M : ℝ) ^ k / M.factorial) *
          ((M : ℝ) / (M - k)) := by rw [hfac, pow_succ]; field_simp
      _ ≤ Real.exp ((k : ℝ) ^ 2 / M) * Real.exp (2 * k / M) :=
        mul_le_mul (ih hk') hratio (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
        gcongr
        push_cast
        nlinarith

include hn in
/-- Conditional exponential estimate: multiplicative birthday cost and the actual pair densities
of every retained center, with no averaging yet over crowding of the designated locations. -/
theorem fixed_placement_exp (s : StepList n) (π : Equiv.Perm (Fin n))
    (hM : 0 < (background T).card) (hsize : 8 * T.card ≤ (background T).card) :
    (Nat.card {τ // τ ∈ permsOfFinset (background T) ∧ s.IsSimpleWalk (π * τ)} : ℝ) /
      (background T).card.factorial ≤
    Real.exp (16 * (T.card : ℝ) ^ 2 / (background T).card -
      ∑ f : isolated T × Bool, (badCount T s π (f.1.val + 2) : ℝ) / (background T).card ^ 2) := by
  classical
  let M := (background T).card
  let I := (isolated T).card
  let k := 4 * I
  let b := fun f : isolated T × Bool => badCount T s π (f.1.val + 2)
  have hI : I ≤ T.card := card_le_card (filter_subset _ _)
  have hk : 2 * k ≤ M := by change 8 * _ ≤ M at hsize; dsimp [k]; omega
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hm₂ : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hm
  have hb (f : isolated T × Bool) : b f ≤ M ^ 2 := by
    simpa only [M, b, badCount, card_product, sq] using
      card_filter_le (background T ×ˢ background T) (Fatal s π (f.1.val + 2))
  have hq (f : isolated T × Bool) :
      (M : ℝ) ^ 2 - b f ≤ M ^ 2 * Real.exp (-(b f : ℝ) / M ^ 2) := by
    have ht := Real.add_one_le_exp (-(b f : ℝ) / M ^ 2)
    field_simp at ht
    rw [neg_div]
    linarith
  have h := fixed_placement_count hn T s π
  change _ ≤ (M - k).factorial * ∏ f, (M ^ 2 - b f) at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub (hb _)] at h'
  have hprod : (∏ _ : isolated T × Bool, (M : ℝ) ^ 2) = (M : ℝ) ^ k := by
    rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      ← pow_mul]
    congr 1
    dsimp [k, I]
    omega
  have hd : (0 : ℝ) < M.factorial := by positivity
  calc
    _ ≤ ((M - k).factorial : ℝ) * (∏ f, ((M : ℝ) ^ 2 - b f)) / M.factorial :=
      div_le_div_of_nonneg_right h' hd.le
    _ ≤ ((M - k).factorial : ℝ) * (∏ f, ((M : ℝ) ^ 2 *
          Real.exp (-(b f : ℝ) / M ^ 2))) / M.factorial := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply prod_le_prod₀ (fun f _ => sub_nonneg.mpr (by exact_mod_cast hb f))
      exact fun f _ => hq f
    _ = (((M - k).factorial : ℝ) * (M : ℝ) ^ k / M.factorial) *
          Real.exp (-(∑ f, (b f : ℝ) / M ^ 2)) := by
      rw [prod_mul_distrib, hprod, Real.exp_neg, ← Real.exp_sum]
      simp_rw [neg_div, sum_neg_distrib, Real.exp_neg]
      ring
    _ ≤ Real.exp ((k : ℝ) ^ 2 / M) * Real.exp (-(∑ f, (b f : ℝ) / M ^ 2)) := by
      gcongr
      exact birthday M k hM hk
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      change _ ≤ 16 * (T.card : ℝ) ^ 2 / M - ∑ f, (b f : ℝ) / M ^ 2
      rw [← sub_eq_add_neg]
      gcongr
      have h' : (I : ℝ) ≤ T.card := by exact_mod_cast hI
      dsimp [k]
      push_cast
      nlinarith [sq_nonneg ((T.card : ℝ) - I), mul_self_le_mul_self (by positivity) h']


omit [NeZero n] in
private lemma fatal_flip (s : StepList n) (π : Equiv.Perm (Fin n)) (p a b : Fin n)
    (h : Qualifies (s.steps (π p)) (s.steps (π a)) (s.steps (π b))) :
    Fatal s π p (b, a) ↔ ¬ Fatal s π p (a, b) := by
  have hab : a ≠ b := by
    rintro rfl
    exact (not_lt_of_ge (mul_self_nonneg _)) h.2.2.2.2
  have h' := qualifies_swap h
  simp only [Fatal, h, h', true_and]
  grind

open scoped Classical in
/-- The designated ordered-hit count is a true unordered count: it equals the number
represented with the smaller determinant first (negative, then positive). In particular
the magnitude comparisons and the tie rule do not affect its value. -/
theorem badCount_eq_negFirst (s : StepList n) (π : Equiv.Perm (Fin n)) (p : Fin n) :
    badCount T s π p = (((background T) ×ˢ (background T)).filter fun ab : Fin n × Fin n =>
      Qualifies (s.steps (π p)) (s.steps (π ab.1)) (s.steps (π ab.2)) ∧
        det2 (s.steps (π p)) (s.steps (π ab.1)) < 0).card := by
  classical
  let h := fun a => det2 (s.steps (π p)) (s.steps (π a))
  let qual := fun a b => Qualifies (s.steps (π p)) (s.steps (π a)) (s.steps (π b))
  let U := background T ×ˢ background T
  let F := U.filter (Fatal s π p)
  let N := U.filter fun ab => qual ab.1 ab.2 ∧ h ab.1 < 0
  change F.card = N.card
  let norm := fun ab : Fin n × Fin n => if h ab.1 < 0 then ab else ab.swap
  have hm {a b : Fin n} (hab : qual a b) : h a * h b < 0 := hab.2.2.2.2
  have hu {a b : Fin n} (hu : (a, b) ∈ U) : (b, a) ∈ U :=
    mem_product.mpr (mem_product.mp hu).symm
  have H {a b : Fin n} (hab : qual a b) : ∀ u : Fin n × Fin n,
      u = (a, b) ∨ u = (b, a) → norm u = norm (a, b) := by
    rintro u (rfl | rfl)
    · rfl
    · rcases mul_neg_iff.mp (hm hab) with ⟨hp, hn⟩ | ⟨hn, hp⟩ <;>
        simp [norm, *, not_lt.mpr hp.le]
  apply card_bij (fun x _ => norm x)
  · rintro ⟨a, b⟩ hf
    obtain ⟨hu', hf⟩ := mem_filter.mp hf
    have hq := hf.1
    rcases mul_neg_iff.mp (hm hq) with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · simpa [norm, not_lt.mpr hp.le, N] using
        (mem_filter.mpr ⟨hu hu', qualifies_swap hq, hn⟩ : (b, a) ∈ N)
    · rw [show norm (a, b) = (a, b) by simp [norm, hn]]
      exact mem_filter.mpr ⟨hu', hq, hn⟩
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy eq
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hflip := (fatal_flip s π p a b hx'.1).mp
    dsimp only [norm] at eq
    split_ifs at eq <;> simp_all [Prod.ext_iff]
  · rintro ⟨a, b⟩ hx
    obtain ⟨hxU, hxq, hxneg⟩ := mem_filter.mp hx
    by_cases hf : Fatal s π p (a, b)
    · exact ⟨(a, b), mem_filter.mpr ⟨hxU, hf⟩, by simp [norm, hxneg]⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨hu hxU, (fatal_flip s π p a b hxq).mpr hf⟩,
        (H hxq _ (Or.inr rfl)).trans (by simp [norm, hxneg])⟩

/-- The simple disjoint sign-class bound `q ≤ 1/4`, stated without division. -/
theorem four_mul_badCount_le (s : StepList n) (π : Equiv.Perm (Fin n)) (p : Fin n) :
    4 * badCount T s π p ≤ (background T).card ^ 2 := by
  classical
  rw [badCount_eq_negFirst]
  let h := fun a => det2 (s.steps (π p)) (s.steps (π a))
  let L := (background T).filter fun a => h a < 0
  let R := (background T).filter fun a => ¬ h a < 0
  have hcard : L.card + R.card = (background T).card :=
    card_filter_add_card_filter_not (fun a => h a < 0)
  let D := ((background T) ×ˢ (background T)).filter fun ab : Fin n × Fin n =>
    Qualifies (s.steps (π p)) (s.steps (π ab.1)) (s.steps (π ab.2)) ∧ h ab.1 < 0
  change 4 * D.card ≤ _
  have hsub : D.card ≤ (L ×ˢ R).card := card_le_card (fun ab hab => by
    obtain ⟨hu, hq, hn⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hu
    have hd : h ab.1 * h ab.2 < 0 := hq.2.2.2.2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha, hn⟩, mem_filter.mpr ⟨hb,
      fun hn' => (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn.le hn'.le)) hd⟩⟩)
  rw [card_product] at hsub
  rw [← hcard]
  calc
    _ ≤ 4 * (L.card * R.card) := Nat.mul_le_mul_left 4 hsub
    _ ≤ _ := by
      zify
      nlinarith [sq_nonneg ((L.card : ℤ) - R.card)]


private lemma mem_bg_starts (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ background (starts J π) ↔ π x ∉ J := by simp [background, starts]

private lemma start_card (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (starts J π).card = J.card := by
  apply card_bij (fun x _ => π (x + 2))
  · simp [starts]
  · intro x _ y _ h
    exact add_right_cancel (π.injective h)
  · intro j hj
    exact ⟨π.symm j - 2, by simpa [starts] using hj, by simp⟩

private lemma bg_card (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (background (starts J π)).card = n - J.card := by
  rw [← show Jᶜ.card = n - J.card by simp [card_compl]]
  apply card_bij (fun x _ => π x)
  · intro x hx
    exact mem_compl.mpr ((mem_bg_starts J π x).mp hx)
  · exact fun _ _ _ _ h => π.injective h
  · intro j hj
    exact ⟨π.symm j, (mem_bg_starts J π _).mpr (by simpa using mem_compl.mp hj), by simp⟩

/-- Label-space expression for the number of qualifying unordered background pairs. -/
noncomputable def labelPairs (s : StepList n) (J : Finset (Fin n)) (p : Fin n) : ℕ := by
  classical
  exact ((Jᶜ ×ˢ Jᶜ).filter fun ab : Fin n × Fin n =>
    Qualifies (s.steps p) (s.steps ab.1) (s.steps ab.2) ∧ det2 (s.steps p) (s.steps ab.1) < 0).card

private lemma labelPairs_eq (s : StepList n) (J : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (p : Fin n) : badCount (starts J π) s π p = labelPairs s J (π p) := by
  classical
  rw [badCount_eq_negFirst, labelPairs]
  apply card_bij (fun ab _ => (π ab.1, π ab.2))
  · rintro ⟨a, b⟩ hab
    simpa only [mem_filter, mem_product, mem_compl, mem_bg_starts] using hab
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simpa only [Prod.mk.injEq, π.injective.eq_iff] using h
  · rintro ⟨a, b⟩ hab
    exact ⟨(π.symm a, π.symm b), by
      simpa only [mem_filter, mem_product, mem_compl, mem_bg_starts, π.apply_symm_apply] using hab,
      by simp⟩

private def Agree (J : Finset (Fin n)) (π σ : Equiv.Perm (Fin n)) :=
  ∀ j ∈ J, π.symm j = σ.symm j

private lemma agree_iff (J : Finset (Fin n)) (π τ : Equiv.Perm (Fin n)) :
    Agree J π (π * τ) ↔ τ ∈ permsOfFinset (background (starts J π)) := by
  constructor
  · intro h
    apply mem_perms_of_finset_iff.mpr
    intro x hx
    apply (mem_bg_starts J π x).mpr
    intro hj
    have he := h (π x) hj
    change π.symm (π x) = τ.symm (π.symm (π x)) at he
    rw [π.symm_apply_apply] at he
    exact hx (τ.eq_symm_apply.mp he)
  · intro h j hj
    change π.symm j = τ.symm (π.symm j)
    apply τ.eq_symm_apply.mpr
    apply fixed_off h
    simpa [mem_bg_starts] using hj

private lemma placement_reindex (J : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin n) → Prop) :
    Nat.card {σ // Agree J π σ ∧ P σ} =
      Nat.card {τ // τ ∈ permsOfFinset (background (starts J π)) ∧ P (π * τ)} := by
  apply Nat.card_congr
  refine { toFun := fun ⟨σ, hs, h⟩ => ⟨π⁻¹ * σ, (agree_iff J π _).mp ?_, by simpa⟩,
           invFun := fun ⟨τ, h, h'⟩ => ⟨π * τ, (agree_iff J π τ).mpr h, h'⟩,
           left_inv := ?_, right_inv := ?_ }
  · simpa using hs
  · rintro ⟨σ, h⟩; simp
  · rintro ⟨τ, h⟩; simp

include hn in
/-- Average over uniformly random placements of the designated labels. The density of every
retained center is computed solely from the original label list; the only randomness left on
the right is which centers have other designated labels within four cyclic slots. -/
theorem treatProb_le_placement_exp (s : StepList n) (J : Finset (Fin n))
    (hM : 0 < n - J.card) (hsize : 8 * J.card ≤ n - J.card) :
    s.treatProb ≤ (∑ π : Equiv.Perm (Fin n),
      Real.exp (16 * (J.card : ℝ) ^ 2 / (n - J.card : ℕ) -
        ∑ f : isolated (starts J π) × Bool,
          (labelPairs s J (π (f.1.val + 2)) : ℝ) / (n - J.card : ℕ) ^ 2)) / n.factorial := by
  classical
  let D : ℝ := (n - J.card).factorial
  let K := fun π σ => if Agree J π σ ∧ s.IsSimpleWalk σ then (1 / D) else 0
  have rows (π : Equiv.Perm (Fin n)) : ∑ σ, K π σ ≤
      Real.exp (16 * (J.card : ℝ) ^ 2 / (n - J.card : ℕ) -
        ∑ f : isolated (starts J π) × Bool,
          (labelPairs s J (π (f.1.val + 2)) : ℝ) / (n - J.card : ℕ) ^ 2) := by
    rw [show (∑ σ, K π σ) = _ from sum_mask _ (1 / D), placement_reindex]
    have h := fixed_placement_exp hn (starts J π) s π (by rwa [bg_card]) (by
      rwa [start_card, bg_card])
    simpa only [bg_card, start_card, labelPairs_eq, div_eq_mul_inv, one_mul, D] using h
  have cols (σ : Equiv.Perm (Fin n)) : ∑ π, K π σ = if s.IsSimpleWalk σ then 1 else 0 := by
    by_cases hs : s.IsSimpleWalk σ
    · simp only [hs, ↓reduceIte]
      have hh (π : Equiv.Perm (Fin n)) :
          K π σ = if Agree J σ π ∧ True then 1 / D else 0 := by
        have he : Agree J π σ ↔ Agree J σ π :=
          ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
        simp [K, hs, he]
      simp_rw [hh]
      rw [sum_mask, placement_reindex, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [D, card_perms_of_finset, bg_card, Nat.factorial_ne_zero]
    · simp [K, hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), if s.IsSimpleWalk σ then (1 : ℝ) else 0 := by
      rw [sum_mask, mul_one]
    _ = ∑ σ, ∑ π, K π σ := by simp_rw [cols]
    _ = ∑ π, ∑ σ, K π σ := sum_comm
    _ ≤ _ := sum_le_sum fun π _ => rows π

end

section
variable {n : ℕ} [NeZero n]

private def meetWin (x y : Fin n) : Prop :=
  ∃ a b : Fin 5, x + (a.val : Fin n) = y + (b.val : Fin n)

private lemma meet_swap {x y : Fin n} (h : meetWin x y) : meetWin y x := by
  obtain ⟨a, b, e⟩ := h
  exact ⟨b, a, e.symm⟩

private def lost (T : Finset (Fin n)) := T \ isolated T

private lemma mem_lost {T : Finset (Fin n)} {k : Fin n} :
    k ∈ lost T ↔ k ∈ T ∧ ∃ l ∈ T, l ≠ k ∧ meetWin k l := by
  classical
  simp [lost, isolated, meetWin]
  tauto

private def rim (k : Fin n) :=
  (univ.image fun i : Fin 4 => k + ((i.val + 1 : ℕ) : Fin n)) ∪
  (univ.image fun i : Fin 4 => k - ((i.val + 1 : ℕ) : Fin n))

private lemma meet_offset {x y : Fin n} (hne : x ≠ y) (h : meetWin x y) :
    ∃ i : Fin 4, x = y + ((i.val + 1 : ℕ) : Fin n) ∨
      y = x + ((i.val + 1 : ℕ) : Fin n) := by
  obtain ⟨a, b, e⟩ := h
  have half {x y : Fin n} {a b : Fin 5} (lt : a.val < b.val)
      (e : x + (a.val : Fin n) = y + (b.val : Fin n)) :
      ∃ i : Fin 4, x = y + ((i.val + 1 : ℕ) : Fin n) := by
    let i : Fin 4 := ⟨b.val - a.val - 1, by omega⟩
    refine ⟨i, add_right_cancel (b := (a.val : Fin n)) ?_⟩
    rw [e, add_assoc, ← Nat.cast_add, show i.val + 1 + a.val = b.val by dsimp [i]; omega]
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · obtain ⟨i, hi⟩ := half hab e
    exact ⟨i, Or.inl hi⟩
  · exact (hne (add_right_cancel (hab ▸ e))).elim
  · obtain ⟨i, hi⟩ := half hab e.symm
    exact ⟨i, Or.inr hi⟩

/-- A window starts at `k` but its actual center is `k + 2`. It is isolated precisely when
no other center is one to four steps away in either direction on the circle. -/
theorem isolated_iff_center_offsets (T : Finset (Fin n)) (k : Fin n) :
    k ∈ isolated T ↔ k ∈ T ∧ ∀ l ∈ T, l ≠ k → ∀ i : Fin 4,
      k + 2 ≠ (l + 2) + ((i.val + 1 : ℕ) : Fin n) ∧
      l + 2 ≠ (k + 2) + ((i.val + 1 : ℕ) : Fin n) := by
  constructor
  · intro h
    obtain ⟨hk, h⟩ := mem_filter.mp h
    refine ⟨hk, fun l hl hne i => ?_⟩
    let a : Fin 5 := ⟨i.val + 1, by omega⟩
    constructor
    · intro eq
      apply h l hl hne 0 a
      have e : k = l + ((i.val + 1 : ℕ) : Fin n) :=
        add_right_cancel (eq.trans (add_right_comm l _ _))
      simpa [a] using e
    · intro eq
      apply h l hl hne a 0
      have e : l = k + ((i.val + 1 : ℕ) : Fin n) :=
        add_right_cancel (eq.trans (add_right_comm k _ _))
      simpa [a] using e.symm
  · rintro ⟨hk, h⟩
    refine mem_filter.mpr ⟨hk, fun l hl hne a b eq => ?_⟩
    obtain ⟨i, he | he⟩ := meet_offset (Ne.symm hne) ⟨a, b, eq⟩
    · exact (h l hl hne i).1 (by rw [he, add_right_comm l])
    · exact (h l hl hne i).2 (by rw [he, add_right_comm k])

private lemma mem_rim {x y : Fin n} (hne : x ≠ y) (h : meetWin x y) : x ∈ rim y := by
  obtain ⟨i, hi | hi⟩ := meet_offset hne h
  · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, sub_eq_iff_eq_add.mpr hi⟩)

private def nearSlots (T : Finset (Fin n)) := T.biUnion rim

private lemma nearSlots_size (T : Finset (Fin n)) : (nearSlots T).card ≤ 8 * T.card := by
  have h (x : Fin n) : (rim x).card ≤ 8 := by
    apply (card_union_le _ _).trans
    simpa using Nat.add_le_add (card_image_le (s := univ) (f := fun i : Fin 4 =>
      x + ((i.val + 1 : ℕ) : Fin n))) (card_image_le (s := univ) (f := fun i : Fin 4 =>
      x - ((i.val + 1 : ℕ) : Fin n)))
  calc
    _ ≤ ∑ x ∈ T, (rim x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, 8 := sum_le_sum fun x _ => h x
    _ = _ := by simp [Nat.mul_comm]

private def covers (y p : Fin n) : Prop := ∃ a : Fin 5, y + (a.val : Fin n) = p

private lemma endpoints {x y : Fin n} (hne : x ≠ y) (h : meetWin x y) :
    covers y x ∨ covers y (x + 4) := by
  obtain ⟨i, hi | hi⟩ := meet_offset hne h
  · exact Or.inl ⟨⟨i.val + 1, by omega⟩, hi.symm⟩
  · refine Or.inr ⟨⟨4 - (i.val + 1), by omega⟩, ?_⟩
    rw [hi, add_assoc, ← Nat.cast_add]
    have he : i.val + 1 + (4 - (i.val + 1)) = 4 := by omega
    exact congrArg (fun k : ℕ => x + (k : Fin n)) he

private noncomputable def atPoint (T : Finset (Fin n)) (p : Fin n) : Finset (Fin n) := by
  classical
  exact (isolated T).filter fun y => covers y p

private lemma atPoint_size (T : Finset (Fin n)) (p : Fin n) : (atPoint T p).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro y hy v hv
  obtain ⟨hyT, a, ea⟩ := mem_filter.mp hy
  obtain ⟨hvT, b, eb⟩ := mem_filter.mp hv
  by_contra hne
  exact (mem_filter.mp hyT).2 v (mem_filter.mp hvT).1 (Ne.symm hne) a b (ea.trans eb.symm)

private lemma lost_step (T : Finset (Fin n)) (x : Fin n) :
    (lost (insert x T)).card ≤ (lost T).card + if x ∈ nearSlots T then 3 else 0 := by
  classical
  have older {y : Fin n} (hy : y ∈ lost (insert x T)) (hne : y ≠ x) (ho : y ∉ lost T) :
      y ∈ isolated T ∧ meetWin x y := by
    obtain ⟨hyT, l, hl, hly, hmeet⟩ := mem_lost.mp hy
    have hy' := (mem_insert.mp hyT).resolve_left hne
    have hi : y ∈ isolated T := by simpa [lost, hy'] using ho
    refine ⟨hi, ?_⟩
    rcases mem_insert.mp hl with rfl | hl
    · exact meet_swap hmeet
    · exact (ho (mem_lost.mpr ⟨hy', l, hl, hly, hmeet⟩)).elim
  split_ifs with h
  · let A := atPoint T x ∪ atPoint T (x + 4)
    have ha : A.card ≤ 2 := (card_union_le _ _).trans
      (Nat.add_le_add (atPoint_size T x) (atPoint_size T (x + 4)))
    have hsub : lost (insert x T) ⊆ insert x (lost T ∪ A) := by
      intro y hy
      by_cases e : y = x
      · simp [e]
      apply mem_insert_of_mem
      by_cases ho : y ∈ lost T
      · exact mem_union_left _ ho
      apply mem_union_right
      obtain ⟨hi, hm⟩ := older hy e ho
      rcases endpoints (Ne.symm e) hm with ha | hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, hb⟩)
    have h1 := card_le_card hsub
    have h2 := card_insert_le x (lost T ∪ A)
    have h3 := card_union_le (lost T) A
    omega
  · rw [add_zero]
    apply card_le_card
    intro y hy
    by_contra ho
    apply h
    by_cases e : y = x
    · subst y
      obtain ⟨_, l, hl, hne, hm⟩ := mem_lost.mp hy
      exact mem_biUnion.mpr ⟨l, (mem_insert.mp hl).resolve_left hne, mem_rim hne.symm hm⟩
    · obtain ⟨hi, hm⟩ := older hy e ho
      exact mem_biUnion.mpr ⟨y, (mem_filter.mp hi).1, mem_rim (Ne.symm e) hm⟩

private noncomputable def crowdW (T : Finset (Fin n)) := Real.exp ((lost T).card / 2 : ℝ)

private noncomputable def cost := Real.exp (3 / 2) - 1

private lemma cost_nonneg : 0 ≤ cost := by
  unfold cost
  linarith [Real.one_le_exp (show 0 ≤ (3 / 2 : ℝ) by norm_num)]

private lemma insertion_row (T A : Finset (Fin n)) (u : Fin n → Fin n)
    (hu : Function.Injective u) :
    ∑ r ∈ A, crowdW (insert (u r) T) ≤ crowdW T * (A.card + cost * 8 * T.card) := by
  classical
  have h (r : Fin n) : crowdW (insert (u r) T) ≤
      crowdW T * (1 + if u r ∈ nearSlots T then cost else 0) := by
    have hc := lost_step T (u r)
    by_cases he : u r ∈ nearSlots T
    · simp only [he, ↓reduceIte] at hc ⊢
      rw [crowdW, crowdW, show 1 + cost = Real.exp (3 / 2) by unfold cost; ring,
        ← Real.exp_add, Real.exp_le_exp]
      have h' : ((lost (insert (u r) T)).card : ℝ) ≤ (lost T).card + 3 := by exact_mod_cast hc
      linarith
    · simp [he] at hc
      simp only [he, ↓reduceIte, add_zero, mul_one, crowdW, Real.exp_le_exp]
      gcongr
  have hc : (A.filter fun r => u r ∈ nearSlots T).card ≤ 8 * T.card := by
    apply le_trans _ (nearSlots_size T)
    exact card_le_card_of_injOn u (fun _ hr => (mem_filter.mp hr).2) hu.injOn
  calc
    _ ≤ ∑ r ∈ A, crowdW T * (1 + if u r ∈ nearSlots T then cost else 0) :=
      sum_le_sum fun r _ => h r
    _ = crowdW T * (A.card + (A.filter fun r => u r ∈ nearSlots T).card * cost) := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]; simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hc' : ((A.filter fun r => u r ∈ nearSlots T).card : ℝ) ≤ 8 * T.card :=
        by exact_mod_cast hc
      linarith [mul_le_mul_of_nonneg_right hc' cost_nonneg]

private lemma insert_swap_starts (J : Finset (Fin n)) {j r : Fin n}
    (hj : j ∉ J) (hr : r ∉ J) (π : Equiv.Perm (Fin n)) :
    starts (insert j J) (Equiv.swap j r * π) = insert (π.symm r - 2) (starts J π) := by
  classical
  ext k
  simp only [starts, mem_filter, mem_univ, true_and, mem_insert, Equiv.Perm.mul_apply]
  have he : k = π.symm r - 2 ↔ π (k + 2) = r := by
    rw [eq_sub_iff_add_eq]
    exact π.eq_symm_apply
  rw [he]
  by_cases h : π (k + 2) = r
  · simp [h]
  by_cases h' : π (k + 2) = j
  · simp_all [eq_comm]
  simp [Equiv.swap_apply_of_ne_of_ne h' h, h', h]

private noncomputable def totalW (J : Finset (Fin n)) :=
  ∑ π : Equiv.Perm (Fin n), crowdW (starts J π)

private lemma totalW_step (J : Finset (Fin n)) {j : Fin n} (hj : j ∉ J) :
    (Jᶜ.card : ℝ) * totalW (insert j J) ≤ totalW J * (Jᶜ.card + cost * 8 * J.card) := by
  classical
  have eqr (r : Fin n) (hr : r ∈ Jᶜ) :
      totalW (insert j J) = ∑ π : Equiv.Perm (Fin n),
        crowdW (insert (π.symm r - 2) (starts J π)) := by
    unfold totalW
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap j r)) (fun π =>
      crowdW (starts (insert j J) π))]
    exact sum_congr rfl fun π _ => congrArg crowdW (insert_swap_starts J hj (mem_compl.mp hr) π)
  calc
    _ = ∑ _r ∈ Jᶜ, totalW (insert j J) := by simp
    _ = ∑ r ∈ Jᶜ, ∑ π : Equiv.Perm (Fin n), crowdW (insert (π.symm r - 2) (starts J π)) :=
      sum_congr rfl eqr
    _ = ∑ π : Equiv.Perm (Fin n), ∑ r ∈ Jᶜ, crowdW (insert (π.symm r - 2) (starts J π)) :=
      sum_comm
    _ ≤ ∑ π : Equiv.Perm (Fin n), crowdW (starts J π) * (Jᶜ.card + cost * 8 * J.card) := by
      apply sum_le_sum
      intro π _
      have hi : Function.Injective (fun r => π.symm r - 2) := fun a b e =>
        π.symm.injective (sub_left_inj.mp e)
      simpa only [start_card] using insertion_row (starts J π) Jᶜ _ hi
    _ = _ := (sum_mul ..).symm

private lemma totalW_bound (J : Finset (Fin n)) (M : ℕ) (hM : 0 < M) (hfree : M ≤ n - J.card) :
    totalW J ≤ (n.factorial : ℝ) * Real.exp (4 * cost * J.card ^ 2 / M) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [totalW, starts, crowdW, lost, Fintype.card_perm]
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj] at hfree ⊢
    have hfree' : M ≤ n - J.card := by omega
    have hA : (M : ℝ) ≤ Jᶜ.card := by
      exact_mod_cast (show M ≤ Jᶜ.card by simpa [card_compl] using hfree')
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hA' := hM'.trans_le hA
    have hj' : 0 ≤ (J.card : ℝ) := by positivity
    have hc := cost_nonneg
    let u : ℝ := 8 * cost * J.card / M
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hinc : cost * 8 * J.card ≤ Jᶜ.card * u := by
      calc
        _ = (M : ℝ) * u := by dsimp [u]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hA hu
    have hfac : Jᶜ.card + cost * 8 * J.card ≤ (Jᶜ.card : ℝ) * Real.exp u := by
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hA'.le]
    have hnn : 0 ≤ totalW J := sum_nonneg fun _ _ => Real.exp_nonneg _
    have hstep : totalW (insert j J) ≤ totalW J * Real.exp u := by
      apply le_of_mul_le_mul_left _ hA'
      calc
        _ ≤ _ := totalW_step J hj
        _ ≤ totalW J * (Jᶜ.card * Real.exp u) := mul_le_mul_of_nonneg_left hfac hnn
        _ = _ := by ring
    calc
      _ ≤ ((n.factorial : ℝ) * Real.exp (4 * cost * J.card ^ 2 / M)) * Real.exp u :=
        hstep.trans (mul_le_mul_of_nonneg_right (ih hfree') (Real.exp_nonneg _))
      _ = (n.factorial : ℝ) * Real.exp (4 * cost * J.card ^ 2 / M + u) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
        gcongr
        dsimp [u]
        push_cast
        rw [← add_div]
        gcongr
        nlinarith

/-- Uniform placements of distinct designated labels, with no conditioning on final isolation.
The exponent on the left counts lost centers at half weight, over the entire permutation space. -/
theorem crowding_moment (J : Finset (Fin n)) (hM : 0 < n - J.card) :
    (∑ π : Equiv.Perm (Fin n),
      Real.exp (((starts J π \ isolated (starts J π)).card : ℝ) / 2)) / n.factorial ≤
      Real.exp (4 * (Real.exp (3 / 2) - 1) * J.card ^ 2 / (n - J.card : ℕ)) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  rw [mul_comm]
  exact totalW_bound J _ hM le_rfl

private lemma sum_starts (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (q : Fin n → ℝ) :
    ∑ k ∈ starts J π, q (π (k + 2)) = ∑ j ∈ J, q j := by
  apply sum_bij (fun k _ => π (k + 2))
  · simp [starts]
  · exact fun _ _ _ _ e => add_right_cancel (π.injective e)
  · intro j hj
    exact ⟨π.symm j - 2, by simpa [starts] using hj, by simp⟩
  · intros; rfl

private lemma missing_density (J : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (q : Fin n → ℝ) (hq : ∀ j, q j ≤ 1 / 4) :
    2 * (∑ j ∈ J, q j) - (∑ f : isolated (starts J π) × Bool, q (π (f.1.val + 2))) ≤
      ((lost (starts J π)).card : ℝ) / 2 := by
  classical
  let T := starts J π
  let w (k : Fin n) := q (π (k + 2))
  have he : (∑ f : isolated T × Bool, w f.1.val) = 2 * ∑ k ∈ isolated T, w k := by
    rw [Fintype.sum_prod_type]
    simp [two_mul, sum_add_distrib, sum_attach _ w]
  have hsub : isolated T ⊆ T := filter_subset _ _
  have hsum := sum_sdiff_eq_sub (f := w) hsub
  have hb : ∑ k ∈ lost T, w k ≤ (lost T).card * (1 / 4 : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ lost T, (1 / 4 : ℝ) := sum_le_sum fun k _ => hq (π (k + 2))
      _ = _ := by simp
  rw [← sum_starts J π q]
  change 2 * (∑ k ∈ T, w k) - _ ≤ _
  rw [he]
  change (∑ k ∈ lost T, w k) = _ at hsum
  linarith

end

/-- Fully unconditioned two-flank scan for a planar step list. Each density counts unordered
strictly straddling background pairs obeying the width test for the designated label. -/
theorem treatProb_le_flank_exp {n : ℕ} (hn : 10 ≤ n) (s : StepList n) (J : Finset (Fin n))
    (hsize : 8 * J.card ≤ n - J.card) :
    s.treatProb ≤ Real.exp
      (-2 * (∑ j ∈ J, (labelPairs s J j : ℝ) / (n - J.card : ℕ) ^ 2) +
        (16 + 4 * (Real.exp (3 / 2) - 1)) * J.card ^ 2 / (n - J.card : ℕ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let M := n - J.card
  let m : ℝ := J.card
  let q (j : Fin n) : ℝ := labelPairs s J j / (M : ℝ) ^ 2
  let a := 16 * m ^ 2 / (M : ℝ) - 2 * ∑ j ∈ J, q j
  have hM : 0 < M := by dsimp [M]; omega
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq (j : Fin n) : q j ≤ 1 / 4 := by
    have h := four_mul_badCount_le (starts J (1 : Equiv.Perm (Fin n))) s 1 j
    rw [labelPairs_eq, bg_card] at h
    change 4 * labelPairs s J j ≤ M ^ 2 at h
    have h' : 4 * (labelPairs s J j : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast h
    dsimp [q]
    apply (div_le_iff₀ (sq_pos_of_pos hMr)).mpr
    linarith
  have row (π : Equiv.Perm (Fin n)) : Real.exp (16 * m ^ 2 / (M : ℝ) -
      ∑ f : isolated (starts J π) × Bool, q (π (f.1.val + 2))) ≤
      Real.exp a * crowdW (starts J π) := by
    rw [crowdW, ← Real.exp_add, Real.exp_le_exp]
    dsimp only [a]
    linarith [missing_density J π q hq]
  calc
    _ ≤ _ := treatProb_le_placement_exp (by omega) s J hM hsize
    _ ≤ (∑ π : Equiv.Perm (Fin n), Real.exp a * crowdW (starts J π)) / n.factorial :=
      div_le_div_of_nonneg_right (sum_le_sum fun π _ => row π) (by positivity)
    _ = Real.exp a * ((∑ π : Equiv.Perm (Fin n), crowdW (starts J π)) / n.factorial) := by
      rw [← mul_sum, mul_div_assoc]
    _ ≤ Real.exp a * Real.exp (4 * cost * m ^ 2 / M) :=
      mul_le_mul_of_nonneg_left (crowding_moment J hM) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a, q, m, M, cost]
      ring

end Rwd.FlankScan
