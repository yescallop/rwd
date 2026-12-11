/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.FlankScan

/-!
# Three overlapping tests at isolated center labels

For a fixed center `p`, the four independent reference draws are arranged
as `a,b,p,c,d`. Testing all three consecutive triples uses the *same* two inner
labels in the middle window. Fixed-placement permutation completions restore
sampling without replacement. The geometry permits closed endpoint contact.
-/

@[expose] public section

namespace Rwd.ThreeWindowScan

open Finset Fin.NatCast FlankScan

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

private lemma center_fixed {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ permsOfFinset (background T))
    (k : Fin n) (hk : k ∈ T) : τ (k + 2) = k + 2 := fixed_off hτ _ (by simp [background, hk])

/-- A four-label test block, in chronological rather than flank-pair order. -/
abbrev Quartet (α : Type*) := (α × α) × (α × α)

/-- Ordered background draws passing the three overlapping closed-contact tests. -/
noncomputable def passing (s : StepList n) (B : Finset (Fin n)) (p : Fin n) :
    Finset (Quartet (Fin n)) := by
  classical
  let pairs := B ×ˢ B
  exact (pairs ×ˢ pairs).filter fun v =>
    ¬ s.IsBadTripleOrder v.1.1 v.1.2 p ∧ ¬ s.IsBadTripleOrder v.1.2 p v.2.1 ∧
      ¬ s.IsBadTripleOrder p v.2.1 v.2.2

private def readFour (π : Equiv.Perm (Fin n)) (f : isolated T) : Quartet (Fin n) :=
  ((π (slots hn T ((f, false), true)), π (slots hn T ((f, false), false))),
   (π (slots hn T ((f, true), false)), π (slots hn T ((f, true), true))))

private lemma read_passes (J : Finset (Fin n)) (π τ : Equiv.Perm (Fin n))
    (hτ : τ ∈ permsOfFinset (background (starts J π))) (s : StepList n)
    (hs : s.IsSimpleWalk (π * τ)) (f : isolated (starts J π)) :
    readFour hn _ (π * τ) f ∈ passing s Jᶜ (π (f.val + 2)) := by
  classical
  let T := starts J π
  let σ := π * τ
  let k := f.val
  have he : σ (k + 2) = π (k + 2) := by
    change π (τ (k + 2)) = _
    rw [center_fixed T hτ _ (mem_filter.mp f.property).1]
  have hbg (b c : Bool) : σ (slots hn T ((f, b), c)) ∈ Jᶜ := by
    have hb := maps_bg hτ (slot_background hn T (f, b) c)
    simpa [background, starts, σ, T] using hb
  have h1 : k + 1 + 1 = k + 2 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    change (1 % n + 1 % n) % n = 2 % n
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  have h2 : k + 1 + 2 = k + 3 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    change (1 % n + 2 % n) % n = 3 % n
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  have h3 : k + 2 + 1 = k + 3 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    change (2 % n + 1 % n) % n = 3 % n
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  have h4 : k + 2 + 2 = k + 4 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    change (2 % n + 2 % n) % n = 4 % n
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  rw [passing, mem_filter]
  refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hbg false true, hbg false false⟩,
    mem_product.mpr ⟨hbg true false, hbg true true⟩⟩, ?_⟩
  change ¬ s.IsBadTripleOrder (σ k) (σ (k + 1)) (π (k + 2)) ∧
    ¬ s.IsBadTripleOrder (σ (k + 1)) (π (k + 2)) (σ (k + 3)) ∧
    ¬ s.IsBadTripleOrder (π (k + 2)) (σ (k + 3)) (σ (k + 4))
  rw [← he]
  exact ⟨fun h => cyclic_bad (by omega) s σ k h hs,
    fun h => cyclic_bad (by omega) s σ (k + 1) (by simpa only [h1, h2] using h) hs,
    fun h => cyclic_bad (by omega) s σ (k + 2) (by simpa only [h3, h4] using h) hs⟩

private lemma capacity (L : Finset (Equiv.Perm (Fin n)))
    (hL : L ⊆ permsOfFinset (background T)) (π : Equiv.Perm (Fin n))
    (v : isolated T → Quartet (Fin n)) :
    (L.filter fun τ => readFour hn T (π * τ) = v).card ≤
      ((background T).card - 4 * (isolated T).card).factorial := by
  classical
  let S := univ.map (slots hn T)
  have hS : S ⊆ background T := by
    intro x hx
    obtain ⟨⟨f, b⟩, _, rfl⟩ := mem_map.mp hx
    exact slot_background hn T f b
  have hc : S.card = 4 * (isolated T).card := by simp [S]; omega
  rw [← hc, ← card_sdiff_of_subset hS, ← card_perms_of_finset]
  let F := L.filter fun τ => readFour hn T (π * τ) = v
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
        obtain ⟨⟨⟨f, side⟩, b⟩, _, rfl⟩ := mem_map.mp hxS
        have ee := congrFun (hτv.trans hρv.symm) f
        have ef : τ (slots hn T ((f, side), b)) = ρ (slots hn T ((f, side), b)) := by
          apply π.injective
          cases side <;> cases b
          · exact congrArg (fun t => t.1.2) ee
          · exact congrArg (fun t => t.1.1) ee
          · exact congrArg (fun t => t.2.1) ee
          · exact congrArg (fun t => t.2.2) ee
        exact hx (by simp [Equiv.Perm.mul_apply, ef])
    · exact (mul_right_injective _).injOn
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem]
    simp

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

include hn in
/-- Fixed-placement count using the complete per-center quartet survivor count, without
assuming independent flips or independent draws in the original permutation. -/
theorem placement_count (J : Finset (Fin n)) (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Nat.card {τ // τ ∈ permsOfFinset (background (starts J π)) ∧ s.IsSimpleWalk (π * τ)} ≤
      (n - J.card - 4 * (isolated (starts J π)).card).factorial *
        ∏ f : isolated (starts J π), (passing s Jᶜ (π (f.val + 2))).card := by
  classical
  let T := starts J π
  let L := (permsOfFinset (background T)).filter fun τ => s.IsSimpleWalk (π * τ)
  let A := fun f : isolated T => passing s Jᶜ (π (f.val + 2))
  have h : ∀ τ ∈ L, readFour hn T (π * τ) ∈ Fintype.piFinset A := by
    intro τ hτ
    obtain ⟨hτ, hs⟩ := mem_filter.mp hτ
    exact Fintype.mem_piFinset.mpr (read_passes hn J π τ hτ s hs)
  have hc := card_le_mul_card_image_of_maps_to h _
    (fun v _ => capacity hn T L (filter_subset _ _) π v)
  rw [Fintype.card_piFinset] at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : univ.filter (fun τ => τ ∈ permsOfFinset (background T) ∧ s.IsSimpleWalk (π * τ)) =
      L := by ext τ; simp [L]
  rw [he, ← bg_card J π]
  exact hc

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

private lemma sum_mask {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (w : ℝ) :
    (∑ x, if P x then w else 0) = (Nat.card {x // P x} : ℝ) * w := by
  rw [← sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_const, nsmul_eq_mul]

include hn in
/-- Actual probability bound. Its right hand side averages over center placements only:
the independent-draw local factors are explicitly enumerated four-label finite sets. -/
theorem treatProb_le_placement (J : Finset (Fin n)) (s : StepList n) :
    s.treatProb ≤ (∑ π : Equiv.Perm (Fin n),
      ((n - J.card - 4 * (isolated (starts J π)).card).factorial : ℝ) *
        (∏ f : isolated (starts J π), ((passing s Jᶜ (π (f.val + 2))).card : ℝ)) /
          (n - J.card).factorial) / n.factorial := by
  classical
  let D : ℝ := (n - J.card).factorial
  let K := fun π σ => if Agree J π σ ∧ s.IsSimpleWalk σ then (1 / D) else 0
  have rows (π : Equiv.Perm (Fin n)) : ∑ σ, K π σ ≤
      ((n - J.card - 4 * (isolated (starts J π)).card).factorial : ℝ) *
        (∏ f : isolated (starts J π), ((passing s Jᶜ (π (f.val + 2))).card : ℝ)) /
          (n - J.card).factorial := by
    rw [show (∑ σ, K π σ) = _ from sum_mask _ (1 / D), placement_reindex]
    have h := (Nat.cast_le (α := ℝ)).mpr (placement_count hn J s π)
    push_cast at h
    simpa only [D, div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (n - J.card).factorial)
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

private lemma sum_starts (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (q : Fin n → ℝ) :
    ∑ k ∈ starts J π, q (π (k + 2)) = ∑ j ∈ J, q j := by
  apply sum_bij (fun k _ => π (k + 2))
  · simp [starts]
  · exact fun _ _ _ _ e => add_right_cancel (π.injective e)
  · intro j hj
    exact ⟨π.symm j - 2, by simpa [starts] using hj, by simp⟩
  · intros; rfl

private lemma missing (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ j ∈ J, w j ≤ 1 / 2) :
    ∑ j ∈ J, w j - ∑ f : isolated (starts J π), w (π (f.val + 2)) ≤
      ((starts J π \ isolated (starts J π)).card : ℝ) / 2 := by
  let T := starts J π
  let v (k : Fin n) := w (π (k + 2))
  have hsub : isolated T ⊆ T := filter_subset _ _
  rw [← sum_starts J π w]
  change (∑ k ∈ T, v k) - ∑ f : isolated T, v f.val ≤ _
  rw [show (∑ f : isolated T, v f.val) = ∑ k ∈ isolated T, v k from sum_attach _ v]
  have hsum := sum_sdiff_eq_sub (f := v) hsub
  have hb : ∑ k ∈ T \ isolated T, v k ≤ ∑ _k ∈ T \ isolated T, (1 / 2 : ℝ) :=
    sum_le_sum fun k hk => hw _ (mem_filter.mp (mem_sdiff.mp hk).1).2
  rw [← hsum]
  simpa [T, div_eq_mul_inv] using hb

end

/-- Transfer any local quartet survival bounds to actual, unconditioned simplicity.
Only centers with a neighbor within four cyclic offsets pay the crowding cost. -/
theorem treatProb_le_of_local {n : ℕ} (hn : 10 ≤ n) (s : StepList n) (J : Finset (Fin n))
    (hsize : 8 * J.card ≤ n - J.card) (w : Fin n → ℝ) (hw : ∀ j ∈ J, w j ≤ 1 / 2)
    (hlocal : ∀ j ∈ J, ((passing s Jᶜ j).card : ℝ) ≤
      (n - J.card : ℕ) ^ (4 : ℕ) * Real.exp (-w j)) :
    s.treatProb ≤ Real.exp (-(∑ j ∈ J, w j) +
      (16 + 4 * (Real.exp (3 / 2) - 1)) * J.card ^ 2 / (n - J.card : ℕ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let M := n - J.card
  let a := 16 * (J.card : ℝ) ^ 2 / M - ∑ j ∈ J, w j
  let W (π : Equiv.Perm (Fin n)) :=
    Real.exp (((starts J π \ isolated (starts J π)).card : ℝ) / 2)
  have hM : 0 < M := by dsimp [M]; omega
  have row (π : Equiv.Perm (Fin n)) :
      ((M - 4 * (isolated (starts J π)).card).factorial : ℝ) *
        (∏ f : isolated (starts J π), ((passing s Jᶜ (π (f.val + 2))).card : ℝ)) /
          M.factorial ≤ Real.exp a * W π := by
    let T := starts J π
    let k := 4 * (isolated T).card
    let v (f : isolated T) := w (π (f.val + 2))
    have hI : (isolated T).card ≤ J.card := (card_le_card (filter_subset _ T)).trans
      (start_card J π).le
    have hk : 2 * k ≤ M := by dsimp [k, M]; omega
    have hp : (∏ f : isolated T, ((passing s Jᶜ (π (f.val + 2))).card : ℝ)) ≤
        ∏ f : isolated T, (M : ℝ) ^ 4 * Real.exp (-v f) :=
      prod_le_prod₀ (fun _ _ => by positivity) fun f _ =>
        hlocal _ (mem_filter.mp (mem_filter.mp f.property).1).2
    have he : (∏ f : isolated T, (M : ℝ) ^ 4 * Real.exp (-v f)) =
        (M : ℝ) ^ k * Real.exp (-(∑ f, v f)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, ← pow_mul,
        ← Real.exp_sum, sum_neg_distrib]
    have h₁ : ((k : ℝ) ^ 2) ≤ 16 * (J.card : ℝ) ^ 2 := by
      dsimp [k]
      push_cast
      have h := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr hI)
      nlinarith
    calc
      _ ≤ ((M - k).factorial : ℝ) * ((M : ℝ) ^ k * Real.exp (-(∑ f, v f))) /
          M.factorial := by rw [← he]; gcongr
      _ = (((M - k).factorial : ℝ) * (M : ℝ) ^ k / M.factorial) *
          Real.exp (-(∑ f, v f)) := by ring
      _ ≤ Real.exp ((k : ℝ) ^ 2 / M) * Real.exp (-(∑ f, v f)) := by
        gcongr
        exact birthday _ _ hM hk
      _ ≤ _ := by
        dsimp only [W]
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hd := missing J π w hw
        change (∑ j ∈ J, w j) - ∑ f : isolated T, v f ≤ _ at hd
        dsimp only [a]
        linarith [div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) M)]
  calc
    _ ≤ _ := treatProb_le_placement (by omega) J s
    _ ≤ (∑ π : Equiv.Perm (Fin n), Real.exp a * W π) / n.factorial :=
      div_le_div_of_nonneg_right (sum_le_sum fun π _ => row π) (by positivity)
    _ = Real.exp a * ((∑ π : Equiv.Perm (Fin n), W π) / n.factorial) := by
      rw [← mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (crowding_moment J hM) (Real.exp_nonneg a)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [a, M]; ring

noncomputable section
variable {α : Type*}

private def av (B : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ B, f i) / B.card

private lemma av_const (B : Finset α) (h : 0 < B.card) (v : ℝ) :
    av B (fun _ => v) = v := by simp [av, h.ne', mul_div_cancel_left₀]

private lemma av_add (B : Finset α) (f g : α → ℝ) :
    av B (fun i => f i + g i) = av B f + av B g := by simp [av, sum_add_distrib, add_div]

private lemma av_sub (B : Finset α) (f g : α → ℝ) :
    av B (fun i => f i - g i) = av B f - av B g := by simp [av, sum_sub_distrib, sub_div]

private lemma av_mul (B : Finset α) (k : ℝ) (f : α → ℝ) :
    av B (fun i => k * f i) = k * av B f := by
  simp only [av, ← mul_sum, mul_div_assoc]

private lemma av_mono (B : Finset α) {f g : α → ℝ} (h : ∀ i ∈ B, f i ≤ g i) :
    av B f ≤ av B g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private lemma av_congr (B : Finset α) {f g : α → ℝ} (h : ∀ i ∈ B, f i = g i) :
    av B f = av B g := by simp only [av, sum_congr rfl h]

private lemma av_nonneg (B : Finset α) {f : α → ℝ} (h : ∀ i ∈ B, 0 ≤ f i) :
    0 ≤ av B f := div_nonneg (sum_nonneg h) (by positivity)

private lemma av_comm (B : Finset α) (f : α → α → ℝ) :
    av B (fun i => av B (f i)) = av B (fun j => av B (fun i => f i j)) := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

private def mass (B : Finset α) (c : α → α → ℝ) := av B fun i => av B (c i)

private lemma mass_add (B : Finset α) (c f : α → α → ℝ) :
    mass B (fun i j => c i j + f i j) = mass B c + mass B f := by
  simp only [mass, av_add]

/-- Exchanging endpoints turns the weighted row-degree moment into half the total
edge mass times the fixed sum of the two endpoint weights. -/
private lemma edge_moment (B : Finset α) (c : α → α → ℝ) (u : α → ℝ) (t : ℝ)
    (hs : ∀ i j, c i j = c j i) (ht : ∀ i j, (u i + u j) * c i j = t * c i j) :
    2 * av B (fun i => u i * av B (c i)) = t * mass B c := by
  let d i j := u i * c i j
  have ha : mass B d = av B (fun i => u i * av B (c i)) := by simp [d, mass, av_mul]
  have hb : mass B (fun i j => d j i) = mass B d := av_comm B _
  have hh : mass B (fun i j => d i j + d j i) = t * mass B c := by
    have ee : (fun i j => d i j + d j i) = (fun i j => t * c i j) := by
      funext i j
      dsimp [d]
      rw [← hs i j, ← add_mul, ht]
    rw [ee]
    simp only [mass, av_mul]
  rw [mass_add, hb, ha] at hh
  linarith

/-- Average a pointwise quadratic tangent bound on center/flank overlaps. -/
private lemma tangent (B : Finset α) (c f u : α → ℝ) (z : ℝ)
    (hc : ∀ i ∈ B, 0 ≤ c i) (hu : ∀ i ∈ B, f i + c i ≤ u i) :
    av B (fun i => c i * f i) ≤
      (1 - 2 * z) * av B (fun i => u i * c i) + z ^ 2 * av B (fun i => u i * u i) := by
  rw [← av_mul, ← av_mul, ← av_add]
  exact av_mono B fun i hi => by
    nlinarith [mul_nonneg (hc i hi) (sub_nonneg.mpr (hu i hi)), sq_nonneg (c i - z * u i)]

/-- Condition on the two near draws. Expanding the passing probability and dropping the
negative triple-overlap term gives a Bonferroni upper bound. -/
private lemma pass_expect (B : Finset α) (hB : 0 < B.card) (c : α → α → ℝ)
    (f : α → ℝ) (hs : ∀ i j, c i j = c j i) (hc : ∀ i ∈ B, ∀ j ∈ B, 0 ≤ c i j)
    (hf : ∀ i ∈ B, 0 ≤ f i) :
    mass B (fun i j => (1 - c i j) * (1 - f i) * (1 - f j)) ≤
      (1 - av B f) ^ 2 - mass B c + 2 * av B (fun i => f i * av B (c i)) := by
  let a i j := (1 - f i) * (1 - f j)
  let d i j := f i * c i j
  have ha : mass B a = (1 - av B f) ^ 2 := by
    simp only [a, mass, av_mul, av_sub, av_const B hB]
    rw [show (fun i => (1 - f i) * (1 - av B f)) =
      (fun i => (1 - av B f) * (1 - f i)) by funext i; ring]
    rw [av_mul, av_sub, av_const B hB, sq]
  have hd : mass B d = av B (fun i => f i * av B (c i)) := by simp [d, mass, av_mul]
  have he : mass B (fun i j => d j i) = mass B d := av_comm B _
  have h : mass B (fun i j => (1 - c i j) * (1 - f i) * (1 - f j)) ≤
      mass B (fun i j => (a i j - c i j) + d i j + d j i) :=
    av_mono B fun i hi => av_mono B fun j hj => by
      dsimp [a, d]
      rw [← hs i j]
      nlinarith [mul_nonneg (mul_nonneg (hc i hi j hj) (hf i hi)) (hf j hj)]
  have hab : mass B (fun i j => a i j - c i j) = mass B a - mass B c := by
    simp only [mass, av_sub]
  rw [mass_add, mass_add, hab, he, hd, ha] at h
  linarith

/-- Split at flank share three quarters and compare with a squared exponential minorant. -/
private lemma scalar {q t b : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : b ≤ 1) :
    (1 - q * t) ^ 2 - 2 * q * (1 - t) + 2 * (b * q * (1 - t) * t) ≤
      Real.exp (-(3 / 2 * q)) := by
  have h : 2 * (1 - t) * t + q * t ^ 2 ≤ 1 / 2 + 9 / 16 * q := by
    by_cases h₁ : t ≤ 3 / 4
    · have h₂ := mul_self_le_mul_self ht h₁
      nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg hq (sub_nonneg.mpr h₂)]
    · have h₃ := mul_self_le_mul_self ht ht'
      nlinarith [mul_nonneg hq (sub_nonneg.mpr h₃),
        mul_nonneg (show 0 ≤ t - 3 / 4 by linarith) (show 0 ≤ t - 1 / 4 by linarith)]
  have hloss := mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (mul_nonneg hq
    (sub_nonneg.mpr ht')) ht)
  have hsq : 0 ≤ 1 - 3 / 4 * q := by linarith
  calc
    _ ≤ (1 - 3 / 4 * q) ^ 2 := by nlinarith [mul_nonneg hq (sub_nonneg.mpr h)]
    _ ≤ (Real.exp (-(3 / 4 * q))) ^ 2 := by
      gcongr
      linarith [Real.add_one_le_exp (-(3 / 4 * q))]
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

/-- An arbitrary table splits every low/high pair among the center and its two endpoints.
The row-degree estimate permits neutral labels, including a zero strict-pair density. -/
private lemma graph_bound (B : Finset α) (hB : 0 < B.card) (l h : α → ℝ)
    (hside : ∀ i, l i = 0 ∧ h i = 0 ∨ l i = 1 ∧ h i = 0 ∨ l i = 0 ∧ h i = 1)
    (c f : α → α → ℝ) (hs : ∀ i j, c i j = c j i)
    (hc : ∀ i j, 0 ≤ c i j) (hf : ∀ i j, 0 ≤ f i j)
    (he : ∀ i j, c i j + f i j + f j i = l i * h j + h i * l j) :
    mass B (fun i j => (1 - c i j) * (1 - av B (f i)) * (1 - av B (f j))) ≤
      Real.exp (-(3 / 2 * (av B l * av B h))) := by
  let x := av B l
  let y := av B h
  let q := x * y
  let u i := l i * y + h i * x
  let g i j := l i * h j + h i * l j
  let C i := av B (c i)
  let F i := av B (f i)
  let A := av B C
  let V := av B F
  have hx : 0 ≤ x := av_nonneg B fun i _ => by rcases hside i with ha|ha|ha <;> simp [ha.1]
  have hy : 0 ≤ y := av_nonneg B fun i _ => by rcases hside i with ha|ha|ha <;> simp [ha.2]
  have hxy : x + y ≤ 1 := by
    rw [← av_const B hB 1]
    change av B l + av B h ≤ _
    rw [← av_add]
    exact av_mono B fun i _ => by rcases hside i with ha|ha|ha <;> norm_num [ha.1, ha.2]
  have hq : 0 ≤ q := mul_nonneg hx hy
  have hq' : q ≤ 1 / 4 := by
    dsimp [q]
    nlinarith [sq_nonneg (x - y), mul_self_le_mul_self (add_nonneg hx hy) hxy]
  have hu i : av B (g i) = u i := by simp [g, u, av_add, av_mul, x, y]
  have hm : mass B g = 2 * q := by
    simp only [mass, hu, u, av_add]
    simp only [mul_comm _ y, mul_comm _ x, av_mul]
    change y * x + x * y = _
    dsimp [q]
    ring
  have hgs : ∀ i j, g i j = g j i := fun i j => by dsimp [g]; ring
  have hcs i j : c i j ≤ g i j := by dsimp [g]; linarith [he i j, hf i j, hf j i]
  have hew i j : (u i + u j) * g i j = (x + y) * g i j ∧
      (u i + u j) * c i j = (x + y) * c i j := by
    have hh := hcs i j
    have hn := hc i j
    rcases hside i with a|a|a <;> rcases hside j with b|b|b <;>
      simp [u, g, a.1, a.2, b.1, b.2, add_comm] at * <;>
      simp [show c i j = 0 by linarith]
  have hU := edge_moment B g u (x + y) hgs (fun i j => (hew i j).1)
  simp only [hu, hm] at hU
  have hC := edge_moment B c u (x + y) hs (fun i j => (hew i j).2)
  change 2 * av B (fun i => u i * C i) = (x + y) * A at hC
  have hfn i : 0 ≤ F i := av_nonneg B fun j _ => hf i j
  have hcn i : 0 ≤ C i := av_nonneg B fun j _ => hc i j
  have hV : 0 ≤ V := av_nonneg B fun i _ => hfn i
  have hA : 0 ≤ A := av_nonneg B fun i _ => hcn i
  have htot : A + V + V = 2 * q := by
    have hflip : mass B (fun i j => f j i) = mass B f := av_comm B _
    have e : (fun i j => c i j + f i j + f j i) = g := funext fun i => funext (he i)
    have e' := congrArg (mass B) e
    rw [mass_add, mass_add, hflip, hm] at e'
    exact e'
  have hfcu i : F i + C i ≤ u i := by
    rw [← hu]
    change av B (f i) + av B (c i) ≤ _
    rw [← av_add]
    exact av_mono B fun j _ => by dsimp [g]; linarith [he i j, hf j i]
  let t := V / q
  by_cases hz : q = 0
  · have hpoint (i j : α) : (1 - c i j) * (1 - F i) * (1 - F j) ≤ 1 := by
      have hFi : F i ≤ 1 := by
        have H := hfcu i
        rcases hside i with a|a|a <;> simp [u, a.1, a.2] at H <;> linarith [hcn i]
      have hFj : F j ≤ 1 := by
        have H := hfcu j
        rcases hside j with a|a|a <;> simp [u, a.1, a.2] at H <;> linarith [hcn j]
      calc
        _ ≤ 1 * (1 - F i) * (1 - F j) := by
          gcongr; linarith [hc i j]
        _ ≤ 1 * 1 * 1 := by gcongr <;> linarith [hfn i, hfn j]
        _ = _ := by norm_num
    change _ ≤ Real.exp (-(3 / 2 * q))
    simp only [hz, mul_zero, neg_zero, Real.exp_zero]
    exact (av_mono B (g := fun _ => av B (fun _ => (1 : ℝ))) fun i _ =>
      av_mono B fun j _ => hpoint i j).trans_eq (by simp [av_const B hB])
  have hqp := lt_of_le_of_ne hq (Ne.symm hz)
  have et : q * t = V := by dsimp [t]; field_simp
  have ht : 0 ≤ t := div_nonneg hV hq
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ hqp]; linarith
  have eA : A = 2 * q * (1 - t) := by nlinarith
  have htang := tangent B C F u (1 - t) (fun i _ => hcn i) (fun i _ => hfcu i)
  have eqC : av B (fun i => u i * C i) = (x + y) * q * (1 - t) := by rw [eA] at hC; linarith
  have eqU : av B (fun i => u i * u i) = (x + y) * q := by linarith
  rw [eqC, eqU] at htang
  have hpass := pass_expect B hB c F hs (fun i _ j _ => hc i j) (fun i _ => hfn i)
  change _ ≤ (1 - V) ^ 2 - A + 2 * av B (fun i => F i * C i) at hpass
  simp_rw [mul_comm (F _) (C _)] at hpass
  apply hpass.trans
  apply le_trans _ (scalar hq hq' ht ht' hxy)
  rw [← et, eA]
  linarith

private def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0

private lemma bit_one {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]
private lemma bit_zero {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit, h]

/-- Commute the four iid draws to condition on the near pair. The middle window reuses
the same two labels tested by the flanks. -/
private lemma quartet_mass {n : ℕ} (s : StepList n) (B : Finset (Fin n)) (p : Fin n)
    (hB : 0 < B.card) (c f : Fin n → Fin n → ℝ)
    (safe : ∀ a ∈ B, ∀ b ∈ B, ∀ i ∈ B, ∀ j ∈ B,
      bit (¬ s.IsBadTripleOrder a b p ∧ ¬ s.IsBadTripleOrder b p i ∧
        ¬ s.IsBadTripleOrder p i j) ≤ (1 - c b i) * (1 - f b a) * (1 - f i j)) :
    ((passing s B p).card : ℝ) ≤ (B.card : ℝ) ^ 4 *
      mass B (fun i j => (1 - c i j) * (1 - av B (f i)) * (1 - av B (f j))) := by
  classical
  let D a b i j := bit (¬ s.IsBadTripleOrder a b p ∧ ¬ s.IsBadTripleOrder b p i ∧
        ¬ s.IsBadTripleOrder p i j)
  let N : ℝ := B.card
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast hB.ne'
  have cnt : ((passing s B p).card : ℝ) = ∑ a ∈ B, ∑ b ∈ B, ∑ i ∈ B, ∑ j ∈ B, D a b i j := by
    simp only [passing, card_filter, Nat.cast_sum, sum_product, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, D, bit]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    split_ifs <;> rfl
  have norm (g : Fin n → ℝ) : ∑ a ∈ B, g a = N * av B g := by
    change _ = N * (_ / N)
    field_simp
  have scale (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
      (∑ a ∈ B, ∑ b ∈ B, ∑ i ∈ B, ∑ j ∈ B, g a b i j) =
      N ^ 4 * av B (fun a => av B (fun b => av B (fun i => av B (g a b i)))) := by
    simp_rw [norm (g _ _ _)]
    simp_rw [← mul_sum, norm (fun i => av B (g _ _ i))]
    simp_rw [← mul_sum, norm (fun b => av B (fun i => av B (g _ b i)))]
    rw [← mul_sum, norm]
    ring
  rw [cnt, scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (av_mono B (fun a ha => av_mono B fun b hb => av_mono B fun i hi =>
    av_mono B fun j hj => safe a ha b hb i hi j hj)).trans
  simp only [mass, av_mul, av_sub, av_const B hB]
  rw [av_comm B (fun a b =>
    av B (fun j => (1 - c b j) * (1 - f b a) * (1 - av B (f j))))]
  apply av_mono B
  intro i _
  rw [av_comm B (fun a j => (1 - c i j) * (1 - f i a) * (1 - av B (f j)))]
  apply av_mono B
  intro j _
  have eq : (fun a => (1 - c i j) * (1 - f i a) * (1 - av B (f j))) =
      (fun a => ((1 - c i j) * (1 - av B (f j))) * (1 - f i a)) := by funext a; ring
  rw [eq, av_mul, av_sub, av_const B hB]
  exact le_of_eq (by ring)

/-- Strict classes use the determinant sign. With positive center and negative background X,
positive determinant means slope strictly below the center, negative means strictly above. -/
def below {n : ℕ} (s : StepList n) (p i : Fin n) := 0 < det2 (s.steps p) (s.steps i)

/-- Strict upper slope class; equal slopes lie in neither class. -/
def above {n : ℕ} (s : StepList n) (p i : Fin n) := det2 (s.steps p) (s.steps i) < 0

/-- Strict straddler counts divided by the background population, one factor for each side. -/
noncomputable def density {n : ℕ} (s : StepList n) (B : Finset (Fin n)) (p : Fin n) : ℝ := by
  classical
  exact (((B.filter (below s p)).card : ℝ) / B.card) *
    (((B.filter (above s p)).card : ℝ) / B.card)

private inductive Pivot where
  | center | low | high
  deriving DecidableEq

private def pick (P L H : Plane) : Pivot := by
  classical
  exact if det2 H P ≤ det2 L H ∧ det2 P L ≤ det2 L H then .center
    else if det2 P L ≤ det2 H P then .low else .high

private lemma choice_ok {n : ℕ} (s : StepList n) (p l h : Fin n)
    (hp : 0 < (s.steps p).1) (hl : (s.steps l).1 < 0) (hh : (s.steps h).1 < 0)
    (hL : below s p l) (hH : above s p h) :
    let t := pick (s.steps p) (s.steps l) (s.steps h)
    (t = .center → s.IsBadTripleOrder l p h ∧ s.IsBadTripleOrder h p l) ∧
    (t = .low → s.IsBadTripleOrder p l h ∧ s.IsBadTripleOrder h l p) ∧
    (t = .high → s.IsBadTripleOrder p h l ∧ s.IsBadTripleOrder l h p) := by
  let P := s.steps p
  let L := s.steps l
  let H := s.steps h
  change 0 < P.1 at hp
  change L.1 < 0 at hl
  change H.1 < 0 at hh
  change 0 < det2 P L at hL
  change det2 P H < 0 at hH
  have b : 0 < det2 H P := by rw [det2_swap P H]; linarith
  have a : 0 < det2 L H := by
    have e : P.1 * det2 L H = (-L.1) * det2 H P + (-H.1) * det2 P L := by unfold det2; ring
    exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos (neg_pos.mpr hl) b)
      (mul_pos (neg_pos.mpr hh) hL)) hp.le
  change (pick P L H = _ → _) ∧ (pick P L H = _ → _) ∧ (pick P L H = _ → _)
  simp only [pick]
  split_ifs with hc hf
  · obtain ⟨b₁, c₁⟩ := hc
    exact ⟨fun _ => ⟨Or.inr (Or.inr (Or.inl ⟨a, b, hL, b₁, c₁⟩)),
      Or.inr (Or.inr (Or.inr ⟨a, b, hL, b₁, c₁⟩))⟩, by simp, by simp⟩
  · have ea : det2 L H ≤ det2 H P := by by_contra! he; exact hc ⟨he.le, hf.trans he.le⟩
    exact ⟨by simp, fun _ => ⟨Or.inr (Or.inr (Or.inr ⟨b, hL, a, hf, ea⟩)),
      Or.inr (Or.inr (Or.inl ⟨b, hL, a, hf, ea⟩))⟩, by simp⟩
  · have hf' := le_of_lt (lt_of_not_ge hf)
    have ea : det2 L H ≤ det2 P L := by by_contra! he; exact hc ⟨hf'.trans he.le, he.le⟩
    exact ⟨by simp, by simp, fun _ => ⟨Or.inr (Or.inr (Or.inl ⟨hL, a, b, ea, hf'⟩)),
      Or.inr (Or.inr (Or.inr ⟨hL, a, b, ea, hf'⟩))⟩⟩

private def cm (L H : Prop) (L' H' : Prop) (a b : Pivot) : Prop :=
  (L ∧ H' ∧ a = .center) ∨ (L' ∧ H ∧ b = .center)

private def fm (L H : Prop) (L' H' : Prop) (a b : Pivot) : Prop :=
  (L ∧ H' ∧ a = .low) ∨ (L' ∧ H ∧ b = .high)

private lemma partition (L H L' H' : Prop) (a b : Pivot)
    (hx : ¬ (L ∧ H)) (hy : ¬ (L' ∧ H')) :
    bit (cm L H L' H' a b) + bit (fm L H L' H' a b) + bit (fm L' H' L H b a) =
      bit L * bit H' + bit H * bit L' := by
  classical
  cases a <;> cases b <;> by_cases x : L <;> by_cases y : H <;>
    by_cases z : L' <;> by_cases w : H' <;>
    first | exact (hx ⟨x, y⟩).elim | exact (hy ⟨z, w⟩).elim | norm_num [x, y, z, w, bit, cm, fm]

private lemma bit_av (B : Finset α) (P : α → Prop) [DecidablePred P] :
    av B (fun i => bit (P i)) = ((B.filter P).card : ℝ) / B.card := by
  simp only [av, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, bit]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases e : P i <;> simp [e]

/-- Four iid labels about a positive center. Every strict straddler is counted,
regardless of advance, retreat or slope gap. For ties between maximal dependence
coefficients use the fixed priority center, low, high. -/
theorem local_bound {n : ℕ} (s : StepList n) (B : Finset (Fin n)) (p : Fin n)
    (hB : 0 < B.card) (hp : 0 < (s.steps p).1) (hneg : ∀ i ∈ B, (s.steps i).1 < 0) :
    ((passing s B p).card : ℝ) ≤ (B.card : ℝ) ^ 4 * Real.exp (-(3 / 2 * density s B p)) := by
  classical
  let L := below s p
  let H := above s p
  let v i j := pick (s.steps p) (s.steps i) (s.steps j)
  let C i j := cm (L i) (H i) (L j) (H j) (v i j) (v j i)
  let F i j := fm (L i) (H i) (L j) (H j) (v i j) (v j i)
  have dis i : ¬ (L i ∧ H i) := fun a => (not_lt_of_gt a.1) a.2
  have hc i j : bit (C i j) = bit (C j i) := by simp [C, cm, or_comm]
  have hC i (hi : i ∈ B) j (hj : j ∈ B) (hc : C i j) :
      s.IsBadTripleOrder i p j := by
    rcases hc with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact ((choice_ok s p i j hp (hneg _ hi) (hneg _ hj) h₁ h₂).1 h₃).1
    · exact ((choice_ok s p j i hp (hneg _ hj) (hneg _ hi) h₁ h₂).1 h₃).2
  have hF i (hi : i ∈ B) j (hj : j ∈ B) (hf : F i j) :
      s.IsBadTripleOrder p i j ∧ s.IsBadTripleOrder j i p := by
    rcases hf with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact (choice_ok s p i j hp (hneg _ hi) (hneg _ hj) h₁ h₂).2.1 h₃
    · exact (choice_ok s p j i hp (hneg _ hj) (hneg _ hi) h₁ h₂).2.2 h₃
  have hpos (P : Prop) : 0 ≤ bit P := by by_cases z : P <;> simp [bit, z]
  have hn (P : Prop) : 0 ≤ 1 - bit P := by by_cases z : P <;> simp [bit, z]
  apply (quartet_mass s B p hB (fun i j => bit (C i j)) (fun i j => bit (F i j)) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have g := graph_bound B hB (fun i => bit (L i)) (fun i => bit (H i)) (fun i => ?_)
      (fun i j => bit (C i j)) (fun i j => bit (F i j)) hc (fun i j => hpos _)
      (fun i j => hpos _) (fun i j => partition _ _ _ _ _ _ (dis i) (dis j))
    · simpa only [bit_av, L, H, density] using g
    · by_cases x : L i
      · have y : ¬ H i := fun e => dis i ⟨x, e⟩
        simp [bit, x, y]
      · by_cases y : H i <;> simp [bit, x, y]
  · intro a ha b hb i hi j hj
    by_cases z : ¬ s.IsBadTripleOrder a b p ∧ ¬ s.IsBadTripleOrder b p i ∧
        ¬ s.IsBadTripleOrder p i j
    · have z₁ : ¬ F b a := fun e => z.1 (hF _ hb _ ha e).2
      have z₂ : ¬ C b i := fun e => z.2.1 (hC _ hb _ hi e)
      have z₃ : ¬ F i j := fun e => z.2.2 (hF _ hi _ hj e).1
      simp [bit_one z, bit_zero z₁, bit_zero z₂, bit_zero z₃]
    · rw [bit_zero z]
      exact mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)

/-- The finite width-independent three-window scan. The local weight is three halves
times the product of the strict low/high slope counts divided by the squared background
population. The finite-population and random-location costs are explicit. -/
theorem treatProb_le_three_window {n : ℕ} (hn : 10 ≤ n) (s : StepList n)
    (J : Finset (Fin n)) (hp : ∀ j ∈ J, 0 < (s.steps j).1)
    (hb : ∀ i ∉ J, (s.steps i).1 < 0) (hsize : 8 * J.card ≤ n - J.card) :
    s.treatProb ≤ Real.exp (-(∑ j ∈ J, 3 / 2 * density s Jᶜ j) +
      (16 + 4 * (Real.exp (3 / 2) - 1)) * J.card ^ 2 / (n - J.card : ℕ)) := by
  classical
  have hc : Jᶜ.card = n - J.card := by simp [card_compl]
  have hM : 0 < Jᶜ.card := by rw [hc]; omega
  apply treatProb_le_of_local hn s J hsize
  · intro j _
    let L := Jᶜ.filter (below s j)
    let H := Jᶜ.filter (above s j)
    have hd : Disjoint L H := disjoint_left.mpr fun i h₁ h₂ =>
      (not_lt_of_gt (mem_filter.mp h₁).2) (mem_filter.mp h₂).2
    have hLH : L.card + H.card ≤ Jᶜ.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h := (Nat.cast_le (α := ℝ)).mpr hLH
    push_cast at h
    have h' := mul_self_le_mul_self (add_nonneg (Nat.cast_nonneg L.card) (Nat.cast_nonneg H.card)) h
    have hMr : (0 : ℝ) < Jᶜ.card := by exact_mod_cast hM
    change 3 / 2 * ((L.card / (Jᶜ.card : ℝ)) * (H.card / (Jᶜ.card : ℝ))) ≤ 1 / 2
    field_simp
    nlinarith [sq_nonneg ((L.card : ℝ) - H.card)]
  · intro j hj
    simpa only [hc] using local_bound s Jᶜ j hM (hp _ hj) (fun i hi => hb _ (mem_compl.mp hi))

end
end Rwd.ThreeWindowScan
