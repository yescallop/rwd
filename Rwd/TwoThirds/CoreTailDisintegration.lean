/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.ProtectedCorner
public import Rwd.TwoThirds.Assembly
public import Rwd.TwoThirds.Tails
public import Rwd.TwoThirds.AngularAlternative

/-!
# Core/Tail Disintegration and Conditional Protected-Corner Assembly

This module bridges the permutation space `Equiv.Perm (Fin n)` to the tagged-word probability
space `(Fin k ≃ {x // x ∈ C}) × Equiv.Perm (Fin k)` used in `Rwd.ProtectedCorner`:

1. **Cyclic-shift reduction (`card_filter_eq_of_cyclic_inv`)**: for any cyclic-shift-invariant
   predicate `P` on `Equiv.Perm (Fin n)` and any core subset `C` of size `k`,
   `k * |{π | P π}| = n * |{π | π 0 ∈ C ∧ P π}|`.
2. **Exact `β`-averaged disintegration (`taggedWordsOfComp`, `sum_comp_tail_assemblePerm_eq`)**:
   slicing a tail permutation `ρ : Equiv.Perm (Fin (n - k))` according to a weak composition
   `c ∈ weakComp k (n - k)` produces `W(c, ρ) : TaggedWords C k` with
   `(W(c, ρ).emptyTags).card = zeroCount c`, and for every `β : Equiv.Perm (Fin k)` the map
   `(α, c, ρ) ↦ W(c, ρ).assemblePerm α β` is a bijection onto `{π // π 0 ∈ C}`. Averaging over
   `β` yields the exact disintegration
   `k! * |{π | π 0 ∈ C ∧ P π}| = ∑ c, ∑ ρ, |{(α, β) | P (W(c, ρ).assemblePerm α β)}|`.
3. **Size-bias nonempty-capture bound on `W.assemblePerm` (`card_simple_assemblePerm_le_exp`)**:
   for any fixed `W : TaggedWords C k` (`4 ≤ k < n`) with mean nonempty capture count `D(W)`,
   the fraction of `(α, β)` yielding a simple walk is at most `exp(-D(W) / 8)`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Cyclic-shift reduction to `π 0 ∈ C` -/

open Classical in
/-- For any cyclic-shift-invariant predicate `P` on `Equiv.Perm (Fin n)` (`n ≥ 1`) and any
subset `C : Finset (Fin n)`, `C.card * |{π | P π}| = n * |{π | π 0 ∈ C ∧ P π}|`. -/
theorem card_filter_mul_eq_of_cyclic_inv {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (P : Equiv.Perm (Fin n) → Prop)
    (hinv : ∀ (π : Equiv.Perm (Fin n)) (q : Fin n), P (π * Equiv.addRight q) ↔ P π) :
    C.card * (Finset.univ.filter P).card =
      n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card := by
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter P
  let S₀ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => π 0 ∈ C ∧ P π
  -- Double-count pairs `(π, q)` with `P π ∧ π q ∈ C`.
  let Pairs : Finset (Equiv.Perm (Fin n) × Fin n) :=
    Finset.univ.filter fun pq => P pq.1 ∧ pq.1 pq.2 ∈ C
  have h1 : Pairs.card = C.card * S.card := by
    have hsum : Pairs.card = ∑ π ∈ S, (Finset.univ.filter fun q : Fin n => π q ∈ C).card := by
      have hbi : Pairs = S.biUnion fun π =>
          (Finset.univ.filter fun q : Fin n => π q ∈ C).image fun q => (π, q) := by
        ext ⟨π, q⟩
        simp only [Pairs, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hP, hC⟩; exact ⟨π, hP, q, hC, rfl, rfl⟩
        · rintro ⟨π', hP, q', hC, rfl, rfl⟩; exact ⟨hP, hC⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => congrArg Prod.snd h)]
      · intro π₁ _ π₂ _ hne
        exact Finset.disjoint_left.mpr fun pq h₁ h₂ => by
          rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
    rw [hsum]
    have hfib : ∀ π : Equiv.Perm (Fin n),
        (Finset.univ.filter fun q : Fin n => π q ∈ C).card = C.card := fun π => by
      refine Finset.card_bij (fun q _ => π q)
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q₁ _ q₂ _ h => π.injective h)
        (fun x hx => ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
          by simp⟩)
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : Pairs.card = n * S₀.card := by
    have hbij : Pairs.card = (S₀ ×ˢ (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun pq _ => (pq.1 * Equiv.addRight pq.2, pq.2)) ?_ ?_ ?_
      · rintro ⟨π, q⟩ hpq
        rcases (Finset.mem_filter.mp hpq).2 with ⟨hP, hC⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · simpa [Equiv.Perm.coe_mul, Equiv.coe_addRight] using hC
        · exact (hinv π q).mpr hP
      · rintro ⟨π₁, q₁⟩ _ ⟨π₂, q₂⟩ _ heq
        have hq : q₁ = q₂ := congrArg Prod.snd heq
        subst hq
        have hπ : π₁ * Equiv.addRight q₁ = π₂ * Equiv.addRight q₁ := congrArg Prod.fst heq
        exact Prod.ext (mul_right_cancel hπ) rfl
      · rintro ⟨π₀, q⟩ hpq
        rcases Finset.mem_product.mp hpq with ⟨hπ₀, _⟩
        rcases (Finset.mem_filter.mp hπ₀).2 with ⟨hC0, hP0⟩
        refine ⟨(π₀ * Equiv.addRight (-q), q),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv π₀ (-q)).mpr hP0, ?_⟩, ?_⟩
        · simpa [Equiv.Perm.coe_mul, Equiv.coe_addRight] using hC0
        · refine Prod.ext ?_ rfl
          ext i
          simp [Equiv.Perm.coe_mul, Equiv.coe_addRight]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  change C.card * S.card = n * S₀.card
  omega

/-! ### Section 2: `taggedWordsOfComp` and exact `β`-averaged disintegration -/

/-- Prefix sum of a weak composition `c : Fin k → Fin (N + 1)` before index `i`. -/
def compPrefix {k N : ℕ} (c : Fin k → Fin (N + 1)) (i : ℕ) : ℕ :=
  ∑ j : Fin k with j.val < i, (c j).val

private lemma compPrefix_zero {k N : ℕ} (c : Fin k → Fin (N + 1)) : compPrefix c 0 = 0 := by
  simp [compPrefix]

private lemma compPrefix_succ {k N : ℕ} (c : Fin k → Fin (N + 1)) (t : Fin k) :
    compPrefix c (t.val + 1) = compPrefix c t.val + (c t).val := by
  unfold compPrefix
  have hunion :
      (Finset.univ.filter fun j : Fin k => j.val < t.val + 1) =
        insert t (Finset.univ.filter fun j : Fin k => j.val < t.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : t ∉ (Finset.univ.filter fun j : Fin k => j.val < t.val) := by
    simp
  rw [hunion, Finset.sum_insert hnot, add_comm]

lemma compPrefix_add_lt {k N : ℕ} {c : Fin k → Fin (N + 1)} (hc : c ∈ weakComp k N)
    (t : Fin k) (r : Fin (c t).val) : compPrefix c t.val + r.val < N := by
  have hsum : ∑ j : Fin k, (c j).val = N := (Finset.mem_filter.mp hc).2
  have hle : compPrefix c (t.val + 1) ≤ ∑ j : Fin k, (c j).val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [compPrefix_succ] at hle
  omega

private lemma compPrefix_self {k N : ℕ} {c : Fin k → Fin (N + 1)} (hc : c ∈ weakComp k N) :
    compPrefix c k = N := by
  have hsum : ∑ j : Fin k, (c j).val = N := (Finset.mem_filter.mp hc).2
  unfold compPrefix
  have hall : (Finset.univ.filter fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  rw [hall, hsum]

/-- Helper: flattening sliced `List.ofFn` blocks recovers the prefix `List.ofFn` up to `pref m`.
equals `List.ofFn (fun j : Fin (pref m) => f j)`. -/
private lemma flatten_slice_ofFn {α : Type*} {k N : ℕ} {c : Fin k → Fin (N + 1)}
    (hc : c ∈ weakComp k N) (f : Fin N → α) :
    ∀ m (hm : m ≤ k),
      (List.ofFn fun t : Fin m =>
        List.ofFn fun r : Fin (c ⟨t.val, by omega⟩).val =>
          f ⟨compPrefix c t.val + r.val, compPrefix_add_lt hc ⟨t.val, by omega⟩ r⟩).flatten =
      List.ofFn fun j : Fin (compPrefix c m) =>
        f ⟨j.val, by
          have hle : compPrefix c m ≤ compPrefix c k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hm⟩)
              (fun _ _ _ => Nat.zero_le _)
          rw [compPrefix_self hc] at hle; omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [compPrefix_zero]
  | succ m ih =>
    intro hm
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, compPrefix_succ c ⟨m, hm⟩]
    · intro i h1 h2
      rw [List.length_ofFn] at h2
      rw [List.getElem_ofFn, List.getElem_append]
      split_ifs with hlt
      · rw [List.length_ofFn] at hlt
        rw [List.getElem_ofFn]
      · rw [List.length_ofFn] at hlt
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        simp only [List.length_ofFn]
        omega

/-- Construct `TaggedWords C k` from a weak composition `c ∈ weakComp k (n - k)` and a tail
permutation `ρ : Equiv.Perm (Fin (n - k))` (given a fixed tail indexing `eTail`). -/
def taggedWordsOfComp {n k : ℕ} (C : Finset (Fin n)) (eTail : Fin (n - k) ≃ {x : Fin n // x ∉ C})
    {c : Fin k → Fin (n - k + 1)} (hc : c ∈ weakComp k (n - k))
    (ρ : Equiv.Perm (Fin (n - k))) : TaggedWords C k where
  words t := List.ofFn fun r : Fin (c t).val =>
    (eTail (ρ ⟨compPrefix c t.val + r.val, compPrefix_add_lt hc t r⟩)).val
  nodup_flatten := by
    have hflat := flatten_slice_ofFn hc (fun j => (eTail (ρ j)).val) k le_rfl
    have hflat' :
        (List.ofFn fun t : Fin k =>
          List.ofFn fun r : Fin (c t).val =>
            (eTail (ρ ⟨compPrefix c t.val + r.val, compPrefix_add_lt hc t r⟩)).val).flatten =
        List.ofFn fun j : Fin (n - k) => (eTail (ρ j)).val := by
      rw [hflat]
      apply List.ext_getElem
      · simp [compPrefix_self hc]
      · intro i h1 h2
        simp [List.getElem_ofFn]
    rw [hflat', List.nodup_ofFn]
    intro i j h
    exact ρ.injective (eTail.injective (Subtype.ext h))
  mem_flatten_iff x := by
    have hflat := flatten_slice_ofFn hc (fun j => (eTail (ρ j)).val) k le_rfl
    have hflat' :
        (List.ofFn fun t : Fin k =>
          List.ofFn fun r : Fin (c t).val =>
            (eTail (ρ ⟨compPrefix c t.val + r.val, compPrefix_add_lt hc t r⟩)).val).flatten =
        List.ofFn fun j : Fin (n - k) => (eTail (ρ j)).val := by
      rw [hflat]
      apply List.ext_getElem
      · simp [compPrefix_self hc]
      · intro i h1 h2
        simp [List.getElem_ofFn]
    rw [hflat', List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; exact (eTail (ρ j)).property
    · intro hx
      refine ⟨ρ.symm (eTail.symm ⟨x, hx⟩), by simp⟩

lemma emptyTags_card_taggedWordsOfComp {n k : ℕ} (C : Finset (Fin n))
    (eTail : Fin (n - k) ≃ {x : Fin n // x ∉ C})
    {c : Fin k → Fin (n - k + 1)} (hc : c ∈ weakComp k (n - k))
    (ρ : Equiv.Perm (Fin (n - k))) :
    (taggedWordsOfComp C eTail hc ρ).emptyTags.card = zeroCount c := by
  unfold TaggedWords.emptyTags zeroCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, taggedWordsOfComp]
  simp [List.ofFn_eq_nil_iff]

/-- Helper: flattening a list of blocks `[core] ++ tails` (`core ∈ C`, `tails ⊆ Cᶜ`) is injective
on the list of blocks. -/
private lemma flatten_coreBlocks_injective {n : ℕ} (C : Finset (Fin n)) :
    ∀ (L₁ L₂ : List (List (Fin n))),
      (∀ b ∈ L₁, ∃ a t, b = a :: t ∧ a ∈ C ∧ ∀ x ∈ t, x ∉ C) →
      (∀ b ∈ L₂, ∃ a t, b = a :: t ∧ a ∈ C ∧ ∀ x ∈ t, x ∉ C) →
      L₁.flatten = L₂.flatten → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ h₂ hflat
    cases L₂ with
    | nil => rfl
    | cons b₂ bs₂ =>
      rcases h₂ b₂ (List.mem_cons_self ..) with ⟨a, t, rfl, _, _⟩
      simp at hflat
  | cons b₁ bs₁ ih =>
    intro L₂ h₁ h₂ hflat
    cases L₂ with
    | nil =>
      rcases h₁ b₁ (List.mem_cons_self ..) with ⟨a, t, rfl, _, _⟩
      simp at hflat
    | cons b₂ bs₂ =>
      rcases h₁ b₁ (List.mem_cons_self ..) with ⟨a₁, t₁, rfl, ha₁, ht₁⟩
      rcases h₂ b₂ (List.mem_cons_self ..) with ⟨a₂, t₂, rfl, ha₂, ht₂⟩
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
      rcases hflat with ⟨rfl, htail⟩
      -- Show `t₁ = t₂` by induction on `t₁` and `t₂`, using `∀ x ∈ tᵢ, x ∉ C` while the head of
      -- any nonempty `bsᵢ.flatten` lies in `C`.
      have hheadC : ∀ (bs : List (List (Fin n))),
          (∀ b ∈ bs, ∃ a t, b = a :: t ∧ a ∈ C ∧ ∀ x ∈ t, x ∉ C) →
          ∀ x xs, bs.flatten = x :: xs → x ∈ C := by
        intro bs hbs x xs heq
        cases bs with
        | nil => simp at heq
        | cons b bs' =>
          rcases hbs b (List.mem_cons_self ..) with ⟨a, t, rfl, ha, _⟩
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at heq
          exact heq.1 ▸ ha
      have hsplit : ∀ (u₁ u₂ : List (Fin n)),
          (∀ x ∈ u₁, x ∉ C) → (∀ x ∈ u₂, x ∉ C) →
          u₁ ++ bs₁.flatten = u₂ ++ bs₂.flatten → u₁ = u₂ ∧ bs₁.flatten = bs₂.flatten := by
        intro u₁
        induction u₁ with
        | nil =>
          intro u₂ _ hu₂ heq
          cases u₂ with
          | nil => exact ⟨rfl, heq⟩
          | cons y ys =>
            exfalso
            exact hu₂ y (List.mem_cons_self ..)
              (hheadC bs₁ (fun b hb => h₁ b (List.mem_cons_of_mem _ hb)) y _ heq)
        | cons x xs ihu =>
          intro u₂ hu₁ hu₂ heq
          cases u₂ with
          | nil =>
            exfalso
            exact hu₁ x (List.mem_cons_self ..)
              (hheadC bs₂ (fun b hb => h₂ b (List.mem_cons_of_mem _ hb)) x _ heq.symm)
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hrest⟩
            obtain ⟨hxs, hfl⟩ := ihu ys (fun z hz => hu₁ z (List.mem_cons_of_mem _ hz))
              (fun z hz => hu₂ z (List.mem_cons_of_mem _ hz)) hrest
            exact ⟨by rw [hxs], hfl⟩
      obtain ⟨ht_eq, hfl_eq⟩ := hsplit t₁ t₂ ht₁ ht₂ htail
      rw [ht_eq]
      congr 1
      exact ih bs₂ (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
        (fun b hb => h₂ b (List.mem_cons_of_mem _ hb)) hfl_eq

open Classical in
/-- Exact `β`-averaged disintegration of `{π : Equiv.Perm (Fin n) | π 0 ∈ C ∧ P π}` over weak
compositions `c ∈ weakComp k (n - k)`, tail permutations `ρ : Equiv.Perm (Fin (n - k))`, core
orderings `α : Fin k ≃ {x // x ∈ C}`, and tag assignments `β : Equiv.Perm (Fin k)`. -/
theorem sum_comp_tail_assemblePerm_eq {n k : ℕ} [NeZero n] [NeZero k] (hk : 1 ≤ k) (hkn : k < n)
    (C : Finset (Fin n)) (hC : C.card = k) (eTail : Fin (n - k) ≃ {x : Fin n // x ∉ C})
    (P : Equiv.Perm (Fin n) → Prop) :
    k.factorial * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card =
      ∑ c ∈ (weakComp k (n - k)).attach, ∑ ρ : Equiv.Perm (Fin (n - k)),
        (Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card := by
  -- For each fixed `β : Equiv.Perm (Fin k)`, the map `(α, c, ρ) ↦ W(c, ρ).assemblePerm α β`
  -- is a bijection onto `{π : Equiv.Perm (Fin n) | π 0 ∈ C}`!
  have hfor_beta : ∀ β : Equiv.Perm (Fin k),
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card =
      (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) ×
          {c // c ∈ weakComp k (n - k)} × Equiv.Perm (Fin (n - k)) =>
        P ((taggedWordsOfComp C eTail p.2.1.property p.2.2).assemblePerm p.1 β)).card := by
    intro β
    -- Define the total map `f : Dom → Target` where `Target = {π : Perm (Fin n) | π 0 ∈ C}`.
    let Dom := (Fin k ≃ {x : Fin n // x ∈ C}) ×
      {c // c ∈ weakComp k (n - k)} × Equiv.Perm (Fin (n - k))
    let f : Dom → Equiv.Perm (Fin n) := fun p =>
      (taggedWordsOfComp C eTail p.2.1.property p.2.2).assemblePerm p.1 β
    have hf_mem : ∀ p : Dom, f p 0 ∈ C := by
      intro ⟨α, ⟨c, hc⟩, ρ⟩
      dsimp only [f]
      -- `assembledList α β` starts with `(α 0).val ∈ C`.
      have hhead : (taggedWordsOfComp C eTail hc ρ).assembledList α β =
          (α 0).val :: ((taggedWordsOfComp C eTail hc ρ).words (β 0) ++
            ((List.ofFn fun j : Fin (k - 1) =>
              (taggedWordsOfComp C eTail hc ρ).blockList α β ⟨j.val + 1, by omega⟩).flatten)) := by
        unfold TaggedWords.assembledList
        rcases k with _ | k'
        · omega
        · rw [List.ofFn_succ, List.flatten_cons]
          simp only [TaggedWords.blockList, List.cons_append]
          rfl
      have h0 : (taggedWordsOfComp C eTail hc ρ).assemblePerm α β 0 = (α 0).val := by
        rw [TaggedWords.assemblePerm_apply]
        simp [hhead]
      rw [h0]
      exact (α 0).property
    have hf_inj : Function.Injective f := by
      rintro ⟨α₁, ⟨c₁, hc₁⟩, ρ₁⟩ ⟨α₂, ⟨c₂, hc₂⟩, ρ₂⟩ heq
      have hlist : (taggedWordsOfComp C eTail hc₁ ρ₁).assembledList α₁ β =
          (taggedWordsOfComp C eTail hc₂ ρ₂).assembledList α₂ β := by
        apply List.ext_getElem
        · rw [TaggedWords.length_assembledList, TaggedWords.length_assembledList]
        · intro i h1 h2
          have hi : i < n := by rwa [TaggedWords.length_assembledList] at h1
          have hget := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨i, hi⟩) heq
          simpa [f, TaggedWords.assemblePerm_apply] using hget
      have hblocks : List.ofFn ((taggedWordsOfComp C eTail hc₁ ρ₁).blockList α₁ β) =
          List.ofFn ((taggedWordsOfComp C eTail hc₂ ρ₂).blockList α₂ β) :=
        flatten_coreBlocks_injective C _ _
          (fun b hb => by
            rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
            exact ⟨(α₁ i).val, _, rfl, (α₁ i).property,
              fun x hx => (taggedWordsOfComp C eTail hc₁ ρ₁).mem_words_not_mem_core hx⟩)
          (fun b hb => by
            rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
            exact ⟨(α₂ i).val, _, rfl, (α₂ i).property,
              fun x hx => (taggedWordsOfComp C eTail hc₂ ρ₂).mem_words_not_mem_core hx⟩)
          hlist
      have hblock_eq : ∀ i : Fin k,
          (taggedWordsOfComp C eTail hc₁ ρ₁).blockList α₁ β i =
            (taggedWordsOfComp C eTail hc₂ ρ₂).blockList α₂ β i := fun i => by
        have h := congrArg (fun L => L[i.val]?) hblocks
        simpa [List.getElem?_ofFn, i.isLt] using h
      have hα : α₁ = α₂ := by
        ext i
        have h := congrArg List.head? (hblock_eq i)
        simp only [TaggedWords.blockList, List.head?_cons, Option.some.injEq] at h
        exact congrArg Fin.val h
      have hwords : ∀ t : Fin k,
          (taggedWordsOfComp C eTail hc₁ ρ₁).words t =
            (taggedWordsOfComp C eTail hc₂ ρ₂).words t := fun t => by
        have := congrArg List.tail (hblock_eq (β.symm t))
        simpa [TaggedWords.blockList] using this
      have hc_eq : c₁ = c₂ := by
        ext t
        have := congrArg List.length (hwords t)
        simpa [taggedWordsOfComp] using this
      subst hc_eq
      have hρ : ρ₁ = ρ₂ := by
        have hflat1 := flatten_slice_ofFn hc₁ (fun j => (eTail (ρ₁ j)).val) k le_rfl
        have hflat2 := flatten_slice_ofFn hc₁ (fun j => (eTail (ρ₂ j)).val) k le_rfl
        have hofFn_eq : List.ofFn (taggedWordsOfComp C eTail hc₁ ρ₁).words =
            List.ofFn (taggedWordsOfComp C eTail hc₁ ρ₂).words :=
          List.ext_getElem (by simp) (fun i h1 _ => by
            rw [List.length_ofFn] at h1
            simp [List.getElem_ofFn, hwords ⟨i, h1⟩])
        have hfl := congrArg List.flatten hofFn_eq
        dsimp only [taggedWordsOfComp] at hfl
        rw [hflat1, hflat2] at hfl
        ext j
        have hj : j.val < compPrefix c₁ k := by rw [compPrefix_self hc₁]; exact j.isLt
        have hget := congrArg (fun L => L[j.val]?) hfl
        simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at hget
        exact congrArg Fin.val (eTail.injective (Subtype.ext hget))
      exact Prod.ext hα (Prod.ext rfl hρ)
    -- Cardinality equality `Fintype.card Dom = |{π : Perm (Fin n) | π 0 ∈ C}|`.
    have hcard_dom : Fintype.card Dom = k * (n - 1).factorial := by
      have hcard_α : Fintype.card (Fin k ≃ {x : Fin n // x ∈ C}) = k.factorial := by
        have hsub : Fintype.card {x : Fin n // x ∈ C} = k := by rw [Fintype.card_coe, hC]
        rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hsub])),
          Fintype.card_fin]
      have hcard_c : Fintype.card {c // c ∈ weakComp k (n - k)} = Nat.choose (n - 1) (k - 1) := by
        rw [Fintype.card_coe, card_weakComp hk, show n - k + k - 1 = n - 1 by omega]
      have hcard_ρ : Fintype.card (Equiv.Perm (Fin (n - k))) = (n - k).factorial := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [Fintype.card_prod, Fintype.card_prod, hcard_α, hcard_c, hcard_ρ]
      have hch := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
      rw [show n - 1 - (k - 1) = n - k by omega] at hch
      have hk_fac : k.factorial = k * (k - 1).factorial := by
        cases k with
        | zero => omega
        | succ k' => exact Nat.factorial_succ k'
      calc k.factorial * (Nat.choose (n - 1) (k - 1) * (n - k).factorial)
          = k * (Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial) := by
            rw [hk_fac]; ring
        _ = k * (n - 1).factorial := by rw [hch]
    have hcard_tgt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C).card =
        k * (n - 1).factorial := by
      have hcyc := card_filter_mul_eq_of_cyclic_inv C (fun _ => True) (fun _ _ => Iff.rfl)
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        and_true, hC] at hcyc
      have hn_fac : n.factorial = n * (n - 1).factorial := by
        cases n with
        | zero => omega
        | succ n' => exact Nat.factorial_succ n'
      rw [hn_fac] at hcyc
      have hn_pos : 0 < n := by omega
      exact Nat.eq_of_mul_eq_mul_left hn_pos (by linarith)
    -- Therefore `f` maps `Finset.univ : Finset Dom` bijectively onto `{π | π 0 ∈ C}`!
    have him_eq : Finset.univ.image f =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro π hπ
        rcases Finset.mem_image.mp hπ with ⟨p, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem p⟩
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_dom, hcard_tgt]
    symm
    refine Finset.card_bij (fun p _ => f p) ?_ (fun p₁ _ p₂ _ h => hf_inj h) ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem p, (Finset.mem_filter.mp hp).2⟩
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hπ0, hP⟩
      have hmem : π ∈ Finset.univ.image f :=
        him_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩
      rcases Finset.mem_image.mp hmem with ⟨p, _, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩
  -- Sum `hfor_beta` over all `β : Equiv.Perm (Fin k)` and swap sums!
  have hsum_beta :
      k.factorial * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card =
        ∑ β : Equiv.Perm (Fin k),
          (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) ×
              {c // c ∈ weakComp k (n - k)} × Equiv.Perm (Fin (n - k)) =>
            P ((taggedWordsOfComp C eTail p.2.1.property p.2.2).assemblePerm p.1 β)).card := by
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_perm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun β _ => hfor_beta β
  rw [hsum_beta]
  -- Rewrite both sides as indicator sums over `(α, β, c, ρ)`.
  simp_rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have h1 :
      ∑ α : Fin k ≃ {x : Fin n // x ∈ C}, ∑ β : Equiv.Perm (Fin k),
        ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ ρ : Equiv.Perm (Fin (n - k)),
          (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) =
      ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ ρ : Equiv.Perm (Fin (n - k)),
        ∑ α : Fin k ≃ {x : Fin n // x ∈ C}, ∑ β : Equiv.Perm (Fin k),
          (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) := by
    calc _ = ∑ α, ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ β, ∑ ρ,
              (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ α, ∑ β, ∑ ρ,
              (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ α, ∑ ρ, ∑ β,
              (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ c : {c // c ∈ weakComp k (n - k)}, ∑ ρ, ∑ α, ∑ β,
              (if P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm α β) then 1 else 0) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [h1]
  have hattach : (Finset.univ : Finset {c // c ∈ weakComp k (n - k)}) =
      (weakComp k (n - k)).attach := by
    ext x; simp
  rw [hattach]

/-! ### Section 3: Nonempty-capture size-bias bound on `TaggedWords.assemblePerm` -/

open Classical in
/-- Mean number of nonempty captured adjacent pairs for a fixed `W : TaggedWords C k` (`k = |C|`)
on a step list `s : StepList n`. -/
noncomputable def taggedMeanCaptures {n k : ℕ} {C : Finset (Fin n)} (s : StepList n)
    (W : TaggedWords C k) : ℝ :=
  (∑ t : Fin k, ∑ u : {x : Fin n // x ∈ C}, ∑ v ∈ Finset.univ.erase u,
    if W.words t ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t)
    then (1 : ℝ) else 0) / ((k : ℝ) * ((k : ℝ) - 1))

open Classical in
/-- **Size-bias nonempty-capture bound for `TaggedWords.assemblePerm`**: for any fixed
`W : TaggedWords C k` (`4 ≤ k < n`) on `s : StepList n`, the fraction of `(α, β)` pairs yielding
a simple walk `W.assemblePerm α β` is at most `exp(-taggedMeanCaptures s W / 8)`. -/
theorem card_simple_assemblePerm_le_exp {n k : ℕ} [NeZero k] (hk : 4 ≤ k) (hkn : k < n)
    {C : Finset (Fin n)} (hC : C.card = k) (s : StepList n) (W : TaggedWords C k) :
    ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
      s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2)).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      Real.exp (-(taggedMeanCaptures s W) / 8) := by
  have hn4 : 4 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let eC : Fin k ≃ {x : Fin n // x ∈ C} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hC])
  -- For each fixed `β`, bound over `σ : Equiv.Perm (Fin k)` (where `α = σ.trans eC`).
  have hfor_beta : ∀ β : Equiv.Perm (Fin k),
      ((Finset.univ.filter fun α : Fin k ≃ {x : Fin n // x ∈ C} =>
        s.IsSimpleWalk (W.assemblePerm α β)).card : ℝ) / (k.factorial : ℝ) ≤
      Real.exp (-(taggedMeanCaptures s W) / 8) := by
    intro β
    let Hit : Fin k → Fin k → Fin k → Prop := fun i u v =>
      W.words (β i) ≠ [] ∧
        IsCapturedInRect (s.steps (eC u).val) (s.steps (eC v).val) (W.wordDisp s (β i))
    have hmean_eq : adjMeanHits Hit = taggedMeanCaptures s W := by
      unfold adjMeanHits taggedMeanCaptures
      congr 1
      refine Fintype.sum_equiv β _ _ fun i => ?_
      refine Fintype.sum_equiv eC _ _ fun u => ?_
      refine Finset.sum_bij (fun v _ => eC v) ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hv).1 (eC.injective h), Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h; exact eC.injective h
      · intro w hw
        refine ⟨eC.symm w, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hw).1 (by rw [← h, Equiv.apply_symm_apply]),
            Finset.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩
      · intro v _; simp only [Hit]; split_ifs <;> rfl
    -- Every simple `α = σ.trans eC` must have `adjHitCount Hit σ = 0`.
    have hcard_le :
        (Finset.univ.filter fun α : Fin k ≃ {x : Fin n // x ∈ C} =>
          s.IsSimpleWalk (W.assemblePerm α β)).card ≤
        (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => adjHitCount Hit σ = 0).card := by
      refine Finset.card_le_card_of_injOn (fun α => α.trans eC.symm) ?_ ?_
      · intro α hα
        have hsimp : s.IsSimpleWalk (W.assemblePerm α β) := (Finset.mem_filter.mp hα).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        let σ : Equiv.Perm (Fin k) := α.trans eC.symm
        by_contra hne0
        have hpos : 0 < adjHitCount Hit σ := Nat.pos_of_ne_zero hne0
        unfold adjHitCount at hpos
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        have hhit : Hit i (σ i) (σ (i + 1)) := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
        rcases hhit with ⟨hne_w, hcap⟩
        -- Shift `W.assemblePerm α β` so slot `i` starts at index `0`!
        let α' : Fin k ≃ {x : Fin n // x ∈ C} := (TaggedWords.shiftPerm k i).trans α
        let β' : Equiv.Perm (Fin k) := β * TaggedWords.shiftPerm k i
        have hsimp' : s.IsSimpleWalk (W.assemblePerm α' β') := by
          obtain ⟨q, hq⟩ := ProtectedCorner.assemblePerm_shift W α β i
          rw [show W.assemblePerm α' β' = W.assemblePerm α β * cyclicShift n ^ q from hq]
          exact (s.isSimpleWalk_comp_dihedral (W.assemblePerm α β)
            (Subgroup.pow_mem (dihedralSubgroup n)
              (cyclicShift_mem_dihedralSubgroup n) q)).mpr hsimp
        let L : ℕ := (W.words (β i)).length
        have hL1 : 1 ≤ L := List.length_pos_of_ne_nil hne_w
        -- Since `k ≥ 4`, there are at least 3 other core elements, so `L + 2 < n`.
        have hLn : L + 2 < n := by
          have hsub_len : (W.words (β i)).length ≤ (List.ofFn W.words).flatten.length := by
            have hmem : W.words (β i) ∈ List.ofFn W.words := List.mem_ofFn.mpr ⟨β i, rfl⟩
            exact List.Sublist.length_le (List.sublist_flatten_of_mem hmem)
          have hflat_len : (List.ofFn W.words).flatten.length = n - k := by
            have h1 := W.length_assembledList α β
            -- `assembledList` has length `k + flatten.length = n`.
            have h2 : (W.assembledList α β).length = k + (List.ofFn W.words).flatten.length := by
              unfold TaggedWords.assembledList
              rw [List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn,
                List.sum_ofFn, List.sum_ofFn]
              dsimp only [Function.comp_def]
              have : ∑ x : Fin k, (W.blockList α β x).length =
                  ∑ x : Fin k, (1 + (W.words (β x)).length) :=
                Finset.sum_congr rfl fun x _ => by simp [TaggedWords.blockList, add_comm]
              rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
              congr 1
              exact Fintype.sum_equiv β _ _ fun _ => rfl
            omega
          omega
        -- Verify the steps of `π' = W.assemblePerm α' β'` at `0`, `1..L`, and `L + 1`.
        let π' : Equiv.Perm (Fin n) := W.assemblePerm α' β'
        have hlist' : W.assembledList α' β' =
            (α' 0).val :: (W.words (β' 0) ++ (α' 1).val ::
              (W.words (β' 1) ++ ((List.ofFn fun j : Fin (k - 2) =>
                W.blockList α' β' ⟨j.val + 2, by omega⟩).flatten))) := by
          unfold TaggedWords.assembledList
          rcases k with _ | k₁
          · omega
          · rcases k₁ with _ | k₂
            · omega
            · rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
              simp only [TaggedWords.blockList, List.cons_append]
              rfl
        have hπ0 : π' ⟨0, by omega⟩ = (eC (σ i)).val := by
          rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
          have hget : (W.assembledList α' β')[0]'(by rw [W.length_assembledList]; omega) =
              (α' 0).val := by
            simp [hlist']
          have hα0 : α' 0 = eC (σ i) := by simp [α', σ, TaggedWords.shiftPerm_apply]
          rw [hget, hα0]
        have hπL1 : π' ⟨L + 1, by omega⟩ = (eC (σ (i + 1))).val := by
          rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
          have hβ0 : β' 0 = β i := by simp [β', TaggedWords.shiftPerm_apply]
          have hL_eq : (W.words (β' 0)).length = L := by rw [hβ0]
          have hget : (W.assembledList α' β')[L + 1]'(by rw [W.length_assembledList]; omega) =
              (α' 1).val := by
            simp only [hlist', List.getElem_cons_succ,
              List.getElem_append_right (by omega : (W.words (β' 0)).length ≤ L),
              hL_eq, Nat.sub_self, List.getElem_cons_zero]
          have hα1 : α' 1 = eC (σ (i + 1)) := by simp [α', σ, TaggedWords.shiftPerm_apply, add_comm]
          rw [hget, hα1]
        have hdisp : ∑ j : Fin L, s.steps (π' ⟨j.val + 1, by omega⟩) = W.wordDisp s (β i) := by
          have hβ0 : β' 0 = β i := by simp [β', TaggedWords.shiftPerm_apply]
          have hstep : ∀ j : Fin L, π' ⟨j.val + 1, by omega⟩ = (W.words (β i))[j.val]'j.isLt := by
            intro j
            rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
            have hjlt : j.val < (W.words (β' 0)).length := by rw [hβ0]; exact j.isLt
            have hget : (W.assembledList α' β')[j.val + 1]'(by rw [W.length_assembledList]; omega) =
                (W.words (β' 0))[j.val]'hjlt := by
              simp only [hlist', List.getElem_cons_succ, List.getElem_append_left hjlt]
            rw [hget]
            simp [hβ0]
          have hsum_list : ∀ (M : List (Fin n)),
              TaggedWords.listDisp s M = ∑ j : Fin M.length, s.steps (M[j.val]'j.isLt) := by
            intro M
            induction M with
            | nil => simp [TaggedWords.listDisp]
            | cons x xs ihM =>
              rw [TaggedWords.listDisp_cons, ihM]
              symm
              exact Fin.sum_univ_succ (fun j : Fin (xs.length + 1) =>
                s.steps ((x :: xs)[j.val]'j.isLt))
          unfold TaggedWords.wordDisp
          rw [hsum_list (W.words (β i))]
          exact Finset.sum_congr rfl fun j _ => by rw [hstep j]
        have hcap' : IsCapturedInRect (s.steps (π' ⟨0, by omega⟩)) (s.steps (π' ⟨L + 1, by omega⟩))
            (∑ j : Fin L, s.steps (π' ⟨j.val + 1, by omega⟩)) := by
          rwa [hπ0, hπL1, hdisp]
        exact not_isSimpleWalk_of_captured_nonempty_between hn4 hL1 hLn s π' hcap' hsimp'
      · intro α₁ _ α₂ _ h
        ext i
        have h1 := congrArg (fun σ : Equiv.Perm (Fin k) => (eC (σ i)).val.val) h
        simpa [Equiv.trans_apply] using h1
    have hprob := prob_zero_hits_le_exp hk Hit
    rw [hmean_eq] at hprob
    refine le_trans ?_ hprob
    gcongr
  -- Average `hfor_beta` over all `β : Equiv.Perm (Fin k)`.
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hsplit :
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2)).card : ℝ) =
      ∑ β : Equiv.Perm (Fin k),
        ((Finset.univ.filter fun α : Fin k ≃ {x : Fin n // x ∈ C} =>
          s.IsSimpleWalk (W.assemblePerm α β)).card : ℝ) := by
    have hnat :
        (Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2)).card =
        ∑ β : Equiv.Perm (Fin k),
          (Finset.univ.filter fun α : Fin k ≃ {x : Fin n // x ∈ C} =>
            s.IsSimpleWalk (W.assemblePerm α β)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  rw [hsplit, div_le_iff₀ (pow_pos hfac_pos 2)]
  calc ∑ β : Equiv.Perm (Fin k),
          ((Finset.univ.filter fun α : Fin k ≃ {x : Fin n // x ∈ C} =>
            s.IsSimpleWalk (W.assemblePerm α β)).card : ℝ)
      ≤ ∑ _β : Equiv.Perm (Fin k), (k.factorial : ℝ) * Real.exp (-(taggedMeanCaptures s W) / 8) :=
        Finset.sum_le_sum fun β _ => by
          have := (div_le_iff₀ hfac_pos).mp (hfor_beta β)
          linarith
    _ = Real.exp (-(taggedMeanCaptures s W) / 8) * (k.factorial : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Section 4: Retained-multiset conditional protected-corner bound -/

open Classical in
/-- Exact count of `(α, β)` pairs satisfying both `IsPinned` and `IsExposedAfter`, expressed in
terms of `ProtectedCorner.pinnedExposedProb`. -/
lemma card_isPinned_and_isExposedAfter_eq {n k K : ℕ} [NeZero k] (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane) :
    ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
      TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
      ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁).card : ℝ) =
      (k : ℝ) * ((K.factorial : ℝ) ^ 2) *
        ProtectedCorner.pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := by
  have hKfac_pos : (0 : ℝ) < (K.factorial : ℝ) ^ 2 := by positivity
  -- Step 1: Cyclic-shift bijection between `IsPinned ∧ IsExposedAfter` and
  -- `(IsPinnedAt 0 ∧ IsExposedAfter) × Fin k`.
  let S := Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
    TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
    ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
  let S₀ := Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
    TaggedWords.IsPinnedAt u v t₀ t₁ side 0 αβ.1 αβ.2 ∧
    ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
  have hexp_shift : ∀ (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (i₀ : Fin k),
      ProtectedCorner.IsExposedAfter s
        (W.assemblePerm ((TaggedWords.shiftPerm k i₀).trans α) (β * TaggedWords.shiftPerm k i₀))
        u.val b₀ b₁ ↔
      ProtectedCorner.IsExposedAfter s (W.assemblePerm α β) u.val b₀ b₁ := by
    intro α β i₀
    rw [ProtectedCorner.isExposedAfter_iff_hi_or_lo (v := v.val),
      ProtectedCorner.isExposedAfter_iff_hi_or_lo (v := v.val),
      ProtectedCorner.isExposedAfterHi_shift (Fin.pos u.val) W s u.val v.val b₀ b₁ α β i₀,
      ProtectedCorner.isExposedAfterLo_shift (Fin.pos u.val) W s u.val v.val b₀ b₁ α β i₀]
  have hcard_S : S.card = k * S₀.card := by
    have hbij : S.card = (S₀ ×ˢ (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij
        (fun αβ _ =>
          let i₀ := αβ.1.symm u
          (((TaggedWords.shiftPerm k i₀).trans αβ.1, αβ.2 * TaggedWords.shiftPerm k i₀), i₀))
        ?_ ?_ ?_
      · rintro ⟨α, β⟩ hαβ
        rcases (Finset.mem_filter.mp hαβ).2 with ⟨⟨i₀, hpin⟩, hexp⟩
        have hi₀ : α.symm u = i₀ := (Equiv.symm_apply_eq α).mpr hpin.1.symm
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · rw [hi₀]
          refine ⟨by simp [TaggedWords.shiftPerm_apply, hpin.1],
            by simp [TaggedWords.shiftPerm_apply, add_comm, hpin.2.1],
            by simp [TaggedWords.shiftPerm_apply, hpin.2.2.1], ?_⟩
          cases side with
          | left =>
            simpa [TaggedWords.shiftPerm_apply, show (-1 : Fin k) + i₀ = i₀ - 1 by abel] using
              hpin.2.2.2
          | right =>
            simpa [TaggedWords.shiftPerm_apply, show (1 : Fin k) + i₀ = i₀ + 1 by abel] using
              hpin.2.2.2
        · exact (hexp_shift α β (α.symm u)).mpr hexp
      · rintro ⟨α₁, β₁⟩ _ ⟨α₂, β₂⟩ _ heq
        have hi : α₁.symm u = α₂.symm u := congrArg Prod.snd heq
        have h1 : (TaggedWords.shiftPerm k (α₁.symm u)).trans α₁ =
            (TaggedWords.shiftPerm k (α₂.symm u)).trans α₂ := congrArg (fun x => x.1.1) heq
        have h2 : β₁ * TaggedWords.shiftPerm k (α₁.symm u) =
            β₂ * TaggedWords.shiftPerm k (α₂.symm u) := congrArg (fun x => x.1.2) heq
        rw [hi] at h1 h2
        have hα : α₁ = α₂ := by
          ext j
          have := congrArg (fun e : Fin k ≃ {x : Fin n // x ∈ C} =>
            (e ((TaggedWords.shiftPerm k (α₂.symm u)).symm j)).val.val) h1
          simpa [Equiv.trans_apply] using this
        exact Prod.ext hα (mul_right_cancel h2)
      · rintro ⟨⟨α₀, β₀⟩, i₀⟩ hp
        rcases Finset.mem_product.mp hp with ⟨h0, _⟩
        rcases (Finset.mem_filter.mp h0).2 with ⟨hpin0, hexp0⟩
        let α := (TaggedWords.shiftPerm k i₀).symm.trans α₀
        let β := β₀ * (TaggedWords.shiftPerm k i₀)⁻¹
        have hα_shift : (TaggedWords.shiftPerm k i₀).trans α = α₀ := by
          ext j; simp [α, Equiv.trans_apply]
        have hβ_shift : β * TaggedWords.shiftPerm k i₀ = β₀ := by
          simp [β, mul_assoc]
        have hα_i₀ : α i₀ = u := by
          have : ((TaggedWords.shiftPerm k i₀).trans α) 0 = u := by rw [hα_shift]; exact hpin0.1
          simpa [Equiv.trans_apply, TaggedWords.shiftPerm_apply] using this
        have hsymm : α.symm u = i₀ := (Equiv.symm_apply_eq α).mpr hα_i₀.symm
        refine ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, ?_⟩, ?_⟩, ?_⟩
        · refine ⟨hα_i₀, ?_, ?_, ?_⟩
          · have : ((TaggedWords.shiftPerm k i₀).trans α) 1 = v := by
              rw [hα_shift]; simpa using hpin0.2.1
            simpa [Equiv.trans_apply, TaggedWords.shiftPerm_apply, add_comm] using this
          · have : (β * TaggedWords.shiftPerm k i₀) 0 = t₀ := by rw [hβ_shift]; exact hpin0.2.2.1
            simpa [Equiv.Perm.coe_mul, TaggedWords.shiftPerm_apply] using this
          · cases side with
            | left =>
              have : (β * TaggedWords.shiftPerm k i₀) (0 - 1) = t₁ := by
                rw [hβ_shift]; exact hpin0.2.2.2
              simpa [Equiv.Perm.coe_mul, TaggedWords.shiftPerm_apply,
                show (-1 : Fin k) + i₀ = i₀ - 1 by abel] using this
            | right =>
              have : (β * TaggedWords.shiftPerm k i₀) (0 + 1) = t₁ := by
                rw [hβ_shift]; exact hpin0.2.2.2
              simpa [Equiv.Perm.coe_mul, TaggedWords.shiftPerm_apply,
                show (1 : Fin k) + i₀ = i₀ + 1 by abel] using this
        · rw [← hexp_shift α β i₀, hα_shift, hβ_shift]; exact hexp0
        · refine Prod.ext (Prod.ext ?_ ?_) hsymm
          · rw [hsymm]; exact hα_shift
          · rw [hsymm]; exact hβ_shift
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Step 2: Bijection between `S₀` and the filter in `pinnedExposedProb` via `pinnedAtZeroEquiv`.
  let e0 := TaggedWords.pinnedAtZeroEquiv hK u v huv t₀ t₁ ht side eC eT
  have hcard_S₀ : S₀.card =
      (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
        ProtectedCorner.IsExposedAfter s
          (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
            (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2)) u.val b₀ b₁).card := by
    symm
    refine Finset.card_bij (fun p _ => (e0 p).val) ?_ ?_ ?_
    · intro p hp
      have hexp := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 p).property, ?_⟩
      exact hexp
    · intro p₁ _ p₂ _ h; exact e0.injective (Subtype.ext h)
    · intro αβ hαβ
      rcases (Finset.mem_filter.mp hαβ).2 with ⟨hpin0, hexp⟩
      let p := e0.symm ⟨αβ, hpin0⟩
      have hep : (e0 p).val = αβ := congrArg Subtype.val (e0.apply_symm_apply ⟨αβ, hpin0⟩)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hep⟩
      have hpair : (TaggedWords.unpinCore hK u v huv eC p.1,
          TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2) = αβ := hep
      have h1 : TaggedWords.unpinCore hK u v huv eC p.1 = αβ.1 := congrArg Prod.fst hpair
      have h2 : TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2 = αβ.2 := congrArg Prod.snd hpair
      rwa [h1, h2]
  -- Step 3: Combine with `pinnedExposedProb` definition.
  unfold ProtectedCorner.pinnedExposedProb
  have hfilt_eq :
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
        (fun p => ProtectedCorner.IsExposedAfter s
          (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
            (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2)) u.val b₀ b₁)
        (fun _ => Classical.propDecidable _) Finset.univ).card = S₀.card := by
    rw [hcard_S₀]
  change (S.card : ℝ) = _
  rw [hcard_S, hfilt_eq, Fintype.card_perm, Fintype.card_fin]
  push_cast
  field_simp [hKfac_pos.ne']

open Classical in
/-- Projection rank (1-indexed, strictly injective with tie-breaking by `Fin n` index) of an
element `x ∈ Class` by decreasing `|det2 b (s.steps x.val)|`. -/
noncomputable def projRank {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) (x : {x : Fin n // x ∈ C}) : ℕ :=
  1 + (Class.filter fun g =>
    |det2 b (s.steps x.val)| < |det2 b (s.steps g.val)| ∨
    (|det2 b (s.steps x.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < x.val.val)).card

open Classical in
/-- The set of elements of `Class` with projection rank at most `projRank s b Class x`
(all having `|det2 b (s.steps g.val)| ≥ |det2 b (s.steps x.val)|`, including `x` itself). -/
noncomputable def projTopSet {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) (x : {x : Fin n // x ∈ C}) :
    Finset {x : Fin n // x ∈ C} :=
  insert x (Class.filter fun g =>
    |det2 b (s.steps x.val)| < |det2 b (s.steps g.val)| ∨
    (|det2 b (s.steps x.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < x.val.val))

lemma projRank_pos {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) (x : {x : Fin n // x ∈ C}) :
    1 ≤ projRank s b Class x := by
  unfold projRank; omega

lemma projRank_le_card {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) {x : {x : Fin n // x ∈ C}} (hx : x ∈ Class) :
    projRank s b Class x ≤ Class.card := by
  unfold projRank
  have hsub :
      (Class.filter fun g =>
        |det2 b (s.steps x.val)| < |det2 b (s.steps g.val)| ∨
        (|det2 b (s.steps x.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < x.val.val)) ⊆
      Class.erase x := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgC, hlt | ⟨_, hidx⟩⟩
    · refine Finset.mem_erase.mpr ⟨fun h => ?_, hgC⟩
      subst h; exact lt_irrefl _ hlt
    · refine Finset.mem_erase.mpr ⟨fun h => ?_, hgC⟩
      subst h; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  have hpos : 1 ≤ Class.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

lemma card_projTopSet {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) (x : {x : Fin n // x ∈ C}) :
    (projTopSet s b Class x).card = projRank s b Class x := by
  unfold projTopSet projRank
  have hnot : x ∉ Class.filter (fun g =>
      |det2 b (s.steps x.val)| < |det2 b (s.steps g.val)| ∨
      (|det2 b (s.steps x.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < x.val.val)) := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with hlt | ⟨_, hidx⟩
    · exact lt_irrefl _ hlt
    · omega
  rw [Finset.card_insert_of_notMem hnot, add_comm]

lemma projRank_injOn {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Class : Finset {x : Fin n // x ∈ C}) :
    Set.InjOn (projRank s b Class) (Class : Set {x : Fin n // x ∈ C}) := by
  intro x hx y hy heq
  by_contra hxy
  have hlt_imp : ∀ a b' : {x : Fin n // x ∈ C}, a ∈ Class → b' ∈ Class →
      (|det2 b (s.steps b'.val)| < |det2 b (s.steps a.val)| ∨
       (|det2 b (s.steps b'.val)| = |det2 b (s.steps a.val)| ∧ a.val.val < b'.val.val)) →
      projRank s b Class a < projRank s b Class b' := by
    intro a b' ha _ hab
    unfold projRank
    have hlt_card :
        (Class.filter fun g =>
          |det2 b (s.steps a.val)| < |det2 b (s.steps g.val)| ∨
          (|det2 b (s.steps a.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < a.val.val)).card <
        (Class.filter fun g =>
          |det2 b (s.steps b'.val)| < |det2 b (s.steps g.val)| ∨
          (|det2 b (s.steps b'.val)| = |det2 b (s.steps g.val)| ∧
            g.val.val < b'.val.val)).card := by
      refine Finset.card_lt_card ⟨fun g hg => ?_, fun hsub => ?_⟩
      · rcases Finset.mem_filter.mp hg with ⟨hgC, h1⟩
        refine Finset.mem_filter.mpr ⟨hgC, ?_⟩
        rcases hab with hab1 | ⟨hab1, hab2⟩
        · rcases h1 with h11 | ⟨h11, _⟩
          · exact Or.inl (lt_trans hab1 h11)
          · exact Or.inl (by linarith)
        · rcases h1 with h11 | ⟨h11, h12⟩
          · exact Or.inl (by linarith)
          · exact Or.inr ⟨by linarith, by omega⟩
      · have ha_in : a ∈ Class.filter (fun g =>
            |det2 b (s.steps b'.val)| < |det2 b (s.steps g.val)| ∨
            (|det2 b (s.steps b'.val)| = |det2 b (s.steps g.val)| ∧ g.val.val < b'.val.val)) :=
          Finset.mem_filter.mpr ⟨ha, hab⟩
        rcases (Finset.mem_filter.mp (hsub ha_in)).2 with h1 | ⟨_, h2⟩
        · exact lt_irrefl _ h1
        · omega
    omega
  rcases lt_trichotomy |det2 b (s.steps x.val)| |det2 b (s.steps y.val)| with h1 | h2 | h3
  · have := hlt_imp y x hy hx (Or.inl h1); omega
  · have hne : x.val.val ≠ y.val.val := fun h => hxy (Subtype.ext (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_imp x y hx hy (Or.inr ⟨h2.symm, hlt⟩); omega
    · have := hlt_imp y x hy hx (Or.inr ⟨h2, hgt⟩); omega
  · have := hlt_imp x y hx hy (Or.inl h3); omega

open Classical in
/-- Deterministic flagged core set `F`: top `h` elements in each of `Cminus` and `Cplus` under
both `|det2 b₀|` and `|det2 b₁|` (`|F| ≤ 4 * h`). -/
noncomputable def flaggedCoreSet {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (h : ℕ) : Finset (Fin n) :=
  (Cminus.filter fun u => projRank s b₀ Cminus u ≤ h ∨ projRank s b₁ Cminus u ≤ h).image
    Subtype.val ∪
  (Cplus.filter fun v => projRank s b₀ Cplus v ≤ h ∨ projRank s b₁ Cplus v ≤ h).image
    Subtype.val

lemma card_flaggedCoreSet_le {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (h : ℕ) :
    (flaggedCoreSet s b₀ b₁ Cminus Cplus h).card ≤ 4 * h := by
  classical
  have hsingle : ∀ (b : Plane) (Class : Finset {x : Fin n // x ∈ C}),
      (Class.filter fun x => projRank s b Class x ≤ h).card ≤ h := fun b Class => by
    have hbij : (Class.filter fun x => projRank s b Class x ≤ h).card ≤
        (Finset.Icc 1 h).card := by
      refine Finset.card_le_card_of_injOn (projRank s b Class) ?_ ?_
      · intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨projRank_pos s b Class x, (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩)
      · intro x hx y hy heq
        exact projRank_injOn s b Class
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 heq
    simpa [Nat.card_Icc] using hbij
  unfold flaggedCoreSet
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 : ((Cminus.filter fun u => projRank s b₀ Cminus u ≤ h ∨
      projRank s b₁ Cminus u ≤ h).image Subtype.val).card ≤ 2 * h := by
    refine le_trans Finset.card_image_le ?_
    have hsub : (Cminus.filter fun u => projRank s b₀ Cminus u ≤ h ∨
        projRank s b₁ Cminus u ≤ h) ⊆
        (Cminus.filter fun u => projRank s b₀ Cminus u ≤ h) ∪
        (Cminus.filter fun u => projRank s b₁ Cminus u ≤ h) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huC, h0 | h1⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huC, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huC, h1⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have ha := hsingle b₀ Cminus
    have hb := hsingle b₁ Cminus
    omega
  have h2 : ((Cplus.filter fun v => projRank s b₀ Cplus v ≤ h ∨
      projRank s b₁ Cplus v ≤ h).image Subtype.val).card ≤ 2 * h := by
    refine le_trans Finset.card_image_le ?_
    have hsub : (Cplus.filter fun v => projRank s b₀ Cplus v ≤ h ∨
        projRank s b₁ Cplus v ≤ h) ⊆
        (Cplus.filter fun v => projRank s b₀ Cplus v ≤ h) ∪
        (Cplus.filter fun v => projRank s b₁ Cplus v ≤ h) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvC, h0 | h1⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvC, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvC, h1⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have ha := hsingle b₀ Cplus
    have hb := hsingle b₁ Cplus
    omega
  omega

/-- Helper: if `-z ∈ cone(b₀, b₁)` (`0 < det2 b₀ b₁`), `z ≠ 0`, `u ∈ Cminus`, `v ∈ Cplus`,
and `0 < det2 u v`, then `InOpenCone z u v`. -/
private lemma inOpenCone_of_tail_cone {b₀ b₁ : Plane}
    (hD : 0 < det2 b₀ b₁) {u v z : Plane} (hz_ne : z ≠ 0)
    (hu₀ : det2 b₀ u < 0) (hu₁ : det2 b₁ u < 0)
    (hv₀ : 0 < det2 b₀ v) (hv₁ : 0 < det2 b₁ v)
    (huv : 0 < det2 u v)
    (hz₀ : 0 ≤ det2 b₀ (-z)) (hz₁ : 0 ≤ det2 (-z) b₁) :
    InOpenCone z u v := by
  -- Express `-z = α₀ • b₀ + α₁ • b₁` with `α₀, α₁ ≥ 0` and `0 < α₀ + α₁`.
  let α₀ : ℝ := det2 (-z) b₁ / det2 b₀ b₁
  let α₁ : ℝ := det2 b₀ (-z) / det2 b₀ b₁
  have hα₀ : 0 ≤ α₀ := div_nonneg hz₁ hD.le
  have hα₁ : 0 ≤ α₁ := div_nonneg hz₀ hD.le
  have hdecomp : -z = α₀ • b₀ + α₁ • b₁ := by
    ext <;> dsimp only [α₀, α₁] <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hD.ne'] <;> simp only [det2, Prod.fst_neg, Prod.snd_neg] <;> ring
  have hα_pos : 0 < α₀ + α₁ := by
    by_contra hle
    push Not at hle
    have h0 : α₀ = 0 := by linarith
    have h1 : α₁ = 0 := by linarith
    rw [h0, h1, zero_smul, zero_smul, add_zero] at hdecomp
    exact hz_ne (neg_eq_zero.mp hdecomp)
  -- Express `-z = a • u + b • v` via Cramer's rule; both `a, b > 0`.
  let a : ℝ := det2 (-z) v / det2 u v
  let b : ℝ := det2 u (-z) / det2 u v
  have hdet_zv : 0 < det2 (-z) v := by
    rw [hdecomp]
    have heq : det2 (α₀ • b₀ + α₁ • b₁) v = α₀ * det2 b₀ v + α₁ * det2 b₁ v := by
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq]
    rcases eq_or_lt_of_le hα₀ with h0 | h0
    · rw [← h0, zero_mul, zero_add]; exact mul_pos (by linarith) hv₁
    · have : 0 ≤ α₁ * det2 b₁ v := mul_nonneg hα₁ hv₁.le
      linarith [mul_pos h0 hv₀]
  have hdet_uz : 0 < det2 u (-z) := by
    rw [hdecomp]
    have heq : det2 u (α₀ • b₀ + α₁ • b₁) = α₀ * (-det2 b₀ u) + α₁ * (-det2 b₁ u) := by
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq]
    rcases eq_or_lt_of_le hα₀ with h0 | h0
    · rw [← h0, zero_mul, zero_add]; exact mul_pos (by linarith) (by linarith)
    · have : 0 ≤ α₁ * (-det2 b₁ u) := mul_nonneg hα₁ (by linarith)
      linarith [mul_pos h0 (by linarith : 0 < -det2 b₀ u)]
  refine ⟨a, b, div_pos hdet_zv huv, div_pos hdet_uz huv, ?_⟩
  ext <;> dsimp only [a, b] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [huv.ne'] <;> simp only [det2, Prod.fst_neg, Prod.snd_neg] <;> ring

open Classical in
/-- Pair-wise `b`-projection top set choosing the flank with larger `|det2 b ·|`. -/
private noncomputable def pairTopSet {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) :
    Finset {x : Fin n // x ∈ C} :=
  if |det2 b (s.steps v.val)| ≤ |det2 b (s.steps u.val)| then
    projTopSet s b Cminus u
  else
    projTopSet s b Cplus v

open Classical in
/-- Pair-wise `b`-projection rank `r(u, v) = (pairTopSet s b Cminus Cplus u v).card`. -/
private noncomputable def pairRank {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) : ℕ :=
  (pairTopSet s b Cminus Cplus u v).card

private lemma pairRank_pos {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b : Plane)
    (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (u v : {x : Fin n // x ∈ C}) :
    1 ≤ pairRank s b Cminus Cplus u v := by
  unfold pairRank pairTopSet
  split_ifs
  · rw [card_projTopSet]; exact projRank_pos s b Cminus u
  · rw [card_projTopSet]; exact projRank_pos s b Cplus v

private lemma pairRank_le_card {n k : ℕ} {C : Finset (Fin n)} (hC : C.card = k) (s : StepList n)
    (b : Plane) (Cminus Cplus : Finset {x : Fin n // x ∈ C})
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus) :
    pairRank s b Cminus Cplus u v ≤ k := by
  have hsub : ∀ S : Finset {x : Fin n // x ∈ C}, S.card ≤ k := fun S => by
    have := Finset.card_le_univ S
    rwa [Fintype.card_coe, hC] at this
  unfold pairRank pairTopSet
  split_ifs
  · rw [card_projTopSet]; exact le_trans (projRank_le_card s b Cminus hu) (hsub Cminus)
  · rw [card_projTopSet]; exact le_trans (projRank_le_card s b Cplus hv) (hsub Cplus)

open Classical in
private lemma card_pairRank_fiber_le {n k : ℕ} {C : Finset (Fin n)} (hC : C.card = k)
    (s : StepList n) (b : Plane) (Cminus Cplus : Finset {x : Fin n // x ∈ C}) (r : ℕ) :
    ((Cminus ×ˢ Cplus).filter fun uv => pairRank s b Cminus Cplus uv.1 uv.2 = r).card ≤ 2 * k := by
  have hle_k : ∀ S : Finset {x : Fin n // x ∈ C}, S.card ≤ k := fun S => by
    have := Finset.card_le_univ S; rwa [Fintype.card_coe, hC] at this
  let A := (Cminus ×ˢ Cplus).filter fun uv => projRank s b Cminus uv.1 = r
  let B := (Cminus ×ˢ Cplus).filter fun uv => projRank s b Cplus uv.2 = r
  have hsub :
      ((Cminus ×ˢ Cplus).filter fun uv => pairRank s b Cminus Cplus uv.1 uv.2 = r) ⊆ A ∪ B := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨hmem, hr⟩
    unfold pairRank pairTopSet at hr
    split_ifs at hr
    · rw [card_projTopSet] at hr
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hr⟩)
    · rw [card_projTopSet] at hr
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hr⟩)
  have hA : A.card ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd
      (fun uv huv => Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp huv)).1).2) ?_) (hle_k Cplus)
    intro uv₁ h₁ uv₂ h₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hm₁, hr₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hm₂, hr₂⟩
    have hu : uv₁.1 = uv₂.1 := projRank_injOn s b Cminus
      (Finset.mem_product.mp hm₁).1 (Finset.mem_product.mp hm₂).1 (hr₁.trans hr₂.symm)
    exact Prod.ext hu heq
  have hB : B.card ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst
      (fun uv huv => Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp huv)).1).1) ?_) (hle_k Cminus)
    intro uv₁ h₁ uv₂ h₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hm₁, hr₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hm₂, hr₂⟩
    have hv : uv₁.2 = uv₂.2 := projRank_injOn s b Cplus
      (Finset.mem_product.mp hm₁).2 (Finset.mem_product.mp hm₂).2 (hr₁.trans hr₂.symm)
    exact Prod.ext heq hv
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A B
  omega

/-- Separation property of `pairTopSet` for the first coordinate (`b₀`). -/
private lemma pairTopSet_sep_fst {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    {Cminus Cplus : Finset {x : Fin n // x ∈ C}} {c₀ : ℝ} {K : ℕ}
    (hCm : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0)
    (hCp : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val))
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus)
    (hCm_ge : c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ))
    (hCp_ge : c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ)) :
    let G₀ := pairTopSet s b₀ Cminus Cplus u v
    (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
      (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤
        -(1 / 2) ∧ c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
    (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
      (1 / 2 : ℝ) ≤
        (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
      c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
  have hu₀ : det2 b₀ (s.steps u.val) < 0 := (hCm u hu).1
  have hv₀ : 0 < det2 b₀ (s.steps v.val) := (hCp v hv).1
  have hspan : det2 b₀ (s.steps v.val - s.steps u.val) =
      det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hspan_pos : 0 < det2 b₀ (s.steps v.val - s.steps u.val) := by linarith
  have herase_p : c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ) := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩)]
    simp; linarith
  have herase_m : c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ) := by
    rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
    simp; linarith
  dsimp only [pairTopSet]
  split_ifs with hle
  · left
    refine ⟨fun g hg => ?_, fun g hg => ⟨?_, herase_p⟩⟩
    · rcases Finset.mem_insert.mp hg with rfl | hfilt
      · exact hu
      · exact (Finset.mem_filter.mp hfilt).1
    · have hg_mem : g ∈ Cminus := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact hu
        · exact (Finset.mem_filter.mp hfilt).1
      have hg₀ : det2 b₀ (s.steps g.val) < 0 := (hCm g hg_mem).1
      have habs_ge : |det2 b₀ (s.steps u.val)| ≤ |det2 b₀ (s.steps g.val)| := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact le_rfl
        · rcases (Finset.mem_filter.mp hfilt).2 with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
      rw [abs_of_neg hu₀, abs_of_neg hg₀] at habs_ge
      rw [abs_of_pos hv₀, abs_of_neg hu₀] at hle
      change det2 b₀ (s.steps g.val) / det2 b₀ (s.steps v.val - s.steps u.val) ≤ -(1 / 2)
      rw [div_le_iff₀ hspan_pos]
      linarith
  · right
    push Not at hle
    refine ⟨fun g hg => ?_, fun g hg => ⟨?_, herase_m⟩⟩
    · rcases Finset.mem_insert.mp hg with rfl | hfilt
      · exact hv
      · exact (Finset.mem_filter.mp hfilt).1
    · have hg_mem : g ∈ Cplus := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact hv
        · exact (Finset.mem_filter.mp hfilt).1
      have hg₀ : 0 < det2 b₀ (s.steps g.val) := (hCp g hg_mem).1
      have habs_ge : |det2 b₀ (s.steps v.val)| ≤ |det2 b₀ (s.steps g.val)| := by
        rcases Finset.mem_insert.mp hg with rfl | hfilt
        · exact le_rfl
        · rcases (Finset.mem_filter.mp hfilt).2 with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
      rw [abs_of_pos hv₀, abs_of_pos hg₀] at habs_ge
      rw [abs_of_pos hv₀, abs_of_neg hu₀] at hle
      change (1 / 2 : ℝ) ≤ det2 b₀ (s.steps g.val) / det2 b₀ (s.steps v.val - s.steps u.val)
      rw [le_div_iff₀ hspan_pos]
      linarith

/-- Separation property of `pairTopSet` for the second coordinate (`b₁`). -/
private lemma pairTopSet_sep_snd {n : ℕ} {C : Finset (Fin n)} (s : StepList n) (b₀ b₁ : Plane)
    {Cminus Cplus : Finset {x : Fin n // x ∈ C}} {c₀ : ℝ} {K : ℕ}
    (hCm : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0)
    (hCp : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val))
    {u v : {x : Fin n // x ∈ C}} (hu : u ∈ Cminus) (hv : v ∈ Cplus)
    (hCm_ge : c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ))
    (hCp_ge : c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ)) :
    let G₁ := pairTopSet s b₁ Cminus Cplus u v
    (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
      (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤
        -(1 / 2) ∧ c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
    (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
      (1 / 2 : ℝ) ≤
        (ProtectedCorner.normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
      c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
  have h := pairTopSet_sep_fst s b₁ b₀ (fun x hx => (hCm x hx).symm) (fun x hx => (hCp x hx).symm)
    hu hv hCm_ge hCp_ge
  rcases h with ⟨hsub, hprop⟩ | ⟨hsub, hprop⟩
  · left; exact ⟨hsub, fun g hg => by simpa [ProtectedCorner.normCoord] using hprop g hg⟩
  · right; exact ⟨hsub, fun g hg => by simpa [ProtectedCorner.normCoord] using hprop g hg⟩

/-- Helper: cyclic-shift `W.assemblePerm α β` to place `W.words (β (i₀ - 1))` at `0 .. L - 1`,
`α i₀` at `L`, `α (i₀ + 1)` at `L + 1`, and `W.words (β (i₀ + 1))` at `L + 2 .. L + 1 + R`,
assuming `W.words (β i₀) = []` and `4 ≤ k`. -/
private lemma exists_captured_neighbor_at_corner {m k : ℕ} [NeZero m] [NeZero k]
    (hk4 : 4 ≤ k) (hkm : k < m + 1) {C : Finset (Fin (m + 1))} (W : TaggedWords C k)
    (s : StepList (m + 1)) (b₀ b₁ : Plane) (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (α : Fin k ≃ {x : Fin (m + 1) // x ∈ C}) (β : Equiv.Perm (Fin k))
    (hsimp : s.IsSimpleWalk (W.assemblePerm α β))
    (i₀ : Fin k)
    (hu₀ : det2 b₀ (s.steps (α i₀).val) < 0) (hu₁ : det2 b₁ (s.steps (α i₀).val) < 0)
    (hv₀ : 0 < det2 b₀ (s.steps (α (i₀ + 1)).val)) (hv₁ : 0 < det2 b₁ (s.steps (α (i₀ + 1)).val))
    (huv : 0 < det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val))
    (hempty : W.words (β i₀) = [])
    (hL_ne : W.words (β (i₀ - 1)) ≠ []) (hR_ne : W.words (β (i₀ + 1)) ≠ []) :
    IsCapturedInRect (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (W.wordDisp s (β (i₀ - 1))) ∨
      IsCapturedInRect (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (W.wordDisp s (β (i₀ + 1))) := by
  have hn4 : 4 ≤ m + 1 := by omega
  let L : ℕ := (W.words (β (i₀ - 1))).length
  let R : ℕ := (W.words (β (i₀ + 1))).length
  have hL1 : 1 ≤ L := List.length_pos_of_ne_nil hL_ne
  have hR1 : 1 ≤ R := List.length_pos_of_ne_nil hR_ne
  -- Shift `W.assemblePerm α β` to slot `i₀ - 1`, then shift 1 step further past `(α (i₀ - 1)).val`!
  let α' : Fin k ≃ {x : Fin (m + 1) // x ∈ C} := (TaggedWords.shiftPerm k (i₀ - 1)).trans α
  let β' : Equiv.Perm (Fin k) := β * TaggedWords.shiftPerm k (i₀ - 1)
  have h2_eq : (2 : Fin k) = 1 + 1 := by
    apply Fin.ext
    change 2 % k = (1 % k + 1 % k) % k
    rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : 2 < k)]
  have hα'1 : α' 1 = α i₀ := by
    simp [α', TaggedWords.shiftPerm_apply]
  have hα'2 : α' 2 = α (i₀ + 1) := by
    simp only [α', Equiv.trans_apply, TaggedWords.shiftPerm_apply, h2_eq]
    congr 1; abel
  have hβ'0 : β' 0 = β (i₀ - 1) := by simp [β', TaggedWords.shiftPerm_apply]
  have hβ'1 : β' 1 = β i₀ := by
    simp [β', TaggedWords.shiftPerm_apply]
  have hβ'2 : β' 2 = β (i₀ + 1) := by
    simp only [β', Equiv.Perm.coe_mul, Function.comp_apply, TaggedWords.shiftPerm_apply, h2_eq]
    congr 1; abel
  -- Expand the first 3 blocks of `W.assembledList α' β'`.
  have hlist' : ∃ tailRest : List (Fin (m + 1)),
      W.assembledList α' β' =
        (α' 0).val :: (W.words (β (i₀ - 1)) ++
          (α i₀).val :: (α (i₀ + 1)).val :: (W.words (β (i₀ + 1)) ++ tailRest)) := by
    unfold TaggedWords.assembledList
    rcases k with _ | k₁
    · omega
    · rcases k₁ with _ | k₂
      · omega
      · rcases k₂ with _ | k₃
        · omega
        · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
            List.flatten_cons, List.flatten_cons, List.flatten_cons]
          simp only [TaggedWords.blockList, List.cons_append]
          have h1_eq : (0 : Fin (k₃ + 2)).succ = (1 : Fin (k₃ + 3)) := rfl
          have h2_eq : (0 : Fin (k₃ + 1)).succ.succ = (2 : Fin (k₃ + 3)) := rfl
          rw [h1_eq, h2_eq, hα'1, hα'2, hβ'0, hβ'1, hβ'2, hempty, List.nil_append]
          exact ⟨_, rfl⟩
  rcases hlist' with ⟨tailRest, hlist_eq⟩
  -- Length bound `L + 2 + R ≤ m` (since `(α' 0).val` is outside the `L + 2 + R` slice!).
  have hlen_tot : (W.assembledList α' β').length = m + 1 := W.length_assembledList α' β'
  have hlen_eq : 1 + (L + (1 + (1 + (R + tailRest.length)))) = m + 1 := by
    have := congrArg List.length hlist_eq
    simp only [List.length_cons, List.length_append, hlen_tot] at this
    dsimp only [L, R]; omega
  have hLR : L + 2 + R ≤ m + 1 := by omega
  -- Define `π := W.assemblePerm α' β' * cyclicShift (m + 1)` so index `0` starts at `W.words
  -- (β (i₀ - 1))`!
  let π : Equiv.Perm (Fin (m + 1)) := W.assemblePerm α' β' * cyclicShift (m + 1)
  have hsimp_π : s.IsSimpleWalk π := by
    obtain ⟨q, hq⟩ := ProtectedCorner.assemblePerm_shift W α β (i₀ - 1)
    have hsimp' : s.IsSimpleWalk (W.assemblePerm α' β') := by
      rw [show W.assemblePerm α' β' = W.assemblePerm α β * cyclicShift (m + 1) ^ q from hq]
      exact (s.isSimpleWalk_comp_dihedral (W.assemblePerm α β)
        (Subgroup.pow_mem (dihedralSubgroup (m + 1))
          (cyclicShift_mem_dihedralSubgroup (m + 1)) q)).mpr hsimp
    exact (s.isSimpleWalk_comp_cyclicShift (W.assemblePerm α' β')).mpr hsimp'
  -- Step extraction lemma for `π ⟨j, _⟩` when `j < L + 2 + R`.
  have hπ_get : ∀ j : ℕ, (hj : j < m) →
      π ⟨j, by omega⟩ =
        (W.words (β (i₀ - 1)) ++ (α i₀).val :: (α (i₀ + 1)).val ::
          (W.words (β (i₀ + 1)) ++ tailRest))[j]'(by
            have := congrArg List.length hlist_eq
            simp only [List.length_cons, hlen_tot] at this; omega) := by
    intro j hj
    dsimp only [π]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply]
    have hadd : (⟨j, by omega⟩ + 1 : Fin (m + 1)).val = j + 1 := by
      change (j + 1 % (m + 1)) % (m + 1) = j + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega)]
    rw [TaggedWords.assemblePerm_apply]
    simp only [hadd, hlist_eq, List.getElem_cons_succ]
  have hπL : π ⟨L, by omega⟩ = (α i₀).val := by
    rw [hπ_get L (by omega), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  have hπL1 : π ⟨L + 1, by omega⟩ = (α (i₀ + 1)).val := by
    rw [hπ_get (L + 1) (by omega), List.getElem_append_right (by omega : L ≤ L + 1)]
    have hsub : L + 1 - (W.words (β (i₀ - 1))).length = 1 := by dsimp only [L]; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  have hπ_left : ∀ j : Fin L, π ⟨j.val, by omega⟩ = (W.words (β (i₀ - 1)))[j.val]'j.isLt := by
    intro j
    rw [hπ_get j.val (by omega), List.getElem_append_left j.isLt]
  have hπ_right : ∀ j : Fin R, π ⟨L + 2 + j.val, by omega⟩ =
      (W.words (β (i₀ + 1)))[j.val]'j.isLt := by
    intro j
    rw [hπ_get (L + 2 + j.val) (by omega),
      List.getElem_append_right (by omega : L ≤ L + 2 + j.val)]
    have hsub : L + 2 + j.val - (W.words (β (i₀ - 1))).length = j.val + 2 := by
      dsimp only [L]; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_append_left j.isLt]
  -- Every tail step `x ∉ C` has `affineCoord u v (-s.steps x)` in `[0, ∞)²`.
  have hcone_aff : ∀ x : Fin (m + 1), x ∉ C →
      0 ≤ (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) (-s.steps x)).1 ∧
      0 ≤ (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) (-s.steps x)).2 := by
    intro x hx
    obtain ⟨a, b, ha, hb, heq⟩ := inOpenCone_of_tail_cone hD (s.nonzero x)
      hu₀ hu₁ hv₀ hv₁ huv (htail_cone x hx).1 (htail_cone x hx).2
    have h1 : (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (-s.steps x)).1 = a := by
      rw [heq]; unfold affineCoord
      have : det2 (a • s.steps (α i₀).val + b • s.steps (α (i₀ + 1)).val)
          (s.steps (α (i₀ + 1)).val) =
          a * det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) := by
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, mul_div_cancel_right₀ _ huv.ne']
    have h2 : (affineCoord (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val)
        (-s.steps x)).2 = b := by
      rw [heq]; unfold affineCoord
      have : det2 (s.steps (α i₀).val)
          (a • s.steps (α i₀).val + b • s.steps (α (i₀ + 1)).val) =
          b * det2 (s.steps (α i₀).val) (s.steps (α (i₀ + 1)).val) := by
        simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, mul_div_cancel_right₀ _ huv.ne']
    rw [h1, h2]
    exact ⟨ha.le, hb.le⟩
  have hcap := exists_captured_neighbor_of_isSimpleWalk hn4 s π L L R le_rfl hL1 hR1 hLR
    (by rwa [hπL, hπL1])
    (fun j _ hj2 => by
      rw [hπL, hπL1, show π j = π ⟨j.val, by omega⟩ from rfl, hπ_left ⟨j.val, hj2⟩]
      exact hcone_aff _ (W.mem_words_not_mem_core (List.getElem_mem hj2)))
    (fun j hj1 hj2 => by
      rw [hπL, hπL1]
      have hltR : j.val - (L + 2) < R := by omega
      have hj_eq : j = ⟨L + 2 + (j.val - (L + 2)), by omega⟩ :=
        Fin.ext (show j.val = L + 2 + (j.val - (L + 2)) by omega)
      rw [hj_eq, hπ_right ⟨j.val - (L + 2), hltR⟩]
      exact hcone_aff _ (W.mem_words_not_mem_core (List.getElem_mem hltR)))
    hsimp_π
  have hsum_list : ∀ (M : List (Fin (m + 1))),
      TaggedWords.listDisp s M = ∑ j : Fin M.length, s.steps (M[j.val]'j.isLt) := by
    intro M
    induction M with
    | nil => simp [TaggedWords.listDisp]
    | cons x xs ihM =>
      rw [TaggedWords.listDisp_cons, ihM]
      symm
      exact Fin.sum_univ_succ (fun j : Fin (xs.length + 1) =>
        s.steps ((x :: xs)[j.val]'j.isLt))
  have hWL_sum : ∑ j : Fin (m + 1) with L - L ≤ j.val ∧ j.val < L, s.steps (π j) =
      W.wordDisp s (β (i₀ - 1)) := by
    unfold TaggedWords.wordDisp
    rw [hsum_list]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, j.isLt⟩,
        Fin.ext rfl⟩)
      (fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2.2
        simpa using congrArg s.steps (hπ_left ⟨j.val, hlt⟩))
  have hWR_sum : ∑ j : Fin (m + 1) with L + 2 ≤ j.val ∧ j.val < L + 2 + R, s.steps (π j) =
      W.wordDisp s (β (i₀ + 1)) := by
    unfold TaggedWords.wordDisp
    rw [hsum_list]
    refine Finset.sum_bij (fun j hj => ⟨j.val - (L + 2), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.val - (L + 2) = j₂.val - (L + 2) := congrArg Fin.val h
        omega))
      (fun j _ => ⟨⟨L + 2 + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; have := j.isLt; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have h1 := (Finset.mem_filter.mp hj).2
        have hltR : j.val - (L + 2) < R := by omega
        have hjeq : j = ⟨L + 2 + (j.val - (L + 2)), by omega⟩ :=
          Fin.ext (show j.val = L + 2 + (j.val - (L + 2)) by omega)
        conv_lhs => rw [hjeq]
        exact congrArg s.steps (hπ_right ⟨j.val - (L + 2), hltR⟩))
  rwa [hπL, hπL1, hWL_sum, hWR_sum] at hcap

open Classical in
/-- Covering lemma for `card_unflaggedProtected_assemblePerm_le`: every `(α, β)` yielding a simple
walk with an unflagged protected exposed counterclockwise corner falls into either the
adjacent-empty union `E_empty` or the unflagged captured-nonempty union `E_nonempty`. -/
private lemma unflaggedProtected_subset_union {m k h : ℕ} [NeZero m] [NeZero k] (hk4 : 4 ≤ k)
    (hkm : k < m + 1) {C : Finset (Fin (m + 1))} (s : StepList (m + 1)) (b₀ b₁ : Plane)
    (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (W : TaggedWords C k) :
    let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
    let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
    let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
    let PinExp : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Fin k → Fin k →
        TaggedWords.CaptureSide →
        Finset ((Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k)) :=
      fun u v t₀ t₁ side =>
        Finset.univ.filter fun αβ =>
          TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
          ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
    let Target := Finset.univ.filter
      fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
      s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
      s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
      ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
        s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))
    let E_empty :=
      (Cminus ×ˢ Cplus).biUnion fun uv =>
        W.emptyTags.biUnion fun t₀ =>
          (W.emptyTags.erase t₀).biUnion fun t₁ =>
            PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
    let UnflagPairs := (Cminus ×ˢ Cplus).filter fun uv => uv.1.val ∉ F ∧ uv.2.val ∉ F
    let CapTags : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Finset (Fin k) :=
      fun u v => Finset.univ.filter fun t₁ =>
        W.words t₁ ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)
    let E_nonempty :=
      UnflagPairs.biUnion fun uv =>
        W.emptyTags.biUnion fun t₀ =>
          (CapTags uv.1 uv.2).biUnion fun t₁ =>
            PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
    Target ⊆ E_empty ∪ E_nonempty := by
  intro Cminus Cplus F PinExp Target E_empty UnflagPairs CapTags E_nonempty
  rintro ⟨α, β⟩ hαβ
  rcases (Finset.mem_filter.mp hαβ).2 with ⟨hsimp, hprot, hunflag⟩
  let π := W.assemblePerm α β
  rcases hprot with ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
  let u₀ : Fin (m + 1) := π ((finRotate (m + 1))⁻¹ pos)
  let v₀ : Fin (m + 1) := π pos
  have huC : u₀ ∈ C := by
    by_contra hnot
    have h2 := (htail_cone u₀ hnot).2
    have : det2 (-s.steps u₀) b₁ = det2 b₁ (s.steps u₀) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  have hvC : v₀ ∈ C := by
    by_contra hnot
    have h1 := (htail_cone v₀ hnot).1
    have : det2 b₀ (-s.steps v₀) = -det2 b₀ (s.steps v₀) := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
    linarith
  let u : {x : Fin (m + 1) // x ∈ C} := ⟨u₀, huC⟩
  let v : {x : Fin (m + 1) // x ∈ C} := ⟨v₀, hvC⟩
  have hu_mem : u ∈ Cminus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀, hu₁⟩
  have hv_mem : v ∈ Cplus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀, hv₁⟩
  -- Find slot `i₀ = α.symm u`, show `W.words (β i₀) = []` and `α (i₀ + 1) = v`.
  let i₀ : Fin k := α.symm u
  have hα_i₀ : α i₀ = u := Equiv.apply_symm_apply α u
  -- Shift to slot `i₀`: `u₀` is at index `0` of `π' = W.assemblePerm α' β'`.
  let α' : Fin k ≃ {x : Fin (m + 1) // x ∈ C} := (TaggedWords.shiftPerm k i₀).trans α
  let β' : Equiv.Perm (Fin k) := β * TaggedWords.shiftPerm k i₀
  obtain ⟨q, hq⟩ := ProtectedCorner.assemblePerm_shift W α β i₀
  let π' : Equiv.Perm (Fin (m + 1)) := W.assemblePerm α' β'
  have hπ'_eq : π' = π * cyclicShift (m + 1) ^ q := hq
  have hlist' : W.assembledList α' β' =
      u₀ :: (W.words (β i₀) ++ (α (i₀ + 1)).val ::
        (W.words (β (i₀ + 1)) ++ (List.ofFn fun j : Fin (k - 2) =>
          W.blockList α' β' ⟨j.val + 2, by omega⟩).flatten)) := by
    unfold TaggedWords.assembledList
    rcases k with _ | k₁
    · omega
    · rcases k₁ with _ | k₂
      · omega
      · rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
        simp only [TaggedWords.blockList, List.cons_append]
        have hα0 : (α' 0).val = u₀ := by simp [α', TaggedWords.shiftPerm_apply, hα_i₀, u]
        have hα1 : (α' 1).val = (α (i₀ + 1)).val := by
          simp [α', TaggedWords.shiftPerm_apply, add_comm]
        have hβ0 : β' 0 = β i₀ := by simp [β', TaggedWords.shiftPerm_apply]
        have hβ1 : β' 1 = β (i₀ + 1) := by simp [β', TaggedWords.shiftPerm_apply, add_comm]
        have hsucc0 : Fin.succ (0 : Fin (k₂ + 1)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1 + 1)])
        rw [hsucc0, hα0, hα1, hβ0, hβ1]
        congr 4
  have hπ'0 : π' 0 = u₀ := by
    rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
    simp only [Fin.val_zero, hlist', List.getElem_cons_zero]
  -- In `π' = π * cyclicShift^q`, the step at `1` is the step immediately after `u₀` in `π`,
  -- which is `π pos = v₀`!
  have hπ'1 : π' ⟨1, by omega⟩ = v₀ := by
    have h0_eq : (cyclicShift (m + 1) ^ q) 0 = (finRotate (m + 1))⁻¹ pos := by
      apply π.injective
      change (π * cyclicShift (m + 1) ^ q) 0 = u₀
      rw [← hπ'_eq, hπ'0]
    have h1_eq : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = pos := by
      have hstep : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ =
          cyclicShift (m + 1) ((cyclicShift (m + 1) ^ q) 0) := by
        have : (⟨1, by omega⟩ : Fin (m + 1)) = cyclicShift (m + 1) 0 := by
          rw [cyclicShift_apply]; apply Fin.ext
          change 1 = (0 + 1 % (m + 1)) % (m + 1)
          rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
        rw [this, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          ← pow_succ, ← pow_succ']
      rw [hstep, h0_eq]
      have hcyc_rot : ∀ x : Fin (m + 1), cyclicShift (m + 1) x = finRotate (m + 1) x := fun x => by
        rw [cyclicShift_apply]
        by_cases hlast : x = Fin.last m
        · rw [hlast, finRotate_last]
          apply Fin.ext
          rw [Fin.val_add, Fin.val_last, Fin.val_zero]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.mod_self]
        · apply Fin.ext
          have hlt : x.val < m := by
            have := x.isLt
            have hne : x.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
            omega
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast), Fin.val_add]
          have h1v : (1 : Fin (m + 1)).val = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.mod_eq_of_lt (by omega)]
      rw [hcyc_rot]; exact Equiv.apply_symm_apply _ _
    rw [hπ'_eq, Equiv.Perm.coe_mul, Function.comp_apply, h1_eq]
  have hβi₀_empty : W.words (β i₀) = [] := by
    cases hw : W.words (β i₀) with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx1 : π' ⟨1, by omega⟩ = x := by
        rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
        simp [hlist', hw]
      have hxv : x = v₀ := hx1.symm.trans hπ'1
      have hx_notC : x ∉ C := W.mem_words_not_mem_core (by rw [hw]; exact List.mem_cons_self ..)
      exact hx_notC (hxv ▸ hvC)
  have hα_i₀1 : α (i₀ + 1) = v := by
    apply Subtype.ext
    have h1 : π' ⟨1, by omega⟩ = (α (i₀ + 1)).val := by
      rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
      simp [hlist', hβi₀_empty]
    exact h1.symm.trans hπ'1
  -- Exposure `IsExposedAfter s π u₀ b₀ b₁` follows directly from `hmin` and Cramer's rule on `d`.
  have hexp : ProtectedCorner.IsExposedAfter s π u₀ b₀ b₁ := by
    let α₀ : ℝ := det2 d b₁ / det2 b₀ b₁
    let α₁ : ℝ := det2 b₀ d / det2 b₀ b₁
    have hα₀ : 0 < α₀ := div_pos hd1 hD
    have hα₁ : 0 < α₁ := div_pos hd0 hD
    have hd_eq : α₀ • b₀ + α₁ • b₁ = d := by
      ext <;> dsimp only [α₀, α₁] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> field_simp [hD.ne'] <;> simp only [det2] <;> ring
    refine ⟨α₀, α₁, hα₀.le, hα₁.le, by linarith, fun j => ?_⟩
    rw [hd_eq]
    -- `s.waypoint π ((π.symm u₀).val + 1) = s.waypoint π pos.val`.
    have hwp_u : s.waypoint π ((π.symm u₀).val + 1) = s.waypoint π pos.val := by
      have hsym : π.symm u₀ = (finRotate (m + 1))⁻¹ pos :=
        (Equiv.symm_apply_eq π).mpr rfl
      rw [hsym]
      generalize hprev : (finRotate (m + 1))⁻¹ pos = prev
      have hrot : finRotate (m + 1) prev = pos := by
        rw [← hprev]; exact Equiv.apply_symm_apply _ _
      by_cases hlast : prev = Fin.last m
      · rw [hlast, Fin.val_last, s.waypoint_self, ← hrot, hlast, finRotate_last, Fin.val_zero,
          s.waypoint_zero]
      · have hval : (finRotate (m + 1) prev).val = prev.val + 1 := by
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast)]
        rw [← hval, hrot]
    rw [hwp_u]
    by_cases hj : j.val = m + 1
    · rw [hj, s.waypoint_self, ← s.waypoint_zero π]
      by_cases hp0 : (0 : Fin (m + 1)) = pos
      · rw [show (0 : ℕ) = pos.val from congrArg Fin.val hp0]
      · exact (hmin 0 hp0).le
    · let jf : Fin (m + 1) := ⟨j.val, by omega⟩
      by_cases hjp : jf = pos
      · rw [show j.val = pos.val from congrArg Fin.val hjp]
      · exact (hmin jf hjp).le
  -- Distinctness of neighboring tags `β (i₀ - 1) ≠ β i₀` and `β (i₀ + 1) ≠ β i₀`.
  have hi_sub_ne : i₀ - 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin k) = 0 := by
      have := congrArg (fun x => i₀ - x) h; simpa using this
    have := congrArg Fin.val h1
    change 1 % k = 0 at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hi_add_ne : i₀ + 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin k) = 0 := by
      have := congrArg (fun x => x - i₀) h; simpa using this
    have := congrArg Fin.val h1
    change 1 % k = 0 at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have htL_ne : β (i₀ - 1) ≠ β i₀ := fun h => hi_sub_ne (β.injective h)
  have htR_ne : β (i₀ + 1) ≠ β i₀ := fun h => hi_add_ne (β.injective h)
  have ht₀_mem : β i₀ ∈ W.emptyTags := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβi₀_empty⟩
  -- Branch on whether either outer neighboring gap is empty!
  by_cases hL_empty : W.words (β (i₀ - 1)) = []
  · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩,
      Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
        Finset.mem_biUnion.mpr ⟨β (i₀ - 1),
          Finset.mem_erase.mpr ⟨htL_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_empty⟩⟩,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
  · by_cases hR_empty : W.words (β (i₀ + 1)) = []
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩,
        Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
          Finset.mem_biUnion.mpr ⟨β (i₀ + 1),
            Finset.mem_erase.mpr ⟨htR_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_empty⟩⟩,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
    · -- Both outer gaps are nonempty!
      -- First show `u.val ∉ F` and `v.val ∉ F` using `hunflag`!
      -- Predecessor of `u₀` in `π` is the last element of `W.words (β (i₀ - 1))` (a tail step!),
      -- and successor of `v₀` in `π` is the first element of `W.words (β (i₀ + 1))` (a tail step!).
      have hpred_notC : π (((finRotate (m + 1))⁻¹ pos) - 1) ∉ C := by
        -- Shift `π'` backward by 1: the last element of `W.assembledList α' β'` is the last
        -- element of `W.words (β (i₀ - 1))`!
        have hlast_mem : π' (Fin.last m) ∈ W.words (β (i₀ - 1)) := by
          -- `W.blockList α' β' (Fin.last (k - 1))` ends with `W.words (β (i₀ - 1))`!
          let lastK : Fin k := ⟨k - 1, by omega⟩
          have hlast_blk : β' lastK = β (i₀ - 1) := by
            simp only [β', Equiv.Perm.coe_mul, Function.comp_apply, TaggedWords.shiftPerm_apply]
            congr 1
            have hlast_neg : lastK = -1 := by
              apply Fin.ext
              rw [Fin.val_neg']
              have h1k : (1 : Fin k).val = 1 := by
                change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [h1k, Nat.mod_eq_of_lt (by omega)]
            rw [hlast_neg]; abel
          have hne_last : W.words (β' lastK) ≠ [] := by rw [hlast_blk]; exact hL_empty
          have hgetLast : (W.assembledList α' β').getLast (by
              intro hnil
              have := W.length_assembledList α' β'
              rw [hnil, List.length_nil] at this; omega) =
              (W.words (β' lastK)).getLast hne_last := by
            unfold TaggedWords.assembledList
            have hlast_ofFn :
                (List.ofFn (W.blockList α' β')) =
                  (List.ofFn (W.blockList α' β')).dropLast ++
                    [W.blockList α' β' lastK] := by
              have hne : List.ofFn (W.blockList α' β') ≠ [] := by
                intro h; have := congrArg List.length h; simp at this; omega
              conv_lhs => rw [← List.dropLast_append_getLast hne]
              congr 2
              rw [List.getLast_eq_getElem]
              simp [List.getElem_ofFn, lastK]
            have hflat_eq : (List.ofFn (W.blockList α' β')).flatten =
                (List.ofFn (W.blockList α' β')).dropLast.flatten ++ W.blockList α' β' lastK := by
              conv_lhs => rw [hlast_ofFn]
              simp only [List.flatten_append, List.flatten_singleton]
            have hne_blk : W.blockList α' β' lastK ≠ [] := by simp [TaggedWords.blockList]
            have hgl : ((List.ofFn (W.blockList α' β')).dropLast.flatten ++
                W.blockList α' β' lastK).getLast (by simp [hne_blk]) =
                (W.words (β' lastK)).getLast hne_last := by
              rw [List.getLast_append_of_ne_nil _ hne_blk]
              exact List.getLast_cons hne_last
            exact (List.getLast_congr _ _ hflat_eq).trans hgl
          have hpi_last : π' (Fin.last m) = (W.assembledList α' β').getLast (by
              intro hnil; have := W.length_assembledList α' β'
              rw [hnil, List.length_nil] at this; omega) := by
            rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply,
              List.getLast_eq_getElem]
            congr 1
            rw [W.length_assembledList, Fin.val_last]; omega
          rw [hpi_last, hgetLast, ← hlast_blk]
          exact List.getLast_mem hne_last
        have hidx : (cyclicShift (m + 1) ^ q) (Fin.last m) = ((finRotate (m + 1))⁻¹ pos) - 1 := by
          have h0_eq : (cyclicShift (m + 1) ^ q) 0 = (finRotate (m + 1))⁻¹ pos := by
            apply π.injective
            change (π * cyclicShift (m + 1) ^ q) 0 = u₀
            rw [← hπ'_eq, hπ'0]
          have hlast_eq : (Fin.last m : Fin (m + 1)) = 0 - 1 := by
            apply Fin.ext
            rw [Fin.val_last, zero_sub, Fin.val_neg']
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
          have hpow_add : ∀ (q' : ℕ) (x : Fin (m + 1)),
              (cyclicShift (m + 1) ^ q') x = x + Fin.ofNat (m + 1) q' := by
            intro q'
            induction q' with
            | zero => intro x; simp
            | succ r ih =>
              intro x
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
              have h1 : Fin.ofNat (m + 1) (r + 1) = Fin.ofNat (m + 1) r + 1 := by
                apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
              rw [h1]; abel
          rw [hpow_add q] at h0_eq ⊢
          rw [hlast_eq, ← h0_eq]
          abel
        have hmem_w : π (((finRotate (m + 1))⁻¹ pos) - 1) ∈ W.words (β (i₀ - 1)) := by
          rw [← hidx]
          change (π * cyclicShift (m + 1) ^ q) (Fin.last m) ∈ W.words (β (i₀ - 1))
          rwa [← hπ'_eq]
        exact W.mem_words_not_mem_core hmem_w
      have hsucc_notC : π (pos + 1) ∉ C := by
        -- In `π'`, index `0` is `u₀`, index `1` is `v₀`, and index `2` is the head of
        -- `W.words (β (i₀ + 1))`.
        cases hwR : W.words (β (i₀ + 1)) with
        | nil => exact absurd hwR hR_empty
        | cons y ys =>
          have h2_val : π' ⟨2, by omega⟩ = y := by
            rw [show π' = W.assemblePerm α' β' from rfl, TaggedWords.assemblePerm_apply]
            simp [hlist', hβi₀_empty, hwR]
          have hidx2 : (cyclicShift (m + 1) ^ q) ⟨2, by omega⟩ = pos + 1 := by
            have h1_eq : (cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = pos := by
              apply π.injective
              change (π * cyclicShift (m + 1) ^ q) ⟨1, by omega⟩ = v₀
              rw [← hπ'_eq, hπ'1]
            have hpow_add : ∀ (q' : ℕ) (x : Fin (m + 1)),
                (cyclicShift (m + 1) ^ q') x = x + Fin.ofNat (m + 1) q' := by
              intro q'
              induction q' with
              | zero => intro x; simp
              | succ r ih =>
                intro x
                rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
                have h1 : Fin.ofNat (m + 1) (r + 1) = Fin.ofNat (m + 1) r + 1 := by
                  apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
                rw [h1]; abel
            rw [hpow_add q] at h1_eq ⊢
            have h21 : (⟨2, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ + 1 := by
              apply Fin.ext
              change 2 = (1 + 1 % (m + 1)) % (m + 1)
              rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1),
                Nat.mod_eq_of_lt (by omega : 2 < m + 1)]
            have hsub2 := congrArg (fun x => x + 1) h1_eq
            rw [h21]
            abel_nf at hsub2 ⊢
            exact hsub2
          have hy_eq : π (pos + 1) = y := by
            rw [← hidx2]
            change (π * cyclicShift (m + 1) ^ q) ⟨2, by omega⟩ = y
            rwa [← hπ'_eq]
          rw [hy_eq]
          exact W.mem_words_not_mem_core (by rw [hwR]; exact List.mem_cons_self ..)
      have hprev_add1 : ((finRotate (m + 1))⁻¹ pos) + 1 = pos := by
        have hcyc : ∀ x : Fin (m + 1), x + 1 = finRotate (m + 1) x := fun x => by
          by_cases hlast : x = Fin.last m
          · rw [hlast, finRotate_last]; apply Fin.ext
            rw [Fin.val_add, Fin.val_last, Fin.val_zero]
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.mod_self]
          · apply Fin.ext
            have hlt : x.val < m := by
              have := x.isLt
              have hne : x.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
              omega
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast), Fin.val_add]
            have h1v : (1 : Fin (m + 1)).val = 1 := by
              change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v, Nat.mod_eq_of_lt (by omega)]
        rw [hcyc]; exact Equiv.apply_symm_apply _ _
      have hu_notF : u.val ∉ F := fun huF => hunflag ⟨u.val, huF, Or.inl ⟨hsimp,
        (finRotate (m + 1))⁻¹ pos, rfl, by
          rw [hprev_add1]
          exact inOpenCone_of_tail_cone hD (s.nonzero _) hu₀ hu₁ hv₀ hv₁ huv
            (htail_cone _ hpred_notC).1 (htail_cone _ hpred_notC).2⟩⟩
      have hv_notF : v.val ∉ F := fun hvF => hunflag ⟨v.val, hvF, Or.inr ⟨hsimp,
        pos, rfl, by
          have hsub1 : pos - 1 = (finRotate (m + 1))⁻¹ pos := by
            conv_lhs => rw [← hprev_add1]
            exact add_sub_cancel_right _ _
          rw [hsub1]
          exact inOpenCone_of_tail_cone hD (s.nonzero _) hu₀ hu₁ hv₀ hv₁ huv
            (htail_cone _ hsucc_notC).1 (htail_cone _ hsucc_notC).2⟩⟩
      -- Apply 1D-IVT corner-rectangle capture!
      have hcap_lr := exists_captured_neighbor_at_corner hk4 hkm W s b₀ b₁ hD htail_cone
        α β hsimp i₀ (by rwa [hα_i₀]) (by rwa [hα_i₀]) (by rwa [hα_i₀1]) (by rwa [hα_i₀1])
        (by rwa [hα_i₀, hα_i₀1]) hβi₀_empty hL_empty hR_empty
      rw [hα_i₀, hα_i₀1] at hcap_lr
      rcases hcap_lr with hcapL | hcapR
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, hu_notF, hv_notF⟩,
          Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
            Finset.mem_biUnion.mpr ⟨β (i₀ - 1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_empty, hcapL⟩,
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, hu_notF, hv_notF⟩,
          Finset.mem_biUnion.mpr ⟨β i₀, ht₀_mem,
            Finset.mem_biUnion.mpr ⟨β (i₀ + 1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_empty, hcapR⟩,
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨i₀, hα_i₀, hα_i₀1, rfl, rfl⟩, hexp⟩)⟩⟩⟩)

set_option maxHeartbeats 800000 in
-- Combining adjacent-empty and captured-nonempty Finset union bounds in one theorem.
open Classical in
/-- **Retained-multiset conditional protected-corner bound**: for any `c₀ > 0` there exists
`C_ret > 0` such that for any `m ≥ 3`, `4 ≤ k < m + 1`, `K + 2 = k`, `1 ≤ h`, step list
`s : StepList (m + 1)`, core set `C` (`|C| = k`), boundary rays `b₀, b₁` (`det2 b₀ b₁ > 0`)
with `-z ∈ cone(b₀, b₁)` for all `z ∉ C`, classes `Cminus, Cplus` of size at least `c₀ K + 1`,
and any fixed `W : TaggedWords C k`, the fraction of `(α, β)` yielding a simple walk with an
unflagged protected exposed counterclockwise corner is at most
`C_ret * ((e / k)^2 * (1 + log k)^5 + (e / k) * D * (1 + log k)^4 / h)`,
where `e = W.emptyTags.card` and `D = taggedMeanCaptures s W`. -/
theorem card_unflaggedProtected_assemblePerm_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_ret : ℝ, 0 < C_ret ∧ ∀ {m k K h : ℕ} [NeZero m] [NeZero k], K + 2 = k → 4 ≤ k →
      k < m + 1 → 1 ≤ h → ∀ {C : Finset (Fin (m + 1))}, C.card = k →
      ∀ (s : StepList (m + 1)) (b₀ b₁ : Plane), 0 < det2 b₀ b₁ →
      (∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁) →
      ∀ (W : TaggedWords C k),
      let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
      let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
      let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
      c₀ * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
      c₀ * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
        s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
        s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
        ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
          s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 +
        ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
          (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
  obtain ⟨C_pc, hC_pc_pos, hpc⟩ := ProtectedCorner.pinnedExposedProb_le hc₀
  refine ⟨64 * C_pc, by positivity, ?_⟩
  intro m k K h _ _ hK hk4 hkm hh1 C hC s b₀ b₁ hD htail_cone W Cminus Cplus F hCm_ge hCp_ge
  have hKpos : 1 ≤ K := by omega
  have hCm_prop : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0 :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hCp_prop : ∀ x ∈ Cplus, 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val) :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hdisj_pm : Disjoint Cplus Cminus := by
    rw [Finset.disjoint_left]
    intro x hxp hxm
    linarith [(hCp_prop x hxp).1, (hCm_prop x hxm).1]
  -- Define the pinned-exposed event set `PinExp u v t₀ t₁ side`.
  let PinExp : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Fin k → Fin k →
      TaggedWords.CaptureSide →
      Finset ((Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k)) :=
    fun u v t₀ t₁ side =>
      Finset.univ.filter fun αβ =>
        TaggedWords.IsPinned u v t₀ t₁ side αβ.1 αβ.2 ∧
        ProtectedCorner.IsExposedAfter s (W.assemblePerm αβ.1 αβ.2) u.val b₀ b₁
  -- Upper bound on `(PinExp u v t₀ t₁ side).card / (k!)^2` for captured `t₁`.
  have hPinExp_le : ∀ (u v : {x : Fin (m + 1) // x ∈ C}) (hu : u ∈ Cminus) (hv : v ∈ Cplus)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (hcap : IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)),
      ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
            (1 / (pairRank s b₀ Cminus Cplus u v : ℝ) +
             1 / (pairRank s b₁ Cminus Cplus u v : ℝ))) := by
    intro u v hu hv t₀ t₁ ht ht₀ side hcap
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_pm (h ▸ hv) hu
    have hcard_eC : Fintype.card {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} = K := by
      have h1 : Fintype.card {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} =
          ((Finset.univ.erase u).erase v : Finset {y : Fin (m + 1) // y ∈ C}).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp [and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hC]
      omega
    have hcard_eT : Fintype.card {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} = K := by
      have h1 : Fintype.card {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} =
          ((Finset.univ.erase t₀).erase t₁ : Finset (Fin k)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext t; simp [and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let eC : Fin K ≃ {x : {y : Fin (m + 1) // y ∈ C} // x ≠ u ∧ x ≠ v} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_eC])
    let eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_eT])
    rcases hcap with ⟨lam, mu, hlam0, hlam1, hmu0, hmu1, hcap_eq⟩
    have ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val) := by
      have : det2 b₀ (s.steps v.val - s.steps u.val) =
          det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [(hCm_prop u hu).1, (hCp_prop v hv).1]
    have ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val) := by
      have : det2 b₁ (s.steps v.val - s.steps u.val) =
          det2 b₁ (s.steps v.val) - det2 b₁ (s.steps u.val) := by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [(hCm_prop u hu).2, (hCp_prop v hv).2]
    have hprob := hpc hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
      (hCm_prop u hu).1.le (hCm_prop u hu).2.le (hCp_prop v hv).1.le (hCp_prop v hv).2.le
      ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap_eq
      Cplus Cminus hdisj_pm hu hv
      (fun x hx => ⟨(hCp_prop x hx).1.le, (hCp_prop x hx).2.le⟩)
      (fun x hx => ⟨(hCm_prop x hx).1.le, (hCm_prop x hx).2.le⟩)
      (pairTopSet s b₀ Cminus Cplus u v) (pairTopSet s b₁ Cminus Cplus u v)
      (pairRank_pos s b₀ Cminus Cplus u v) (pairRank_pos s b₁ Cminus Cplus u v)
      (pairTopSet_sep_fst s b₀ b₁ hCm_prop hCp_prop hu hv hCm_ge hCp_ge)
      (pairTopSet_sep_snd s b₀ b₁ hCm_prop hCp_prop hu hv hCm_ge hCp_ge)
    have hcard_eq := card_isPinned_and_isExposedAfter_eq hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
    have hfac_ratio :
        (k : ℝ) * ((K.factorial : ℝ) ^ 2) / ((k.factorial : ℝ) ^ 2) =
          1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) := by
      have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * (K.factorial : ℝ) := by
        have hnat : k.factorial = k * (k - 1) * K.factorial := by
          rw [← hK, Nat.factorial_succ, Nat.factorial_succ]
          have : K + 2 - 1 = K + 1 := by omega
          rw [this]; ring
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [← hcast]
        exact_mod_cast hnat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hKfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
      rw [hk_fac]
      field_simp [hk_pos.ne', hk1_pos.ne', hKfac_pos.ne']
    change ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ _
    have heq_div : ((PinExp u v t₀ t₁ side).card : ℝ) / ((k.factorial : ℝ) ^ 2) =
        (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ProtectedCorner.pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := by
      rw [hcard_eq, mul_div_right_comm, hfac_ratio]
    rw [heq_div]
    exact mul_le_mul_of_nonneg_left hprob (by positivity)
  -- Step 1: Cover the target event by `E_empty ∪ E_nonempty`.
  let Target := Finset.univ.filter
    fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
    s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
    s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
    ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
      s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))
  let E_empty :=
    (Cminus ×ˢ Cplus).biUnion fun uv =>
      W.emptyTags.biUnion fun t₀ =>
        (W.emptyTags.erase t₀).biUnion fun t₁ =>
          PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
  let UnflagPairs := (Cminus ×ˢ Cplus).filter fun uv => uv.1.val ∉ F ∧ uv.2.val ∉ F
  let CapTags : {x : Fin (m + 1) // x ∈ C} → {x : Fin (m + 1) // x ∈ C} → Finset (Fin k) :=
    fun u v => Finset.univ.filter fun t₁ =>
      W.words t₁ ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁)
  let E_nonempty :=
    UnflagPairs.biUnion fun uv =>
      W.emptyTags.biUnion fun t₀ =>
        (CapTags uv.1 uv.2).biUnion fun t₁ =>
          PinExp uv.1 uv.2 t₀ t₁ .left ∪ PinExp uv.1 uv.2 t₀ t₁ .right
  have hcover : Target ⊆ E_empty ∪ E_nonempty :=
    unflaggedProtected_subset_union hk4 hkm s b₀ b₁ hD htail_cone W
  -- Step 2: Bound `|E_empty| / (k!)^2`.
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
  have hE_empty_le : (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5) := by
    have hcard_E : (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) := by
      have hnat : E_empty.card ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ W.emptyTags.erase t₀,
            ((PinExp uv.1 uv.2 t₀ t₁ .left).card + (PinExp uv.1 uv.2 t₀ t₁ .right).card) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun uv _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₀ _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₁ _ => ?_)
        exact Finset.card_union_le _ _
      have hcast : (E_empty.card : ℝ) ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ W.emptyTags.erase t₀,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ)) := by exact_mod_cast hnat
      rw [div_le_iff₀ hfac_pos]
      calc (E_empty.card : ℝ) ≤ _ := hcast
        _ = (∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))) *
              ((k.factorial : ℝ) ^ 2) := by
          simp_rw [Finset.sum_mul, add_mul, div_mul_cancel₀ _ hfac_pos.ne']
    -- For empty `t₁`, `wordDisp s t₁ = 0` is trivially captured with `lam = 0, mu = 0`.
    have hcap_empty : ∀ (u v : {x : Fin (m + 1) // x ∈ C}) (t₁ : Fin k), W.words t₁ = [] →
        IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t₁) := fun u v t₁ ht₁ =>
      ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp [W.wordDisp_of_empty s ht₁]⟩
    have hsum_le :
        ∑ uv ∈ Cminus ×ˢ Cplus, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
        2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) := by
      have hterm : ∀ uv ∈ Cminus ×ˢ Cplus,
          ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
          2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
              ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
            (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) := by
        intro uv huv
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        let B := (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
            (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
             1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)))
        have h1 :
            ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ W.emptyTags.erase t₀,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
            ∑ t₀ ∈ W.emptyTags, ∑ _t₁ ∈ W.emptyTags.erase t₀, (B + B) := by
          refine Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun t₁ ht₁ => ?_
          have htne : t₀ ≠ t₁ := (Finset.mem_erase.mp ht₁).1.symm
          have ht₀_e : W.words t₀ = [] := (Finset.mem_filter.mp ht₀).2
          have ht₁_e : W.words t₁ = [] := (Finset.mem_filter.mp (Finset.mem_erase.mp ht₁).2).2
          exact add_le_add
            (hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .left (hcap_empty uv.1 uv.2 t₁ ht₁_e))
            (hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .right (hcap_empty uv.1 uv.2 t₁ ht₁_e))
        refine le_trans h1 (le_of_eq ?_)
        have hcard_e : ∑ t₀ ∈ W.emptyTags, ((W.emptyTags.erase t₀).card : ℝ) =
            (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) := by
          by_cases he0 : W.emptyTags.card = 0
          · rw [Finset.card_eq_zero.mp he0]; simp
          · have he1 : 1 ≤ W.emptyTags.card := Nat.pos_of_ne_zero he0
            have hcon : ∀ t₀ ∈ W.emptyTags,
                ((W.emptyTags.erase t₀).card : ℝ) = (W.emptyTags.card : ℝ) - 1 := fun t₀ ht₀ => by
              rw [Finset.card_erase_of_mem ht₀, Nat.cast_sub he1]; simp
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard_e]
        dsimp only [B]; ring
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hadj := adjacent_empty_sum_le (Cminus ×ˢ Cplus)
      (fun uv => pairRank s b₀ Cminus Cplus uv.1 uv.2)
      (fun uv => pairRank s b₁ Cminus Cplus uv.1 uv.2)
      k W.emptyTags.card (by omega) hC_pc_pos.le
      (fun uv huv => pairRank_pos s b₀ Cminus Cplus uv.1 uv.2)
      (fun uv huv => pairRank_le_card hC s b₀ Cminus Cplus
        (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2)
      (fun uv huv => pairRank_pos s b₁ Cminus Cplus uv.1 uv.2)
      (fun uv huv => pairRank_le_card hC s b₁ Cminus Cplus
        (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2)
      (fun r _ => card_pairRank_fiber_le hC s b₀ Cminus Cplus r)
      (fun r _ => card_pairRank_fiber_le hC s b₁ Cminus Cplus r)
    -- `adjacent_empty_sum_le` gives `≤ 16 * C_pc * (e / k)^2 * (1 + log k)^5`
    -- (up to factor 2 for `side`).
    have hsum_adj :
        2 * ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) ≤
        64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5) := by
      have he_le : ((W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) /
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ uv ∈ Cminus ×ˢ Cplus,
            (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))) ≤
          16 * C_pc * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 := by
        rw [← Finset.mul_sum] at hadj
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hratio : (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) / ((k : ℝ) - 1) ^ 2 ≤
            4 * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hk1_pos)]
          have he_nn : (0 : ℝ) ≤ (W.emptyTags.card : ℝ) := Nat.cast_nonneg _
          have h1 : (W.emptyTags.card : ℝ) * ((W.emptyTags.card : ℝ) - 1) ≤
              (W.emptyTags.card : ℝ) ^ 2 := by nlinarith
          have h2 : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by nlinarith
          have h3 : 4 * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * ((k : ℝ) - 1) ^ 2 =
              (W.emptyTags.card : ℝ) ^ 2 * (4 * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := by
            field_simp [hk_pos.ne']
          rw [h3]
          have h4 : 1 ≤ 4 * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]; linarith
          nlinarith [sq_nonneg (W.emptyTags.card : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * C_pc by positivity))
          (show 0 ≤ (1 + Real.log (k : ℝ)) ^ 5 by positivity)
        have hrew : ∑ uv ∈ Cminus ×ˢ Cplus,
            C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
               1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) =
            C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
              ∑ uv ∈ Cminus ×ˢ Cplus,
                (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                 1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) := by
          rw [Finset.mul_sum]
        rw [hrew]
        linarith
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hterm_nn : 0 ≤ C_pc * ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 *
          (1 + Real.log (k : ℝ)) ^ 5 := by positivity
      linarith
    exact le_trans hcard_E (le_trans hsum_le hsum_adj)
  -- Step 3: Bound `|E_nonempty| / (k!)^2`.
  have hE_nonempty_le : (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
        (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
    have hcard_E : (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
        ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) := by
      have hnat : E_nonempty.card ≤ ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ CapTags uv.1 uv.2,
            ((PinExp uv.1 uv.2 t₀ t₁ .left).card + (PinExp uv.1 uv.2 t₀ t₁ .right).card) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun uv _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₀ _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₁ _ => ?_)
        exact Finset.card_union_le _ _
      have hcast : (E_nonempty.card : ℝ) ≤ ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags,
          ∑ t₁ ∈ CapTags uv.1 uv.2,
            (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) +
             ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ)) := by exact_mod_cast hnat
      rw [div_le_iff₀ hfac_pos]
      calc (E_nonempty.card : ℝ) ≤ _ := hcast
        _ = (∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))) *
              ((k.factorial : ℝ) ^ 2) := by
          simp_rw [Finset.sum_mul, add_mul, div_mul_cancel₀ _ hfac_pos.ne']
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have h1l4_nn : 0 ≤ (1 + Real.log (k : ℝ)) ^ 4 := pow_nonneg (by linarith) 4
    -- For every unflagged `(u, v)`, `h < pairRank b₀` and `h < pairRank b₁`.
    have hrank_gt_h : ∀ uv ∈ UnflagPairs,
        (h : ℝ) ≤ (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) ∧
        (h : ℝ) ≤ (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) := by
      intro uv huv
      rcases Finset.mem_filter.mp huv with ⟨hmem, huF, hvF⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      have hu_gt : h < projRank s b₀ Cminus uv.1 ∧ h < projRank s b₁ Cminus uv.1 := by
        constructor <;> (by_contra hle; push Not at hle; apply huF)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨uv.1, Finset.mem_filter.mpr ⟨hu, Or.inl hle⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨uv.1, Finset.mem_filter.mpr ⟨hu, Or.inr hle⟩, rfl⟩)
      have hv_gt : h < projRank s b₀ Cplus uv.2 ∧ h < projRank s b₁ Cplus uv.2 := by
        constructor <;> (by_contra hle; push Not at hle; apply hvF)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨uv.2, Finset.mem_filter.mpr ⟨hv, Or.inl hle⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨uv.2, Finset.mem_filter.mpr ⟨hv, Or.inr hle⟩, rfl⟩)
      constructor
      · unfold pairRank pairTopSet
        split_ifs <;> rw [card_projTopSet]
        · exact_mod_cast hu_gt.1.le
        · exact_mod_cast hv_gt.1.le
      · unfold pairRank pairTopSet
        split_ifs <;> rw [card_projTopSet]
        · exact_mod_cast hu_gt.2.le
        · exact_mod_cast hv_gt.2.le
    -- Each unflagged `(u, v, t₀, t₁)` contributes at most
    -- `4 / (k (k - 1)^2) * C_pc (1 + log k)^4 / h`.
    have hterm_le :
        ∑ uv ∈ UnflagPairs, ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
        (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) *
          ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
            C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun uv huv => ?_
      rcases Finset.mem_filter.mp huv with ⟨hmem, _, _⟩
      rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
      have ⟨hr0, hr1⟩ := hrank_gt_h uv huv
      have hinv_le : 1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
          1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 2 / (h : ℝ) := by
        have h1 : 1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 1 / (h : ℝ) :=
          one_div_le_one_div_of_le hh_pos hr0
        have h2 : 1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ) ≤ 1 / (h : ℝ) :=
          one_div_le_one_div_of_le hh_pos hr1
        have h2h : (1 : ℝ) / (h : ℝ) + 1 / (h : ℝ) = 2 / (h : ℝ) := by ring
        linarith
      have hsingle : ∀ t₀ ∈ W.emptyTags, ∀ t₁ ∈ CapTags uv.1 uv.2,
          (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
           ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2)) ≤
          (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
        intro t₀ ht₀ t₁ ht₁
        have ht₀_e : W.words t₀ = [] := (Finset.mem_filter.mp ht₀).2
        rcases (Finset.mem_filter.mp ht₁).2 with ⟨ht₁_ne, hcap⟩
        have htne : t₀ ≠ t₁ := fun h => ht₁_ne (h ▸ ht₀_e)
        have hL := hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .left hcap
        have hR := hPinExp_le uv.1 uv.2 hu hv t₀ t₁ htne ht₀_e .right hcap
        have hboth :
            2 * ((1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
                (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                 1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)))) ≤
            (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
          have hfac_nn : 0 ≤ 2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              (C_pc * (1 + Real.log (k : ℝ)) ^ 4) := by positivity
          calc 2 * ((1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                (C_pc * (1 + Real.log (k : ℝ)) ^ 4 *
                  (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                   1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ))))
              = (2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                  (C_pc * (1 + Real.log (k : ℝ)) ^ 4)) *
                  (1 / (pairRank s b₀ Cminus Cplus uv.1 uv.2 : ℝ) +
                   1 / (pairRank s b₁ Cminus Cplus uv.1 uv.2 : ℝ)) := by ring
            _ ≤ (2 * (1 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                  (C_pc * (1 + Real.log (k : ℝ)) ^ 4)) * (2 / (h : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv_le hfac_nn
            _ = (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc *
                  (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
                  ring
        linarith
      calc ∑ t₀ ∈ W.emptyTags, ∑ t₁ ∈ CapTags uv.1 uv.2,
              (((PinExp uv.1 uv.2 t₀ t₁ .left).card : ℝ) / ((k.factorial : ℝ) ^ 2) +
               ((PinExp uv.1 uv.2 t₀ t₁ .right).card : ℝ) / ((k.factorial : ℝ) ^ 2))
          ≤ ∑ _t₀ ∈ W.emptyTags, ∑ _t₁ ∈ CapTags uv.1 uv.2,
              ((4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) * C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) :=
            Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun t₁ ht₁ => hsingle t₀ ht₀ t₁ ht₁
        _ = ((CapTags uv.1 uv.2).card : ℝ) *
              ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
                C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    -- Bound `∑ uv ∈ UnflagPairs, (CapTags uv.1 uv.2).card ≤ k * (k - 1) * taggedMeanCaptures s W`.
    have hcap_sum_le :
        (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) ≤
          (k : ℝ) * ((k : ℝ) - 1) * taggedMeanCaptures s W := by
      unfold taggedMeanCaptures
      have hk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith
      rw [mul_div_cancel₀ _ hk1_pos.ne']
      calc ∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)
          ≤ ∑ uv ∈ Cminus ×ˢ Cplus, ((CapTags uv.1 uv.2).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ∑ t : Fin k, ∑ uv ∈ Cminus ×ˢ Cplus,
              if W.words t ≠ [] ∧
                IsCapturedInRect (s.steps uv.1.val) (s.steps uv.2.val) (W.wordDisp s t)
              then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun uv _ => ?_
            unfold CapTags
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        _ ≤ ∑ t : Fin k, ∑ u : {x : Fin (m + 1) // x ∈ C}, ∑ v ∈ Finset.univ.erase u,
              if W.words t ≠ [] ∧ IsCapturedInRect (s.steps u.val) (s.steps v.val) (W.wordDisp s t)
              then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.sum_product]
            refine le_trans (Finset.sum_le_sum fun u hu =>
              Finset.sum_le_sum_of_subset_of_nonneg
                (show Cplus ⊆ Finset.univ.erase u from fun v hv => Finset.mem_erase.mpr
                  ⟨fun h => Finset.disjoint_left.mp hdisj_pm (h ▸ hv) hu, Finset.mem_univ _⟩)
                (fun _ _ _ => by split_ifs <;> norm_num)) ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun u =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    -- Combine!
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    have hcoeff_nn : 0 ≤ (W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
        C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by norm_num) (mul_nonneg hk_pos.le (sq_nonneg _))))
        hC_pc_pos.le) h1l4_nn) hh_pos.le
    refine le_trans hcard_E (le_trans hterm_le ?_)
    calc (∑ uv ∈ UnflagPairs, ((CapTags uv.1 uv.2).card : ℝ)) *
            ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ))
        ≤ ((k : ℝ) * ((k : ℝ) - 1) * taggedMeanCaptures s W) *
            ((W.emptyTags.card : ℝ) * (4 / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
              C_pc * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hcap_sum_le hcoeff_nn
      _ = 4 * C_pc * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) * taggedMeanCaptures s W *
            (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hh_pos.ne']
      _ ≤ 64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
            (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
          have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            linarith
          have hdiv_le : (W.emptyTags.card : ℝ) / ((k : ℝ) - 1) ≤
              2 * ((W.emptyTags.card : ℝ) / (k : ℝ)) := by
            rw [div_le_iff₀ hk1_pos]
            have : 2 * ((W.emptyTags.card : ℝ) / (k : ℝ)) * ((k : ℝ) - 1) =
                (W.emptyTags.card : ℝ) * (2 * ((k : ℝ) - 1) / (k : ℝ)) := by ring
            rw [this]
            have hge1 : 1 ≤ 2 * ((k : ℝ) - 1) / (k : ℝ) := by
              rw [le_div_iff₀ hk_pos]; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) W.emptyTags.card]
          have hD_nn : 0 ≤ taggedMeanCaptures s W := by
            unfold taggedMeanCaptures
            apply div_nonneg _ (by positivity)
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hrest_nn : 0 ≤ C_pc * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
            positivity
          have hrew1 : 4 * C_pc * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) *
              taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) =
              4 * ((W.emptyTags.card : ℝ) / ((k : ℝ) - 1)) *
                (C_pc * taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by ring
          have hrew2 : 64 * C_pc * (((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) =
              64 * ((W.emptyTags.card : ℝ) / (k : ℝ)) *
                (C_pc * taggedMeanCaptures s W * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by ring
          rw [hrew1, hrew2]
          have hek_nn : 0 ≤ (W.emptyTags.card : ℝ) / (k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hrest_nn
  -- Step 4: Combine `E_empty` and `E_nonempty`!
  have hTarget_le : (Target.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
      (E_empty.card : ℝ) / ((k.factorial : ℝ) ^ 2) +
      (E_nonempty.card : ℝ) / ((k.factorial : ℝ) ^ 2) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hfac_pos.le
    exact_mod_cast le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  change (Target.card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ _
  linarith

end Rwd
