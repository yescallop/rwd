/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.CenteredBridge
public import Rwd.Symmetries

/-!
# Protected-Corner Application of Centered-Bridge Persistence

This module formalizes the application of `Rwd.centered_bridge_persistence` at a protected exposed
corner for a closed labeled planar step list `s : StepList n`:

1. **Tagged word model and uniform independent residual law**: Given a core subset `C ⊆ Fin n` of
   cardinality `k ≥ 3` and a tagged word family `W : TaggedWords C k` partitioning `Cᶜ` into `k`
   ordered tail words (some possibly empty, and distinct tags possibly sharing displacements), every
   pair `(α, β) : (Fin k ≃ C) × Equiv.Perm (Fin k)` assembles a permutation `assemblePerm W α β`.
   Every realized permutation with `π 0 ∈ C` has exact fiber size `e!` (where `e` is the number of
   empty tags). After pinning oriented flanks `u ≠ v ∈ C`, a central empty tag `t₀`, a specified
   captured neighboring tag `t₁ ≠ t₀` (empty or nonempty), and a capture side (`left` or `right`),
   the remaining `K = k - 2` core labels and `K` word tags follow the exact uniform independent
   distribution on `Equiv.Perm (Fin K) × Equiv.Perm (Fin K)`, with pinning probability
   `1 / (k * (k - 1)^2)` and without fixing any core label beyond a pinned empty gap.
2. **Exposure implies centered, negated residual bridge persistence**: Using the actual boundary
   rays `b₀, b₁`, positive normalization `a_i = det2 b_i (s.steps v - s.steps u) > 0`, and convex
   interpolation `θ ∈ [0, 1]`, exposure of the corner between `u` and `v` in `cone(b₀, b₁)`
   implies `bridgePersistEvent` (with `B₀ = 2`) for the centered, negated residual bridge on either
   the `b₀`-half `[1/2, 1]` or the `b₁`-half `[0, 1/2]`, accounting for both the residual start
   vector and the centering drift.
3. **Conditional `O((1 + log k)^4 / r)` bound**: Applying `Rwd.centered_bridge_persistence` on each
   half yields the conditional bound `C * (1 + Real.log k)^4 / r` (including `r = 1`) and the
   combined full-cone bound `C * (1 + Real.log k)^4 * (1 / r₀ + 1 / r₁)`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Tagged words, assembly, and fiber count -/

/-- A tagged family of `k` tail words partitioning `Cᶜ` into `k` ordered lists (some possibly
empty). Distinct tags `t₁ ≠ t₂` may share the same displacement vector or both be empty. -/
structure TaggedWords {n : ℕ} (C : Finset (Fin n)) (k : ℕ) where
  /-- The ordered list of tail labels assigned to tag `t`. -/
  words : Fin k → List (Fin n)
  /-- All tail labels across all `k` words are pairwise distinct. -/
  nodup_flatten : (List.ofFn words).flatten.Nodup
  /-- The union of all `k` words is exactly `Cᶜ`. -/
  mem_flatten_iff : ∀ x : Fin n, x ∈ (List.ofFn words).flatten ↔ x ∉ C

namespace TaggedWords

variable {n k : ℕ} {C : Finset (Fin n)} (W : TaggedWords C k)

/-- The set of empty word tags in `W`. -/
def emptyTags : Finset (Fin k) :=
  Finset.univ.filter fun t => W.words t = []

lemma mem_words_not_mem_core {t : Fin k} {x : Fin n} (hx : x ∈ W.words t) : x ∉ C := by
  rw [← W.mem_flatten_iff, List.mem_flatten]
  exact ⟨W.words t, List.mem_ofFn.mpr ⟨t, rfl⟩, hx⟩

lemma nodup_words (t : Fin k) : (W.words t).Nodup := by
  have h := List.nodup_flatten.mp W.nodup_flatten
  exact h.1 (W.words t) (List.mem_ofFn.mpr ⟨t, rfl⟩)

lemma disjoint_words {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    List.Disjoint (W.words t₁) (W.words t₂) := by
  have hpair := (List.nodup_flatten.mp W.nodup_flatten).2
  have hlen : (List.ofFn W.words).length = k := List.length_ofFn
  have hdisj : ∀ i j : Fin k, i < j → List.Disjoint (W.words i) (W.words j) := by
    intro i j hij
    have hget := List.pairwise_iff_getElem.mp hpair i.val j.val (by omega) (by omega) hij
    simpa [List.getElem_ofFn] using hget
  rcases lt_or_gt_of_ne hne with h | h
  · exact hdisj t₁ t₂ h
  · exact (hdisj t₂ t₁ h).symm

/-- Total vector displacement of a list of step labels. -/
def listDisp (s : StepList n) (L : List (Fin n)) : Plane :=
  (L.map s.steps).sum

@[simp] lemma listDisp_nil (s : StepList n) : listDisp s [] = 0 := rfl

@[simp] lemma listDisp_cons (s : StepList n) (x : Fin n) (L : List (Fin n)) :
    listDisp s (x :: L) = s.steps x + listDisp s L := rfl

lemma listDisp_append (s : StepList n) (L₁ L₂ : List (Fin n)) :
    listDisp s (L₁ ++ L₂) = listDisp s L₁ + listDisp s L₂ := by
  simp [listDisp, List.map_append, List.sum_append]

lemma listDisp_flatten (s : StepList n) (Ls : List (List (Fin n))) :
    listDisp s Ls.flatten = (Ls.map (listDisp s)).sum := by
  induction Ls with
  | nil => simp [listDisp]
  | cons L Ls ih => simp [listDisp_append, ih]

/-- Vector displacement of the word with tag `t`. -/
def wordDisp (s : StepList n) (t : Fin k) : Plane :=
  listDisp s (W.words t)

lemma wordDisp_of_empty (s : StepList n) {t : Fin k} (ht : W.words t = []) :
    W.wordDisp s t = 0 := by
  simp [wordDisp, ht]

/-- The block list `[α i] ++ W.words (β i)` at core slot `i : Fin k`. -/
def blockList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (i : Fin k) :
    List (Fin n) :=
  (α i).val :: W.words (β i)

/-- The assembled list of all `n` labels from core ordering `α` and tag assignment `β`. -/
def assembledList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) : List (Fin n) :=
  (List.ofFn (W.blockList α β)).flatten

lemma mem_assembledList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (x : Fin n) :
    x ∈ W.assembledList α β := by
  rw [assembledList, List.mem_flatten]
  by_cases hx : x ∈ C
  · let i := α.symm ⟨x, hx⟩
    refine ⟨W.blockList α β i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simp [blockList, i]
  · have hmem : x ∈ (List.ofFn W.words).flatten := (W.mem_flatten_iff x).mpr hx
    rw [List.mem_flatten] at hmem
    rcases hmem with ⟨L, hL, hxL⟩
    rcases List.mem_ofFn.mp hL with ⟨t, rfl⟩
    let i := β.symm t
    refine ⟨W.blockList α β i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simp [blockList, i, hxL]

lemma nodup_assembledList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    (W.assembledList α β).Nodup := by
  rw [assembledList, List.nodup_flatten]
  constructor
  · intro L hL
    rcases List.mem_ofFn.mp hL with ⟨i, rfl⟩
    rw [blockList, List.nodup_cons]
    exact ⟨fun hmem => W.mem_words_not_mem_core hmem (α i).property, W.nodup_words (β i)⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := by
      intro h; exact Nat.ne_of_lt hij (congrArg Fin.val h)
    intro x hx₁ hx₂
    simp only [blockList, List.mem_cons] at hx₁ hx₂
    rcases hx₁ with rfl | hx₁
    · rcases hx₂ with hα | hx₂
      · exact hne (α.injective (Subtype.ext hα))
      · exact W.mem_words_not_mem_core hx₂ (α ⟨i, hi⟩).property
    · rcases hx₂ with rfl | hx₂
      · exact W.mem_words_not_mem_core hx₁ (α ⟨j, hj⟩).property
      · exact W.disjoint_words (β.injective.ne hne) hx₁ hx₂

lemma length_assembledList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    (W.assembledList α β).length = n := by
  have hperm : (W.assembledList α β).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup (W.nodup_assembledList α β) (List.nodup_finRange n)).mpr ?_
    intro x
    simp [W.mem_assembledList α β x]
  simpa using hperm.length_eq

/-- The permutation of `Fin n` assembled from core ordering `α` and word-tag assignment `β`. -/
noncomputable def assemblePerm (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun j : Fin n => (W.assembledList α β)[j.val]'(by rw [W.length_assembledList]; exact j.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => by
        have hnd := W.nodup_assembledList α β
        have heq := (List.Nodup.getElem_inj_iff hnd).mp hij
        exact Fin.ext heq, rfl⟩)

@[simp] lemma assemblePerm_apply (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k))
    (j : Fin n) :
    W.assemblePerm α β j =
      (W.assembledList α β)[j.val]'(by rw [W.length_assembledList]; exact j.isLt) := rfl

private lemma flatten_ofFn_singleton {α : Type*} :
    ∀ {m : ℕ} (f : Fin m → α), (List.ofFn (fun i : Fin m => [f i])).flatten = List.ofFn f
  | 0, _ => by simp
  | m + 1, f => by simp [List.ofFn_succ, flatten_ofFn_singleton]

private lemma takeWhile_eq_self_of_forall {α : Type*} (p : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, p x = true) → L.takeWhile p = L
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = true := h x (by simp)
    rw [List.takeWhile_cons, hx]
    simp [takeWhile_eq_self_of_forall p xs (fun y hy => h y (by simp [hy]))]

/-- Core labels extracted in order by filtering `assembledList` for membership in `C`. -/
lemma filter_core_assembledList (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    (W.assembledList α β).filter (fun x => decide (x ∈ C)) =
      List.ofFn (fun i : Fin k => (α i).val) := by
  unfold assembledList
  rw [List.filter_flatten, List.map_ofFn]
  have hfilt : ∀ i : Fin k,
      (W.blockList α β i).filter (fun x => decide (x ∈ C)) = [(α i).val] := fun i => by
    rw [blockList, List.filter_cons, ite_eq_left_iff.mpr (by simp [(α i).property])]
    congr 1
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [W.mem_words_not_mem_core hx]
  have hcomp : (fun i : Fin k => (W.blockList α β i).filter (fun x => decide (x ∈ C))) =
      (fun i : Fin k => [(α i).val]) := funext hfilt
  change (List.ofFn (fun i : Fin k => (W.blockList α β i).filter (fun x => decide (x ∈ C)))).flatten
    = _
  rw [hcomp]
  exact flatten_ofFn_singleton (fun i => (α i).val)

/-- Two pairs `(α₁, β₁)` and `(α₂, β₂)` assemble the same permutation iff `α₁ = α₂` and
`W.words (β₁ i) = W.words (β₂ i)` for all `i : Fin k`. -/
lemma assemblePerm_eq_iff (α₁ α₂ : Fin k ≃ {x : Fin n // x ∈ C})
    (β₁ β₂ : Equiv.Perm (Fin k)) :
    W.assemblePerm α₁ β₁ = W.assemblePerm α₂ β₂ ↔
      α₁ = α₂ ∧ ∀ i : Fin k, W.words (β₁ i) = W.words (β₂ i) := by
  have hlist_eq : W.assemblePerm α₁ β₁ = W.assemblePerm α₂ β₂ ↔
      W.assembledList α₁ β₁ = W.assembledList α₂ β₂ := by
    constructor
    · intro h
      refine List.ext_getElem (by rw [W.length_assembledList, W.length_assembledList]) ?_
      intro j hj₁ hj₂
      have hj : j < n := by rwa [W.length_assembledList] at hj₁
      exact congrFun (congrArg DFunLike.coe h) ⟨j, hj⟩
    · intro h
      ext j
      simp [assemblePerm_apply, h]
  rw [hlist_eq]
  constructor
  · intro h
    have hα_list : List.ofFn (fun i : Fin k => (α₁ i).val) =
        List.ofFn (fun i : Fin k => (α₂ i).val) := by
      rw [← W.filter_core_assembledList α₁ β₁, ← W.filter_core_assembledList α₂ β₂, h]
    have hα : α₁ = α₂ := Equiv.ext fun i => Subtype.ext <| by
      have hi := congrArg (fun L => L[i.val]?) hα_list
      simpa using hi
    subst hα
    refine ⟨rfl, ?_⟩
    -- Prove by induction on `d = k - m` that every suffix starting at `m` determines `W.words`.
    have hblocks : ∀ (d m : ℕ), m + d = k →
        ((List.finRange k).drop m).flatMap (W.blockList α₁ β₁) =
        ((List.finRange k).drop m).flatMap (W.blockList α₁ β₂) →
        ∀ i : Fin k, m ≤ i.val → W.words (β₁ i) = W.words (β₂ i) := by
      intro d
      induction d with
      | zero =>
        intro m hmd _ i hi; omega
      | succ d ih =>
        intro m hmd hEq i hi
        have hmlt : m < k := by omega
        let i₀ : Fin k := ⟨m, hmlt⟩
        have hdrop : (List.finRange k).drop m = i₀ :: (List.finRange k).drop (m + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hmlt])]
          simp [i₀]
        rw [hdrop, List.flatMap_cons, List.flatMap_cons, blockList, blockList] at hEq
        have htail : W.words (β₁ i₀) ++
            ((List.finRange k).drop (m + 1)).flatMap (W.blockList α₁ β₁) =
            W.words (β₂ i₀) ++
            ((List.finRange k).drop (m + 1)).flatMap (W.blockList α₁ β₂) :=
          (List.cons.inj hEq).2
        have htw : ∀ (β : Equiv.Perm (Fin k)),
            (W.words (β i₀) ++
              ((List.finRange k).drop (m + 1)).flatMap (W.blockList α₁ β)).takeWhile
              (fun x => decide (x ∉ C)) = W.words (β i₀) := fun β => by
          have hall : ∀ x ∈ W.words (β i₀), decide (x ∉ C) = true := fun x hx =>
            decide_eq_true (W.mem_words_not_mem_core hx)
          by_cases hlast : m + 1 = k
          · have hnil : (List.finRange k).drop (m + 1) = [] :=
              List.drop_eq_nil_of_le (by simp [hlast])
            rw [hnil, List.flatMap_nil, List.append_nil, takeWhile_eq_self_of_forall _ _ hall]
          · have hm1 : m + 1 < k := by omega
            let i₁ : Fin k := ⟨m + 1, hm1⟩
            have hdrop1 : (List.finRange k).drop (m + 1) =
                i₁ :: (List.finRange k).drop (m + 2) := by
              rw [List.drop_eq_getElem_cons (by simp [hm1])]
              simp [i₁]
            rw [hdrop1, List.flatMap_cons, blockList, List.takeWhile_append_of_pos hall]
            simp [(α₁ i₁).property]
        have hwi₀ : W.words (β₁ i₀) = W.words (β₂ i₀) := by
          rw [← htw β₁, ← htw β₂, htail]
        rw [hwi₀] at htail
        have hrest := List.append_cancel_left htail
        by_cases him : i.val = m
        · have : i = i₀ := Fin.ext him
          rw [this]; exact hwi₀
        · exact ih (m + 1) (by omega) hrest i (by omega)
    have hflat_eq : ∀ (β : Equiv.Perm (Fin k)),
        W.assembledList α₁ β = ((List.finRange k).drop 0).flatMap (W.blockList α₁ β) := fun β => by
      simp [assembledList, List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
    rw [hflat_eq β₁, hflat_eq β₂] at h
    intro i
    exact hblocks k 0 (Nat.zero_add k) h i (Nat.zero_le _)
  · rintro ⟨rfl, hw⟩
    unfold assembledList
    congr 1
    refine List.ofFn_inj.mpr ?_
    funext i
    simp [blockList, hw i]

/-- Exact fiber size of `assemblePerm`: for every `(α, β)`, the number of `(α', β')` assembling
the same permutation is `W.emptyTags.card !`. -/
theorem card_fiber_assemblePerm (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    (@Finset.filter ((Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k))
      (fun p => W.assemblePerm p.1 p.2 = W.assemblePerm α β)
      (Classical.decPred _) Finset.univ).card =
      W.emptyTags.card.factorial := by
  classical
  have hchar : ∀ (p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k)),
      W.assemblePerm p.1 p.2 = W.assemblePerm α β ↔
        p.1 = α ∧ ∀ i : Fin k,
          (W.words (β i) ≠ [] → p.2 i = β i) ∧
          (W.words (β i) = [] → p.2 i ∈ W.emptyTags) := by
    intro ⟨α', β'⟩
    rw [W.assemblePerm_eq_iff]
    constructor
    · rintro ⟨rfl, hw⟩
      refine ⟨rfl, fun i => ⟨fun hne => ?_, fun hemp => ?_⟩⟩
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        have hx' : x ∈ W.words (β' i) := by rwa [hw i]
        by_contra hne_tag
        exact W.disjoint_words hne_tag hx' hx
      · simp [emptyTags, hw i, hemp]
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, fun i => ?_⟩
      by_cases hemp : W.words (β i) = []
      · have hmem := (h i).2 hemp
        simp only [emptyTags, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hmem, hemp]
      · rw [(h i).1 hemp]
  let E := {t : Fin k // t ∈ W.emptyTags}
  have hbij :
      (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        W.assemblePerm p.1 p.2 = W.assemblePerm α β).card =
      Fintype.card (Equiv.Perm E) := by
    refine Finset.card_bij
      (fun p hp =>
        Equiv.Perm.subtypePerm (p.2 * β⁻¹) (fun t => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hc := ((hchar p).mp hp).2
          simp only [Equiv.Perm.mul_apply, emptyTags, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ht
            by_contra hne
            have heq := (hc (β⁻¹ t)).1 (by simpa using hne)
            rw [heq] at ht
            exact hne (by simpa using ht)
          · intro ht
            have hmem := (hc (β⁻¹ t)).2 (by simpa using ht)
            simpa [emptyTags] using hmem))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hc₁ := (hchar p₁).mp hp₁
        have hc₂ := (hchar p₂).mp hp₂
        ext1
        · exact hc₁.1.trans hc₂.1.symm
        · ext i
          by_cases hemp : W.words (β i) = []
          · have hmem : β i ∈ W.emptyTags := by simp [emptyTags, hemp]
            have hsub := congrArg (fun σ : Equiv.Perm E => (σ ⟨β i, hmem⟩).val) heq
            have h1 : p₁.2 i = p₂.2 i := by
              change (p₁.2 * β⁻¹) (β i) = (p₂.2 * β⁻¹) (β i) at hsub
              simpa [Equiv.Perm.mul_apply] using hsub
            exact congrArg Fin.val h1
          · rw [(hc₁.2 i).1 hemp, (hc₂.2 i).1 hemp])
      (fun τ _ => by
        let σ : Equiv.Perm (Fin k) := Equiv.Perm.ofSubtype τ
        refine ⟨(α, σ * β), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine (hchar (α, σ * β)).mpr ⟨rfl, fun i => ⟨fun hne => ?_, fun hemp => ?_⟩⟩
          · have hnot : β i ∉ W.emptyTags := by simp [emptyTags, hne]
            simp [σ, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot]
          · have hmem : β i ∈ W.emptyTags := by simp [emptyTags, hemp]
            simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hmem]
            exact (τ ⟨β i, hmem⟩).property
        · ext ⟨t, ht⟩
          simp [σ])
  have hfeq :
      (@Finset.filter ((Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k))
        (fun p => W.assemblePerm p.1 p.2 = W.assemblePerm α β)
        (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        W.assemblePerm p.1 p.2 = W.assemblePerm α β) := by
    ext p; simp
  rw [hfeq, hbij, Fintype.card_perm, Fintype.card_coe]

/-! ### Section 2: Cyclic shift of `(α, β)` and pinned uniform independent residual law -/

/-- Which neighboring gap of the oriented corner `(u, v)` holds the specified captured word `t₁`. -/
inductive CaptureSide where
  | left : CaptureSide
  | right : CaptureSide
  deriving DecidableEq

/-- Cyclic shift of a `Fin k`-indexed map by `r : Fin k`. -/
def shiftPerm (k : ℕ) [NeZero k] (r : Fin k) : Equiv.Perm (Fin k) :=
  (cyclicShift k) ^ r.val

lemma shiftPerm_apply {k : ℕ} [NeZero k] (r i : Fin k) :
    shiftPerm k r i = i + r := by
  have hpow : ∀ (m : ℕ) (x : Fin k), ((cyclicShift k) ^ m) x = x + Fin.ofNat k m := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ d ihd =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply, ihd]
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
        Nat.add_assoc]
  have hr : Fin.ofNat k r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  simpa [shiftPerm, hr] using hpow r.val i

/-- The event that `(α, β)` places `u` at core slot `i₀`, `v` at `i₀ + 1`, empty tag `t₀` at gap
`i₀`, and captured tag `t₁` at the neighboring gap determined by `side`. -/
def IsPinnedAt [NeZero k] (u v : {x : Fin n // x ∈ C}) (t₀ t₁ : Fin k)
    (side : TaggedWords.CaptureSide)
    (i₀ : Fin k) (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) : Prop :=
  α i₀ = u ∧ α (i₀ + 1) = v ∧ β i₀ = t₀ ∧
    match side with
    | .left => β (i₀ - 1) = t₁
    | .right => β (i₀ + 1) = t₁

/-- The pinned event at some (necessarily unique) core slot `i₀ : Fin k`. -/
def IsPinned [NeZero k] (u v : {x : Fin n // x ∈ C}) (t₀ t₁ : Fin k)
    (side : TaggedWords.CaptureSide)
    (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) : Prop :=
  ∃ i₀ : Fin k, IsPinnedAt u v t₀ t₁ side i₀ α β

/-- Given `hK : K + 2 = k`, reconstruct `α` pinned at slot `0` (`α 0 = u`, `α 1 = v`) from
`πc : Equiv.Perm (Fin K)` and a fixed reference bijection `eC`. -/
noncomputable def unpinCore {K : ℕ} (hK : K + 2 = k)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (πc : Equiv.Perm (Fin K)) : Fin k ≃ {x : Fin n // x ∈ C} :=
  Equiv.ofBijective
    (fun i : Fin k =>
      if h0 : i.val = 0 then u
      else if h1 : i.val = 1 then v
      else (eC (πc ⟨i.val - 2, by omega⟩)).val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => by
        dsimp only at hij
        split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
        · exact Fin.ext (by omega)
        · exact absurd hij huv
        · exact absurd hij.symm (eC _).property.1
        · exact absurd hij.symm huv
        · exact Fin.ext (by omega)
        · exact absurd hij.symm (eC _).property.2
        · exact absurd hij (eC _).property.1
        · exact absurd hij (eC _).property.2
        · have hsub := πc.injective (eC.injective (Subtype.ext hij))
          have hval := congrArg Fin.val hsub
          dsimp only at hval
          exact Fin.ext (by omega),
      by
        have hcardC : Fintype.card {x : Fin n // x ∈ C} = k := by
          have hcardR : Fintype.card {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v} = K := by
            rw [← Fintype.card_fin K]; exact Fintype.card_congr eC.symm
          have hcompl : Fintype.card {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v} + 2 =
              Fintype.card {x : Fin n // x ∈ C} := by
            classical
            have hs : (Finset.univ.filter
                fun x : {y : Fin n // y ∈ C} => x ≠ u ∧ x ≠ v) =
                Finset.univ \ {u, v} := by
              ext x; simp
            rw [Fintype.card_subtype, hs, Finset.card_sdiff, Finset.inter_univ,
              Finset.card_pair huv, Finset.card_univ]
            have h2 : 2 ≤ Fintype.card {x : Fin n // x ∈ C} := by
              have hpair : ({u, v} : Finset {x : Fin n // x ∈ C}).card ≤
                  (Finset.univ : Finset {x : Fin n // x ∈ C}).card :=
                Finset.card_le_univ _
              rw [Finset.card_pair huv, Finset.card_univ] at hpair
              exact hpair
            omega
          omega
        simp [hcardC]⟩)

/-- Reconstruct the word-tag permutation `β : Equiv.Perm (Fin k)` pinned at slot `0` with
`β 0 = t₀` and `β (side slot) = t₁` from `πw : Equiv.Perm (Fin K)`. -/
noncomputable def unpinTag {K : ℕ} (hK : K + 2 = k)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (πw : Equiv.Perm (Fin K)) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective
    (fun i : Fin k =>
      match side with
      | .right =>
        if h0 : i.val = 0 then t₀
        else if h1 : i.val = 1 then t₁
        else (eT (πw ⟨i.val - 2, by omega⟩)).val
      | .left =>
        if h0 : i.val = 0 then t₀
        else if hlast : i.val = k - 1 then t₁
        else (eT (πw ⟨i.val - 1, by omega⟩)).val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => by
        cases side <;> dsimp only at hij
        · split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
          · exact Fin.ext (by omega)
          · exact absurd hij ht
          · exact absurd hij.symm (eT _).property.1
          · exact absurd hij.symm ht
          · exact Fin.ext (by omega)
          · exact absurd hij.symm (eT _).property.2
          · exact absurd hij (eT _).property.1
          · exact absurd hij (eT _).property.2
          · have hsub := πw.injective (eT.injective (Subtype.ext hij))
            have hval := congrArg Fin.val hsub
            dsimp only at hval
            exact Fin.ext (by omega)
        · split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
          · exact Fin.ext (by omega)
          · exact absurd hij ht
          · exact absurd hij.symm (eT _).property.1
          · exact absurd hij.symm ht
          · exact Fin.ext (by omega)
          · exact absurd hij.symm (eT _).property.2
          · exact absurd hij (eT _).property.1
          · exact absurd hij (eT _).property.2
          · have hsub := πw.injective (eT.injective (Subtype.ext hij))
            have hval := congrArg Fin.val hsub
            dsimp only at hval
            exact Fin.ext (by omega),
      rfl⟩)

lemma isPinnedAt_zero_unpin {K : ℕ} [NeZero k] (hK : K + 2 = k)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (πc πw : Equiv.Perm (Fin K)) :
    IsPinnedAt u v t₀ t₁ side 0
      (unpinCore hK u v huv eC πc)
      (unpinTag hK t₀ t₁ ht side eT πw) := by
  have hk2 : 1 < k := by omega
  have h1val : (1 : Fin k).val = 1 := by
    change 1 % k = 1; exact Nat.mod_eq_of_lt hk2
  have h01 : ((0 : Fin k) + 1).val = 1 := by rw [zero_add, h1val]
  have h0m1 : ((0 : Fin k) - 1).val = k - 1 := by
    rw [zero_sub, Fin.val_neg', h1val]
    have : k - 1 < k := by omega
    exact Nat.mod_eq_of_lt this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [unpinCore]
  · simp only [unpinCore, Equiv.ofBijective_apply, h01]
    simp
  · cases side <;> simp [unpinTag]
  · cases side
    · simp only [unpinTag, Equiv.ofBijective_apply, h0m1]
      have hne0 : k - 1 ≠ 0 := by omega
      simp [hne0]
    · simp only [unpinTag, Equiv.ofBijective_apply, h01]
      simp

/-- **Uniform independent residual assignment law at slot `0`**:
the pinned set `IsPinnedAt u v t₀ t₁ side 0` is in exact bijection with
`Equiv.Perm (Fin K) × Equiv.Perm (Fin K)` via `(unpinCore, unpinTag)`. -/
noncomputable def pinnedAtZeroEquiv {K : ℕ} [NeZero k] (hK : K + 2 = k)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁}) :
    (Equiv.Perm (Fin K) × Equiv.Perm (Fin K)) ≃
      {p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) //
        IsPinnedAt u v t₀ t₁ side 0 p.1 p.2} :=
  Equiv.ofBijective
    (fun q => ⟨(unpinCore hK u v huv eC q.1, unpinTag hK t₀ t₁ ht side eT q.2),
      isPinnedAt_zero_unpin hK u v huv t₀ t₁ ht side eC eT q.1 q.2⟩)
    ⟨fun ⟨πc₁, πw₁⟩ ⟨πc₂, πw₂⟩ h => by
      have h1 : unpinCore hK u v huv eC πc₁ = unpinCore hK u v huv eC πc₂ :=
        congrArg (fun x => x.val.1) h
      have h2 : unpinTag hK t₀ t₁ ht side eT πw₁ = unpinTag hK t₀ t₁ ht side eT πw₂ :=
        congrArg (fun x => x.val.2) h
      refine Prod.ext (Equiv.ext fun j => ?_) (Equiv.ext fun j => ?_)
      · have hj := congrFun (congrArg DFunLike.coe h1) ⟨j.val + 2, by omega⟩
        simp only [unpinCore, Equiv.ofBijective_apply] at hj
        have hne0 : j.val + 2 ≠ 0 := by omega
        have hne1 : j.val + 2 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte] at hj
        have hsub := eC.injective (Subtype.ext hj)
        simpa using hsub
      · cases side
        · have hj := congrFun (congrArg DFunLike.coe h2) ⟨j.val + 1, by omega⟩
          simp only [unpinTag, Equiv.ofBijective_apply] at hj
          have hne0 : j.val + 1 ≠ 0 := by omega
          have hnel : j.val + 1 ≠ k - 1 := by omega
          simp only [hne0, hnel, ↓reduceDIte] at hj
          have hsub := eT.injective (Subtype.ext hj)
          simpa using hsub
        · have hj := congrFun (congrArg DFunLike.coe h2) ⟨j.val + 2, by omega⟩
          simp only [unpinTag, Equiv.ofBijective_apply] at hj
          have hne0 : j.val + 2 ≠ 0 := by omega
          have hne1 : j.val + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte] at hj
          have hsub := eT.injective (Subtype.ext hj)
          simpa using hsub,
    fun ⟨⟨α, β⟩, hpin⟩ => by
      have hk2 : 1 < k := by omega
      have h1val : (1 : Fin k).val = 1 := by
        change 1 % k = 1; exact Nat.mod_eq_of_lt hk2
      have h01 : ((0 : Fin k) + 1).val = 1 := by rw [zero_add, h1val]
      have h0m1 : ((0 : Fin k) - 1).val = k - 1 := by
        rw [zero_sub, Fin.val_neg', h1val]
        exact Nat.mod_eq_of_lt (by omega)
      let fC : Fin K → {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v} := fun j =>
        ⟨α ⟨j.val + 2, by omega⟩, by
          constructor
          · intro heq
            have : (⟨j.val + 2, by omega⟩ : Fin k) = 0 := α.injective (heq.trans hpin.1.symm)
            have := congrArg Fin.val this; dsimp at this; omega
          · intro heq
            have : (⟨j.val + 2, by omega⟩ : Fin k) = 0 + 1 := α.injective (heq.trans hpin.2.1.symm)
            have := congrArg Fin.val this; rw [h01] at this; dsimp at this; omega⟩
      let πc : Equiv.Perm (Fin K) :=
        Equiv.ofBijective (fun j => eC.symm (fC j))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => by
              have hval := congrArg Subtype.val (eC.symm.injective hij)
              have heq := α.injective hval
              have := congrArg Fin.val heq; dsimp at this
              exact Fin.ext (by omega), rfl⟩)
      let fT : Fin K → {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} := fun j =>
        match side with
        | .left =>
          ⟨β ⟨j.val + 1, by omega⟩, by
            constructor
            · intro heq
              have : (⟨j.val + 1, by omega⟩ : Fin k) = 0 :=
                β.injective (heq.trans hpin.2.2.1.symm)
              have := congrArg Fin.val this; dsimp at this; omega
            · intro heq
              have hpin_l : β (0 - 1) = t₁ := hpin.2.2.2
              have : (⟨j.val + 1, by omega⟩ : Fin k) = 0 - 1 :=
                β.injective (heq.trans hpin_l.symm)
              have := congrArg Fin.val this; rw [h0m1] at this; dsimp at this; omega⟩
        | .right =>
          ⟨β ⟨j.val + 2, by omega⟩, by
            constructor
            · intro heq
              have : (⟨j.val + 2, by omega⟩ : Fin k) = 0 :=
                β.injective (heq.trans hpin.2.2.1.symm)
              have := congrArg Fin.val this; dsimp at this; omega
            · intro heq
              have hpin_r : β (0 + 1) = t₁ := hpin.2.2.2
              have : (⟨j.val + 2, by omega⟩ : Fin k) = 0 + 1 :=
                β.injective (heq.trans hpin_r.symm)
              have := congrArg Fin.val this; rw [h01] at this; dsimp at this; omega⟩
      let πw : Equiv.Perm (Fin K) :=
        Equiv.ofBijective (fun j => eT.symm (fT j))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => by
              have hval := congrArg Subtype.val (eT.symm.injective hij)
              cases side
              · have heq := β.injective hval
                have := congrArg Fin.val heq; dsimp at this
                exact Fin.ext (by omega)
              · have heq := β.injective hval
                have := congrArg Fin.val heq; dsimp at this
                exact Fin.ext (by omega), rfl⟩)
      refine ⟨(πc, πw), Subtype.ext (Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_))⟩
      · simp only [unpinCore, Equiv.ofBijective_apply]
        split_ifs with hi0 hi1
        · have : i = 0 := Fin.ext hi0; rw [this, hpin.1]
        · have : i = 0 + 1 := Fin.ext (by rw [h01]; exact hi1); rw [this, hpin.2.1]
        · simp only [πc, Equiv.ofBijective_apply, Equiv.apply_symm_apply, fC]
          congr 1; exact Fin.ext (by simp; omega)
      · cases side
        · simp only [unpinTag, Equiv.ofBijective_apply]
          split_ifs with hi0 hi1
          · have : i = 0 := Fin.ext hi0; rw [this, hpin.2.2.1]
          · have : i = 0 - 1 := Fin.ext (by rw [h0m1]; exact hi1); rw [this, hpin.2.2.2]
          · simp only [πw, Equiv.ofBijective_apply, Equiv.apply_symm_apply, fT]
            congr 1; exact Fin.ext (by simp; omega)
        · simp only [unpinTag, Equiv.ofBijective_apply]
          split_ifs with hi0 hi1
          · have : i = 0 := Fin.ext hi0; rw [this, hpin.2.2.1]
          · have : i = 0 + 1 := Fin.ext (by rw [h01]; exact hi1); rw [this, hpin.2.2.2]
          · simp only [πw, Equiv.ofBijective_apply, Equiv.apply_symm_apply, fT]
            congr 1; exact Fin.ext (by simp; omega)⟩

/-- Rotating `(α, β)` by `i₀` identifies `IsPinnedAt ... i₀` with `IsPinnedAt ... 0`. -/
lemma isPinnedAt_iff_shift [NeZero k] (u v : {x : Fin n // x ∈ C}) (t₀ t₁ : Fin k)
    (side : TaggedWords.CaptureSide) (i₀ : Fin k)
    (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) :
    IsPinnedAt u v t₀ t₁ side i₀ α β ↔
      IsPinnedAt u v t₀ t₁ side 0
        ((shiftPerm k i₀).trans α) (β * shiftPerm k i₀) := by
  simp only [IsPinnedAt, Equiv.trans_apply, Equiv.Perm.mul_apply, shiftPerm_apply, zero_add]
  cases side <;> simp [add_comm, sub_eq_add_neg]

/-- Exact cardinality of the pinned event across all `k` cyclic slots: `k * (K!)^2`. -/
theorem card_isPinned {K : ℕ} [NeZero k] (hK : K + 2 = k)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (hcardC : Fintype.card {x : Fin n // x ∈ C} = k) :
    (@Finset.filter ((Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k))
      (fun p => IsPinned u v t₀ t₁ side p.1 p.2)
      (Classical.decPred _) Finset.univ).card =
      k * (K.factorial) ^ 2 := by
  classical
  have hcardSubC : Fintype.card {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v} = K := by
    have hs : (Finset.univ.filter fun x : {y : Fin n // y ∈ C} => x ≠ u ∧ x ≠ v) =
        Finset.univ \ {u, v} := by ext x; simp
    rw [Fintype.card_subtype, hs, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_pair huv, Finset.card_univ, hcardC]
    omega
  have hcardSubT : Fintype.card {t : Fin k // t ≠ t₀ ∧ t ≠ t₁} = K := by
    have hs : (Finset.univ.filter fun t : Fin k => t ≠ t₀ ∧ t ≠ t₁) =
        Finset.univ \ {t₀, t₁} := by ext t; simp
    rw [Fintype.card_subtype, hs, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_pair ht, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨eC⟩ := Fintype.truncEquivFinOfCardEq hcardSubC
  obtain ⟨eT⟩ := Fintype.truncEquivFinOfCardEq hcardSubT
  have hpart :
      (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        IsPinned u v t₀ t₁ side p.1 p.2) =
      Finset.univ.biUnion (fun i₀ : Fin k =>
        Finset.univ.filter fun p => IsPinnedAt u v t₀ t₁ side i₀ p.1 p.2) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hslot : ∀ i₀ : Fin k,
      (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        IsPinnedAt u v t₀ t₁ side i₀ p.1 p.2).card = (K.factorial) ^ 2 := fun i₀ => by
    have hrot :
        (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          IsPinnedAt u v t₀ t₁ side i₀ p.1 p.2).card =
        (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          IsPinnedAt u v t₀ t₁ side 0 p.1 p.2).card := by
      refine Finset.card_bij
        (fun p _ => ((shiftPerm k i₀).trans p.1, p.2 * shiftPerm k i₀))
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (isPinnedAt_iff_shift u v t₀ t₁ side i₀ p.1 p.2).mp hp)
        (fun p₁ _ p₂ _ heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          refine Prod.ext (Equiv.ext fun i => ?_) (mul_right_cancel h2)
          have := congrFun (congrArg DFunLike.coe h1) ((shiftPerm k i₀).symm i)
          simpa using this)
        (fun q hq => by
          refine ⟨((shiftPerm k i₀).symm.trans q.1, q.2 * (shiftPerm k i₀)⁻¹), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rw [isPinnedAt_iff_shift]
            have h1 : (shiftPerm k i₀).trans ((shiftPerm k i₀).symm.trans q.1) = q.1 := by
              ext i; simp
            rw [h1]
            simpa [mul_assoc] using hq
          · refine Prod.ext (Equiv.ext fun i => by simp) (by simp [mul_assoc]))
    rw [hrot, ← Fintype.card_subtype]
    rw [← Fintype.card_congr (pinnedAtZeroEquiv hK u v huv t₀ t₁ ht side eC.symm eT.symm)]
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      (fun i₀ : Fin k =>
        Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          IsPinnedAt u v t₀ t₁ side i₀ p.1 p.2) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (p.1.injective (hp₁.1.trans hp₂.1.symm))
  convert (by rw [hpart, Finset.card_biUnion hdisj]; simp [hslot] :
    (Finset.univ.filter fun p : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
      IsPinned u v t₀ t₁ side p.1 p.2).card = k * K.factorial ^ 2)

end TaggedWords

/-! ### Section 3: Exposure at a protected corner implies centered-bridge persistence -/

namespace ProtectedCorner

/-- Corner exposure after step `u`: there is a nonzero nonnegative combination
`b = α₀ • b₀ + α₁ • b₁`
such that the vertex `s.waypoint π ((π.symm u).val + 1)` (immediately after step `u`) minimizes
`det2 b ·` over all waypoints of the walk `π`. -/
def IsExposedAfter {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (u : Fin n)
    (b₀ b₁ : Plane) : Prop :=
  ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 < α₀ + α₁ ∧
    ∀ j : Fin (n + 1),
      det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π ((π.symm u).val + 1)) ≤
        det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π j.val)

/-- Exposure after `u` in the `b₀`-half of the normalized cone (`α₁ * a₁ ≤ α₀ * a₀`, corresponding
to `θ ∈ [1/2, 1]`). -/
def IsExposedAfterHi {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (u v : Fin n)
    (b₀ b₁ : Plane) : Prop :=
  ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 < α₀ + α₁ ∧
    α₁ * det2 b₁ (s.steps v - s.steps u) ≤ α₀ * det2 b₀ (s.steps v - s.steps u) ∧
    ∀ j : Fin (n + 1),
      det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π ((π.symm u).val + 1)) ≤
        det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π j.val)

/-- Exposure after `u` in the `b₁`-half of the normalized cone (`α₀ * a₀ ≤ α₁ * a₁`, corresponding
to `θ ∈ [0, 1/2]`). -/
def IsExposedAfterLo {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (u v : Fin n)
    (b₀ b₁ : Plane) : Prop :=
  ∃ α₀ α₁ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 < α₀ + α₁ ∧
    α₀ * det2 b₀ (s.steps v - s.steps u) ≤ α₁ * det2 b₁ (s.steps v - s.steps u) ∧
    ∀ j : Fin (n + 1),
      det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π ((π.symm u).val + 1)) ≤
        det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π j.val)

lemma isExposedAfter_iff_hi_or_lo {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (u v : Fin n) (b₀ b₁ : Plane) :
    IsExposedAfter s π u b₀ b₁ ↔
      IsExposedAfterHi s π u v b₀ b₁ ∨ IsExposedAfterLo s π u v b₀ b₁ := by
  constructor
  · rintro ⟨α₀, α₁, h0, h1, hpos, hmin⟩
    rcases le_total (α₁ * det2 b₁ (s.steps v - s.steps u))
        (α₀ * det2 b₀ (s.steps v - s.steps u)) with h | h
    · exact Or.inl ⟨α₀, α₁, h0, h1, hpos, h, hmin⟩
    · exact Or.inr ⟨α₀, α₁, h0, h1, hpos, h, hmin⟩
  · rintro (⟨α₀, α₁, h0, h1, hpos, _, hmin⟩ | ⟨α₀, α₁, h0, h1, hpos, _, hmin⟩)
    · exact ⟨α₀, α₁, h0, h1, hpos, hmin⟩
    · exact ⟨α₀, α₁, h0, h1, hpos, hmin⟩

/-- Helper: cyclic shift translates every waypoint by `-s.steps (π 0)` and preserves the vertex
after `u`. -/
lemma waypoint_after_comp_cyclicShift {n : ℕ} (hn : 0 < n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (u : Fin n) :
    s.waypoint (π * cyclicShift n) (((π * cyclicShift n).symm u).val + 1) =
      s.waypoint π ((π.symm u).val + 1) - s.steps (π ⟨0, hn⟩) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set idx : Fin n := π.symm u
  have hsymm : (π * cyclicShift n).symm u = (cyclicShift n)⁻¹ idx := by
    apply (π * cyclicShift n).injective
    simp [idx, Equiv.Perm.mul_apply]
  rw [hsymm, cyclicShift_inv_apply]
  by_cases h0 : idx.val = 0
  · have hidx0 : idx = 0 := Fin.ext h0
    have hm1 : (idx - 1).val = n - 1 := by
      rw [hidx0, zero_sub, Fin.val_neg']
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    have hval1 : (idx - 1).val + 1 = n := by omega
    rw [hval1, s.waypoint_self, h0, show (0 : ℕ) + 1 = (⟨0, hn⟩ : Fin n).val + 1 from rfl,
      s.waypoint_succ, s.waypoint_zero, zero_add, sub_self]
  · have hm1 : (idx - 1).val = idx.val - 1 := by
      rw [Fin.sub_def]
      by_cases hn1 : n = 1
      · omega
      · have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have hmod : (n - 1 + idx.val) % n = idx.val - 1 := by
          have : n - 1 + idx.val = n + (idx.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hmod]
    have hlt : (idx - 1).val + 1 < n := by omega
    let k : Fin n := ⟨(idx - 1).val + 1, hlt⟩
    change s.waypoint (π * cyclicShift n) k.val = _
    rw [s.waypoint_comp_cyclicShift hn π k]
    have hrot : (cyclicShift n k).val = idx.val + 1 ∨ idx.val + 1 = n := by
      rw [cyclicShift_apply]
      by_cases hlast : idx.val + 1 = n
      · exact Or.inr hlast
      · left
        have hkval : k.val = idx.val := by dsimp [k]; omega
        have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, hkval, h1, Nat.mod_eq_of_lt (by omega)]
    rcases hrot with hrot | hlast
    · have hkval : k.val = idx.val := by dsimp [k]; omega
      rw [hkval]
    · have hkval : k.val = n - 1 := by dsimp [k]; omega
      have hrot0 : (cyclicShift n k).val = 0 := by
        rw [cyclicShift_apply]
        have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, hkval, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hkval, hlast, show n - 1 + 1 = n by omega]

/-- Any single-direction exposure inequality at `u` is invariant under `cyclicShift n`. -/
lemma exposed_dir_comp_cyclicShift {n : ℕ} (hn : 0 < n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (u : Fin n) (b : Plane) :
    (∀ j : Fin (n + 1),
      det2 b (s.waypoint (π * cyclicShift n) (((π * cyclicShift n).symm u).val + 1)) ≤
        det2 b (s.waypoint (π * cyclicShift n) j.val)) ↔
    (∀ j : Fin (n + 1),
      det2 b (s.waypoint π ((π.symm u).val + 1)) ≤ det2 b (s.waypoint π j.val)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hshift_all : ∀ j : Fin (n + 1),
      ∃ j' : Fin (n + 1),
        s.waypoint (π * cyclicShift n) j.val = s.waypoint π j'.val - s.steps (π ⟨0, hn⟩) := by
    intro j
    by_cases hjn : j.val = n
    · refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp only
      rw [hjn, s.waypoint_self, show (1 : ℕ) = (⟨0, hn⟩ : Fin n).val + 1 from rfl,
        s.waypoint_succ, s.waypoint_zero, zero_add, sub_self]
    · let jf : Fin n := ⟨j.val, by omega⟩
      refine ⟨⟨jf.val + 1, by omega⟩, ?_⟩
      exact s.waypoint_comp_cyclicShift hn π jf
  have hshift_back : ∀ j' : Fin (n + 1),
      ∃ j : Fin (n + 1),
        s.waypoint (π * cyclicShift n) j.val = s.waypoint π j'.val - s.steps (π ⟨0, hn⟩) := by
    intro j'
    by_cases hj'n : j'.val = n
    · refine ⟨⟨n - 1, by omega⟩, ?_⟩
      have h := s.waypoint_comp_cyclicShift hn π ⟨n - 1, by omega⟩
      dsimp only at h ⊢
      rw [show n - 1 + 1 = n by omega, s.waypoint_self] at h
      rw [hj'n, s.waypoint_self]
      exact h
    · by_cases hj'0 : j'.val = 0
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        have h := s.waypoint_comp_cyclicShift hn π ⟨n - 1, by omega⟩
        dsimp only at h ⊢
        rw [show n - 1 + 1 = n by omega, s.waypoint_self] at h
        rw [hj'0, s.waypoint_zero]
        exact h
      · refine ⟨⟨j'.val - 1, by omega⟩, ?_⟩
        have h := s.waypoint_comp_cyclicShift hn π ⟨j'.val - 1, by omega⟩
        dsimp only at h ⊢
        rwa [show j'.val - 1 + 1 = j'.val by omega] at h
  rw [waypoint_after_comp_cyclicShift hn s π u]
  constructor
  · intro h j'
    obtain ⟨j, hj⟩ := hshift_back j'
    have hle := h j
    rw [hj, det2_sub_right, det2_sub_right] at hle
    linarith
  · intro h j
    obtain ⟨j', hj'⟩ := hshift_all j
    rw [hj', det2_sub_right, det2_sub_right]
    linarith [h j']

lemma exposed_dir_comp_cyclicShift_pow {n : ℕ} (hn : 0 < n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (u : Fin n) (b : Plane) (r : ℕ) :
    (∀ j : Fin (n + 1),
      det2 b (s.waypoint (π * (cyclicShift n) ^ r)
        (((π * (cyclicShift n) ^ r).symm u).val + 1)) ≤
        det2 b (s.waypoint (π * (cyclicShift n) ^ r) j.val)) ↔
    (∀ j : Fin (n + 1),
      det2 b (s.waypoint π ((π.symm u).val + 1)) ≤ det2 b (s.waypoint π j.val)) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, exposed_dir_comp_cyclicShift hn s (π * (cyclicShift n) ^ m) u b, ih]

/-- Rotating `(α, β)` by `i₀ : Fin k` shifts `assemblePerm W α β` by a power of `cyclicShift n`. -/
lemma assemblePerm_shift {n k : ℕ} [NeZero k] {C : Finset (Fin n)} (W : TaggedWords C k)
    (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    ∃ r : ℕ,
      W.assemblePerm ((TaggedWords.shiftPerm k i₀).trans α) (β * TaggedWords.shiftPerm k i₀) =
        W.assemblePerm α β * (cyclicShift n) ^ r := by
  -- Split `List.ofFn (W.blockList α β)` at `i₀.val` into `B₁ ++ B₂`.
  let B := List.ofFn (W.blockList α β)
  let L₁ := (B.take i₀.val).flatten
  let L₂ := (B.drop i₀.val).flatten
  have hB : W.assembledList α β = L₁ ++ L₂ := by
    unfold TaggedWords.assembledList L₁ L₂ B
    rw [← List.flatten_append, List.take_append_drop]
  have hrot : W.assembledList ((TaggedWords.shiftPerm k i₀).trans α)
      (β * TaggedWords.shiftPerm k i₀) = L₂ ++ L₁ := by
    unfold TaggedWords.assembledList L₁ L₂ B
    rw [← List.flatten_append]
    congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_ofFn, List.length_append, List.length_drop, List.length_take]
      omega
    · intro j hj₁ hj₂
      simp only [List.length_ofFn] at hj₁
      simp only [List.getElem_ofFn, TaggedWords.blockList, Equiv.trans_apply,
        Equiv.Perm.mul_apply, TaggedWords.shiftPerm_apply]
      have hj_lt_k : j < k := hj₁
      have hlen_drop : ((List.ofFn (W.blockList α β)).drop i₀.val).length = k - i₀.val := by
        simp
      by_cases hlt : j < k - i₀.val
      · rw [List.getElem_append_left (by omega), List.getElem_drop, List.getElem_ofFn]
        have hi₀j : i₀.val + j < k := by have := i₀.isLt; omega
        have hadd : (⟨j, hj_lt_k⟩ + i₀ : Fin k).val = i₀.val + j := by
          rw [Fin.val_add, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]; omega
        have heq : (⟨j, hj_lt_k⟩ + i₀ : Fin k) = ⟨i₀.val + j, hi₀j⟩ := Fin.ext hadd
        rw [heq]; rfl
      · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_ofFn]
        have hlt_sub : j - (k - i₀.val) < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj_lt_k
        have hadd : (⟨j, hj_lt_k⟩ + i₀ : Fin k).val = j - (k - i₀.val) := by
          rw [Fin.val_add]
          have : j + i₀.val = k + (j - (k - i₀.val)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub]
        have heq : (⟨j, hj_lt_k⟩ + i₀ : Fin k) = ⟨j - (k - i₀.val), hlt_sub⟩ := Fin.ext hadd
        rw [heq]
        have hidx_eq : (⟨j - (k - i₀.val), hlt_sub⟩ : Fin k) =
            ⟨j - ((List.ofFn (W.blockList α β)).drop i₀.val).length,
              by rw [hlen_drop]; exact hlt_sub⟩ :=
          Fin.ext (by simp only [hlen_drop])
        rw [hidx_eq]; rfl
  refine ⟨L₁.length, ?_⟩
  have hlen : L₁.length + L₂.length = n := by
    have := W.length_assembledList α β
    rw [hB, List.length_append] at this
    exact this
  by_cases hn0 : n = 0
  · subst hn0; exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn0⟩
    have hpow : ∀ (m : ℕ) (x : Fin n), ((cyclicShift n) ^ m) x = x + Fin.ofNat n m := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ d ihd =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply, ihd]
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
          Nat.add_assoc]
    ext j
    simp only [TaggedWords.assemblePerm_apply, Equiv.Perm.mul_apply, hpow]
    simp only [hrot, hB]
    by_cases hj : j.val < L₂.length
    · have hL1_lt : L₁.length < n := by omega
      have hidx : (j + Fin.ofNat n L₁.length).val = j.val + L₁.length := by
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hL1_lt, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_append_left hj]
      simp only [hidx]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel]
    · have hidx : (j + Fin.ofNat n L₁.length).val = j.val - L₂.length := by
        rw [Fin.val_add, Fin.val_ofNat]
        by_cases hfull : L₁.length = n
        · have hL2 : L₂.length = 0 := by omega
          rw [hfull, Nat.mod_self, add_zero, Nat.mod_eq_of_lt j.isLt, hL2, Nat.sub_zero]
        · have hL1_lt : L₁.length < n := by omega
          rw [Nat.mod_eq_of_lt hL1_lt]
          have : j.val + L₁.length = n + (j.val - L₂.length) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [hidx]
      rw [List.getElem_append_left (by omega)]

/-- `IsExposedAfterHi` is invariant under rotating `(α, β)` by `i₀`. -/
lemma isExposedAfterHi_shift {n k : ℕ} [NeZero k] (hn : 0 < n) {C : Finset (Fin n)}
    (W : TaggedWords C k) (s : StepList n) (u v : Fin n) (b₀ b₁ : Plane)
    (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    IsExposedAfterHi s (W.assemblePerm ((TaggedWords.shiftPerm k i₀).trans α)
        (β * TaggedWords.shiftPerm k i₀)) u v b₀ b₁ ↔
      IsExposedAfterHi s (W.assemblePerm α β) u v b₀ b₁ := by
  obtain ⟨r, hr⟩ := assemblePerm_shift W α β i₀
  rw [hr]
  unfold IsExposedAfterHi
  constructor <;> rintro ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
  · exact ⟨α₀, α₁, h0, h1, hpos, hhalf,
      (exposed_dir_comp_cyclicShift_pow hn s _ u _ r).mp hmin⟩
  · exact ⟨α₀, α₁, h0, h1, hpos, hhalf,
      (exposed_dir_comp_cyclicShift_pow hn s _ u _ r).mpr hmin⟩

/-- `IsExposedAfterLo` is invariant under rotating `(α, β)` by `i₀`. -/
lemma isExposedAfterLo_shift {n k : ℕ} [NeZero k] (hn : 0 < n) {C : Finset (Fin n)}
    (W : TaggedWords C k) (s : StepList n) (u v : Fin n) (b₀ b₁ : Plane)
    (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k)) (i₀ : Fin k) :
    IsExposedAfterLo s (W.assemblePerm ((TaggedWords.shiftPerm k i₀).trans α)
        (β * TaggedWords.shiftPerm k i₀)) u v b₀ b₁ ↔
      IsExposedAfterLo s (W.assemblePerm α β) u v b₀ b₁ := by
  obtain ⟨r, hr⟩ := assemblePerm_shift W α β i₀
  rw [hr]
  unfold IsExposedAfterLo
  constructor <;> rintro ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
  · exact ⟨α₀, α₁, h0, h1, hpos, hhalf,
      (exposed_dir_comp_cyclicShift_pow hn s _ u _ r).mp hmin⟩
  · exact ⟨α₀, α₁, h0, h1, hpos, hhalf,
      (exposed_dir_comp_cyclicShift_pow hn s _ u _ r).mpr hmin⟩

/-- Waypoint of `assemblePerm W α β` at any prefix length `m ≤ n` equals the `listDisp` of the
first `m` elements of `assembledList W α β`. -/
lemma waypoint_assemblePerm_eq_listDisp {n k : ℕ} {C : Finset (Fin n)} (W : TaggedWords C k)
    (s : StepList n) (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k))
    {m : ℕ} (hm : m ≤ n) :
    s.waypoint (W.assemblePerm α β) m =
      TaggedWords.listDisp s ((W.assembledList α β).take m) := by
  induction m with
  | zero => simp [StepList.waypoint_zero]
  | succ j ih =>
    have hj : j < n := by omega
    have hlt : j < (W.assembledList α β).length := by rw [W.length_assembledList]; exact hj
    rw [show j + 1 = (⟨j, hj⟩ : Fin n).val + 1 from rfl, s.waypoint_succ, ih (by omega),
      List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      TaggedWords.listDisp_append, TaggedWords.listDisp_cons, TaggedWords.listDisp_nil, add_zero]
    rfl

/-- For a list split as `L₁ ++ L₂`, the waypoint at `L₁.length` equals `listDisp s L₁`. -/
lemma waypoint_assemblePerm_of_prefix {n k : ℕ} {C : Finset (Fin n)} (W : TaggedWords C k)
    (s : StepList n) (α : Fin k ≃ {x : Fin n // x ∈ C}) (β : Equiv.Perm (Fin k))
    (L₁ L₂ : List (Fin n)) (hsplit : W.assembledList α β = L₁ ++ L₂) :
    ∃ m : Fin (n + 1), s.waypoint (W.assemblePerm α β) m.val = TaggedWords.listDisp s L₁ := by
  have hm : L₁.length ≤ n := by
    have := W.length_assembledList α β
    rw [hsplit, List.length_append] at this; omega
  refine ⟨⟨L₁.length, by omega⟩, ?_⟩
  rw [waypoint_assemblePerm_eq_listDisp W s α β hm, hsplit, List.take_left]

/-- Every residual prefix sum of the `K` blocks `(c_r + w_r)` (starting from `start`) is realized
as `s.waypoint π m - s.steps u` for an actual waypoint `m : Fin (n + 1)` of `π`,
for both `CaptureSide.left` (`start = s.steps v`) and `CaptureSide.right`
(`start = s.steps v + W.wordDisp s t₁`). -/
lemma exists_waypoint_residual_prefix {n k K : ℕ} [NeZero k] (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (πc πw : Equiv.Perm (Fin K)) (j : Fin (K + 1)) :
    let α := TaggedWords.unpinCore hK u v huv eC πc
    let β := TaggedWords.unpinTag hK t₀ t₁ ht side eT πw
    let start : Plane := match side with
      | .left => s.steps v.val
      | .right => s.steps v.val + W.wordDisp s t₁
    ∃ m : Fin (n + 1),
      s.waypoint (W.assemblePerm α β) m.val - s.steps u.val =
        start + ∑ r : Fin K with r.val < j.val,
          (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val) := by
  intro α β start
  have hpin := TaggedWords.isPinnedAt_zero_unpin hK u v huv t₀ t₁ ht side eC eT πc πw
  have h1val : (1 : Fin k).val = 1 := by
    change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
  have h01 : ((0 : Fin k) + 1).val = 1 := by rw [zero_add, h1val]
  have hα0 : α ⟨0, by omega⟩ = u := hpin.1
  have hα1 : α ⟨1, by omega⟩ = v := by
    have : (⟨1, by omega⟩ : Fin k) = 0 + 1 := Fin.ext h01.symm
    rw [this]; exact hpin.2.1
  have hβ0 : β ⟨0, by omega⟩ = t₀ := hpin.2.2.1
  have hα_res : ∀ r : Fin K, α ⟨r.val + 2, by omega⟩ = (eC (πc r)).val := fun r => by
    simp only [α, TaggedWords.unpinCore, Equiv.ofBijective_apply]
    have h0 : r.val + 2 ≠ 0 := by omega
    have h1 : r.val + 2 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  -- Helper: `listDisp` of the first `d` blocks equals the sum of block displacements.
  have hdisp_take : ∀ d : ℕ, d ≤ k →
      TaggedWords.listDisp s ((List.ofFn (W.blockList α β)).take d).flatten =
        ∑ i : Fin k with i.val < d, (s.steps (α i).val + W.wordDisp s (β i)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hdlt : d < (List.ofFn (W.blockList α β)).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hdlt, Option.toList_some,
        List.flatten_append, TaggedWords.listDisp_append, ih (by omega)]
      simp only [List.getElem_ofFn, List.flatten_cons, List.flatten_nil, List.append_nil,
        TaggedWords.blockList, TaggedWords.listDisp_cons, TaggedWords.wordDisp]
      have hfilt : (Finset.univ.filter fun i : Fin k => i.val < d + 1) =
          insert ⟨d, by omega⟩ (Finset.univ.filter fun i : Fin k => i.val < d) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  cases side
  · -- Left capture: take first `j.val + 1` blocks plus `[α (j.val + 1)]`.
    have hβ_res : ∀ r : Fin K, β ⟨r.val + 1, by omega⟩ = (eT (πw r)).val := fun r => by
      simp only [β, TaggedWords.unpinTag, Equiv.ofBijective_apply]
      have h0 : r.val + 1 ≠ 0 := by omega
      have hl : r.val + 1 ≠ k - 1 := by omega
      simp only [h0, hl, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    let B := List.ofFn (W.blockList α β)
    have hj1lt : j.val + 1 < B.length := by simp [B]; omega
    let L₁ := (B.take (j.val + 1)).flatten ++ [(α ⟨j.val + 1, by omega⟩).val]
    let L₂ := W.words (β ⟨j.val + 1, by omega⟩) ++ (B.drop (j.val + 2)).flatten
    have hsplit : W.assembledList α β = L₁ ++ L₂ := by
      unfold TaggedWords.assembledList L₁ L₂ B
      have hdrop : (List.ofFn (W.blockList α β)).drop (j.val + 1) =
          W.blockList α β ⟨j.val + 1, by omega⟩ ::
            (List.ofFn (W.blockList α β)).drop (j.val + 2) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_ofFn]
      calc (List.ofFn (W.blockList α β)).flatten
          = ((List.ofFn (W.blockList α β)).take (j.val + 1) ++
              (List.ofFn (W.blockList α β)).drop (j.val + 1)).flatten := by
            rw [List.take_append_drop]
        _ = ((List.ofFn (W.blockList α β)).take (j.val + 1)).flatten ++
              (W.blockList α β ⟨j.val + 1, by omega⟩ ++
                ((List.ofFn (W.blockList α β)).drop (j.val + 2)).flatten) := by
            rw [List.flatten_append, hdrop, List.flatten_cons]
        _ = _ := by
            simp [TaggedWords.blockList, List.append_assoc]
    obtain ⟨m, hm⟩ := waypoint_assemblePerm_of_prefix W s α β L₁ L₂ hsplit
    refine ⟨m, ?_⟩
    rw [hm]
    simp only [L₁, TaggedWords.listDisp_append, TaggedWords.listDisp_cons,
      TaggedWords.listDisp_nil, add_zero, start]
    -- Show `∑_{i < j+1} (s(α i) + W(β i)) + s(α(j+1)) - s(u) = s(v) + ∑_{r < j} ...`.
    have hsum_d : ∀ (d : ℕ) (hd : d ≤ K),
        (∑ i : Fin k with i.val < d + 1, (s.steps (α i).val + W.wordDisp s (β i))) +
          s.steps (α ⟨d + 1, by omega⟩).val =
        s.steps u.val + s.steps v.val +
          ∑ r : Fin K with r.val < d,
            (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val) := by
      intro d hd
      induction d with
      | zero =>
        have hfilt : (Finset.univ.filter fun i : Fin k => i.val < 1) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton, hα0, hβ0, W.wordDisp_of_empty s ht₀, add_zero, hα1]
        simp
      | succ d ih =>
        have hfilt_k : (Finset.univ.filter fun i : Fin k => i.val < d + 2) =
            insert ⟨d + 1, by omega⟩ (Finset.univ.filter fun i : Fin k => i.val < d + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        have hfilt_K : (Finset.univ.filter fun r : Fin K => r.val < d + 1) =
            insert ⟨d, by omega⟩ (Finset.univ.filter fun r : Fin K => r.val < d) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        rw [hfilt_k, Finset.sum_insert (by simp), hfilt_K, Finset.sum_insert (by simp)]
        have hih := ih (by omega)
        have hαd := hα_res ⟨d, by omega⟩
        have hβd := hβ_res ⟨d, by omega⟩
        simp only at hαd hβd
        rw [hαd, hβd]
        have hstep := congrArg (· + (s.steps (eC (πc ⟨d, by omega⟩)).val.val +
          W.wordDisp s (eT (πw ⟨d, by omega⟩)).val)) hih
        abel_nf at hstep ⊢
        exact hstep
    rw [hdisp_take (j.val + 1) (by omega), hsum_d j.val (Nat.lt_succ_iff.mp j.isLt)]; abel
  · -- Right capture: take first `j.val + 2` blocks.
    have hβ1 : β ⟨1, by omega⟩ = t₁ := by
      have : (⟨1, by omega⟩ : Fin k) = 0 + 1 := Fin.ext h01.symm
      rw [this]; exact hpin.2.2.2
    have hβ_res : ∀ r : Fin K, β ⟨r.val + 2, by omega⟩ = (eT (πw r)).val := fun r => by
      simp only [β, TaggedWords.unpinTag, Equiv.ofBijective_apply]
      have h0 : r.val + 2 ≠ 0 := by omega
      have h1 : r.val + 2 ≠ 1 := by omega
      simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    let B := List.ofFn (W.blockList α β)
    let L₁ := (B.take (j.val + 2)).flatten
    let L₂ := (B.drop (j.val + 2)).flatten
    have hsplit : W.assembledList α β = L₁ ++ L₂ := by
      unfold TaggedWords.assembledList L₁ L₂ B
      rw [← List.flatten_append, List.take_append_drop]
    obtain ⟨m, hm⟩ := waypoint_assemblePerm_of_prefix W s α β L₁ L₂ hsplit
    refine ⟨m, ?_⟩
    rw [hm]
    simp only [L₁, B, hdisp_take (j.val + 2) (by omega), start]
    have hsum_d : ∀ (d : ℕ) (hd : d ≤ K),
        (∑ i : Fin k with i.val < d + 2, (s.steps (α i).val + W.wordDisp s (β i))) =
        s.steps u.val + (s.steps v.val + W.wordDisp s t₁) +
          ∑ r : Fin K with r.val < d,
            (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val) := by
      intro d hd
      induction d with
      | zero =>
        have hfilt : (Finset.univ.filter fun i : Fin k => i.val < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
          hα0, hβ0, W.wordDisp_of_empty s ht₀, add_zero, hα1, hβ1]
        simp
      | succ d ih =>
        have hfilt_k : (Finset.univ.filter fun i : Fin k => i.val < d + 3) =
            insert ⟨d + 2, by omega⟩ (Finset.univ.filter fun i : Fin k => i.val < d + 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        have hfilt_K : (Finset.univ.filter fun r : Fin K => r.val < d + 1) =
            insert ⟨d, by omega⟩ (Finset.univ.filter fun r : Fin K => r.val < d) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        rw [hfilt_k, Finset.sum_insert (by simp), hfilt_K, Finset.sum_insert (by simp),
          ih (by omega)]
        have hαd := hα_res ⟨d, by omega⟩
        have hβd := hβ_res ⟨d, by omega⟩
        simp only at hαd hβd
        rw [hαd, hβd]
        abel
    rw [hsum_d j.val (Nat.lt_succ_iff.mp j.isLt)]
    abel

/-- Total residual displacement identity: the sum of all `K` residual core and word vectors
equals `-(s.steps u + s.steps v + W.wordDisp s t₁)`. -/
lemma sum_residual_eq_neg_pinned {n k K : ℕ} [NeZero k] (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁}) :
    (∑ r : Fin K, (s.steps (eC r).val.val + W.wordDisp s (eT r).val)) =
      -(s.steps u.val + s.steps v.val + W.wordDisp s t₁) := by
  -- Use `s.waypoint π n = 0` for `π = assemblePerm W (unpinCore ... 1) (unpinTag ... 1)`!
  let α := TaggedWords.unpinCore hK u v huv eC 1
  let β := TaggedWords.unpinTag hK t₀ t₁ ht side eT 1
  have hsum_all : TaggedWords.listDisp s (W.assembledList α β) = 0 := by
    have h := waypoint_assemblePerm_eq_listDisp W s α β le_rfl
    rw [s.waypoint_self, List.take_of_length_le (by rw [W.length_assembledList])] at h
    exact h.symm
  have hdisp_all :
      TaggedWords.listDisp s (W.assembledList α β) =
        ∑ i : Fin k, (s.steps (α i).val + W.wordDisp s (β i)) := by
    have htake : ∀ d : ℕ, d ≤ k →
        TaggedWords.listDisp s ((List.ofFn (W.blockList α β)).take d).flatten =
          ∑ i : Fin k with i.val < d, (s.steps (α i).val + W.wordDisp s (β i)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hdlt : d < (List.ofFn (W.blockList α β)).length := by simp; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hdlt, Option.toList_some,
          List.flatten_append, TaggedWords.listDisp_append, ih (by omega)]
        simp only [List.getElem_ofFn, List.flatten_cons, List.flatten_nil, List.append_nil,
          TaggedWords.blockList, TaggedWords.listDisp_cons, TaggedWords.wordDisp]
        have hfilt : (Finset.univ.filter fun i : Fin k => i.val < d + 1) =
            insert ⟨d, by omega⟩ (Finset.univ.filter fun i : Fin k => i.val < d) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    have hk := htake k le_rfl
    rw [List.take_of_length_le (by simp)] at hk
    have hfilt : (Finset.univ.filter fun i : Fin k => i.val < k) = Finset.univ := by
      ext i; simp
    rw [hfilt] at hk
    exact hk
  rw [hdisp_all, Finset.sum_add_distrib] at hsum_all
  -- Split `∑ i : Fin k, s.steps (α i)` into `u, v` + `eC`.
  have hcore : (∑ i : Fin k, s.steps (α i).val) =
      s.steps u.val + s.steps v.val + ∑ r : Fin K, s.steps (eC r).val.val := by
    rw [Equiv.sum_comp α (fun x => s.steps x.val)]
    have hpart : (Finset.univ : Finset {x : Fin n // x ∈ C}) =
        insert u (insert v (Finset.univ.filter fun x => x ≠ u ∧ x ≠ v)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    rw [hpart, Finset.sum_insert (by simp [huv]), Finset.sum_insert (by simp)]
    have hsub : (∑ x ∈ Finset.univ.filter (fun x : {y : Fin n // y ∈ C} => x ≠ u ∧ x ≠ v),
        s.steps x.val) = ∑ r : Fin K, s.steps (eC r).val.val := by
      refine (Finset.sum_bij (fun r _ => (eC r).val) (fun r _ => by simp [(eC r).property])
        (fun r₁ _ r₂ _ h => eC.injective (Subtype.ext h))
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨eC.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)).symm
    rw [hsub]; abel
  -- Split `∑ i : Fin k, W.wordDisp s (β i)` into `t₀, t₁` + `eT`.
  have hword : (∑ i : Fin k, W.wordDisp s (β i)) =
      W.wordDisp s t₁ + ∑ r : Fin K, W.wordDisp s (eT r).val := by
    rw [Equiv.sum_comp β (W.wordDisp s)]
    have hpart : (Finset.univ : Finset (Fin k)) =
        insert t₀ (insert t₁ (Finset.univ.filter fun t => t ≠ t₀ ∧ t ≠ t₁)) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    rw [hpart, Finset.sum_insert (by simp [ht]), Finset.sum_insert (by simp),
      W.wordDisp_of_empty s ht₀, zero_add]
    have hsub : (∑ t ∈ Finset.univ.filter (fun t : Fin k => t ≠ t₀ ∧ t ≠ t₁),
        W.wordDisp s t) = ∑ r : Fin K, W.wordDisp s (eT r).val := by
      refine (Finset.sum_bij (fun r _ => (eT r).val) (fun r _ => by simp [(eT r).property])
        (fun r₁ _ r₂ _ h => eT.injective (Subtype.ext h))
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨eT.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)).symm
    rw [hsub]
  rw [hcore, hword] at hsum_all
  rw [Finset.sum_add_distrib]
  exact eq_neg_of_add_eq_zero_left (by
    calc (∑ r : Fin K, s.steps (eC r).val.val) + (∑ r : Fin K, W.wordDisp s (eT r).val) +
          (s.steps u.val + s.steps v.val + W.wordDisp s t₁)
        = (s.steps u.val + s.steps v.val + ∑ r : Fin K, s.steps (eC r).val.val) +
          (W.wordDisp s t₁ + ∑ r : Fin K, W.wordDisp s (eT r).val) := by abel
      _ = 0 := hsum_all)

/-- Normalized coordinate map `Φ(p) = (det2 b₀ p / a₀, det2 b₁ p / a₁)` relative to boundary rays
`b₀, b₁` and flank span `a_i = det2 b_i (v - u)`. -/
noncomputable def normCoord (b₀ b₁ u_vec v_vec : Plane) (p : Plane) : Plane :=
  (det2 b₀ p / det2 b₀ (v_vec - u_vec), det2 b₁ p / det2 b₁ (v_vec - u_vec))

/-- Upper-half linear coordinate transform `(x, y) ↦ (x, (x + y) / 2)`. -/
noncomputable def halfHiMap (p : Plane) : Plane :=
  (p.1, (p.1 + p.2) / 2)

/-- Lower-half linear coordinate transform `(x, y) ↦ (y, (x + y) / 2)`. -/
noncomputable def halfLoMap (p : Plane) : Plane :=
  (p.2, (p.1 + p.2) / 2)

lemma normCoord_add (b₀ b₁ u_vec v_vec p q : Plane) :
    normCoord b₀ b₁ u_vec v_vec (p + q) =
      normCoord b₀ b₁ u_vec v_vec p + normCoord b₀ b₁ u_vec v_vec q := by
  ext <;> simp [normCoord, det2_add_right, add_div]

lemma normCoord_neg (b₀ b₁ u_vec v_vec p : Plane) :
    normCoord b₀ b₁ u_vec v_vec (-p) = -normCoord b₀ b₁ u_vec v_vec p := by
  ext <;> simp [normCoord, det2_neg_right, neg_div]

lemma normCoord_smul (b₀ b₁ u_vec v_vec : Plane) (c : ℝ) (p : Plane) :
    normCoord b₀ b₁ u_vec v_vec (c • p) = c • normCoord b₀ b₁ u_vec v_vec p := by
  ext <;> simp [normCoord, det2_smul_right, mul_div_assoc]

lemma normCoord_sum {ι : Type*} (b₀ b₁ u_vec v_vec : Plane) (S : Finset ι) (f : ι → Plane) :
    normCoord b₀ b₁ u_vec v_vec (∑ i ∈ S, f i) =
      ∑ i ∈ S, normCoord b₀ b₁ u_vec v_vec (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext <;> simp [normCoord]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, normCoord_add, ih]

lemma halfHiMap_add (p q : Plane) : halfHiMap (p + q) = halfHiMap p + halfHiMap q := by
  ext
  · simp [halfHiMap]
  · simp [halfHiMap]; ring

lemma halfHiMap_sub (p q : Plane) : halfHiMap (p - q) = halfHiMap p - halfHiMap q := by
  ext
  · simp [halfHiMap]
  · simp [halfHiMap]; ring

lemma halfHiMap_smul (c : ℝ) (p : Plane) : halfHiMap (c • p) = c • halfHiMap p := by
  ext
  · simp [halfHiMap]
  · simp [halfHiMap]; ring

lemma halfHiMap_sum {ι : Type*} (S : Finset ι) (f : ι → Plane) :
    halfHiMap (∑ i ∈ S, f i) = ∑ i ∈ S, halfHiMap (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext <;> simp [halfHiMap]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, halfHiMap_add, ih]

lemma halfLoMap_add (p q : Plane) : halfLoMap (p + q) = halfLoMap p + halfLoMap q := by
  ext
  · simp [halfLoMap]
  · simp [halfLoMap]; ring

lemma halfLoMap_sub (p q : Plane) : halfLoMap (p - q) = halfLoMap p - halfLoMap q := by
  ext
  · simp [halfLoMap]
  · simp [halfLoMap]; ring

lemma halfLoMap_smul (c : ℝ) (p : Plane) : halfLoMap (c • p) = c • halfLoMap p := by
  ext
  · simp [halfLoMap]
  · simp [halfLoMap]; ring

lemma halfLoMap_sum {ι : Type*} (S : Finset ι) (f : ι → Plane) :
    halfLoMap (∑ i ∈ S, f i) = ∑ i ∈ S, halfLoMap (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext <;> simp [halfLoMap]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, halfLoMap_add, ih]

/-- **Exposure implies centered-bridge persistence (upper half `θ ∈ [1/2, 1]`)**:
if the corner `(u, v)` is exposed in the `b₀`-half of `cone(b₀, b₁)` and the pinned neighboring word
`W t₁` is captured (`-W t₁ = λ • u + μ • v` with `λ, μ ∈ [0, 1]`), then the centered, negated
residual bridge in `halfHiMap ∘ normCoord` coordinates satisfies `bridgePersistEvent` (`B₀ = 2`). -/
theorem isExposedAfterHi_implies_bridgePersistEvent {n k K : ℕ} [NeZero k] (hK : K + 2 = k)
    (hKpos : 1 ≤ K) {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane)
    (hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
    (hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
    (ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
    (ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
    (lam mu : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
    (πc πw : Equiv.Perm (Fin K))
    (hexp : IsExposedAfterHi s
      (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC πc)
        (TaggedWords.unpinTag hK t₀ t₁ ht side eT πw))
      u.val v.val b₀ b₁) :
    let Φ := normCoord b₀ b₁ (s.steps u.val) (s.steps v.val)
    bridgePersistEvent
      (fun r : Fin K => halfHiMap (-Φ (s.steps (eC r).val.val)))
      (fun r : Fin K => halfHiMap (-Φ (W.wordDisp s (eT r).val)))
      2 πc πw := by
  intro Φ
  set a₀ : ℝ := det2 b₀ (s.steps v.val - s.steps u.val)
  set a₁ : ℝ := det2 b₁ (s.steps v.val - s.steps u.val)
  rcases hexp with ⟨α₀, α₁, hα₀, hα₁, hαpos, hhalf, hmin⟩
  set S : ℝ := α₀ * a₀ + α₁ * a₁
  have hS_pos : 0 < S := by
    by_cases h0 : 0 < α₀
    · have : 0 < α₀ * a₀ := mul_pos h0 ha₀
      have : 0 ≤ α₁ * a₁ := mul_nonneg hα₁ ha₁.le
      linarith
    · have h1 : 0 < α₁ := by linarith
      have : 0 < α₁ * a₁ := mul_pos h1 ha₁
      have : 0 ≤ α₀ * a₀ := mul_nonneg hα₀ ha₀.le
      linarith
  set θ : ℝ := α₀ * a₀ / S
  have hθ_ge_half : (1 / 2 : ℝ) ≤ θ := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by norm_num) hS_pos]
    dsimp only [S]; linarith
  have hθ_le_one : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hS_pos]
    have : 0 ≤ α₁ * a₁ := mul_nonneg hα₁ ha₁.le
    dsimp only [S]; linarith
  set θ' : ℝ := 2 * θ - 1
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- Key identity: `proj2D θ' (halfHiMap p) = proj2D θ p` and `proj2D θ (Φ p) = det2 b p / S`.
  have hproj_hi : ∀ p : Plane, proj2D θ' (halfHiMap p) = proj2D θ p := fun p => by
    simp only [proj2D, halfHiMap, θ']; ring
  have hproj_Φ : ∀ p : Plane, proj2D θ (Φ p) = det2 (α₀ • b₀ + α₁ • b₁) p / S := fun p => by
    have h1mθ : 1 - θ = α₁ * a₁ / S := by
      dsimp only [θ]; rw [one_sub_div hS_pos.ne']; dsimp only [S]; ring_nf
    simp only [proj2D, Φ, normCoord, det2_add_left, det2_smul_left]
    rw [h1mθ]
    change α₀ * a₀ / S * (det2 b₀ p / a₀) + α₁ * a₁ / S * (det2 b₁ p / a₁) = _
    field_simp [hS_pos.ne', ha₀.ne', ha₁.ne']
  -- Normalized bounds on `u`, `v`, `start`, and `U`.
  have hXu : -1 ≤ (Φ (s.steps u.val)).1 ∧ (Φ (s.steps u.val)).1 ≤ 0 := by
    simp only [Φ, normCoord]
    constructor
    · rw [le_div_iff₀ ha₀, neg_one_mul]
      have ha₀_eq : a₀ = det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := det2_sub_right _ _ _
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg hu₀ ha₀.le
  have hYu : -1 ≤ (Φ (s.steps u.val)).2 ∧ (Φ (s.steps u.val)).2 ≤ 0 := by
    simp only [Φ, normCoord]
    constructor
    · rw [le_div_iff₀ ha₁, neg_one_mul]
      have ha₁_eq : a₁ = det2 b₁ (s.steps v.val) - det2 b₁ (s.steps u.val) := det2_sub_right _ _ _
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg hu₁ ha₁.le
  have hXv : 0 ≤ (Φ (s.steps v.val)).1 ∧ (Φ (s.steps v.val)).1 ≤ 1 := by
    simp only [Φ, normCoord]
    constructor
    · exact div_nonneg hv₀ ha₀.le
    · rw [div_le_one ha₀]
      have ha₀_eq : a₀ = det2 b₀ (s.steps v.val) - det2 b₀ (s.steps u.val) := det2_sub_right _ _ _
      linarith
  have hYv : 0 ≤ (Φ (s.steps v.val)).2 ∧ (Φ (s.steps v.val)).2 ≤ 1 := by
    simp only [Φ, normCoord]
    constructor
    · exact div_nonneg hv₁ ha₁.le
    · rw [div_le_one ha₁]
      have ha₁_eq : a₁ = det2 b₁ (s.steps v.val) - det2 b₁ (s.steps u.val) := det2_sub_right _ _ _
      linarith
  have hXdiff : (Φ (s.steps v.val)).1 - (Φ (s.steps u.val)).1 = 1 := by
    simp only [Φ, normCoord, ← sub_div, ← det2_sub_right]
    exact div_self ha₀.ne'
  have hYdiff : (Φ (s.steps v.val)).2 - (Φ (s.steps u.val)).2 = 1 := by
    simp only [Φ, normCoord, ← sub_div, ← det2_sub_right]
    exact div_self ha₁.ne'
  have hW_eq : W.wordDisp s t₁ = -(lam • s.steps u.val + mu • s.steps v.val) :=
    neg_eq_iff_eq_neg.mp hcap
  let start : Plane := match side with
    | .left => s.steps v.val
    | .right => s.steps v.val + W.wordDisp s t₁
  have hstart_le : (Φ start).1 ≤ 1 ∧ (Φ start).2 ≤ 1 := by
    cases side
    · exact ⟨hXv.2, hYv.2⟩
    · simp only [start, hW_eq, normCoord_add, normCoord_neg, normCoord_smul, Φ]
      constructor
      · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
        nlinarith [hXu.1, hXu.2, hXv.1, hXv.2, hXdiff]
      · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
        nlinarith [hYu.1, hYu.2, hYv.1, hYv.2, hYdiff]
  have hstart_proj : proj2D θ (Φ start) ≤ 1 := by
    simp only [proj2D]
    have hθ0 : 0 ≤ θ := by linarith
    have h1mθ : 0 ≤ 1 - θ := by linarith
    nlinarith [hstart_le.1, hstart_le.2]
  -- Total residual displacement `U = -(u + v + W t₁)` has `|X(U)| ≤ 1, |Y(U)| ≤ 1`.
  let U : Plane := -(s.steps u.val + s.steps v.val + W.wordDisp s t₁)
  have hU_eq : U = (lam - 1) • s.steps u.val + (mu - 1) • s.steps v.val := by
    simp only [U, hW_eq]
    ext <;> simp <;> ring
  have hU_le : (Φ U).1 ≤ 1 ∧ (Φ U).2 ≤ 1 := by
    rw [hU_eq]
    simp only [Φ, normCoord_add, normCoord_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · nlinarith [hXu.1, hXu.2, hXv.1, hXv.2]
    · nlinarith [hYu.1, hYu.2, hYv.1, hYv.2]
  have hU_proj : proj2D θ (Φ U) ≤ 1 := by
    simp only [proj2D]
    have hθ0 : 0 ≤ θ := by linarith
    have h1mθ : 0 ≤ 1 - θ := by linarith
    nlinarith [hU_le.1, hU_le.2]
  -- Now establish `bridgePersistEvent` at `θ'`.
  refine ⟨θ', hθ'_mem, fun j => ?_⟩
  let c_hi : Fin K → Plane := fun r => halfHiMap (-Φ (s.steps (eC r).val.val))
  let w_hi : Fin K → Plane := fun r => halfHiMap (-Φ (W.wordDisp s (eT r).val))
  -- Compute `empiricalMean c_hi w_hi = (K⁻¹) • halfHiMap (-Φ U)`.
  have hmean : empiricalMean c_hi w_hi = ((K : ℝ)⁻¹) • halfHiMap (-Φ U) := by
    unfold empiricalMean
    congr 1
    have hsum_c_w : ∑ r : Fin K, (c_hi r + w_hi r) =
        halfHiMap (-Φ (∑ r : Fin K, (s.steps (eC r).val.val + W.wordDisp s (eT r).val))) := by
      dsimp only [Φ]; rw [normCoord_sum, ← Finset.sum_neg_distrib, halfHiMap_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [c_hi, w_hi, Φ, ← halfHiMap_add, ← neg_add, ← normCoord_add]
    rw [hsum_c_w, sum_residual_eq_neg_pinned hK W s u v huv t₀ t₁ ht ht₀ side eC eT]
  -- Compute the `j`-th prefix sum of `centeredBlockVec c_hi w_hi πc πw`.
  have hpre : permPrefixSum (centeredBlockVec c_hi w_hi πc πw) 1 j.val =
      halfHiMap (-Φ (∑ r : Fin K with r.val < j.val,
        (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val))) -
      ((j.val : ℝ) / (K : ℝ)) • halfHiMap (-Φ U) := by
    unfold permPrefixSum centeredBlockVec
    simp only [Equiv.Perm.coe_one, id_eq, Finset.sum_sub_distrib, Finset.sum_const, hmean]
    have hcard : (Finset.univ.filter fun r : Fin K => r.val < j.val).card = j.val := by
      have hjle : j.val ≤ K := Nat.lt_succ_iff.mp j.isLt
      have hbij : (Finset.univ.filter fun r : Fin K => r.val < j.val).card =
          (Finset.univ : Finset (Fin j.val)).card := by
        refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by omega⟩, by simp, Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
    congr 1
    dsimp only [Φ]; rw [normCoord_sum, ← Finset.sum_neg_distrib, halfHiMap_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [c_hi, w_hi, Φ, ← halfHiMap_add, ← neg_add, ← normCoord_add]
  -- Obtain the actual waypoint `m` realizing this prefix sum.
  obtain ⟨m, hm⟩ := exists_waypoint_residual_prefix hK W s u v huv t₀ t₁ ht ht₀ side eC eT πc πw j
  -- Note `π 0 = u`, so `(π.symm u).val + 1 = 1` and `s.waypoint π 1 = s.steps u.val`.
  let α := TaggedWords.unpinCore hK u v huv eC πc
  let β := TaggedWords.unpinTag hK t₀ t₁ ht side eT πw
  let π := W.assemblePerm α β
  have hn_pos : 0 < n := by
    have := W.length_assembledList α β
    have hne : W.assembledList α β ≠ [] := by
      intro hemp
      have hmem := W.mem_assembledList α β u.val
      simp [hemp] at hmem
    have : 0 < (W.assembledList α β).length := List.length_pos_iff.mpr hne
    omega
  have hπ0 : π ⟨0, hn_pos⟩ = u.val := by
    simp only [π, TaggedWords.assemblePerm_apply, TaggedWords.assembledList]
    have hB0 : (List.ofFn (W.blockList α β)) =
        W.blockList α β ⟨0, by omega⟩ :: (List.ofFn (W.blockList α β)).drop 1 := by
      have h := List.take_append_drop 1 (List.ofFn (W.blockList α β))
      have htake1 : (List.ofFn (W.blockList α β)).take 1 = [W.blockList α β ⟨0, by omega⟩] := by
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_ofFn]
      rw [htake1, List.singleton_append] at h
      exact h.symm
    have hα0 : α ⟨0, by omega⟩ = u := by simp [α, TaggedWords.unpinCore]
    have hα0' : α 0 = u := by simpa using hα0
    have hflat : (List.ofFn (W.blockList α β)).flatten =
        u.val :: (W.words (β ⟨0, by omega⟩) ++ ((List.ofFn (W.blockList α β)).drop 1).flatten) := by
      conv_lhs => rw [hB0]
      simp [TaggedWords.blockList, hα0']
    simp [hflat]
  have hsymm_u : (π.symm u.val).val + 1 = 1 := by
    have : π.symm u.val = ⟨0, hn_pos⟩ := π.injective (by simp [hπ0])
    rw [this]
  have hwp1 : s.waypoint π ((π.symm u.val).val + 1) = s.steps u.val := by
    rw [hsymm_u, show (1 : ℕ) = (⟨0, hn_pos⟩ : Fin n).val + 1 from rfl,
      s.waypoint_succ, s.waypoint_zero, zero_add, hπ0]
  have hexp_m : 0 ≤ det2 (α₀ • b₀ + α₁ • b₁) (s.waypoint π m.val - s.steps u.val) := by
    rw [det2_sub_right, sub_nonneg, ← hwp1]
    exact hmin m
  have hexp_proj : 0 ≤ proj2D θ (Φ (s.waypoint π m.val - s.steps u.val)) := by
    rw [hproj_Φ]
    exact div_nonneg hexp_m hS_pos.le
  -- Bound the uncentered negated prefix sum by `proj2D θ (Φ start) ≤ 1`.
  have hsum_le : proj2D θ (-Φ (∑ r : Fin K with r.val < j.val,
      (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val))) ≤ 1 := by
    dsimp only [Φ] at hexp_proj ⊢; rw [hm, normCoord_add, proj2D_add] at hexp_proj
    have hneg : proj2D θ (-Φ (∑ r : Fin K with r.val < j.val,
        (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val))) =
        -proj2D θ (Φ (∑ r : Fin K with r.val < j.val,
          (s.steps (eC (πc r)).val.val + W.wordDisp s (eT (πw r)).val))) := by
      simp [proj2D]; ring
    dsimp only [Φ, start] at hstart_proj; cases side <;> (rw [hneg]; linarith)
  -- Bound the centering term `-(j / K) * proj2D θ (-Φ U) = (j / K) * proj2D θ (Φ U) ≤ 1`.
  have hcent_le : -((j.val : ℝ) / (K : ℝ)) * proj2D θ (-Φ U) ≤ 1 := by
    have hneg : proj2D θ (-Φ U) = -proj2D θ (Φ U) := by simp [proj2D]; ring
    rw [hneg, neg_mul, mul_neg, neg_neg]
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have hjK_nn : 0 ≤ (j.val : ℝ) / (K : ℝ) := by positivity
    have hjK_le : (j.val : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one hK_pos_r]
      exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    by_cases hU0 : 0 ≤ proj2D θ (Φ U)
    · calc (j.val : ℝ) / (K : ℝ) * proj2D θ (Φ U)
          ≤ 1 * 1 := mul_le_mul hjK_le hU_proj hU0 zero_le_one
        _ = 1 := one_mul 1
    · push Not at hU0
      have : (j.val : ℝ) / (K : ℝ) * proj2D θ (Φ U) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hjK_nn hU0.le
      linarith
  -- Combine both bounds!
  change proj2D θ' (permPrefixSum (centeredBlockVec c_hi w_hi πc πw) 1 j.val) ≤ 2
  rw [hpre, proj2D_sub, proj2D_smul, hproj_hi, hproj_hi]
  linarith

/-- **Exposure implies centered-bridge persistence (lower half `θ ∈ [0, 1/2]`)**:
symmetric to `isExposedAfterHi_implies_bridgePersistEvent`, using `halfLoMap ∘ normCoord`. -/
theorem isExposedAfterLo_implies_bridgePersistEvent {n k K : ℕ} [NeZero k] (hK : K + 2 = k)
    (hKpos : 1 ≤ K) {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane)
    (hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
    (hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
    (ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
    (ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
    (lam mu : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
    (πc πw : Equiv.Perm (Fin K))
    (hexp : IsExposedAfterLo s
      (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC πc)
        (TaggedWords.unpinTag hK t₀ t₁ ht side eT πw))
      u.val v.val b₀ b₁) :
    let Φ := normCoord b₀ b₁ (s.steps u.val) (s.steps v.val)
    bridgePersistEvent
      (fun r : Fin K => halfLoMap (-Φ (s.steps (eC r).val.val)))
      (fun r : Fin K => halfLoMap (-Φ (W.wordDisp s (eT r).val)))
      2 πc πw := by
  -- Swap `(b₀, b₁)` to reuse `isExposedAfterHi_implies_bridgePersistEvent`!
  have hexp_swap : IsExposedAfterHi s
      (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC πc)
        (TaggedWords.unpinTag hK t₀ t₁ ht side eT πw))
      u.val v.val b₁ b₀ := by
    rcases hexp with ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
    refine ⟨α₁, α₀, h1, h0, by linarith, hhalf, ?_⟩
    simpa [add_comm] using hmin
  have h := isExposedAfterHi_implies_bridgePersistEvent hK hKpos W s u v huv t₀ t₁ ht ht₀ side
    eC eT b₁ b₀ hu₁ hu₀ hv₁ hv₀ ha₁ ha₀ lam mu hlam0 hlam1 hmu0 hmu1 hcap πc πw hexp_swap
  have hmap : ∀ p : Plane,
      halfHiMap (-normCoord b₁ b₀ (s.steps u.val) (s.steps v.val) p) =
      halfLoMap (-normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) p) := fun p => by
    ext
    · simp [halfHiMap, halfLoMap, normCoord]
    · simp [halfHiMap, halfLoMap, normCoord]; ring
  dsimp only
  simp only [← hmap]
  exact h

end ProtectedCorner

/-! ### Section 4: Conditional `O((1 + log k)^4 / r)` exposure bound -/

namespace ProtectedCorner

/-- Conditional probability (over uniform `(πc, πw) : Equiv.Perm (Fin K) × Equiv.Perm (Fin K)`)
that the pinned walk is exposed after `u` in the `b₀`-half of `cone(b₀, b₁)`. -/
noncomputable def pinnedExposedHiProb {n k K : ℕ} (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane) : ℝ :=
  ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
      (fun p => IsExposedAfterHi s
        (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
          (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
        u.val v.val b₀ b₁)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2)

/-- Conditional probability that the pinned walk is exposed after `u` in the `b₁`-half. -/
noncomputable def pinnedExposedLoProb {n k K : ℕ} (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane) : ℝ :=
  ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
      (fun p => IsExposedAfterLo s
        (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
          (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
        u.val v.val b₀ b₁)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2)

/-- Conditional probability that the pinned walk is exposed after `u` in the full cone
`cone(b₀, b₁)`. -/
noncomputable def pinnedExposedProb {n k K : ℕ} (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane) : ℝ :=
  ((@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
      (fun p => IsExposedAfter s
        (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
          (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
        u.val b₀ b₁)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2)

lemma pinnedExposedProb_le_hi_add_lo {n k K : ℕ} (hK : K + 2 = k)
    {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
    (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
    (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (side : TaggedWords.CaptureSide)
    (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
    (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
    (b₀ b₁ : Plane) :
    pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
      pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ +
      pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := by
  classical
  unfold pinnedExposedProb pinnedExposedHiProb pinnedExposedLoProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub :
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
        (fun p => IsExposedAfter s
          (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
            (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
          u.val b₀ b₁)
        (Classical.decPred _) Finset.univ) ⊆
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
        (fun p => IsExposedAfterHi s
          (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
            (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
          u.val v.val b₀ b₁)
        (Classical.decPred _) Finset.univ) ∪
      (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
        (fun p => IsExposedAfterLo s
          (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
            (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
          u.val v.val b₀ b₁)
        (Classical.decPred _) Finset.univ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
    exact (isExposedAfter_iff_hi_or_lo s _ u.val v.val b₀ b₁).mp hp
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **Conditional half-interval bound on the `b₀`-half** (`O((1 + log k)^4 / r₀)`):
for any `c₀ > 0`, there exists `C_hi > 0` depending only on `c₀` such that whenever `K ≥ 1`,
the flank `u` lies in `C⁻` and `v` lies in `C⁺` (with `C⁻, C⁺` disjoint in `C`), `G₀` is a subset
of `r₀ ≥ 1` core labels in either `C⁻` (with `X ≤ -1/2`) or `C⁺` (with `X ≥ 1/2`), and the
opposite class has at least `c₀ K` residual labels (excluding `u, v`), we have
`pinnedExposedHiProb ≤ C_hi * (1 + Real.log k)^4 / r₀`, including `r₀ = 1`. -/
theorem pinnedExposedHiProb_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
      (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ C})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₀ : Finset {x : Fin n // x ∈ C}) (_hG₀_pos : 1 ≤ G₀.card)
      (_hG₀_sep :
        (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C_hi * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by
  obtain ⟨Ccb, hCcb_pos, hcb⟩ :=
    centered_bridge_persistence (B₀ := 2) (c₀ := c₀) (γ := 1 / 4)
      (by norm_num) hc₀ (by norm_num)
  refine ⟨max 1 (2 * Ccb), by positivity, ?_⟩
  intro n k K _ hK hKpos C W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ hG₀_pos hG₀_sep
  have hk_ge_3 : 3 ≤ k := by omega
  have hlog_le : Real.log (K : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by exact_mod_cast hKpos) (by exact_mod_cast (by omega : K ≤ k))
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hKpos)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := le_trans hlogK_nn hlog_le
  have h1lk4 : 1 ≤ (1 + Real.log (k : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
  have h1lK4_le : (1 + Real.log (K : ℝ)) ^ 4 ≤ (1 + Real.log (k : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  -- Case 1: `G₀.card = 1` (rank one).
  by_cases hG1 : G₀.card = 1
  · have hprob1 : pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤ 1 := by
      unfold pinnedExposedHiProb
      have hden : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin K)) : ℝ) ^ 2) := by
        have : 0 < Fintype.card (Equiv.Perm (Fin K)) := Fintype.card_pos_iff.mpr ⟨1⟩
        positivity
      rw [div_le_one hden]
      have hcard_le : (@Finset.filter (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))
          (fun p => IsExposedAfterHi s
            (W.assemblePerm (TaggedWords.unpinCore hK u v huv eC p.1)
              (TaggedWords.unpinTag hK t₀ t₁ ht side eT p.2))
            u.val v.val b₀ b₁)
          (Classical.decPred _) Finset.univ).card ≤
          (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
        calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin K) × Equiv.Perm (Fin K))).card :=
              Finset.card_le_univ _
          _ = (Fintype.card (Equiv.Perm (Fin K))) ^ 2 := by
              rw [Finset.card_univ, Fintype.card_prod, sq]
      exact_mod_cast hcard_le
    have hC1 : (1 : ℝ) ≤ max 1 (2 * Ccb) := le_max_left _ _
    have hbound1 : (1 : ℝ) ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by
      rw [hG1]; push_cast; rw [div_one]; nlinarith
    exact le_trans hprob1 hbound1
  -- Case 2: `2 ≤ G₀.card`.
  have hG2 : 2 ≤ G₀.card := by omega
  let Φ := normCoord b₀ b₁ (s.steps u.val) (s.steps v.val)
  let c_hi : Fin K → Plane := fun r => halfHiMap (-Φ (s.steps (eC r).val.val))
  let w_hi : Fin K → Plane := fun r => halfHiMap (-Φ (W.wordDisp s (eT r).val))
  have hprob_le_bridge :
      pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        bridgePersistProb c_hi w_hi 2 := by
    unfold pinnedExposedHiProb bridgePersistProb
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact isExposedAfterHi_implies_bridgePersistEvent hK hKpos W s u v huv t₀ t₁ ht ht₀ side
        eC eT b₀ b₁ hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap p.1 p.2 hp
  -- Helper to map a subset `S ⊆ {x // x ≠ u ∧ x ≠ v}` into `Finset (Fin K)` via `eC.symm`.
  let embedRes (S : Finset {x : Fin n // x ∈ C}) : Finset (Fin K) :=
    Finset.univ.filter fun r => (eC r).val ∈ S
  have hcard_embed : ∀ (S : Finset {x : Fin n // x ∈ C}),
      u ∉ S → v ∉ S → (embedRes S).card = S.card := fun S huS hvS => by
    refine Finset.card_bij (fun r _ => (eC r).val)
      (fun r hr => by simpa [embedRes] using hr)
      (fun r₁ _ r₂ _ h => eC.injective (Subtype.ext h))
      (fun x hx => by
        have hne_u : x ≠ u := fun h => huS (h ▸ hx)
        have hne_v : x ≠ v := fun h => hvS (h ▸ hx)
        refine ⟨eC.symm ⟨x, hne_u, hne_v⟩, ?_, by simp⟩
        simp [embedRes, hx])
  -- Helper to bound `((S \ {u, v}).card)` when `S` is disjoint from `{v}` or `{u}`.
  rcases hG₀_sep with ⟨hGsub, hGprop⟩ | ⟨hGsub, hGprop⟩
  · -- `G₀ ⊆ Cminus`
    have hv_not_Cminus : v ∉ Cminus := Finset.disjoint_left.mp hdisj hv_mem
    have hv_not_G₀ : v ∉ G₀ := fun h => hv_not_Cminus (hGsub h)
    have hu_not_Cplus : u ∉ Cplus := Finset.disjoint_right.mp hdisj hu_mem
    let G_res := embedRes (G₀.erase u)
    let D_res := embedRes (Cplus.erase v)
    have hG_card : G_res.card = (G₀.erase u).card :=
      hcard_embed _ (Finset.notMem_erase u G₀) (fun h => hv_not_G₀ (Finset.erase_subset _ _ h))
    have hD_card : D_res.card = (Cplus.erase v).card :=
      hcard_embed _ (fun h => hu_not_Cplus (Finset.erase_subset _ _ h))
        (Finset.notMem_erase v Cplus)
    have hG_ge_half : (G₀.card : ℝ) / 2 ≤ (G_res.card : ℝ) := by
      rw [hG_card]
      have h1 : G₀.card - 1 ≤ (G₀.erase u).card := by
        have := Finset.pred_card_le_card_erase (s := G₀) (a := u)
        omega
      have h2 : (G₀.card : ℝ) / 2 ≤ ((G₀.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        linarith [show (2 : ℝ) ≤ G₀.card by exact_mod_cast hG2]
      exact le_trans h2 (by exact_mod_cast h1)
    have hG_pos : 1 ≤ G_res.card := by
      rw [hG_card]
      have := Finset.pred_card_le_card_erase (s := G₀) (a := u)
      omega
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < G₀.card)
    have hc₀_le_D : c₀ * (K : ℝ) ≤ (D_res.card : ℝ) := by
      rw [hD_card]; exact (hGprop g₀ hg₀).2
    have hGD_disj : Disjoint G_res D_res := by
      rw [Finset.disjoint_left]
      intro r hrG hrD
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hrG hrD
      exact Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ hrD)
        (hGsub (Finset.erase_subset _ _ hrG))
    have hsep : IsSeparatedCore c_hi G_res D_res (1 / 4) := by
      left
      intro i hi j hj
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hiG : (eC i).val ∈ G₀ := Finset.erase_subset _ _ hi
      have hjC : (eC j).val ∈ Cplus := Finset.erase_subset _ _ hj
      have hXi : (Φ (s.steps (eC i).val.val)).1 ≤ -(1 / 2) := (hGprop _ hiG).1
      have hYi : (Φ (s.steps (eC i).val.val)).2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ (hGsub hiG)).2 ha₁.le
      have hXj : 0 ≤ (Φ (s.steps (eC j).val.val)).1 :=
        div_nonneg (hCplus _ hjC).1 ha₀.le
      have hYj : 0 ≤ (Φ (s.steps (eC j).val.val)).2 :=
        div_nonneg (hCplus _ hjC).2 ha₁.le
      simp only [c_hi, halfHiMap, Prod.fst_neg, Prod.snd_neg]
      constructor <;> linarith
    have hcb_res := hcb hKpos c_hi w_hi G_res D_res hGD_disj hG_pos hc₀_le_D hsep
    have hG_pos_r : (0 : ℝ) < (G_res.card : ℝ) := Nat.cast_pos.mpr hG_pos
    have hG₀_pos_r : (0 : ℝ) < (G₀.card : ℝ) := Nat.cast_pos.mpr hG₀_pos
    calc pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
        ≤ bridgePersistProb c_hi w_hi 2 := hprob_le_bridge
      _ ≤ Ccb * (1 + Real.log (K : ℝ)) ^ 4 / (G_res.card : ℝ) := hcb_res
      _ ≤ Ccb * (1 + Real.log (k : ℝ)) ^ 4 / ((G₀.card : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1lK4_le hCcb_pos.le)
            (by positivity) hG_ge_half
      _ = (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by ring
      _ ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hG₀_pos_r.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- `G₀ ⊆ Cplus`
    have hu_not_Cplus : u ∉ Cplus := Finset.disjoint_right.mp hdisj hu_mem
    have hu_not_G₀ : u ∉ G₀ := fun h => hu_not_Cplus (hGsub h)
    have hv_not_Cminus : v ∉ Cminus := Finset.disjoint_left.mp hdisj hv_mem
    let G_res := embedRes (G₀.erase v)
    let D_res := embedRes (Cminus.erase u)
    have hG_card : G_res.card = (G₀.erase v).card :=
      hcard_embed _ (fun h => hu_not_G₀ (Finset.erase_subset _ _ h)) (Finset.notMem_erase v G₀)
    have hD_card : D_res.card = (Cminus.erase u).card :=
      hcard_embed _ (Finset.notMem_erase u Cminus)
        (fun h => hv_not_Cminus (Finset.erase_subset _ _ h))
    have hG_ge_half : (G₀.card : ℝ) / 2 ≤ (G_res.card : ℝ) := by
      rw [hG_card]
      have h1 : G₀.card - 1 ≤ (G₀.erase v).card := by
        have := Finset.pred_card_le_card_erase (s := G₀) (a := v)
        omega
      have h2 : (G₀.card : ℝ) / 2 ≤ ((G₀.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        linarith [show (2 : ℝ) ≤ G₀.card by exact_mod_cast hG2]
      exact le_trans h2 (by exact_mod_cast h1)
    have hG_pos : 1 ≤ G_res.card := by
      rw [hG_card]
      have := Finset.pred_card_le_card_erase (s := G₀) (a := v)
      omega
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < G₀.card)
    have hc₀_le_D : c₀ * (K : ℝ) ≤ (D_res.card : ℝ) := by
      rw [hD_card]; exact (hGprop g₀ hg₀).2
    have hGD_disj : Disjoint G_res D_res := by
      rw [Finset.disjoint_left]
      intro r hrG hrD
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hrG hrD
      exact Finset.disjoint_left.mp hdisj (hGsub (Finset.erase_subset _ _ hrG))
        (Finset.erase_subset _ _ hrD)
    have hsep : IsSeparatedCore c_hi G_res D_res (1 / 4) := by
      right
      intro i hi j hj
      simp only [G_res, D_res, embedRes, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hiG : (eC i).val ∈ G₀ := Finset.erase_subset _ _ hi
      have hjC : (eC j).val ∈ Cminus := Finset.erase_subset _ _ hj
      have hXi : (1 / 2 : ℝ) ≤ (Φ (s.steps (eC i).val.val)).1 := (hGprop _ hiG).1
      have hYi : 0 ≤ (Φ (s.steps (eC i).val.val)).2 :=
        div_nonneg (hCplus _ (hGsub hiG)).2 ha₁.le
      have hXj : (Φ (s.steps (eC j).val.val)).1 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ hjC).1 ha₀.le
      have hYj : (Φ (s.steps (eC j).val.val)).2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hCminus _ hjC).2 ha₁.le
      simp only [c_hi, halfHiMap, Prod.fst_neg, Prod.snd_neg]
      constructor <;> linarith
    have hcb_res := hcb hKpos c_hi w_hi G_res D_res hGD_disj hG_pos hc₀_le_D hsep
    have hG₀_pos_r : (0 : ℝ) < (G₀.card : ℝ) := Nat.cast_pos.mpr hG₀_pos
    calc pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
        ≤ bridgePersistProb c_hi w_hi 2 := hprob_le_bridge
      _ ≤ Ccb * (1 + Real.log (K : ℝ)) ^ 4 / (G_res.card : ℝ) := hcb_res
      _ ≤ Ccb * (1 + Real.log (k : ℝ)) ^ 4 / ((G₀.card : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1lK4_le hCcb_pos.le)
            (by positivity) hG_ge_half
      _ = (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by ring
      _ ≤ max 1 (2 * Ccb) * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hG₀_pos_r.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Conditional half-interval bound on the `b₁`-half** (`O((1 + log k)^4 / r₁)`):
symmetric to `pinnedExposedHiProb_le`, using `Y`-projections and `halfLoMap`. -/
theorem pinnedExposedLoProb_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {C : Finset (Fin n)} (W : TaggedWords C k) (s : StepList n)
      (u v : {x : Fin n // x ∈ C}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ C} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ C})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₁ : Finset {x : Fin n // x ∈ C}) (_hG₁_pos : 1 ≤ G₁.card)
      (_hG₁_sep :
        (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₁.card : ℝ) := by
  obtain ⟨C_hi, hC_hi_pos, hhi⟩ := pinnedExposedHiProb_le hc₀
  refine ⟨C_hi, hC_hi_pos, ?_⟩
  intro n k K _ hK hKpos C W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₁ hG₁_pos hG₁_sep
  have hswap_prob :
      pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ =
        pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₁ b₀ := by
    classical
    unfold pinnedExposedLoProb pinnedExposedHiProb
    congr 1
    refine congrArg Nat.cast (Finset.card_bij (fun p _ => p)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α₁, α₀, h1, h0, by linarith, hhalf, ?_⟩⟩
        simpa [add_comm] using hmin)
      (fun _ _ _ _ h => h)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨α₀, α₁, h0, h1, hpos, hhalf, hmin⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨α₁, α₀, h1, h0, by linarith, hhalf, ?_⟩⟩,
          rfl⟩
        simpa [add_comm] using hmin))
  rw [hswap_prob]
  have hCplus_swap : ∀ x ∈ Cplus, 0 ≤ det2 b₁ (s.steps x.val) ∧ 0 ≤ det2 b₀ (s.steps x.val) :=
    fun x hx => ⟨(hCplus x hx).2, (hCplus x hx).1⟩
  have hCminus_swap : ∀ x ∈ Cminus, det2 b₁ (s.steps x.val) ≤ 0 ∧ det2 b₀ (s.steps x.val) ≤ 0 :=
    fun x hx => ⟨(hCminus x hx).2, (hCminus x hx).1⟩
  have hG₁_swap :
      (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
        (normCoord b₁ b₀ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
        c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
      (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
        (1 / 2 : ℝ) ≤ (normCoord b₁ b₀ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
        c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)) := by
    rcases hG₁_sep with ⟨hsub, hprop⟩ | ⟨hsub, hprop⟩
    · left; refine ⟨hsub, fun g hg => ?_⟩
      simpa [normCoord] using hprop g hg
    · right; refine ⟨hsub, fun g hg => ?_⟩
      simpa [normCoord] using hprop g hg
  exact hhi hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₁ b₀
    hu₁ hu₀ hv₁ hv₀ ha₁ ha₀ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus_swap hCminus_swap G₁ hG₁_pos hG₁_swap

/-- **Combined full-cone conditional exposure bound** (`O((1 + log k)^4 * (1/r₀ + 1/r₁))`):
combining both halves of `cone(b₀, b₁)` yields the conditional bound ready for the pair-counting
argument over `r₀` and `r₁`. -/
theorem pinnedExposedProb_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k K : ℕ} [NeZero k] (hK : K + 2 = k) (_hKpos : 1 ≤ K)
      {Cset : Finset (Fin n)} (W : TaggedWords Cset k) (s : StepList n)
      (u v : {x : Fin n // x ∈ Cset}) (huv : u ≠ v)
      (t₀ t₁ : Fin k) (ht : t₀ ≠ t₁) (_ht₀ : W.words t₀ = []) (side : TaggedWords.CaptureSide)
      (eC : Fin K ≃ {x : {y : Fin n // y ∈ Cset} // x ≠ u ∧ x ≠ v})
      (eT : Fin K ≃ {t : Fin k // t ≠ t₀ ∧ t ≠ t₁})
      (b₀ b₁ : Plane)
      (_hu₀ : det2 b₀ (s.steps u.val) ≤ 0) (_hu₁ : det2 b₁ (s.steps u.val) ≤ 0)
      (_hv₀ : 0 ≤ det2 b₀ (s.steps v.val)) (_hv₁ : 0 ≤ det2 b₁ (s.steps v.val))
      (_ha₀ : 0 < det2 b₀ (s.steps v.val - s.steps u.val))
      (_ha₁ : 0 < det2 b₁ (s.steps v.val - s.steps u.val))
      (lam mu : ℝ) (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) (_hmu0 : 0 ≤ mu) (_hmu1 : mu ≤ 1)
      (_hcap : -W.wordDisp s t₁ = lam • s.steps u.val + mu • s.steps v.val)
      (Cplus Cminus : Finset {x : Fin n // x ∈ Cset})
      (_hdisj : Disjoint Cplus Cminus)
      (_hu_mem : u ∈ Cminus) (_hv_mem : v ∈ Cplus)
      (_hCplus : ∀ x ∈ Cplus, 0 ≤ det2 b₀ (s.steps x.val) ∧ 0 ≤ det2 b₁ (s.steps x.val))
      (_hCminus : ∀ x ∈ Cminus, det2 b₀ (s.steps x.val) ≤ 0 ∧ det2 b₁ (s.steps x.val) ≤ 0)
      (G₀ G₁ : Finset {x : Fin n // x ∈ Cset}) (_hG₀_pos : 1 ≤ G₀.card) (_hG₁_pos : 1 ≤ G₁.card)
      (_hG₀_sep :
        (G₀ ⊆ Cminus ∧ ∀ g ∈ G₀,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₀ ⊆ Cplus ∧ ∀ g ∈ G₀,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).1 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ)))
      (_hG₁_sep :
        (G₁ ⊆ Cminus ∧ ∀ g ∈ G₁,
          (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ≤ -(1 / 2) ∧
          c₀ * (K : ℝ) ≤ ((Cplus.erase v).card : ℝ)) ∨
        (G₁ ⊆ Cplus ∧ ∀ g ∈ G₁,
          (1 / 2 : ℝ) ≤ (normCoord b₀ b₁ (s.steps u.val) (s.steps v.val) (s.steps g.val)).2 ∧
          c₀ * (K : ℝ) ≤ ((Cminus.erase u).card : ℝ))),
      pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ ≤
        C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (G₀.card : ℝ) + 1 / (G₁.card : ℝ)) := by
  obtain ⟨C_hi, hC_hi_pos, hhi⟩ := pinnedExposedHiProb_le hc₀
  obtain ⟨C_lo, hC_lo_pos, hlo⟩ := pinnedExposedLoProb_le hc₀
  refine ⟨max C_hi C_lo, by positivity, ?_⟩
  intro n k K _ hK hKpos Cset W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ G₁ hG₀_pos hG₁_pos hG₀_sep hG₁_sep
  have h1 := hhi hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₀ hG₀_pos hG₀_sep
  have h2 := hlo hK hKpos W s u v huv t₀ t₁ ht ht₀ side eC eT b₀ b₁
    hu₀ hu₁ hv₀ hv₁ ha₀ ha₁ lam mu hlam0 hlam1 hmu0 hmu1 hcap
    Cplus Cminus hdisj hu_mem hv_mem hCplus hCminus G₁ hG₁_pos hG₁_sep
  have hsum := pinnedExposedProb_le_hi_add_lo hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
  have hk_ge_3 : 3 ≤ k := by omega
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have h1l4 : 0 ≤ (1 + Real.log (k : ℝ)) ^ 4 := pow_nonneg (by linarith) 4
  have hG₀_nn : (0 : ℝ) ≤ (G₀.card : ℝ) := by positivity
  have hG₁_nn : (0 : ℝ) ≤ (G₁.card : ℝ) := by positivity
  have hhi_max : C_hi * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) ≤
      max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hG₀_nn
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h1l4
  have hlo_max : C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₁.card : ℝ) ≤
      max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₁.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hG₁_nn
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h1l4
  calc pinnedExposedProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁
      ≤ pinnedExposedHiProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ +
        pinnedExposedLoProb hK W s u v huv t₀ t₁ ht side eC eT b₀ b₁ := hsum
    _ ≤ max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₀.card : ℝ) +
        max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 4 / (G₁.card : ℝ) :=
        add_le_add (le_trans h1 hhi_max) (le_trans h2 hlo_max)
    _ = max C_hi C_lo * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (G₀.card : ℝ) + 1 / (G₁.card : ℝ)) := by
        ring

end ProtectedCorner

end Rwd
