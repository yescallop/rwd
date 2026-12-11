/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.ThreeWindowScan

/-!
# Stopped exposure of disjoint four-slot windows

The finite population at a node consists of the images of the still free slots.
The tested labels are read from one permutation, not resampled across windows.
-/

@[expose] public section

namespace Rwd.StoppedWindowScan

open Finset ThreeWindowScan

noncomputable section

variable {n : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

open scoped Classical in
/-- Permutations matching the realized history outside the still free slots. -/
def fiber (D : Finset (Fin n)) (π : Perm n) : Finset (Perm n) :=
  univ.filter fun σ => ∀ x ∉ D, σ x = π x

/-- Exact completion count of an actual permutation history. -/
theorem card_fiber (D : Finset (Fin n)) (π : Perm n) : (fiber D π).card = D.card.factorial := by
  classical
  rw [← card_perms_of_finset D]
  apply card_bij (fun σ _ => π⁻¹ * σ)
  · intro σ hσ
    apply mem_perms_of_finset_iff.mpr
    intro x hx
    by_contra ho
    exact hx (by simp [Equiv.Perm.mul_apply, (mem_filter.mp hσ).2 x ho])
  · exact fun _ _ _ _ e => mul_left_cancel e
  · intro τ hτ
    refine ⟨π * τ, mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩, by simp⟩
    have he : τ x = x := by_contra fun hh => hx (mem_perms_of_finset_iff.mp hτ hh)
    simp [Equiv.Perm.mul_apply, he]

private lemma same_population {D : Finset (Fin n)} {π σ : Perm n} (h : σ ∈ fiber D π) :
    D.map σ.toEmbedding = D.map π.toEmbedding := by
  classical
  apply eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  apply mem_map.mpr
  refine ⟨π.symm (σ y), ?_, π.apply_symm_apply _⟩
  by_contra ho
  have e := (mem_filter.mp h).2 _ ho
  rw [π.apply_symm_apply] at e
  exact ho ((σ.injective e).symm ▸ hy)

/-- Four different numbered slots for a center, with chronological indexing. -/
abbrev Block (n : ℕ) := Fin n × (Fin 4 ↪ Fin n)

def positions (b : Block n) : Finset (Fin n) := univ.map b.2

def readBlock (π : Perm n) (b : Block n) : Quartet (Fin n) :=
  ((π (b.2 0), π (b.2 1)), (π (b.2 2), π (b.2 3)))

private lemma read_agree {π σ : Perm n} {b : Block n}
    (h : readBlock π b = readBlock σ b) : ∀ x ∈ positions b, π x = σ x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  fin_cases i
  · exact congrArg (fun z => z.1.1) h
  · exact congrArg (fun z => z.1.2) h
  · exact congrArg (fun z => z.2.1) h
  · exact congrArg (fun z => z.2.2) h

open scoped Classical in
/-- Both strict classes retain the specified fraction of their original populations.
This is evaluated before the next read. -/
def retained (s : StepList n) (B C : Finset (Fin n)) (δ : ℝ) (p : Fin n) : Prop :=
  ∀ P ∈ [below s p, above s p], (1 - δ) * ((B.filter P).card : ℝ) ≤ (C.filter P).card

private lemma density_retained (s : StepList n) (B C : Finset (Fin n)) (p : Fin n)
    {δ : ℝ} (hδ : δ ≤ 1) (hB : 0 < C.card) (hCB : C.card ≤ B.card)
    (hr : retained s B C δ p) :
    (1 - δ) ^ 2 * density s B p ≤ density s C p := by
  classical
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hB
  have hbc : (C.card : ℝ) ≤ B.card := by exact_mod_cast hCB
  have bound (P : Fin n → Prop) (hp : P ∈ [below s p, above s p]) :
      (1 - δ) * (((B.filter P).card : ℝ) / B.card) ≤ ((C.filter P).card : ℝ) / C.card := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (hr P hp) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hc hbc)
  have hδz : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  have h := mul_le_mul (bound (below s p) (by simp))
    (bound (above s p) (by simp)) (by positivity) (by positivity)
  simpa only [density, sq, mul_mul_mul_comm, mul_assoc, mul_left_comm, mul_comm] using h

/-- The four-slot cost, not a birthday cost for all the slots in the scan. -/
theorem local_completion_cost {N : ℕ} (hN : 12 ≤ N) :
    ((N - 4).factorial : ℝ) * (N : ℝ) ^ 4 ≤ N.factorial * Real.exp (12 / (N : ℝ)) := by
  have h : 4 ≤ N := by omega
  have hfac := Nat.factorial_mul_descFactorial h
  have hr : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hd : (N.descFactorial 4 : ℝ) =
      (N : ℝ) * (N - 1) * (N - 2) * (N - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (show 3 ≤ N by omega), Nat.cast_sub (show 2 ≤ N by omega),
      Nat.cast_sub (show 1 ≤ N by omega)]
    simp
    ring
  have hl : (N : ℝ) ^ 3 * (N - 6) ≤ N.descFactorial 4 := by
    rw [hd]
    nlinarith [mul_nonneg hpos.le (show 0 ≤ 11 * (N : ℝ) - 6 by linarith)]
  have he : (N : ℝ) ≤ (N - 6) * Real.exp (12 / (N : ℝ)) := by
    have h₁ := Real.add_one_le_exp (12 / (N : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (N : ℝ) - 6 by linarith)
    apply le_trans _ h₂
    field_simp
    linarith
  rw [← hfac, Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (N : ℝ) ^ 3 * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (Real.exp_nonneg _)

/-- Each new quartet lies completely in the remaining slot set. -/
def fits (D : Finset (Fin n)) : List (Block n) → Prop
  | [] => True
  | b :: bs => positions b ⊆ D ∧ fits (D \ positions b) bs

/-- All reads pass without a pre-read depletion stop. Every state is calculated from
the prefix of the same permutation; there is no conditioning on future reads. -/
def live (s : StepList n) (B : Finset (Fin n)) (δ : ℝ) (D : Finset (Fin n)) :
    List (Block n) → Perm n → Prop
  | [], _ => True
  | b :: bs, σ => retained s B (D.map σ.toEmbedding) δ b.1 ∧
      readBlock σ b ∈ passing s (D.map σ.toEmbedding) b.1 ∧
      live s B δ (D \ positions b) bs σ

/-- Per-step allowance using the original two slope counts and a common lower
bound on the remaining background population. -/
def rate (s : StepList n) (B : Finset (Fin n)) (δ : ℝ) (N : ℕ) (b : Block n) : ℝ :=
  Real.exp (-((1 - δ) ^ 2 * (3 / 2 * density s B b.1)) + 12 / (N : ℝ))

open scoped Classical in
/-- Stopped permutation recurrence on a fixed history. Children with the same four
read labels agree outside the next free set; empty children contribute zero. -/
theorem live_count (s : StepList n) (B : Finset (Fin n)) (δ : ℝ) (N : ℕ)
    (hδ : δ ≤ 1) (hN : 12 ≤ N) (hneg : ∀ i ∈ B, (s.steps i).1 < 0)
    (bs : List (Block n)) (D : Finset (Fin n)) (π : Perm n)
    (hfits : fits D bs) (hsize : N + 4 * bs.length ≤ D.card)
    (hD : D.map π.toEmbedding ⊆ B) (hpos : ∀ b ∈ bs, 0 < (s.steps b.1).1) :
    (((fiber D π).filter (live s B δ D bs)).card : ℝ) ≤
      D.card.factorial * (bs.map (rate s B δ N)).prod := by
  classical
  induction bs generalizing D π with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, mul_one, ← card_fiber D π, Nat.cast_le] using
      (card_le_card (filter_subset (live s B δ D []) (fiber D π)))
  | cons b bs ih =>
    let C := D.map π.toEmbedding
    let A := (fiber D π).filter (live s B δ D (b :: bs))
    let E := D \ positions b
    let f (σ : Perm n) := readBlock σ b
    have hd : E.card = D.card - 4 := by
      rw [show E = D \ positions b from rfl, card_sdiff_of_subset hfits.1]
      simp [positions]
    have ht : N + 4 * bs.length ≤ E.card := by
      rw [hd]
      simp only [List.length_cons] at hsize
      omega
    have hsiz : N ≤ D.card := by omega
    have hC : 0 < C.card := by rw [show C.card = D.card by simp [C]]; omega
    have hz : 0 ≤ (bs.map (rate s B δ N)).prod :=
      List.prod_nonneg fun u hu => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
        exact Real.exp_nonneg _
    change (A.card : ℝ) ≤ _
    by_cases hA : A.Nonempty
    · obtain ⟨σ, hσ⟩ := hA
      have hm (ρ : Perm n) (hρ : ρ ∈ A) : D.map ρ.toEmbedding = C :=
        same_population (mem_filter.mp hρ).1
      have hr := (mem_filter.mp hσ).2.1
      rw [hm _ hσ] at hr
      have maps (ρ : Perm n) (hρ : ρ ∈ A) : f ρ ∈ passing s C b.1 := by
        have hh := (mem_filter.mp hρ).2.2.1
        rwa [hm _ hρ] at hh
      have children (v : Quartet (Fin n)) :
          ((A.filter (fun ρ => f ρ = v)).card : ℝ) ≤
            E.card.factorial * (bs.map (rate s B δ N)).prod := by
        by_cases hv : (A.filter (fun ρ => f ρ = v)).Nonempty
        · obtain ⟨ρ, hρ⟩ := hv
          obtain ⟨hρA, hρv⟩ := mem_filter.mp hρ
          have he : E.map ρ.toEmbedding ⊆ B := by
            apply (map_subset_map.mpr (sdiff_subset : E ⊆ D)).trans
            rwa [hm _ hρA]
          apply le_trans _ (ih E ρ hfits.2 ht he (fun a ha => hpos a (.tail b ha)))
          exact_mod_cast card_le_card (show A.filter (fun τ => f τ = v) ⊆
              (fiber E ρ).filter (live s B δ E bs) by
            intro τ hτ
            obtain ⟨hτA, hτv⟩ := mem_filter.mp hτ
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp hτA).2.2.2⟩
            intro x hx
            by_cases hxD : x ∈ D
            · exact read_agree (hτv.trans hρv.symm) _ (by simpa [E, hxD] using hx)
            · exact ((mem_filter.mp (mem_filter.mp hτA).1).2 x hxD).trans
                ((mem_filter.mp (mem_filter.mp hρA).1).2 x hxD).symm)
        · rw [not_nonempty_iff_eq_empty.mp hv]
          simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) E.card.factorial) hz
      have hdens := density_retained s B C b.1 hδ hC (card_le_card hD) hr
      have hpass := local_bound s C b.1 hC (hpos _ (.head _)) (fun i hi => hneg _ (hD hi))
      have hcost := local_completion_cost (N := D.card) (by omega)
      have hcmp : 12 / (D.card : ℝ) ≤ 12 / (N : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < N by omega))
          (by exact_mod_cast (show N ≤ D.card by omega))
      have step : ((passing s C b.1).card : ℝ) * E.card.factorial ≤
          D.card.factorial * rate s B δ N b := by
        simp only [C, card_map] at hpass
        calc
          _ ≤ ((D.card : ℝ) ^ 4 * Real.exp (-(3 / 2 * density s C b.1))) *
                E.card.factorial := by gcongr
          _ = (((D.card - 4).factorial : ℝ) * (D.card : ℝ) ^ 4) *
                Real.exp (-(3 / 2 * density s C b.1)) := by rw [hd]; ring
          _ ≤ (D.card.factorial * Real.exp (12 / (D.card : ℝ))) *
                Real.exp (-(3 / 2 * density s C b.1)) := by gcongr
          _ ≤ _ := by
            rw [mul_assoc, ← Real.exp_add, rate]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            linarith [show (1 - δ) ^ 2 * (3 / 2 * density s B b.1) =
                3 / 2 * ((1 - δ) ^ 2 * density s B b.1) by ring]
      calc
        _ = ∑ v ∈ passing s C b.1, ((A.filter (fun ρ => f ρ = v)).card : ℝ) := by
          exact_mod_cast card_eq_sum_card_fiberwise maps
        _ ≤ ∑ _v ∈ passing s C b.1, (E.card.factorial : ℝ) *
              (bs.map (rate s B δ N)).prod := sum_le_sum fun v _ => children v
        _ = (((passing s C b.1).card : ℝ) * E.card.factorial) *
              (bs.map (rate s B δ N)).prod := by simp [mul_assoc]
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right step hz
    · rw [not_nonempty_iff_eq_empty.mp hA]
      simp only [card_empty, Nat.cast_zero, List.map_cons, List.prod_cons]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_nonneg _) hz)

/-- On a fixed permutation history, how many completions can put all labels of
a specified set into the *potential* tested slots, including slots never reached? -/
theorem contain_count (D U T : Finset (Fin n)) (π : Perm n) (hU : U ⊆ D) :
    ((fiber D π).filter fun σ => T ⊆ U.map σ.toEmbedding).card ≤
      (D.card - T.card).factorial * U.card.descFactorial T.card := by
  classical
  let A := (fiber D π).filter fun σ => T ⊆ U.map σ.toEmbedding
  let loc (σ : A) : T ↪ U := {
    toFun i := ⟨σ.val.symm i, by
      obtain ⟨x, hx, e⟩ := mem_map.mp ((mem_filter.mp σ.property).2 i.property)
      simpa [← e] using hx⟩
    inj' := fun i j e => Subtype.ext (σ.val.symm.injective (congrArg Subtype.val e)) }
  have rows (v : T ↪ U) :
      (univ.filter fun σ : A => loc σ = v).card ≤ (D.card - T.card).factorial := by
    let F := univ.filter fun σ : A => loc σ = v
    by_cases hn : F.Nonempty
    · obtain ⟨ρ, hρ⟩ := hn
      let V := T.map ρ.val.symm.toEmbedding
      have hV : V ⊆ D := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
        exact hU (loc ρ ⟨t, ht⟩).property
      rw [← show (D \ V).card = D.card - T.card by rw [card_sdiff_of_subset hV, card_map],
        ← card_fiber (D \ V) ρ.val]
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro σ hσ
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
      by_cases hxD : x ∈ D
      · have hxV : x ∈ V := by simpa [hxD] using hx
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hxV
        have e := ((mem_filter.mp hσ).2).trans ((mem_filter.mp hρ).2).symm
        have ee := congrArg (fun f : T ↪ U => (f ⟨t, ht⟩).val) e
        change σ.val.symm t = ρ.val.symm t at ee
        change σ.val (ρ.val.symm t) = ρ.val (ρ.val.symm t)
        rw [← ee, σ.val.apply_symm_apply, ee, ρ.val.apply_symm_apply]
      · exact ((mem_filter.mp (mem_filter.mp σ.property).1).2 x hxD).trans
          ((mem_filter.mp (mem_filter.mp ρ.property).1).2 x hxD).symm
    · change F.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp hn]
  have hh := card_le_mul_card_image_of_maps_to
    (s := univ) (t := univ) (f := loc) (fun _ _ => mem_univ _) _ (fun v _ => rows v)
  simpa [A, Fintype.card_embedding_eq] using hh

/-- Integer upper tail for one strict class, before any conditioning on survival. -/
theorem class_tail_count (D U C : Finset (Fin n)) (π : Perm n) (hU : U ⊆ D) (v : ℕ) :
    ((fiber D π).filter fun σ => v ≤ (C ∩ U.map σ.toEmbedding).card).card ≤
      C.card.choose v * ((D.card - v).factorial * U.card.descFactorial v) := by
  classical
  let rows (T : Finset (Fin n)) := (fiber D π).filter fun σ => T ⊆ U.map σ.toEmbedding
  apply (card_le_card (t := (C.powersetCard v).biUnion rows) ?_).trans
  · calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _T ∈ C.powersetCard v, ((D.card - v).factorial * U.card.descFactorial v) := by
        apply sum_le_sum
        intro T hT
        simpa only [(mem_powersetCard.mp hT).2] using contain_count D U T π hU
      _ = _ := by simp
  · intro σ hσ
    obtain ⟨hf, hc⟩ := mem_filter.mp hσ
    obtain ⟨T, hT, he⟩ := exists_subset_card_eq hc
    exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT.trans inter_subset_left, he⟩,
      mem_filter.mpr ⟨hf, hT.trans inter_subset_right⟩⟩

private lemma desc_ratio (K M v : ℕ) (h : K ≤ M) (hM : 0 < M) (hv : v ≤ M) :
    (K.descFactorial v : ℝ) ≤ M.descFactorial v * ((K : ℝ) / M) ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have e : ((K - v : ℕ) : ℝ) ≤ (M - v : ℕ) * ((K : ℝ) / M) := by
      by_cases hK : v ≤ K
      · rw [Nat.cast_sub hK, Nat.cast_sub (by omega : v ≤ M)]
        have hm : (0 : ℝ) < M := by exact_mod_cast hM
        rw [← mul_div_assoc, le_div_iff₀ hm]
        have h' : (K : ℝ) ≤ M := by exact_mod_cast h
        nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) v)]
      · rw [Nat.sub_eq_zero_of_le (by omega : K ≤ v), Nat.cast_zero]
        positivity
    simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ ≤ ((M - v : ℕ) * ((K : ℝ) / M)) *
            (M.descFactorial v * ((K : ℝ) / M) ^ v) :=
        mul_le_mul e (ih (by omega)) (by positivity) (by positivity)
      _ = _ := by ring

/-- Explicit unconditional tail for the labels of a single class in the union
of all potential tested slots. This pays no global injection penalty. -/
theorem class_tail (D U C : Finset (Fin n)) (π : Perm n) (hU : U ⊆ D)
    (K R : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hC : C.card ≤ D.card)
    (hR : 0 < R) (hRC : R ≤ C.card) (hK : U.card ≤ K) (hDp : 0 < D.card)
    (hb : Real.exp 1 * K / (δ * D.card) < 1) :
    (((fiber D π).filter fun σ => δ * C.card < ((C ∩ U.map σ.toEmbedding).card : ℝ)).card : ℝ) ≤
      D.card.factorial * (Real.exp 1 * K / (δ * D.card)) ^ (δ * R) := by
  classical
  let v := ⌈δ * C.card⌉₊
  have hv : δ * C.card ≤ v := Nat.le_ceil _
  have hcp : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  have hvp : (0 : ℝ) < v := (mul_pos hδ hcp).trans_le hv
  have hvc : v ≤ C.card := Nat.ceil_le.mpr (by nlinarith)
  have hM : (0 : ℝ) < D.card := by exact_mod_cast hDp
  let q := Real.exp 1 * K / (δ * D.card)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hs : ((fiber D π).filter fun σ => δ * C.card <
        ((C ∩ U.map σ.toEmbedding).card : ℝ)) ⊆
      (fiber D π).filter fun σ => v ≤ (C ∩ U.map σ.toEmbedding).card := by
    intro σ hσ
    exact mem_filter.mpr ⟨(mem_filter.mp hσ).1, Nat.ceil_le.mpr (mem_filter.mp hσ).2.le⟩
  have hchoose : (C.card.choose v : ℝ) ≤ (Real.exp 1 / v * C.card) ^ v :=
    (single_le_sum (f := fun i => (C.card.choose i : ℝ)) (fun _ _ => by positivity)
      (mem_range_succ_iff.mpr le_rfl)).trans (Real.sum_choose_le_exp_pow hvc)
  have hfactor := Nat.factorial_mul_descFactorial (hvc.trans hC)
  have hpop := desc_ratio U.card D.card v (card_le_card hU) hDp (hvc.trans hC)
  have hbase : Real.exp 1 / v * C.card * ((U.card : ℝ) / D.card) ≤ q := by
    dsimp only [q]
    have hh : ((C.card : ℝ) * δ) * U.card ≤ v * (K : ℝ) := by
      rw [mul_comm (C.card : ℝ) δ]
      exact mul_le_mul hv (by exact_mod_cast hK) (by positivity) hvp.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Real.exp_nonneg 1)]
  calc
    _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr
      ((card_le_card hs).trans (class_tail_count D U C π hU v))
    _ = (C.card.choose v : ℝ) *
        ((D.card - v).factorial * (U.card.descFactorial v : ℝ)) := by push_cast; ring
    _ ≤ (Real.exp 1 / v * C.card) ^ v *
        ((D.card - v).factorial * (D.card.descFactorial v * ((U.card : ℝ) / D.card) ^ v)) := by
      gcongr
    _ = (D.card.factorial : ℝ) *
          (Real.exp 1 / v * C.card * ((U.card : ℝ) / D.card)) ^ v := by
      rw [← hfactor, Nat.cast_mul, mul_pow]
      ring
    _ ≤ D.card.factorial * q ^ v :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase v) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_ge' hq hb.le
      · positivity
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hRC) hδ.le).trans hv

open scoped Classical in
/-- The two original strict label classes of each eligible center. -/
def classes (s : StepList n) (B : Finset (Fin n)) (bs : List (Block n)) :
    Finset (Finset (Fin n)) :=
  bs.toFinset.biUnion fun b => {B.filter (below s b.1), B.filter (above s b.1)}

private lemma classes_size (s : StepList n) (B : Finset (Fin n)) (bs : List (Block n)) :
    (classes s B bs).card ≤ 2 * bs.length := by
  classical
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _b ∈ bs.toFinset, 2 := sum_le_sum fun _ _ => card_le_two
    _ = 2 * bs.toFinset.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (List.toFinset_card_le _)

open scoped Classical in
private lemma mem_classes (s : StepList n) (B : Finset (Fin n)) {bs : List (Block n)}
    {b : Block n} (hb : b ∈ bs) {P : Fin n → Prop} (hP : P ∈ [below s b.1, above s b.1]) :
    B.filter P ∈ classes s B bs := by
  classical
  refine mem_biUnion.mpr ⟨b, List.mem_toFinset.mpr hb, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> simp

private lemma live_of_no_stop (s : StepList n) (B U : Finset (Fin n)) (δ : ℝ)
    (bs : List (Block n)) (σ : Perm n) (D : Finset (Fin n)) (hfits : fits D bs)
    (hpop : B ⊆ D.map σ.toEmbedding ∪ U.map σ.toEmbedding)
    (hU : ∀ b ∈ bs, positions b ⊆ U)
    (hgood : ∀ C ∈ classes s B bs, ((C ∩ U.map σ.toEmbedding).card : ℝ) ≤ δ * C.card)
    (hpass : ∀ b ∈ bs, readBlock σ b ∈ passing s B b.1) : live s B δ D bs σ := by
  classical
  induction bs generalizing D with
  | nil => trivial
  | cons b bs ih =>
    have hb : b ∈ b :: bs := .head _
    have hsub : classes s B bs ⊆ classes s B (b :: bs) := by
      intro C hC
      obtain ⟨a, ha, hp⟩ := mem_biUnion.mp hC
      exact mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr (.tail b (List.mem_toFinset.mp ha)), hp⟩
    refine ⟨?_, ?_, ih (D \ positions b) hfits.2 ?_ (fun a ha => hU _ (.tail _ ha))
      (fun C hc => hgood C (hsub hc)) (fun a ha => hpass _ (.tail _ ha))⟩
    · intro P hP
      let C := B.filter P
      let V := U.map σ.toEmbedding
      have hC : C ⊆ ((D.map σ.toEmbedding).filter P) ∪ (C ∩ V) := by
        intro i hi
        obtain ⟨hiB, hp⟩ := mem_filter.mp hi
        rcases mem_union.mp (hpop hiB) with hd | hu
        · exact mem_union_left _ (mem_filter.mpr ⟨hd, hp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hi, hu⟩)
      have hh := (card_le_card hC).trans (card_union_le ..)
      have hh' := (Nat.cast_le (α := ℝ)).mpr hh
      push_cast at hh'
      have hg := hgood C (mem_classes s B hb hP)
      change _ ≤ δ * (C.card : ℝ) at hg
      change (_ : ℝ) * C.card ≤ _
      dsimp only [V] at hh'
      linarith
    · obtain ⟨_, h⟩ := mem_filter.mp (hpass b hb)
      refine mem_filter.mpr ⟨?_, h⟩
      have e (i : Fin 4) : σ (b.2 i) ∈ D.map σ.toEmbedding :=
        mem_map.mpr ⟨_, hfits.1 (mem_map.mpr ⟨i, mem_univ _, rfl⟩), rfl⟩
      exact mem_product.mpr ⟨mem_product.mpr ⟨e 0, e 1⟩, mem_product.mpr ⟨e 2, e 3⟩⟩
    · intro i hi
      rcases mem_union.mp (hpop hi) with hr | hu
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp hr
        by_cases he : x ∈ positions b
        · exact mem_union_right _ (mem_map.mpr ⟨x, hU b hb he, rfl⟩)
        · exact mem_union_left _ (mem_map.mpr ⟨x, mem_sdiff.mpr ⟨hx, he⟩, rfl⟩)
      · exact mem_union_right _ hu

open scoped Classical in
/-- Fixed-placement scan on genuine disjoint quartet slots: pay one unconditional exceptional
term and a product of local, rather than scan-wide, finite-population corrections. -/
theorem fixed_scan_count (s : StepList n) (D U B : Finset (Fin n)) (π : Perm n)
    (bs : List (Block n)) (K R N : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : 12 ≤ N) (hR : 0 < R) (hD : D.map π.toEmbedding = B)
    (hU : U ⊆ D) (hK : U.card ≤ K) (hb : Real.exp 1 * K / (δ * D.card) < 1)
    (hfits : fits D bs) (hsize : N + 4 * bs.length ≤ D.card)
    (hslots : ∀ b ∈ bs, positions b ⊆ U) (hRC : ∀ C ∈ classes s B bs, R ≤ C.card)
    (hneg : ∀ i ∈ B, (s.steps i).1 < 0) (hpos : ∀ b ∈ bs, 0 < (s.steps b.1).1) :
    (((fiber D π).filter fun σ => ∀ b ∈ bs, readBlock σ b ∈ passing s B b.1).card : ℝ) ≤
      D.card.factorial * (2 * bs.length * (Real.exp 1 * K / (δ * D.card)) ^ (δ * R) +
        (bs.map (rate s B δ N)).prod) := by
  classical
  let L := (fiber D π).filter (live s B δ D bs)
  let bad (C : Finset (Fin n)) := (fiber D π).filter fun σ =>
    δ * C.card < ((C ∩ U.map σ.toEmbedding).card : ℝ)
  let A := classes s B bs
  let q := (Real.exp 1 * K / (δ * D.card)) ^ (δ * R)
  have hn : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hB : B.card = D.card := by rw [← hD, card_map]
  have tails (C : Finset (Fin n)) (hC : C ∈ A) : ((bad C).card : ℝ) ≤ D.card.factorial * q := by
    have hh : C ⊆ B := by
      obtain ⟨b, _, h⟩ := mem_biUnion.mp hC
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl <;> exact filter_subset _ _
    apply class_tail D U C π hU K R δ hδ hδ' _ hR (hRC _ hC) hK (by omega) hb
    rw [← hB]
    exact card_le_card hh
  have hex : ((A.biUnion bad).card : ℝ) ≤ D.card.factorial * (2 * bs.length * q) := by
    calc
      _ ≤ ∑ C ∈ A, ((bad C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ A, (D.card.factorial : ℝ) * q := sum_le_sum tails
      _ = (D.card.factorial : ℝ) * (A.card * q) := by simp; ring
      _ ≤ _ := by
        gcongr
        exact_mod_cast classes_size s B bs
  have hsub : ((fiber D π).filter fun σ => ∀ b ∈ bs, readBlock σ b ∈ passing s B b.1) ⊆
      A.biUnion bad ∪ L := by
    intro σ hσ
    obtain ⟨hf, hp⟩ := mem_filter.mp hσ
    by_cases he : ∃ C ∈ A, σ ∈ bad C
    · exact mem_union_left _ (mem_biUnion.mpr he)
    · apply mem_union_right
      refine mem_filter.mpr ⟨hf, live_of_no_stop s B U δ bs σ D hfits ?_ hslots ?_ hp⟩
      · rw [same_population hf, hD]
        exact subset_union_left
      · intro C hc
        exact le_of_not_gt fun h => he ⟨C, hc, mem_filter.mpr ⟨hf, h⟩⟩
  have hl := live_count s B δ N hδ'.le hN hneg bs D π hfits hsize hD.subset hpos
  have hh := (card_le_card hsub).trans (card_union_le ..)
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hh'
  change (L.card : ℝ) ≤ _ at hl
  change _ ≤ D.card.factorial * (2 * bs.length * q + _)
  rw [mul_add]
  linarith

open FlankScan Fin.NatCast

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

private lemma start_card (J : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (starts J π).card = J.card := by
  apply card_bij (fun x _ => π (x + 2))
  · simp [starts]
  · intro x _ y _ h
    exact add_right_cancel (π.injective h)
  · intro j hj
    exact ⟨π.symm j - 2, by simpa [starts] using hj, by simp⟩

private def bits : Fin 4 → Bool × Bool :=
  ![(false, true), (false, false), (true, false), (true, true)]

private def scanBlock (π : Perm n) (f : isolated T) : Block n :=
  (π (f.val + 2), ⟨fun i => slots hn T ((f, (bits i).1), (bits i).2), by
    intro i j h
    have e := (slots hn T).injective h
    have hbits : bits i = bits j := Prod.ext (congrArg (fun x => x.1.2) e)
      (congrArg (fun z : (isolated T × Bool) × Bool => z.2) e)
    exact (show Function.Injective bits by decide) hbits⟩)

private lemma fits_blocks (π : Perm n) (l : List (isolated T)) (hl : l.Nodup)
    (D : Finset (Fin n)) (hm : ∀ f ∈ l, positions (scanBlock hn T π f) ⊆ D) :
    fits D (l.map (scanBlock hn T π)) := by
  induction l generalizing D with
  | nil => trivial
  | cons f l ih =>
    refine ⟨hm _ (.head _), ih (List.nodup_cons.mp hl).2 _ ?_⟩
    intro g hg x hx
    refine mem_sdiff.mpr ⟨hm _ (.tail _ hg) hx, ?_⟩
    intro hy
    obtain ⟨i, _, hi⟩ := mem_map.mp hy
    obtain ⟨j, _, hj⟩ := mem_map.mp hx
    have e := (slots hn T).injective (hi.trans hj.symm)
    have ef : f = g := congrArg (fun z => z.1.1) e
    exact (List.nodup_cons.mp hl).1 (ef.symm ▸ hg)

private lemma bg_map (J : Finset (Fin n)) (π : Perm n) :
    (background (starts J π)).map π.toEmbedding = Jᶜ := by
  ext i
  simp [background, starts]

private lemma simple_pass (J : Finset (Fin n)) (π σ : Perm n)
    (hf : σ ∈ fiber (background (starts J π)) π) (s : StepList n) (hs : s.IsSimpleWalk σ)
    (f : isolated (starts J π)) : readBlock σ (scanBlock hn _ π f) ∈
      passing s Jᶜ (π (f.val + 2)) := by
  classical
  let T := starts J π
  let k := f.val
  have he : σ (k + 2) = π (k + 2) :=
    (mem_filter.mp hf).2 _ (by simp [background, k, (mem_filter.mp f.property).1])
  have hbg (b c : Bool) : σ (slots hn T ((f, b), c)) ∈ Jᶜ := by
    rw [← bg_map J π, ← same_population hf]
    exact mem_map.mpr ⟨_, slot_background hn T _ _, rfl⟩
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

open scoped Classical in
/-- A label is eligible when neither original strict slope count is below the cutoff. -/
def eligible (s : StepList n) (B : Finset (Fin n)) (R : ℕ) (p : Fin n) : Prop :=
  R ≤ min (B.filter (below s p)).card (B.filter (above s p)).card

private lemma bg_fiber_symm [NeZero n] (J : Finset (Fin n)) (π σ : Perm n) :
    σ ∈ fiber (background (starts J π)) π ↔ π ∈ fiber (background (starts J σ)) σ := by
  have eqv (π σ : Perm n) : σ ∈ fiber (background (starts J π)) π ↔
      ∀ j ∈ J, σ.symm j = π.symm j := by
    constructor
    · intro h j hj
      apply σ.symm_apply_eq.mpr
      simpa using ((mem_filter.mp h).2 (π.symm j) (by simp [background, starts, hj])).symm
    · intro h
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
      have hj : π x ∈ J := by simpa [background, starts] using hx
      exact σ.eq_symm_apply.mp (by simpa using (h _ hj).symm)
  rw [eqv, eqv]
  exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩

open scoped Classical in
/-- Disintegrate actual simplicity over center placements and identities only. -/
theorem treatProb_rows [NeZero n] (s : StepList n) (J : Finset (Fin n)) :
    s.treatProb = (∑ π : Perm n,
      (((fiber (background (starts J π)) π).filter s.IsSimpleWalk).card : ℝ) /
        Jᶜ.card.factorial) / n.factorial := by
  classical
  let F (π : Perm n) := fiber (background (starts J π)) π
  let w : ℝ := 1 / Jᶜ.card.factorial
  let f (π σ : Perm n) := if σ ∈ F π ∧ s.IsSimpleWalk σ then w else 0
  have rows (π : Perm n) : ∑ σ, f π σ = (((F π).filter s.IsSimpleWalk).card : ℝ) /
      Jᶜ.card.factorial := by
    unfold f
    rw [← sum_filter]
    have he : univ.filter (fun σ => σ ∈ F π ∧ s.IsSimpleWalk σ) =
        (F π).filter s.IsSimpleWalk := by ext; simp
    rw [he]
    simp [w, div_eq_mul_inv]
  have cols (σ : Perm n) : ∑ π, f π σ = if s.IsSimpleWalk σ then 1 else 0 := by
    by_cases h : s.IsSimpleWalk σ
    · simp only [f, h, and_true, ↓reduceIte]
      have hh (π : Perm n) : σ ∈ F π ↔ π ∈ F σ := bg_fiber_symm J π σ
      simp_rw [hh]
      rw [← sum_filter]
      have hcard : (background (starts J σ)).card = Jᶜ.card := by rw [← bg_map J σ, card_map]
      simp [F, w, card_fiber, hcard, Nat.factorial_ne_zero]
    · simp [f, h]
  change (Nat.card {σ // s.IsSimpleWalk σ} : ℝ) / n.factorial = _
  congr 1
  calc
    _ = ∑ σ : Perm n, if s.IsSimpleWalk σ then (1 : ℝ) else 0 := by
      rw [← sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp
    _ = ∑ σ, ∑ π, f π σ := by simp_rw [cols]
    _ = ∑ π, ∑ σ, f π σ := sum_comm
    _ = _ := sum_congr rfl fun π _ => rows π

open scoped Classical in
/-- Truncating the weight at the original strict slope counts. -/
def keptWeight (s : StepList n) (B : Finset (Fin n)) (R : ℕ) (p : Fin n) : ℝ :=
  if eligible s B R p then 3 / 2 * density s B p else 0

private lemma weight_le (s : StepList n) (B : Finset (Fin n)) (R : ℕ) (p : Fin n)
    (hB : 0 < B.card) : keptWeight s B R p ≤ 1 / 2 := by
  classical
  unfold keptWeight
  split_ifs
  · let L := B.filter (below s p)
    let H := B.filter (above s p)
    have hd : Disjoint L H := disjoint_left.mpr fun i h₁ h₂ =>
      (not_lt_of_gt (mem_filter.mp h₁).2) (mem_filter.mp h₂).2
    have hLH : L.card + H.card ≤ B.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h := (Nat.cast_le (α := ℝ)).mpr hLH
    push_cast at h
    have h' := mul_self_le_mul_self (add_nonneg (Nat.cast_nonneg L.card) (Nat.cast_nonneg H.card)) h
    have hMr : (0 : ℝ) < B.card := by exact_mod_cast hB
    change 3 / 2 * ((L.card / (B.card : ℝ)) * (H.card / (B.card : ℝ))) ≤ 1 / 2
    field_simp
    nlinarith [sq_nonneg ((L.card : ℝ) - H.card)]
  · norm_num

open scoped Classical in
private lemma placement_row [NeZero n] (hn : 5 ≤ n) (s : StepList n) (J : Finset (Fin n))
    (π : Perm n) (R : ℕ) (δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : 12 ≤ Jᶜ.card - 4 * J.card)
    (hb : Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card) < 1)
    (hpos : ∀ j ∈ J, 0 < (s.steps j).1) (hneg : ∀ i ∈ Jᶜ, (s.steps i).1 < 0) :
    (((fiber (background (starts J π)) π).filter s.IsSimpleWalk).card : ℝ) / Jᶜ.card.factorial ≤
      2 * J.card * (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R) +
      Real.exp (-(1 - δ) ^ 2 * ∑ f : isolated (starts J π), keptWeight s Jᶜ R (π (f.val + 2)) +
        12 * J.card / (Jᶜ.card - 4 * J.card : ℕ)) := by
  classical
  let T := starts J π
  let D := background T
  let U := univ.map (slots hn T)
  let I : Finset (isolated T) := univ.filter fun f => eligible s Jᶜ R (π (f.val + 2))
  let block := scanBlock hn T π
  let bs := I.toList.map block
  let N := Jᶜ.card - 4 * J.card
  let q := (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R)
  have hD : D.map π.toEmbedding = Jᶜ := bg_map J π
  have hd : D.card = Jᶜ.card := by rw [← hD, card_map]
  have hm : (isolated T).card ≤ J.card :=
    (card_le_card (filter_subset _ T)).trans (start_card J π).le
  have hi : I.card ≤ J.card := (by simpa using card_le_univ I : I.card ≤ (isolated T).card).trans hm
  have len : bs.length = I.card := by simp [bs]
  have hU : U ⊆ D := by
    intro x hx
    obtain ⟨⟨f, b⟩, _, rfl⟩ := mem_map.mp hx
    exact slot_background hn T f b
  have hs (f : isolated T) : positions (block f) ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨_, mem_univ _, rfl⟩
  have hfit : fits D bs :=
    fits_blocks hn T π I.toList I.nodup_toList D (fun f _ => (hs f).trans hU)
  have hi' {b : Block n} (h : b ∈ bs) : ∃ f ∈ I, block f = b := by
    simpa [bs] using h
  have hrc (C : Finset (Fin n)) (hc : C ∈ classes s Jᶜ bs) : R ≤ C.card := by
    obtain ⟨b, hb, he⟩ := mem_biUnion.mp hc
    obtain ⟨f, hf, rfl⟩ := hi' (List.mem_toFinset.mp hb)
    have hh := (mem_filter.mp hf).2
    change R ≤ min _ _ at hh
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact (le_min_iff.mp hh).1
    · exact (le_min_iff.mp hh).2
  have hrow := fixed_scan_count s D U Jᶜ π bs (4 * J.card) R N δ hδ hδ' hN hR hD hU
    (by simp [U]; omega) (by rwa [hd]) hfit (by rw [len, hd]; dsimp [N]; omega)
    (fun b hb => by obtain ⟨f, _, rfl⟩ := hi' hb; exact hs f) hrc hneg
    (fun b hb => by
      obtain ⟨f, _, rfl⟩ := hi' hb
      exact hpos _ (mem_filter.mp (mem_filter.mp f.property).1).2)
  have hsub : (fiber D π).filter s.IsSimpleWalk ⊆ (fiber D π).filter
      (fun σ => ∀ b ∈ bs, readBlock σ b ∈ passing s Jᶜ b.1) := by
    intro σ hσ
    obtain ⟨hf, hp⟩ := mem_filter.mp hσ
    refine mem_filter.mpr ⟨hf, fun b hb => ?_⟩
    obtain ⟨f, _, rfl⟩ := hi' hb
    exact simple_pass hn J π σ hf s hp f
  have he : (bs.map (rate s Jᶜ δ N)).prod = Real.exp
      (-(1 - δ) ^ 2 * ∑ f : isolated T, keptWeight s Jᶜ R (π (f.val + 2)) +
        I.card * (12 / (N : ℝ))) := by
    let x (f : isolated T) := 3 / 2 * density s Jᶜ (π (f.val + 2))
    have hsum : ∑ f ∈ I, x f = ∑ f : isolated T, keptWeight s Jᶜ R (π (f.val + 2)) := by
      rw [show I = univ.filter _ from rfl, sum_filter]
      rfl
    rw [show bs = I.toList.map block from rfl, List.map_map, prod_map_toList]
    change (∏ f ∈ I, Real.exp (-((1 - δ) ^ 2 * x f) + 12 / (N : ℝ))) = _
    rw [← Real.exp_sum, sum_add_distrib, sum_neg_distrib, ← mul_sum, hsum]
    simp [neg_mul]
  have hq : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hineq := ((Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)).trans hrow
  rw [hd, len, he] at hineq
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Jᶜ.card.factorial)).mpr
  rw [mul_comm]
  apply hineq.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · change 2 * (I.card : ℝ) * q ≤ 2 * (J.card : ℝ) * q
    gcongr
  · apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    change (I.card : ℝ) * (12 / (N : ℝ)) ≤ 12 * J.card / (N : ℝ)
    rw [← mul_div_assoc, mul_comm (I.card : ℝ)]
    gcongr

/-- The stopped width-free finite scan, with the unweighted placement correction.
The sum of the kept weights is the total weight minus that of the ineligible centers. -/
theorem treatProb_stopped_unweighted (hn : 10 ≤ n) (s : StepList n) (J : Finset (Fin n))
    (R : ℕ) (δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : 12 ≤ Jᶜ.card - 4 * J.card)
    (hb : Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card) < 1)
    (hp : ∀ j ∈ J, 0 < (s.steps j).1) (hn' : ∀ i ∉ J, (s.steps i).1 < 0) :
    s.treatProb ≤
      2 * J.card * (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R) +
        Real.exp (-(1 - δ) ^ 2 * ∑ j ∈ J, keptWeight s Jᶜ R j +
          12 * J.card / (Jᶜ.card - 4 * J.card : ℕ) +
          4 * (Real.exp (3 / 2) - 1) * J.card ^ 2 / Jᶜ.card) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let w := keptWeight s Jᶜ R
  let a := -(1 - δ) ^ 2 * ∑ j ∈ J, w j + 12 * J.card / (Jᶜ.card - 4 * J.card : ℕ)
  let b := 2 * J.card * (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R)
  let W (π : Perm n) := Real.exp (((starts J π \ isolated (starts J π)).card : ℝ) / 2)
  have hM : 0 < Jᶜ.card := by omega
  have hM' : 0 < n - J.card := by simpa [card_compl] using hM
  have hr (π : Perm n) :
      (((fiber (background (starts J π)) π).filter s.IsSimpleWalk).card : ℝ) /
        Jᶜ.card.factorial ≤ b + Real.exp a * W π := by
    apply (placement_row (by omega) s J π R δ hR hδ hδ' hN hb hp
      (fun i hi => hn' i (mem_compl.mp hi))).trans
    apply add_le_add le_rfl
    rw [show W π = _ from rfl, ← Real.exp_add, Real.exp_le_exp]
    have hm := missing J π w (fun j _ => weight_le s _ R j hM)
    have hd : (1 - δ) ^ 2 ≤ 1 := by nlinarith [mul_pos hδ (sub_pos.mpr hδ')]
    have hc : (0 : ℝ) ≤ ((starts J π \ isolated (starts J π)).card : ℝ) / 2 := by positivity
    have he := (mul_le_mul_of_nonneg_left hm (sq_nonneg (1 - δ))).trans
      (mul_le_of_le_one_left hc hd)
    dsimp only [a, w] at *
    linarith
  rw [treatProb_rows s J]
  calc
    _ ≤ (∑ π : Perm n, (b + Real.exp a * W π)) / n.factorial :=
      div_le_div_of_nonneg_right (sum_le_sum fun π _ => hr π) (by positivity)
    _ = b + Real.exp a * ((∑ π : Perm n, W π) / n.factorial) := by
      rw [sum_add_distrib, ← mul_sum univ W (Real.exp a), add_div, mul_div_assoc]
      simp [Fintype.card_perm, Nat.factorial_ne_zero]
    _ ≤ b + Real.exp a *
        Real.exp (4 * (Real.exp (3 / 2) - 1) * J.card ^ 2 / (n - J.card : ℕ)) := by
      gcongr
      exact crowding_moment J hM'
    _ = _ := by rw [← Real.exp_add]; simp only [a, w, b, card_compl, Fintype.card_fin]

section
variable [NeZero n]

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

private lemma mem_rim {x y : Fin n} (hne : x ≠ y) (h : meetWin x y) : x ∈ rim y := by
  obtain ⟨i, hi | hi⟩ := meet_offset hne h
  · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, sub_eq_iff_eq_add.mpr hi⟩)

private def nearSlots (T : Finset (Fin n)) := T.biUnion rim

private lemma rim_size (x : Fin n) : (rim x).card ≤ 8 := by
    apply (card_union_le _ _).trans
    simpa using Nat.add_le_add (card_image_le (s := univ) (f := fun i : Fin 4 =>
      x + ((i.val + 1 : ℕ) : Fin n))) (card_image_le (s := univ) (f := fun i : Fin 4 =>
      x - ((i.val + 1 : ℕ) : Fin n)))

private lemma nearSlots_size (T : Finset (Fin n)) : (nearSlots T).card ≤ 8 * T.card := by
  calc
    _ ≤ ∑ x ∈ T, (rim x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, 8 := sum_le_sum fun x _ => rim_size x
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

private def loss (T : Finset (Fin n)) (v : Fin n → ℝ) := ∑ y ∈ lost T, v y

private def charge (T : Finset (Fin n)) (v : Fin n → ℝ) (x : Fin n) (t : ℝ) :=
  (if x ∈ nearSlots T then t else 0) + ∑ y ∈ T, if x ∈ rim y then v y else 0

private lemma insert_charge (T : Finset (Fin n)) (x : Fin n) (hx : x ∉ T)
    (v z : Fin n → ℝ) (t : ℝ) (hv : ∀ y, 0 ≤ v y) (hz : ∀ y, 0 ≤ z y ∧ z y ≤ 1 / 2)
    (he : ∀ y ∈ T, z y = v y) (hxz : z x = t) :
    Real.exp (loss (insert x T) z) ≤
      Real.exp (loss T v) * (1 + Real.exp (3 / 2) * charge T v x t) := by
  classical
  let D := lost (insert x T) \ lost T
  let d := ∑ y ∈ D, z y
  have hsub : lost T ⊆ lost (insert x T) := by
    intro y hy
    obtain ⟨hy, l, hl, hne, hm⟩ := mem_lost.mp hy
    exact mem_lost.mpr ⟨mem_insert_of_mem hy, l, mem_insert_of_mem hl, hne, hm⟩
  have hd : loss (insert x T) z = loss T v + d := by
    have hh := sum_sdiff_eq_sub (f := z) hsub
    have hw : ∑ y ∈ lost T, z y = loss T v := sum_congr rfl fun y hy => he _ (mem_lost.mp hy).1
    change d = loss (insert x T) z - _ at hh
    linarith
  have hdn : 0 ≤ d := sum_nonneg fun y _ => (hz y).1
  have hdcard : D.card ≤ 3 := by
    have hh := lost_step T x
    change (lost (insert x T) \ lost T).card ≤ 3
    rw [card_sdiff_of_subset hsub]
    split_ifs at hh <;> omega
  have hdmax : d ≤ 3 / 2 := by
    have hh := sum_le_sum (s := D) fun y _ => (hz y).2
    simp only [sum_const, nsmul_eq_mul] at hh
    change (∑ y ∈ D, z y) ≤ _
    have hdc : (D.card : ℝ) ≤ 3 := by exact_mod_cast hdcard
    linarith
  let c (y : Fin n) := if y = x then (if x ∈ nearSlots T then t else 0)
    else if x ∈ rim y then v y else 0
  have ht : 0 ≤ t := hxz ▸ (hz x).1
  have hdc : d ≤ charge T v x t := by
    have hc : d ≤ ∑ y ∈ D, c y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
      obtain ⟨hyT, l, hl, hne, hm⟩ := mem_lost.mp hy1
      by_cases ee : y = x
      · subst y
        have hnear : x ∈ nearSlots T := mem_biUnion.mpr
          ⟨l, (mem_insert.mp hl).resolve_left hne, mem_rim hne.symm hm⟩
        simp [c, hnear, hxz]
      · have hy' := (mem_insert.mp hyT).resolve_left ee
        have el : l = x := by
          by_contra hn
          exact hy2 (mem_lost.mpr ⟨hy', l, (mem_insert.mp hl).resolve_left hn, hne, hm⟩)
        subst l
        have hr := mem_rim hne (meet_swap hm)
        simp [c, ee, hr, he y hy']
    apply hc.trans
    calc
      _ ≤ ∑ y ∈ insert x T, c y := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun y hy => (mem_lost.mp (mem_sdiff.mp hy).1).1
        · intro y _ _
          dsimp [c]
          split_ifs <;> first | exact le_rfl | exact ht | exact hv _
      _ = charge T v x t := by
        rw [sum_insert hx]
        dsimp only [charge, c]
        simp only [↓reduceIte]
        congr 1
        apply sum_congr rfl
        intro y hy
        have hne : y ≠ x := fun e => hx (e ▸ hy)
        simp [hne]
  have hex : Real.exp d ≤ 1 + Real.exp (3 / 2) * charge T v x t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_nonneg d)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have h' := mul_le_mul (Real.exp_le_exp.mpr hdmax) hdc hdn (Real.exp_nonneg _)
    linarith
  rw [hd, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hex (Real.exp_nonneg _)

private lemma charge_sum (T A : Finset (Fin n)) (u : Fin n → Fin n) (hu : Function.Injective u)
    (v : Fin n → ℝ) (hv : ∀ y, 0 ≤ v y) (t : ℝ) (ht : 0 ≤ t) :
    ∑ r ∈ A, charge T v (u r) t ≤ 8 * (T.card * t + ∑ y ∈ T, v y) := by
  classical
  have cnt (F : Finset (Fin n)) : (A.filter fun r => u r ∈ F).card ≤ F.card :=
    card_le_card_of_injOn u (fun _ h => (mem_filter.mp h).2) hu.injOn
  have sum_hit (F : Finset (Fin n)) (a : ℝ) (ha : 0 ≤ a) :
      ∑ r ∈ A, (if u r ∈ F then a else 0) ≤ F.card * a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cnt F)) ha
  simp only [charge, sum_add_distrib]
  rw [sum_comm (s := A) (t := T)]
  have hnear := (sum_hit (nearSlots T) t ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (nearSlots_size T)) ht)
  push_cast at hnear
  have hrest : (∑ y ∈ T, ∑ r ∈ A, if u r ∈ rim y then v y else 0) ≤
      ∑ y ∈ T, 8 * v y := by
    apply sum_le_sum
    intro y _
    exact (sum_hit (rim y) (v y) (hv y)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast rim_size y) (hv y))
  rw [← mul_sum] at hrest
  linarith

private def momentRow (w : Fin n → ℝ) (J : Finset (Fin n)) (π : Perm n) :=
  Real.exp (loss (starts J π) (fun y => w (π (y + 2))))

private def total (w : Fin n → ℝ) (J : Finset (Fin n)) := ∑ π : Perm n, momentRow w J π

private lemma insertion (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (J : Finset (Fin n)) {j : Fin n} (hj : j ∉ J) (π : Perm n) :
    ∑ r ∈ Jᶜ, momentRow w (insert j J) (Equiv.swap j r * π) ≤
      momentRow w J π * (Jᶜ.card + Real.exp (3 / 2) * 8 *
        (J.card * w j + ∑ i ∈ J, w i)) := by
  classical
  let T := starts J π
  let v (y : Fin n) := w (π (y + 2))
  let u (r : Fin n) := π.symm r - 2
  have hu : Function.Injective u := fun _ _ e => π.symm.injective (sub_left_inj.mp e)
  have pt (r : Fin n) (hr : r ∈ Jᶜ) :
      momentRow w (insert j J) (Equiv.swap j r * π) ≤
        momentRow w J π * (1 + Real.exp (3 / 2) * charge T v (u r) (w j)) := by
    let σ := Equiv.swap j r * π
    let z (y : Fin n) := w (σ (y + 2))
    have hs : starts (insert j J) σ = insert (u r) T :=
      insert_swap_starts J hj (mem_compl.mp hr) π
    have hu' : u r ∉ T := by simpa [u, T, starts] using mem_compl.mp hr
    have hz (y : Fin n) : 0 ≤ z y ∧ z y ≤ 1 / 2 := hw _
    have he (y : Fin n) (hy : y ∈ T) : z y = v y := by
      have hyj := (mem_filter.mp hy).2
      have h₁ : π (y + 2) ≠ j := fun e => hj (e ▸ hyj)
      have h₂ : π (y + 2) ≠ r := fun e => (mem_compl.mp hr) (e ▸ hyj)
      simp [z, v, σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hx : z (u r) = w j := by simp [z, u, σ, Equiv.Perm.mul_apply]
    change Real.exp (loss (starts (insert j J) σ) z) ≤ _
    rw [hs]
    exact insert_charge T _ hu' v z _ (fun y => (hw _).1) hz he hx
  have hn : 0 ≤ momentRow w J π := Real.exp_nonneg _
  calc
    _ ≤ ∑ r ∈ Jᶜ, momentRow w J π *
          (1 + Real.exp (3 / 2) * charge T v (u r) (w j)) := sum_le_sum pt
    _ = momentRow w J π * (Jᶜ.card +
          Real.exp (3 / 2) * ∑ r ∈ Jᶜ, charge T v (u r) (w j)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]; simp
    _ ≤ _ := by
      rw [mul_assoc (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ hn
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hc := charge_sum T Jᶜ u hu v (fun y => (hw _).1) (w j) (hw _).1
      simpa only [T, v, start_card, sum_starts] using hc

private lemma total_step (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (J : Finset (Fin n)) {j : Fin n} (hj : j ∉ J) :
    (Jᶜ.card : ℝ) * total w (insert j J) ≤ total w J *
      (Jᶜ.card + Real.exp (3 / 2) * 8 * (J.card * w j + ∑ i ∈ J, w i)) := by
  classical
  have hh (r : Fin n) : total w (insert j J) =
      ∑ π : Perm n, momentRow w (insert j J) (Equiv.swap j r * π) :=
    (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap j r)) (momentRow w (insert j J))).symm
  calc
    _ = ∑ _r ∈ Jᶜ, total w (insert j J) := by simp
    _ = ∑ r ∈ Jᶜ, ∑ π : Perm n, momentRow w (insert j J) (Equiv.swap j r * π) :=
      sum_congr rfl fun r _ => hh r
    _ = ∑ π : Perm n, ∑ r ∈ Jᶜ, momentRow w (insert j J) (Equiv.swap j r * π) := sum_comm
    _ ≤ _ := sum_le_sum fun π _ => insertion w hw J hj π
    _ = _ := (sum_mul ..).symm

private lemma total_bound (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (J : Finset (Fin n)) (M : ℕ) (hM : 0 < M) (hfree : M ≤ n - J.card + 1) :
    total w J ≤ n.factorial *
      Real.exp (Real.exp (3 / 2) * 8 * ((J.card : ℝ) - 1) * (∑ i ∈ J, w i) / M) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [total, momentRow, loss, starts, lost, Fintype.card_perm]
  | @insert j J hj ih =>
    have hcard : J.card < n := by
      have hh := card_le_univ (insert j J)
      simpa [card_insert_of_notMem hj, Nat.succ_le_iff] using hh
    rw [card_insert_of_notMem hj] at hfree ⊢
    rw [sum_insert hj]
    let S := ∑ i ∈ J, w i
    let c := Real.exp (3 / 2) * 8
    let k := c * (J.card * w j + S)
    let u := k / (M : ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hS : 0 ≤ S := sum_nonneg fun i _ => (hw _).1
    have hk : 0 ≤ k := by dsimp [k]; positivity [ (hw j).1 ]
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have hA : (M : ℝ) ≤ Jᶜ.card := by
      exact_mod_cast (show M ≤ Jᶜ.card by simp [card_compl]; omega)
    have hAp := hm.trans_le hA
    have hs : k ≤ Jᶜ.card * u := by
      calc
        _ = (M : ℝ) * u := by dsimp [u]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hA hu
    have hfac : Jᶜ.card + k ≤ (Jᶜ.card : ℝ) * Real.exp u := by
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hAp.le]
    have hnn : 0 ≤ total w J := sum_nonneg fun _ _ => Real.exp_nonneg _
    have hstep : total w (insert j J) ≤ total w J * Real.exp u := by
      apply le_of_mul_le_mul_left _ hAp
      calc
        _ ≤ _ := total_step w hw J hj
        _ ≤ total w J * (Jᶜ.card * Real.exp u) := mul_le_mul_of_nonneg_left hfac hnn
        _ = _ := by ring
    apply (hstep.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg _))).trans
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    dsimp only [u, k, c, S]
    push_cast
    exact le_of_eq (by ring)

/-- Exponential moment for missing individual weights on uniform center placements. -/
theorem weighted_crowding (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (J : Finset (Fin n)) :
    (∑ π : Perm n, Real.exp (∑ k ∈ starts J π \ isolated (starts J π), w (π (k + 2)))) /
        n.factorial ≤
      Real.exp (8 * Real.exp (3 / 2) * ((J.card : ℝ) - 1) * (∑ i ∈ J, w i) /
        (Jᶜ.card + 1)) := by
  have h := total_bound w hw J (Jᶜ.card + 1) (by omega) (by simp [card_compl])
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  rw [mul_comm]
  simpa only [total, momentRow, loss, lost, Nat.cast_add, Nat.cast_one,
    mul_comm (Real.exp _) 8] using h

private lemma loss_eq (J : Finset (Fin n)) (π : Perm n) (w : Fin n → ℝ) :
    loss (starts J π) (fun y => w (π (y + 2))) =
      (∑ j ∈ J, w j) - ∑ f : isolated (starts J π), w (π (f.val + 2)) := by
  let T := starts J π
  let v (k : Fin n) := w (π (k + 2))
  have hsub : isolated T ⊆ T := filter_subset _ _
  rw [← sum_starts J π w]
  change (∑ k ∈ T \ isolated T, v k) = (∑ k ∈ T, v k) - ∑ f : isolated T, v f.val
  rw [show (∑ f : isolated T, v f.val) = ∑ k ∈ isolated T, v k from sum_attach _ v,
    sum_sdiff_eq_sub hsub]

end

private lemma density_nonneg (s : StepList n) (B : Finset (Fin n)) (p : Fin n) :
    0 ≤ density s B p := by unfold density; positivity

/-- The width-free stopped scan with the weighted crowding correction. The original weight
of a positive center is three halves its strict straddler density; there is no width test.
The negative term sums only eligible centers and the positive correction sums all centers. -/
theorem treatProb_stopped_weighted (hn : 10 ≤ n) (s : StepList n) (J : Finset (Fin n))
    (hJ : J.Nonempty) (R : ℕ) (δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : 12 ≤ Jᶜ.card - 4 * J.card)
    (hb : Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card) < 1)
    (hp : ∀ j ∈ J, 0 < (s.steps j).1) (hn' : ∀ i ∉ J, (s.steps i).1 < 0) :
    s.treatProb ≤
      2 * J.card * (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R) +
        Real.exp (-(1 - δ) ^ 2 * (∑ j ∈ J, keptWeight s Jᶜ R j) +
          12 * J.card / (Jᶜ.card - 4 * J.card : ℕ) +
          8 * Real.exp (3 / 2) * ((J.card : ℝ) - 1) * (∑ j ∈ J, 3 / 2 * density s Jᶜ j) /
            (Jᶜ.card + 1)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let w := keptWeight s Jᶜ R
  let a := -(1 - δ) ^ 2 * (∑ j ∈ J, w j) + 12 * J.card / (Jᶜ.card - 4 * J.card : ℕ)
  let b := 2 * J.card * (Real.exp 1 * (4 * J.card : ℕ) / (δ * Jᶜ.card)) ^ (δ * R)
  let W (π : Perm n) := momentRow w J π
  have hM : 0 < Jᶜ.card := by omega
  have hw (j : Fin n) : 0 ≤ w j ∧ w j ≤ 1 / 2 := by
    refine ⟨?_, weight_le s _ R j hM⟩
    simp only [w, keptWeight]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (density_nonneg ..)
  have hr (π : Perm n) :
      (((fiber (background (starts J π)) π).filter s.IsSimpleWalk).card : ℝ) /
        Jᶜ.card.factorial ≤ b + Real.exp a * W π := by
    apply (placement_row (by omega) s J π R δ hR hδ hδ' hN hb hp
      (fun i hi => hn' i (mem_compl.mp hi))).trans
    apply add_le_add le_rfl
    simp only [W, momentRow, ← Real.exp_add, Real.exp_le_exp]
    have hd : (1 - δ) ^ 2 ≤ 1 := by nlinarith [mul_pos hδ (sub_pos.mpr hδ')]
    have hc : 0 ≤ loss (starts J π) (fun k => w (π (k + 2))) :=
      sum_nonneg fun k _ => (hw _).1
    have he := mul_le_of_le_one_left hc hd
    rw [loss_eq] at he ⊢
    dsimp only [a, w] at *
    linarith
  have htot := weighted_crowding w hw J
  have hwle : ∑ j ∈ J, w j ≤ ∑ j ∈ J, 3 / 2 * density s Jᶜ j := by
    apply sum_le_sum
    intro j _
    dsimp only [w, keptWeight]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (density_nonneg ..)
  have hj : 1 ≤ (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsum : (∑ π : Perm n, W π) / n.factorial ≤
      Real.exp (8 * Real.exp (3 / 2) * ((J.card : ℝ) - 1) *
        (∑ j ∈ J, 3 / 2 * density s Jᶜ j) / (Jᶜ.card + 1)) := by
    apply htot.trans
    gcongr
  rw [treatProb_rows s J]
  calc
    _ ≤ (∑ π : Perm n, (b + Real.exp a * W π)) / n.factorial :=
      div_le_div_of_nonneg_right (sum_le_sum fun π _ => hr π) (by positivity)
    _ = b + Real.exp a * ((∑ π : Perm n, W π) / n.factorial) := by
      rw [sum_add_distrib, ← mul_sum univ W (Real.exp a), add_div, mul_div_assoc]
      simp [Fintype.card_perm, Nat.factorial_ne_zero]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add]

end
end Rwd.StoppedWindowScan
