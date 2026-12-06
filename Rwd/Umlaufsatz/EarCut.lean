/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.Main

/-!
# Ear-Cut Step for the Discrete Hopf Umlaufsatz

Given a simple polygon `P : SimplePoly K` (`K ≥ 4`) with lex-min vertex `0` and
`0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0)` whose ear triangle `conv(P.v 0, P.v 1, P.v (0-1))`
contains no other vertex `P.v j` (`2 ≤ j ≤ K - 2`), this file constructs the `(K - 1)`-gon
`earCut P`, proves the XOR parity identity `polyCross_earCut`, and establishes the inductive step
`turningSum_and_rightExt_of_earCut`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

namespace SimplePoly

/-- Helper: `(1 : Fin K).val = 1` when `2 ≤ K`. -/
lemma fin_one_val {K : ℕ} [NeZero K] (hK : 2 ≤ K) : (1 : Fin K).val = 1 := by
  have : (1 : Fin K).val = 1 % K := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Helper: `((0 : Fin K) - 1).val = K - 1` when `2 ≤ K`. -/
lemma fin_zero_sub_one_val {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    ((0 : Fin K) - 1).val = K - 1 := by
  have h1v := fin_one_val (K := K) hK
  rw [zero_sub, Fin.val_neg]
  split_ifs with h
  · have := congrArg Fin.val h; rw [h1v] at this; simp at this
  · rw [h1v]

/-- Helper: `(i + 1 : Fin K).val = i.val + 1` when `i.val + 1 < K`. -/
lemma fin_add_one_val_of_lt {K : ℕ} [NeZero K] {i : Fin K} (hi : i.val + 1 < K) :
    (i + 1).val = i.val + 1 := by
  have h1 := fin_one_val (K := K) (by omega)
  change (i.val + (1 : Fin K).val) % K = i.val + 1
  rw [h1, Nat.mod_eq_of_lt hi]

/-- Helper: `(i - 1 : Fin K).val = i.val - 1` when `0 < i.val`. -/
lemma fin_sub_one_val_of_pos {K : ℕ} [NeZero K] {i : Fin K} (hi : 0 < i.val) :
    (i - 1).val = i.val - 1 := by
  rw [Fin.val_sub_one_of_ne_zero fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega]

/-- Helper: `(i + 1 : Fin K) = 0` when `i.val + 1 = K`. -/
lemma fin_add_one_eq_zero {K : ℕ} [NeZero K] {i : Fin K} (hi : i.val + 1 = K) :
    i + 1 = 0 := by
  apply Fin.ext
  by_cases hK : K = 1
  · subst hK; simp
  · have h1 := fin_one_val (K := K) (by omega)
    change (i.val + (1 : Fin K).val) % K = 0
    rw [h1, hi, Nat.mod_self]

/-- Helper: `closedSeg` membership of any non-chord edge of `P` in the ear triangle `T`
occurs only at `P.v 1` or `P.v (0 - 1)`. -/
lemma earCut_edge_inter_tri {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    {j : Fin K} (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ K - 2) :
    ∀ z ∈ closedSeg (P.v j) (P.v (j + 1)),
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) z → z = P.v 1 ∨ z = P.v (0 - 1) := by
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have hj_succ : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
  have hj_ne0 : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hj_nem1 : j ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; omega
  have htri_vert : ∀ k : Fin K, 1 ≤ k.val → k.val ≤ K - 1 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v k) → P.v k = P.v 1 ∨ P.v k = P.v (0 - 1) := by
    intro k hk1 hk2 htri
    by_cases h1 : k.val = 1
    · left; congr 1; exact Fin.ext (by omega)
    · by_cases h2 : k.val = K - 1
      · right; congr 1; exact Fin.ext (by omega)
      · exact False.elim (hno k (by omega) (by omega) htri)
  have he0 : ∀ y ∈ closedSeg (P.v j) (P.v (j + 1)), y ∈ closedSeg (P.v 0) (P.v 1) →
      y = P.v 1 ∧ (P.v j = P.v 1 ∨ P.v (j + 1) = P.v 1) := by
    intro y hyj hy0
    have hinter := P.hinter 0 j hj_ne0.symm
    have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
    rw [h01] at hinter
    have hmem := Set.mem_inter hy0 hyj
    rw [hinter] at hmem
    split_ifs at hmem with h1 h2
    · rw [Set.mem_singleton_iff] at hmem
      exact ⟨by rw [hmem, h1], Or.inl (by rw [h1])⟩
    · exact False.elim (hj_nem1 (by rw [h2]; abel))
    · exact False.elim (Set.notMem_empty _ hmem)
  have he2 : ∀ y ∈ closedSeg (P.v j) (P.v (j + 1)), y ∈ closedSeg (P.v 0) (P.v (0 - 1)) →
      y = P.v (0 - 1) ∧ (P.v j = P.v (0 - 1) ∨ P.v (j + 1) = P.v (0 - 1)) := by
    intro y hyj hy2
    rw [closedSeg_comm] at hy2
    have hinter := P.hinter (0 - 1) j hj_nem1.symm
    rw [sub_add_cancel] at hinter
    have hmem := Set.mem_inter hy2 hyj
    rw [hinter] at hmem
    split_ifs at hmem with h1 h2
    · exact False.elim (hj_ne0 h1)
    · rw [Set.mem_singleton_iff] at hmem
      exact ⟨hmem, Or.inr (by rw [← h2])⟩
    · exact False.elim (Set.notMem_empty _ hmem)
  have hnot_chord : ¬ ((P.v j = P.v 1 ∧ P.v (j + 1) = P.v (0 - 1)) ∨
      (P.v j = P.v (0 - 1) ∧ P.v (j + 1) = P.v 1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · have hj1' := congrArg Fin.val (P.injective_v h1)
      have hj2' := congrArg Fin.val (P.injective_v h2)
      omega
    · have hj1' := congrArg Fin.val (P.injective_v h1); omega
  exact closedSeg_inter_tri_of_no_vert hD
    (htri_vert j (by omega) (by omega))
    (htri_vert (j + 1) (by omega) (by omega))
    he0 he2 hnot_chord (P.hstep j).symm

/-- Construct the `(K - 1)`-gon obtained by cutting off the ear vertex `P.v 0`. -/
def earCut {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) :
    @SimplePoly (K - 1) ⟨by omega⟩ :=
  letI : NeZero (K - 1) := ⟨by omega⟩
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  let ι : Fin (K - 1) → Fin K := fun i ↦ ⟨i.val + 1, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [ι] at this; omega)
  have hι_0 : ι 0 = 1 := Fin.ext (by
    change (0 : Fin (K - 1)).val + 1 = (1 : Fin K).val; rw [h1v]; rfl)
  have hι_last : ∀ i : Fin (K - 1), i.val = K - 2 → ι i = 0 - 1 := fun i hi ↦
    Fin.ext (by dsimp [ι]; omega)
  have hι_succ : ∀ i : Fin (K - 1), i.val < K - 2 → ι (i + 1) = ι i + 1 := fun i hi ↦
    Fin.ext (by
      dsimp [ι]
      rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1),
          fin_add_one_val_of_lt (by dsimp [ι]; omega)])
  have hι_wrap : ∀ i : Fin (K - 1), i.val = K - 2 → ι (i + 1) = 1 := fun i hi ↦ by
    rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1), hι_0]
  have hp1_ne_p2 : P.v 1 ≠ P.v (0 - 1) := fun h ↦ by
    have : P.v 1 - P.v 0 = P.v (0 - 1) - P.v 0 := by rw [h]
    rw [this] at hD; simp only [det2] at hD; linarith
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have hchord_tri : ∀ z ∈ closedSeg (P.v (0 - 1)) (P.v 1),
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) z := by
    rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hz' : P.v (0 - 1) + t • (P.v 1 - P.v (0 - 1)) = (1 - t) • P.v (0 - 1) + t • P.v 1 := by
      ext <;> simp <;> ring
    dsimp only; rw [hz']
    refine ⟨?_, ?_, ?_⟩
    · rw [baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1]; linarith
    · rw [baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p1 hDne).2.1]; linarith
    · rw [baryC_affine, (bary_self_p2 hDne).2.2, (bary_self_p1 hDne).2.2]; linarith
  { hK := by omega
    v := fun i ↦ P.v (ι i)
    hstep := fun i ↦ by
      by_cases hi : i.val < K - 2
      · rw [hι_succ i hi]; exact P.hstep (ι i)
      · have hi' : i.val = K - 2 := by omega
        rw [hι_wrap i hi', hι_last i hi']; exact hp1_ne_p2
    hno_back := fun i c hc heq ↦ by
      by_cases hi1 : i.val < K - 3
      · rw [hι_succ i (by omega), hι_succ (i + 1) (by
          rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)]; omega),
          hι_succ i (by omega)] at heq
        exact P.hno_back (ι i) c hc heq
      · by_cases hi2 : i.val = K - 3
        · -- Vertex `i + 1` is `K - 2` (`p₂`), `i + 1 + 1` is `0` (`p₁`):
          have hi1_val : (i + 1).val = K - 2 := by
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)]; omega
          rw [hι_wrap (i + 1) hi1_val, hι_last (i + 1) hi1_val] at heq
          -- `P.v 1 - P.v (0-1) = c • (P.v (ι i) - P.v (0-1))`
          have hmem_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1))
              (if c ≤ 1 then P.v 1 else P.v (ι i)) := by
            split_ifs with hc1
            · exact ⟨by rw [(bary_self_p1 hDne).1], by rw [(bary_self_p1 hDne).2.1]; norm_num,
                by rw [(bary_self_p1 hDne).2.2]⟩
            · have hcomb : P.v (ι i) = P.v (0 - 1) + c⁻¹ • (P.v 1 - P.v (0 - 1)) := by
                rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul, add_sub_cancel]
              exact hchord_tri _ ⟨c⁻¹, ⟨le_of_lt (inv_pos.mpr hc),
                inv_le_one_of_one_le₀ (le_of_not_ge hc1)⟩, hcomb.symm⟩
          by_cases hc1 : c ≤ 1
          · -- `P.v 1 ∈ closedSeg (P.v (ι i)) (P.v (ι i + 1))` since `P.v (ι i + 1) = P.v (0-1)`:
            have h1_in : P.v 1 ∈ closedSeg (P.v (ι i)) (P.v (ι i + 1)) := by
              have hsucc : ι i + 1 = 0 - 1 := by
                rw [← hι_succ i (by omega), hι_last (i + 1) hi1_val]
              rw [hsucc, closedSeg_comm]
              refine ⟨c, ⟨le_of_lt hc, hc1⟩, ?_⟩
              dsimp only; rw [← heq]; abel
            have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) :=
              ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
            have hinter := P.hinter 0 (ι i) fun h ↦ by
              have := congrArg Fin.val h; dsimp [ι] at this; omega
            have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
            rw [h01] at hinter
            have hsub := Set.mem_inter hmem0 h1_in
            rw [hinter] at hsub
            split_ifs at hsub with h1 h2
            · have := congrArg Fin.val h1; rw [h1v] at this; dsimp [ι] at this; omega
            · have : ι i = 0 - 1 := by rw [h2]; abel
              have := congrArg Fin.val this; dsimp [ι] at this; omega
            · exact Set.notMem_empty _ hsub
          · simp only [hc1, ↓reduceIte] at hmem_tri
            exact hno (ι i) (by dsimp [ι]; omega) (by dsimp [ι]; omega) hmem_tri
        · -- `i.val = K - 2`: `i + 1 = 0` (`p₁`), `i + 1 + 1 = 1` (`P.v 2`):
          have hi' : i.val = K - 2 := by omega
          have hi1_0 : i + 1 = 0 := fin_add_one_eq_zero (by omega)
          have h01' : (0 : Fin (K - 1)) + 1 = 1 := zero_add 1
          rw [hi1_0, h01', hι_0, hι_last i hi'] at heq
          have hι1 : ι 1 = 1 + 1 := Fin.ext (by
            change (1 : Fin (K - 1)).val + 1 = ((1 : Fin K) + 1).val
            rw [fin_one_val (K := K - 1) (by omega), fin_add_one_val_of_lt (by omega), h1v])
          rw [hι1] at heq
          -- `P.v (1 + 1) - P.v 1 = c • (P.v (0-1) - P.v 1)`
          by_cases hc1 : c ≤ 1
          · have hmem : P.v (1 + 1) ∈ closedSeg (P.v (0 - 1)) (P.v 1) := by
              rw [closedSeg_comm]
              refine ⟨c, ⟨le_of_lt hc, hc1⟩, ?_⟩
              dsimp only; rw [← heq]; abel
            exact hno (1 + 1) (by rw [fin_add_one_val_of_lt (by omega)]; omega)
              (by rw [fin_add_one_val_of_lt (by omega)]; omega) (hchord_tri _ hmem)
          · have hmem : P.v (0 - 1) ∈ closedSeg (P.v 1) (P.v (1 + 1)) := by
              refine ⟨c⁻¹, ⟨le_of_lt (inv_pos.mpr hc),
                inv_le_one_of_one_le₀ (le_of_not_ge hc1)⟩, ?_⟩
              dsimp only
              rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul, add_sub_cancel]
            have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
            have h1_nem1 : (1 : Fin K) ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; omega
            have hinter := P.hinter 1 (0 - 1) h1_nem1
            have hsub := Set.mem_inter hmem hmem2
            rw [hinter] at hsub
            split_ifs at hsub with h1 h2
            · have := congrArg Fin.val h1
              rw [fin_add_one_val_of_lt (by omega)] at this; omega
            · rw [sub_add_cancel] at h2
              have := congrArg Fin.val h2; rw [h1v, Fin.val_zero] at this; omega
            · exact Set.notMem_empty _ hsub
    hinter := fun i j hij ↦ by
      by_cases hi : i.val < K - 2 <;> by_cases hj : j.val < K - 2
      · -- Both non-chord edges: directly from `P.hinter (ι i) (ι j)`!
        rw [hι_succ i hi, hι_succ j hj]
        have hne : ι i ≠ ι j := fun h ↦ hij (hι_inj h)
        rw [P.hinter (ι i) (ι j) hne]
        have h1 : (ι j = ι i + 1) ↔ (j = i + 1) := by
          rw [← hι_succ i hi]; exact hι_inj.eq_iff
        have h2 : (ι i = ι j + 1) ↔ (i = j + 1) := by
          rw [← hι_succ j hj]; exact hι_inj.eq_iff
        simp only [h1, h2]
      · -- `i` non-chord, `j` chord (`j.val = K - 2`):
        have hj' : j.val = K - 2 := by omega
        rw [hι_succ i hi, hι_last j hj', hι_wrap j hj']
        have hne1 : j ≠ i + 1 ↔ i.val ≠ K - 3 := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)] at this; omega
        have hne2 : i ≠ j + 1 ↔ i.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : j.val + 1 = K - 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        ext z
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨hzi, hzj⟩
          have hz12 := earCut_edge_inter_tri P hK hD hno (j := ι i)
            (by dsimp [ι]; omega) (by dsimp [ι]; omega) z hzi (hchord_tri z hzj)
          rcases hz12 with rfl | rfl
          · -- `z = P.v 1`: must have `i.val = 0` (`i = j + 1`)!
            have hi0 : i.val = 0 := by
              by_contra hne0
              have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hinter := P.hinter 0 (ι i)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter hmem0 hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha; rw [h1v] at this; dsimp [ι] at this; omega
              · have : ι i = 0 - 1 := by rw [hb]; abel
                have := congrArg Fin.val this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hi0))
            rw [ite_eq_right hj1, ite_eq_left hi1]
            have hi_eq0 : i = 0 := Fin.ext hi0
            rw [hi_eq0, hι_0]; rfl
          · -- `z = P.v (0 - 1)`: must have `i.val = K - 3` (`j = i + 1`)!
            have hi3 : i.val = K - 3 := by
              by_contra hne3
              have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter (0 - 1) (ι i)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have hsub := Set.mem_inter hmem2 hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hi3))
            rw [ite_eq_left hj1]; rfl
        · intro hz
          split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι i + 1 = 0 - 1 := by rw [← hι_succ i hi, ← h1, hι_last j hj']
            exact ⟨by rw [← h1']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι i = 1 := by
              rw [h2, fin_add_one_eq_zero (by omega : j.val + 1 = K - 1), hι_0]
            rw [h2']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- `i` chord (`i.val = K - 2`), `j` non-chord: symmetric to above!
        have hi' : i.val = K - 2 := by omega
        rw [hι_last i hi', hι_wrap i hi', hι_succ j hj]
        have hne1 : j ≠ i + 1 ↔ j.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        have hne2 : i ≠ j + 1 ↔ j.val ≠ K - 3 := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < K - 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < K - 1)] at this; omega
        ext z
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨hzi, hzj⟩
          have hz12 := earCut_edge_inter_tri P hK hD hno (j := ι j)
            (by dsimp [ι]; omega) (by dsimp [ι]; omega) z hzj (hchord_tri z hzi)
          rcases hz12 with rfl | rfl
          · have hj0 : j.val = 0 := by
              by_contra hne0
              have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hinter := P.hinter 0 (ι j)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter hmem0 hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha; rw [h1v] at this; dsimp [ι] at this; omega
              · have : ι j = 0 - 1 := by rw [hb]; abel
                have := congrArg Fin.val this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hj0))
            rw [ite_eq_left hj1]
            have hj_eq0 : j = 0 := Fin.ext hj0
            rw [hj_eq0, hι_0]; rfl
          · have hj3 : j.val = K - 3 := by
              by_contra hne3
              have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter (0 - 1) (ι j)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have hsub := Set.mem_inter hmem2 hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hj3))
            rw [ite_eq_right hj1, ite_eq_left hi1]; rfl
        · intro hz
          split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι j = 1 := by
              rw [h1, fin_add_one_eq_zero (by omega : i.val + 1 = K - 1), hι_0]
            rw [h1']
            exact ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι j + 1 = 0 - 1 := by rw [← hι_succ j hj, ← h2, hι_last i hi']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              by rw [← h2']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- Both `i, j` have `.val = K - 2`, contradicting `i ≠ j`!
        exact False.elim (hij (Fin.ext (by omega))) }

/-- XOR parity identity for `earCut` against `triCross`. -/
lemma polyCross_earCut {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) (q : Plane) :
    let _ : NeZero (K - 1) := ⟨by omega⟩
    P.polyCross q = xor ((earCut P hK hD hno).polyCross q)
      (triCross (P.v 0) (P.v 1) (P.v (0 - 1)) q) := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set P' := earCut P hK hD hno
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have h1v := fin_one_val (K := K) (by omega)
  -- Compare `chainCross P.seq q` and `chainCross P'.seq q`:
  have hmid : ∀ m : ℕ, m ≤ K - 2 →
      chainCross P.seq q (m + 1) = xor (segCross (P.v 0) (P.v 1) q) (chainCross P'.seq q m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [chainCross, Bool.false_xor, Bool.xor_false]
      rw [P.seq_of_lt (by omega), P.seq_of_lt (by omega)]
      have h0 : (⟨0, by omega⟩ : Fin K) = 0 := rfl
      have h1 : (⟨1, by omega⟩ : Fin K) = 1 := Fin.ext (by change 1 = (1 : Fin K).val; rw [h1v])
      rw [h0, h1]
    | succ m ih =>
      have hstep : chainCross P.seq q (m + 1 + 1) =
          xor (chainCross P.seq q (m + 1)) (segCross (P.seq (m + 1)) (P.seq (m + 1 + 1)) q) := rfl
      have hstep' : chainCross P'.seq q (m + 1) =
          xor (chainCross P'.seq q m) (segCross (P'.seq m) (P'.seq (m + 1)) q) := rfl
      rw [hstep, hstep', ih (by omega)]
      have h1 : P.seq (m + 1) = P'.seq m := by
        rw [P.seq_of_lt (by omega), P'.seq_of_lt (by omega)]; rfl
      have h2 : P.seq (m + 2) = P'.seq (m + 1) := by
        rw [P.seq_of_lt (by omega), P'.seq_of_lt (by omega)]; rfl
      rw [h1, h2, Bool.xor_assoc]
  have hP_K : P.polyCross q =
      xor (xor (segCross (P.v 0) (P.v 1) q) (chainCross P'.seq q (K - 2)))
        (segCross (P.v (0 - 1)) (P.v 0) q) := by
    have hKeq : K = (K - 2 + 1) + 1 := by omega
    have h1 : P.polyCross q = chainCross P.seq q ((K - 2 + 1) + 1) := by
      unfold polyCross; congr 1
    rw [h1]
    have hstep : chainCross P.seq q ((K - 2 + 1) + 1) =
        xor (chainCross P.seq q (K - 2 + 1))
          (segCross (P.seq (K - 2 + 1)) (P.seq ((K - 2 + 1) + 1)) q) := rfl
    rw [hstep, hmid (K - 2) (le_refl _)]
    have hseq1 : P.seq (K - 2 + 1) = P.v (0 - 1) := by
      rw [P.seq_of_lt (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
    have hseq2 : P.seq ((K - 2 + 1) + 1) = P.v 0 := by
      rw [← hKeq, P.seq_closed, P.seq_of_lt (by omega)]; rfl
    rw [hseq1, hseq2]
  have hP'_K : P'.polyCross q =
      xor (chainCross P'.seq q (K - 2)) (segCross (P.v (0 - 1)) (P.v 1) q) := by
    have hKeq : K - 1 = (K - 2) + 1 := by omega
    have h1 : P'.polyCross q = chainCross P'.seq q ((K - 2) + 1) := by
      unfold polyCross; congr 1
    rw [h1]
    have hstep : chainCross P'.seq q ((K - 2) + 1) =
        xor (chainCross P'.seq q (K - 2))
          (segCross (P'.seq (K - 2)) (P'.seq ((K - 2) + 1)) q) := rfl
    rw [hstep]
    have hseq1 : P'.seq (K - 2) = P.v (0 - 1) := by
      rw [P'.seq_of_lt (by omega)]; change P.v ⟨K - 2 + 1, _⟩ = P.v (0 - 1)
      congr 1; exact Fin.ext (by dsimp; omega)
    have hseq2 : P'.seq ((K - 2) + 1) = P.v 1 := by
      rw [← hKeq, P'.seq_closed, P'.seq_of_lt (by omega)]
      change P.v ⟨0 + 1, _⟩ = P.v 1
      congr 1; exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
    rw [hseq1, hseq2]
  rw [hP_K, hP'_K, triCross_eq, segCross_comm (P.v (0 - 1)) (P.v 1) q]
  cases segCross (P.v 0) (P.v 1) q <;> cases chainCross P'.seq q (K - 2) <;>
    cases segCross (P.v (0 - 1)) (P.v 0) q <;> cases segCross (P.v 1) (P.v (0 - 1)) q <;> rfl

/-- In `earCut P`, any point `q` strictly inside `T = conv(p₀, p₁, p₂)` (or at `p₀` itself)
has `P'.polyCross q = false`. -/
lemma earCut_polyCross_eq_false_of_baryA_pos {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    {q : Plane} (hq_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) q)
    (hqA : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) q) :
    let _ : NeZero (K - 1) := ⟨by omega⟩
    (earCut P hK hD hno).polyCross q = false := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set P' := earCut P hK hD hno
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  -- Step 1: `P'.polyCross q = P'.polyCross (P.v 0)` because `[P.v 0, q] ⊂ T` with `baryA > 0`
  -- avoids all edges of `P'`!
  have h_eq0 : P'.polyCross q = P'.polyCross (P.v 0) := by
    symm
    apply P'.polyCross_eq_of_seg_disjoint
    intro i
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_edge
    rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
    have hzt' : z = (1 - t) • P.v 0 + t • q := by rw [← hzt]; ext <;> simp <;> ring
    have hzA : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) z := by
      rw [hzt', baryA_affine, (bary_self_p0 hDne).1]
      rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
    have hz_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) z := by
      refine ⟨le_of_lt hzA, ?_, ?_⟩
      · rw [hzt', baryB_affine, (bary_self_p0 hDne).2.1]; nlinarith [hq_tri.2.1]
      · rw [hzt', baryC_affine, (bary_self_p0 hDne).2.2]; nlinarith [hq_tri.2.2]
    by_cases hi : i.val < K - 2
    · have hi_succ : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
      have hz_P : z ∈ closedSeg (P.v ⟨i.val + 1, by omega⟩)
          (P.v (⟨i.val + 1, by omega⟩ + 1)) := by
        have hsucc : (⟨i.val + 1, by omega⟩ : Fin K) + 1 = ⟨(i + 1).val + 1, by omega⟩ :=
          Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)]; dsimp only; omega)
        rw [hsucc]; exact hz_edge
      have hz12 := earCut_edge_inter_tri P hK hD hno (j := ⟨i.val + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega) z hz_P hz_tri
      rcases hz12 with rfl | rfl
      · linarith [(bary_self_p1 hDne).1]
      · linarith [(bary_self_p2 hDne).1]
    · -- Chord edge `i.val = K - 2`: `baryA = 0` on `[p₂, p₁]`, contradicting `hzA`!
      have hi' : i.val = K - 2 := by omega
      have hv1 : P'.v i = P.v (0 - 1) := by
        change P.v ⟨i.val + 1, _⟩ = P.v (0 - 1); congr 1; exact Fin.ext (by dsimp; omega)
      have hv2 : P'.v (i + 1) = P.v 1 := by
        rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1)]
        change P.v ⟨0 + 1, _⟩ = P.v 1; congr 1
        exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
      rw [hv1, hv2] at hz_edge
      rcases hz_edge with ⟨s, _, hzs⟩
      have hzs' : z = (1 - s) • P.v (0 - 1) + s • P.v 1 := by rw [← hzs]; ext <;> simp <;> ring
      have : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) z = 0 := by
        rw [hzs', baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1]; ring
      linarith
  -- Step 2: `P'.polyCross (P.v 0) = P'.polyCross ((P.v 0).1 - 1, (P.v 0).2) = false`!
  set q_far : Plane := ((P.v 0).1 - 1, (P.v 0).2)
  have h_far_false : P'.polyCross q_far = false := by
    have hlt_all : ∀ i : Fin (K - 1), q_far.1 < (P'.v i).1 := fun i ↦ by
      rcases hmin ⟨i.val + 1, by omega⟩ with h | ⟨heq, _⟩
      · dsimp [q_far, P', earCut]; linarith
      · dsimp [q_far, P', earCut]; linarith
    have hloop : ∀ k : ℕ, k ≤ K - 1 → chainCross P'.seq q_far k = false := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [chainCross]
        rw [ih (by omega), P'.seq_of_lt (by omega), P'.seq_succ ⟨k, by omega⟩,
          segCross_of_lt_x (hlt_all _) (hlt_all _)]
        rfl
    exact hloop (K - 1) (le_refl _)
  have h_eq_far : P'.polyCross (P.v 0) = P'.polyCross q_far := by
    apply P'.polyCross_eq_of_seg_disjoint
    intro i
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_edge
    rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
    have hzx : z.1 ≤ (P.v 0).1 := by
      rw [← hzt]; simp [q_far]; linarith
    -- Every point on any edge of `P'` has `x ≥ (P.v 0).1`, forcing `t = 0` and `z = P.v 0`!
    have hge_edge : (P.v 0).1 ≤ z.1 := by
      rcases hz_edge with ⟨s, ⟨hs0, hs1⟩, hzs⟩
      have h1 : (P.v 0).1 ≤ (P'.v i).1 := by
        rcases hmin ⟨i.val + 1, by omega⟩ with h | ⟨heq, _⟩
        · exact le_of_lt h
        · exact le_of_eq heq
      have h2 : (P.v 0).1 ≤ (P'.v (i + 1)).1 := by
        rcases hmin ⟨(i + 1).val + 1, by have := (i + 1).isLt; omega⟩ with h | ⟨heq, _⟩
        · exact le_of_lt h
        · exact le_of_eq heq
      rw [← hzs]; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; nlinarith
    have ht0' : t = 0 := by
      have hx : (P.v 0).1 + t * (((P.v 0).1 - 1) - (P.v 0).1) = z.1 := by
        simpa [q_far] using congrArg Prod.fst hzt
      linarith
    subst ht0'
    have hzp0 : z = P.v 0 := by simpa using hzt.symm
    subst hzp0
    -- Now `P.v 0 ∈ edge i` of `P'`, impossible because `baryA (P.v 0) = 1 > 0`!
    by_cases hi : i.val < K - 2
    · have hi_succ : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
      have hz_P : P.v 0 ∈ closedSeg (P.v ⟨i.val + 1, by omega⟩)
          (P.v (⟨i.val + 1, by omega⟩ + 1)) := by
        have hsucc : (⟨i.val + 1, by omega⟩ : Fin K) + 1 = ⟨(i + 1).val + 1, by omega⟩ :=
          Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)]; dsimp only; omega)
        rw [hsucc]; exact hz_edge
      have hz12 := earCut_edge_inter_tri P hK hD hno (j := ⟨i.val + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega) (P.v 0) hz_P
        ⟨by rw [(bary_self_p0 hDne).1]; norm_num, by rw [(bary_self_p0 hDne).2.1],
         by rw [(bary_self_p0 hDne).2.2]⟩
      rcases hz12 with h | h
      · have := congrArg Fin.val (P.injective_v h); rw [Fin.val_zero, h1v] at this; omega
      · have := congrArg Fin.val (P.injective_v h); rw [Fin.val_zero, hm1v] at this; omega
    · have hi' : i.val = K - 2 := by omega
      have hv1 : P'.v i = P.v (0 - 1) := by
        change P.v ⟨i.val + 1, _⟩ = P.v (0 - 1); congr 1; exact Fin.ext (by dsimp; omega)
      have hv2 : P'.v (i + 1) = P.v 1 := by
        rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1)]
        change P.v ⟨0 + 1, _⟩ = P.v 1; congr 1
        exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
      rw [hv1, hv2] at hz_edge
      rcases hz_edge with ⟨s, _, hzs⟩
      have hzs' : P.v 0 = (1 - s) • P.v (0 - 1) + s • P.v 1 := by rw [← hzs]; ext <;> simp <;> ring
      have : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v 0) = 0 := by
        conv_lhs => arg 4; rw [hzs']
        rw [baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1]; ring
      rw [(bary_self_p0 hDne).1] at this; norm_num at this
  rw [h_eq0, h_eq_far, h_far_false]

set_option maxHeartbeats 800000 in
-- Ear-cut orientation, turning sum, and three-case exterior-parity transfer.
/-- **Ear-cut inductive step**: Given the inductive hypothesis for all `(K - 1)`-gons,
proves `P.turningSum = 2π ∧ P.HasRightExt` in the ear-cut case. -/
lemma turningSum_and_rightExt_of_earCut {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    (ih : let _ : NeZero (K - 1) := ⟨by omega⟩
      ∀ Q : SimplePoly (K - 1), (∀ j, lexLe (Q.v 0) (Q.v j)) →
        0 < det2 (Q.edge (0 - 1)) (Q.edge 0) → Q.turningSum = 2 * Real.pi ∧ Q.HasRightExt) :
    P.turningSum = 2 * Real.pi ∧ P.HasRightExt := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set P' := earCut P hK hD hno
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  set last : Fin (K - 1) := ⟨K - 2, by omega⟩
  have hlast_eq : last = 0 - 1 := Fin.ext (by
    dsimp [last]; exact (fin_zero_sub_one_val (K := K - 1) (by omega)).symm)
  have hP'0 : P'.v 0 = P.v 1 := by
    change P.v ⟨0 + 1, _⟩ = P.v 1; congr 1
    exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
  have hP'last : P'.v last = P.v (0 - 1) := by
    change P.v ⟨K - 2 + 1, _⟩ = P.v (0 - 1); congr 1; exact Fin.ext (by dsimp; omega)
  have hlast_succ : last + 1 = 0 := fin_add_one_eq_zero (by dsimp [last]; omega)
  have hP'_chord : P'.edge last = P.v 1 - P.v (0 - 1) := by
    simp only [edge, hlast_succ, hP'0, hP'last]
  -- Step 1: Show `P'` has `turningSum = 2π ∧ HasRightExt` by ruling out the CW orientation!
  have hP'_ccw : P'.turningSum = 2 * Real.pi ∧ P'.HasRightExt := by
    obtain ⟨i', hi'⟩ := P'.exists_lexMin
    have hdet_ne := P'.det2_ne_zero_of_lexMin hi'
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · -- Contradiction: if `P'` is CW, then `P'.reverse.shift` gives `P'.reverse.HasRightExt`!
      exfalso
      set R := P'.reverse
      set j' : Fin (K - 1) := i'.rev
      have hj'_min : ∀ j, lexLe (R.v j') (R.v j) := fun j ↦ by
        simp only [R, reverse, j', Fin.rev_rev]; exact hi' j.rev
      have hrev_add : ∀ a : Fin (K - 1), (a + 1).rev = a.rev - 1 := fun a ↦ by
        apply Fin.ext
        by_cases ha : a.val + 1 < K - 1
        · rw [Fin.val_rev, fin_add_one_val_of_lt ha,
              fin_sub_one_val_of_pos (by rw [Fin.val_rev]; omega), Fin.val_rev]; omega
        · have ha' : a.val + 1 = K - 1 := by omega
          rw [fin_add_one_eq_zero ha']
          have harev : a.rev = 0 := Fin.ext (by rw [Fin.val_rev, Fin.val_zero]; omega)
          rw [harev, fin_zero_sub_one_val (K := K - 1) (by omega), Fin.val_rev, Fin.val_zero]
      have hrev_sub : ∀ a : Fin (K - 1), (a - 1).rev = a.rev + 1 := fun a ↦ by
        have h := hrev_add (a - 1); rw [sub_add_cancel] at h
        have := congrArg (· + 1) h; simpa using this.symm
      have hj'_pos : 0 < det2 (R.edge (j' - 1)) (R.edge j') := by
        have hrev_e1 : R.edge (j' - 1) = -P'.edge i' := by
          simp only [R, reverse, edge, j', sub_add_cancel, Fin.rev_rev, hrev_sub, neg_sub]
        have hrev_e2 : R.edge j' = -P'.edge (i' - 1) := by
          simp only [R, reverse, edge, j', Fin.rev_rev, hrev_add, sub_add_cancel, neg_sub]
        rw [hrev_e1, hrev_e2]
        have : det2 (-P'.edge i') (-P'.edge (i' - 1)) = -det2 (P'.edge (i' - 1)) (P'.edge i') := by
          simp [det2]; ring
        linarith
      have hR_shift := ih (R.shift j')
        (fun j ↦ by simp only [shift, zero_add]; exact hj'_min (j + j'))
        (by
          have h1 : (R.shift j').edge (0 - 1) = R.edge (j' - 1) := by
            simp only [shift, edge, sub_add_cancel, zero_add]; congr 2; abel
          have h2 : (R.shift j').edge 0 = R.edge j' := by
            simp only [shift, edge, zero_add]; congr 2; abel
          rw [h1, h2]; exact hj'_pos)
      have hR_ext : R.HasRightExt := (hasRightExt_shift R j').mp hR_shift.2
      -- Test `hR_ext` at the reversed chord edge `last` of `R`:
      -- `R.v last = P.v 1` and `R.v 0 = P.v (0 - 1)`!
      have hlast_rev : last.rev = 0 := Fin.ext (by rw [Fin.val_rev]; dsimp [last]; omega)
      have h0_rev : (0 : Fin (K - 1)).rev = last :=
        Fin.ext (by rw [Fin.val_rev]; dsimp [last]; omega)
      have hR_last : R.v last = P.v 1 := by simp only [R, reverse, hlast_rev, hP'0]
      have hR0 : R.v 0 = P.v (0 - 1) := by simp only [R, reverse, h0_rev, hP'last]
      have hR_mid : R.midEdge last = (1 / 2 : ℝ) • (P.v 1 + P.v (0 - 1)) := by
        simp only [midEdge, hlast_succ, hR_last, hR0]
      have hR_edge : R.edge last = P.v (0 - 1) - P.v 1 := by
        simp only [edge, hlast_succ, hR_last, hR0]
      obtain ⟨δ, hδ, hExtL⟩ := hR_ext last
      set u := P.v (0 - 1) - P.v 1
      have hu_ne : u ≠ 0 := fun h ↦ by
        have : P.v (0 - 1) - P.v 0 = P.v 1 - P.v 0 := by
          have := congrArg (fun x ↦ x + (P.v 1 - P.v 0)) h
          simpa [u] using this
        rw [this] at hD; simp only [det2] at hD; linarith
      set cB := -baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) +
        baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last - rightNormal u)
      set cC := -baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) +
        baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last - rightNormal u)
      set ε : ℝ := min (δ / 2) (1 / (4 * (|cB| + |cC| + 1)))
      have hε0 : 0 < ε := lt_min (by linarith) (div_pos one_pos (by positivity))
      have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      set q : Plane := R.midEdge last - ε • rightNormal u
      have hmid_eq : R.midEdge last = (1 - (1 / 2 : ℝ)) • P.v 1 + (1 / 2 : ℝ) • P.v (0 - 1) := by
        rw [hR_mid]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] <;> ring
      have hq_lin : ∀ (f : Plane → ℝ),
          (∀ a b t, f ((1 - t) • a + t • b) = (1 - t) * f a + t * f b) →
          f q = (1 - ε) * f (R.midEdge last) + ε * f (R.midEdge last - rightNormal u) := by
        intro f hf
        have : q = (1 - ε) • R.midEdge last + ε • (R.midEdge last - rightNormal u) := by
          ext <;> simp only [q, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [this, hf]
      have hqA : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) q := by
        have hcalc : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) q =
            ε * (u.1 ^ 2 + u.2 ^ 2) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
          simp only [baryA, q, hR_mid, det2, rightNormal, u, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          congr 1; ring
        rw [hcalc]
        have hu2 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
          have := det2_rightNormal_neg hu_ne
          rw [det2_rightNormal] at this; linarith
        exact div_pos (mul_pos hε0 hu2) hD
      have hqB : 0 < baryB (P.v 0) (P.v 1) (P.v (0 - 1)) q := by
        rw [hq_lin _ (baryB_affine _ _ _)]
        have hmB : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) = 1 / 2 := by
          rw [hmid_eq, baryB_affine, (bary_self_p1 hDne).2.1, (bary_self_p2 hDne).2.1]; ring
        have heq : (1 - ε) * baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) +
            ε * baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last - rightNormal u) =
            1 / 2 + ε * cB := by dsimp [cB]; rw [hmB]; ring
        rw [heq]
        have hεc : ε * (|cB| + |cC| + 1) ≤ 1 / 4 := by
          have h1 : ε ≤ 1 / (4 * (|cB| + |cC| + 1)) := min_le_right _ _
          have hp : (0 : ℝ) < |cB| + |cC| + 1 := by positivity
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
          rwa [show 1 / (4 * (|cB| + |cC| + 1)) * (|cB| + |cC| + 1) = 1 / 4 by
            field_simp [ne_of_gt hp]] at this
        have : -cB ≤ |cB| + |cC| + 1 := by linarith [neg_le_abs cB, abs_nonneg cC]
        nlinarith
      have hqC : 0 < baryC (P.v 0) (P.v 1) (P.v (0 - 1)) q := by
        rw [hq_lin _ (baryC_affine _ _ _)]
        have hmC : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) = 1 / 2 := by
          rw [hmid_eq, baryC_affine, (bary_self_p1 hDne).2.2, (bary_self_p2 hDne).2.2]; ring
        have heq : (1 - ε) * baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last) +
            ε * baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (R.midEdge last - rightNormal u) =
            1 / 2 + ε * cC := by dsimp [cC]; rw [hmC]; ring
        rw [heq]
        have hεc : ε * (|cB| + |cC| + 1) ≤ 1 / 4 := by
          have h1 : ε ≤ 1 / (4 * (|cB| + |cC| + 1)) := min_le_right _ _
          have hp : (0 : ℝ) < |cB| + |cC| + 1 := by positivity
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
          rwa [show 1 / (4 * (|cB| + |cC| + 1)) * (|cB| + |cC| + 1) = 1 / 4 by
            field_simp [ne_of_gt hp]] at this
        have : -cC ≤ |cB| + |cC| + 1 := by linarith [neg_le_abs cC, abs_nonneg cB]
        nlinarith
      have htrue : R.polyCross q = true := by
        have := (hExtL ε hε0 hε_lt).2
        rwa [hR_edge] at this
      have hfalse : P'.polyCross q = false :=
        earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno
          ⟨le_of_lt hqA, le_of_lt hqB, le_of_lt hqC⟩ hqA
      rw [polyCross_reverse P' q, hfalse] at htrue
      exact Bool.false_ne_true htrue
    · -- `0 < det2` at `i'`: apply IH to `P'.shift i'`!
      have hshift := ih (P'.shift i')
        (fun j ↦ by simp only [shift, zero_add]; exact hi' (j + i'))
        (by
          have h1 : (P'.shift i').edge (0 - 1) = P'.edge (i' - 1) := by
            simp only [shift, edge, sub_add_cancel, zero_add]; congr 2; abel
          have h2 : (P'.shift i').edge 0 = P'.edge i' := by
            simp only [shift, edge, zero_add]; congr 2; abel
          rw [h1, h2]; exact hpos)
      exact ⟨by rw [← P'.turningSum_shift i']; exact hshift.1,
             (hasRightExt_shift P' i').mp hshift.2⟩
  -- Step 2: Turning sum `P.turningSum = P'.turningSum = 2π`!
  have hturn : P.turningSum = 2 * Real.pi := by
    have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
    set e₀ := P.edge 0
    set e₁ := P.edge 1
    set eL := P.edge (0 - 1 - 1)
    set eM := P.edge (0 - 1)
    set d := P'.edge last
    have he₀ : e₀ = P.v 1 - P.v 0 := by simp [e₀, edge, h01]
    have heM : eM = P.v 0 - P.v (0 - 1) := by simp [eM, edge]
    have hd_eq : d = P.v 1 - P.v (0 - 1) := hP'_chord
    -- Triangle `(e₀, -d, eM)` has `e₀ + (-d) + eM = 0` and `0 < det2 e₀ (-d)`:
    have htri_sum : turnAngle e₀ (-d) + turnAngle (-d) eM + turnAngle eM e₀ = 2 * Real.pi := by
      apply turnAngle_triangle_pos
      · rw [he₀, hd_eq, heM]; abel
      · rw [he₀, hd_eq]
        have : det2 (P.v 1 - P.v 0) (-(P.v 1 - P.v (0 - 1))) =
            det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by simp [det2]; ring
        linarith
    -- At `p₁` (`vertex 0` of `P'`): `P'.edge 0 = e₁`, `P'.edge (0 - 1) = d`.
    have hP'_e0 : P'.edge 0 = e₁ := by
      simp only [edge, zero_add, hP'0, e₁]
      congr 1
      change P.v ⟨(1 : Fin (K - 1)).val + 1, _⟩ = P.v (1 + 1)
      congr 1; apply Fin.ext; dsimp only
      rw [fin_one_val (K := K - 1) (by omega), fin_add_one_val_of_lt (by omega), h1v]
    have hP'_em1 : P'.edge (0 - 1) = d := by rw [← hlast_eq]
    have hP'_eL : P'.edge (last - 1) = eL := by
      have hl1 : (last - 1).val = K - 3 := by
        rw [fin_sub_one_val_of_pos (by dsimp [last]; omega)]; dsimp [last]; omega
      have h0m2 : ((0 : Fin K) - 1 - 1).val = K - 2 := by
        rw [fin_sub_one_val_of_pos (by omega), hm1v]; omega
      simp only [edge, sub_add_cancel, hP'last, eL]
      congr 1
      change P.v ⟨(last - 1).val + 1, _⟩ = P.v (0 - 1 - 1)
      congr 1; exact Fin.ext (by dsimp; omega)
    -- Apply `ccwAngle_lt_of_rightExt` on `P'` at `0` with `w = -e₀ = P.v 0 - P.v 1`:
    have hccw_p1 : ccwAngle (-d) (-e₀) < ccwAngle (-d) e₁ := by
      have hlt := ccwAngle_lt_of_rightExt P' hP'_ccw.2 0 (w := -e₀)
        (neg_ne_zero.mpr (P.edge_ne_zero 0))
        (by
          intro c hc heq
          have := P.hno_back 0 c⁻¹ (inv_pos.mpr hc)
          rw [h01] at this; apply this
          rw [hP'_e0] at heq
          have heq' : P.v 0 - P.v 1 = c • (P.v (1 + 1) - P.v 1) := by
            simpa [e₀, e₁, edge, h01] using heq
          rw [heq', smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul])
        (by
          intro c hc heq
          rw [hP'_em1, he₀, hd_eq] at heq
          have hdet0 : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) = 0 := by
            have h1 := congrArg (fun x ↦ det2 (P.v 1 - P.v 0) x) heq
            simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
            have : -(c * ((P.v 1).1 - (P.v 0).1) * ((P.v 1).2 - (P.v (0 - 1)).2) -
              c * ((P.v 1).2 - (P.v 0).2) * ((P.v 1).1 - (P.v (0 - 1)).1)) = 0 := by linarith
            have hc_ne : c ≠ 0 := ne_of_gt hc
            have hfac : c * (((P.v 1).1 - (P.v 0).1) * ((P.v (0 - 1)).2 - (P.v 0).2) -
              ((P.v 1).2 - (P.v 0).2) * ((P.v (0 - 1)).1 - (P.v 0).1)) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).resolve_left hc_ne
          linarith)
        ⟨1, one_pos, fun ε hε0 hε1 ↦ by
          have hqeq : P'.v 0 + ε • (-e₀) = (1 - ε) • P.v 1 + ε • P.v 0 := by
            rw [hP'0, he₀]; ext <;> simp <;> ring
          rw [hqeq]
          refine earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno ⟨?_, ?_, ?_⟩ ?_
          · rw [baryA_affine, (bary_self_p1 hDne).1, (bary_self_p0 hDne).1]; linarith
          · rw [baryB_affine, (bary_self_p1 hDne).2.1, (bary_self_p0 hDne).2.1]; linarith
          · rw [baryC_affine, (bary_self_p1 hDne).2.2, (bary_self_p0 hDne).2.2]; linarith
          · rw [baryA_affine, (bary_self_p1 hDne).1, (bary_self_p0 hDne).1]; linarith⟩
      rw [hP'_e0, hP'_em1] at hlt
      have hccw_lt1 : ccwAngle e₁ (-d) < 2 * Real.pi := by
        refine lt_of_le_of_ne ccwAngle_le_two_pi fun heq ↦ ?_
        obtain ⟨c, hc, hce⟩ := eq_pos_smul_rotAng_ccwAngle (P.edge_ne_zero 1)
          (neg_ne_zero.mpr (P'.edge_ne_zero last))
        rw [heq] at hce
        have hrot : rotAng (2 * Real.pi) e₁ = e₁ := by
          ext <;> simp [rotAng, Real.cos_two_pi, Real.sin_two_pi]
        rw [hrot] at hce
        have hback := P'.hno_back last c⁻¹ (inv_pos.mpr hc)
        rw [hlast_succ] at hback; apply hback
        have heq' : P'.v (0 + 1) - P'.v 0 = c⁻¹ • (P'.v last - P'.v 0) := by
          have : P'.v last - P'.v 0 = -d := by simp [d, edge, hlast_succ]
          rw [this, hce, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
          exact hP'_e0
        exact heq'
      have hccw_lt2 : ccwAngle e₁ (-e₀) < 2 * Real.pi := by
        refine lt_of_le_of_ne ccwAngle_le_two_pi fun heq ↦ ?_
        obtain ⟨c, hc, hce⟩ := eq_pos_smul_rotAng_ccwAngle (P.edge_ne_zero 1)
          (neg_ne_zero.mpr (P.edge_ne_zero 0))
        rw [heq] at hce
        have hrot : rotAng (2 * Real.pi) e₁ = e₁ := by
          ext <;> simp [rotAng, Real.cos_two_pi, Real.sin_two_pi]
        rw [hrot] at hce
        have hback := P.hno_back 0 c⁻¹ (inv_pos.mpr hc)
        rw [h01] at hback; apply hback
        have hce' : P.v 0 - P.v 1 = c • (P.v (1 + 1) - P.v 1) := by
          simpa [e₀, e₁, edge, h01] using hce
        rw [hce', smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
      exact ccwAngle_cyclic_lt (P.edge_ne_zero 1) (neg_ne_zero.mpr (P'.edge_ne_zero last))
        (neg_ne_zero.mpr (P.edge_ne_zero 0)) hccw_lt1 hccw_lt2 hlt
    have hsplit_p1 : turnAngle d e₁ + turnAngle e₀ (-d) = turnAngle e₀ e₁ + Real.pi :=
      turnAngle_split_far (P'.edge_ne_zero last) (P.edge_ne_zero 0) (P.edge_ne_zero 1)
        (by
          intro c hc heq
          rw [he₀, hd_eq] at heq
          have h1 := congrArg (fun x ↦ det2 (P.v 1 - P.v 0) x) heq
          simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
          have hfac : c * (((P.v 1).1 - (P.v 0).1) * ((P.v (0 - 1)).2 - (P.v 0).2) -
            ((P.v 1).2 - (P.v 0).2) * ((P.v (0 - 1)).1 - (P.v 0).1)) = 0 := by linarith
          have h0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hc)
          simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith)
        (by
          intro c hc heq
          have hback := P'.hno_back last c (hc)
          rw [hlast_succ] at hback; apply hback
          have h1 : P'.v last - P'.v 0 = -d := by simp [d, edge, hlast_succ]
          rw [h1]; change P'.edge 0 = c • -d; rw [hP'_e0]; exact heq)
        (by
          intro c hc heq
          have hback := P.hno_back 0 c hc
          rw [h01] at hback; apply hback
          simpa [e₀, e₁, edge, h01] using heq)
        hccw_p1
    -- Apply `ccwAngle_lt_of_rightExt` on `P'` at `last` with `w = eM = P.v 0 - P.v (0 - 1)`:
    have hccw_p2 : ccwAngle d (-eL) < ccwAngle d eM := by
      have hlt := ccwAngle_lt_of_rightExt P' hP'_ccw.2 last (w := eM)
        (P.edge_ne_zero (0 - 1))
        (by
          intro c hc heq
          rw [heM] at heq; change P.v 0 - P.v (0 - 1) = c • d at heq; rw [hd_eq] at heq
          have h1 := congrArg (fun x ↦ det2 (P.v 0 - P.v (0 - 1)) x) heq
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h1
          have hfac : c * (((P.v 1).1 - (P.v 0).1) * ((P.v (0 - 1)).2 - (P.v 0).2) -
            ((P.v 1).2 - (P.v 0).2) * ((P.v (0 - 1)).1 - (P.v 0).1)) = 0 := by linarith
          have h0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hc)
          simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith)
        (by
          intro c hc heq
          rw [hP'_eL] at heq
          have hback := P.hno_back (0 - 1 - 1) c hc
          rw [sub_add_cancel] at hback; apply hback
          simpa [eL, eM, edge, sub_add_cancel] using heq)
        ⟨1, one_pos, fun ε hε0 hε1 ↦ by
          have hqeq : P'.v last + ε • eM = (1 - ε) • P.v (0 - 1) + ε • P.v 0 := by
            rw [hP'last, heM]; ext <;> simp <;> ring
          rw [hqeq]
          refine earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno ⟨?_, ?_, ?_⟩ ?_
          · rw [baryA_affine, (bary_self_p2 hDne).1, (bary_self_p0 hDne).1]; linarith
          · rw [baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p0 hDne).2.1]; linarith
          · rw [baryC_affine, (bary_self_p2 hDne).2.2, (bary_self_p0 hDne).2.2]; linarith
          · rw [baryA_affine, (bary_self_p2 hDne).1, (bary_self_p0 hDne).1]; linarith⟩
      rwa [hP'_eL] at hlt
    have hsplit_p2 : turnAngle (-d) eM + turnAngle eL d = turnAngle eL eM + Real.pi := by
      have h := turnAngle_split_far (d := -d) (f_in := eL) (f_out := eM)
        (neg_ne_zero.mpr (P'.edge_ne_zero last))
        (P.edge_ne_zero (0 - 1 - 1)) (P.edge_ne_zero (0 - 1))
        (by
          intro c hc heq
          rw [neg_neg] at heq
          have hback := P'.hno_back (last - 1) c⁻¹ (inv_pos.mpr hc)
          rw [sub_add_cancel] at hback; apply hback
          rw [← hP'_eL] at heq
          have h1 : P'.v (last - 1) - P'.v last = -P'.edge (last - 1) := by
            simp [edge, sub_add_cancel]
          rw [h1, heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]; rfl)
        (by
          intro c hc heq
          rw [neg_neg, heM, hd_eq] at heq
          have h1 := congrArg (fun x ↦ det2 (P.v 0 - P.v (0 - 1)) x) heq
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h1
          have hfac : c * (((P.v 1).1 - (P.v 0).1) * ((P.v (0 - 1)).2 - (P.v 0).2) -
            ((P.v 1).2 - (P.v 0).2) * ((P.v (0 - 1)).1 - (P.v 0).1)) = 0 := by linarith
          have h0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hc)
          simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith)
        (by
          intro c hc heq
          have hback := P.hno_back (0 - 1 - 1) c hc
          rw [sub_add_cancel] at hback; apply hback
          simpa [eL, eM, edge, sub_add_cancel] using heq)
        (by rw [neg_neg]; exact hccw_p2)
      rwa [neg_neg] at h
    -- Relate `P.turningSum` and `P'.turningSum` by splitting off `{0, 1, 0 - 1}` vs `{0, last}`:
    have hsum_diff : P.turningSum - P'.turningSum =
        (turnAngle eM e₀ + turnAngle e₀ e₁ + turnAngle eL eM) -
        (turnAngle d e₁ + turnAngle eL d) := by
      have hreidx : ∀ {N : ℕ} [NeZero N] (Q : SimplePoly N),
          Q.turningSum = ∑ i : Fin N, turnAngle (Q.edge (i - 1)) (Q.edge i) := by
        intro N _ Q
        unfold turningSum
        refine Equiv.sum_comp (Equiv.subRight (1 : Fin N))
          (fun i ↦ turnAngle (Q.edge i) (Q.edge (i + 1))) |>.symm.trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [hreidx P, hreidx P']
      have hP_split : ∑ i : Fin K, turnAngle (P.edge (i - 1)) (P.edge i) =
          turnAngle eM e₀ + turnAngle e₀ e₁ + turnAngle eL eM +
          ∑ i ∈ ((Finset.univ.erase (0 : Fin K)).erase 1).erase (0 - 1),
            turnAngle (P.edge (i - 1)) (P.edge i) := by
        have hm1_ne0 : (0 : Fin K) - 1 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [hm1v, Fin.val_zero] at this; omega
        have hm1_ne1 : (0 : Fin K) - 1 ≠ 1 := fun h ↦ by
          have := congrArg Fin.val h; rw [hm1v, h1v] at this; omega
        have h1_ne0 : (1 : Fin K) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [h1v, Fin.val_zero] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1_ne0, Finset.mem_univ 1⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm1_ne1,
              Finset.mem_erase.mpr ⟨hm1_ne0, Finset.mem_univ (0 - 1)⟩⟩)]
        have h1sub : (1 : Fin K) - 1 = 0 := sub_self 1
        rw [h1sub]; ring
      have hP'_split : ∑ i : Fin (K - 1), turnAngle (P'.edge (i - 1)) (P'.edge i) =
          turnAngle d e₁ + turnAngle eL d +
          ∑ i ∈ (Finset.univ.erase (0 : Fin (K - 1))).erase last,
            turnAngle (P'.edge (i - 1)) (P'.edge i) := by
        have hlast_ne0 : last ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp [last] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K - 1))),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne0, Finset.mem_univ last⟩)]
        rw [hP'_e0, hP'_em1, hP'_eL]; ring
      have hrest :
          ∑ i ∈ ((Finset.univ.erase (0 : Fin K)).erase 1).erase (0 - 1),
            turnAngle (P.edge (i - 1)) (P.edge i) =
          ∑ i ∈ (Finset.univ.erase (0 : Fin (K - 1))).erase last,
            turnAngle (P'.edge (i - 1)) (P'.edge i) := by
        symm
        refine Finset.sum_bij (fun (i : Fin (K - 1)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin K))
          ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
          have hil : i.val ≠ K - 2 := fun h ↦ hi.1 (Fin.ext h)
          refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [hm1v] at this; dsimp at this; omega,
                  fun h ↦ by have := congrArg Fin.val h; rw [h1v] at this; dsimp at this; omega,
                  fun h ↦ by
                    have := congrArg Fin.val h; rw [Fin.val_zero] at this
                    dsimp at this; omega⟩
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hj0 : j.val ≠ 0 := fun h ↦ hj.2.2 (Fin.ext h)
          have hj1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext (by rw [h, h1v]))
          have hjm : j.val ≠ K - 1 := fun h ↦ hj.1 (Fin.ext (by rw [h, hm1v]))
          refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega,
                  fun h ↦ by
                    have := congrArg Fin.val h; rw [Fin.val_zero] at this
                    dsimp at this; omega⟩
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
          have hil : i.val ≠ K - 2 := fun h ↦ hi.1 (Fin.ext h)
          have he1 : P'.edge i = P.edge ⟨i.val + 1, by omega⟩ := by
            simp only [edge]
            have h1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
            have h2 : (⟨i.val + 1, by omega⟩ : Fin K) + 1 = ⟨i.val + 2, by omega⟩ :=
              Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)])
            rw [h2]; change P.v ⟨(i + 1).val + 1, _⟩ - P.v ⟨i.val + 1, _⟩ = _
            congr 2; exact Fin.ext (by dsimp; omega)
          have he2 : P'.edge (i - 1) = P.edge (⟨i.val + 1, by omega⟩ - 1) := by
            have hsub1 : (i - 1).val = i.val - 1 := fin_sub_one_val_of_pos (by omega)
            have hsub2 : ((⟨i.val + 1, by omega⟩ : Fin K) - 1).val = i.val := by
              rw [fin_sub_one_val_of_pos (by dsimp; omega)]; rfl
            simp only [edge, sub_add_cancel]
            change P.v ⟨i.val + 1, _⟩ - P.v ⟨(i - 1).val + 1, _⟩ =
              P.v ⟨i.val + 1, _⟩ - P.v (⟨i.val + 1, _⟩ - 1)
            congr 2; exact Fin.ext (by dsimp; omega)
          rw [he1, he2]
      rw [hP_split, hP'_split, hrest]; ring
    linarith [hP'_ccw.1]
  -- Step 3: `P.HasRightExt` via `polyCross_earCut`!
  refine ⟨hturn, fun i ↦ ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    -- `midEdge P 0 = (1/2) • (p₀ + p₁)` has `baryA = 1/2 > 0`, so it avoids ALL edges of `P'`!
    have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin (K - 1))),
        Disjoint ({P.midEdge 0} : Set Plane) (closedSeg (P'.v j) (P'.v (j + 1))) := by
      intro j _
      rw [Set.disjoint_singleton_left]
      intro hmem
      have hm_eq : P.midEdge 0 = (1 - (1 / 2 : ℝ)) • P.v 0 + (1 / 2 : ℝ) • P.v 1 := by
        simp only [midEdge, zero_add]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      have hmA : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) = 1 / 2 := by
        rw [hm_eq, baryA_affine, (bary_self_p0 hDne).1, (bary_self_p1 hDne).1]; ring
      have hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) := by
        refine ⟨by linarith, ?_, ?_⟩
        · rw [hm_eq, baryB_affine, (bary_self_p0 hDne).2.1, (bary_self_p1 hDne).2.1]; linarith
        · rw [hm_eq, baryC_affine, (bary_self_p0 hDne).2.2, (bary_self_p1 hDne).2.2]; linarith
      by_cases hj : j.val < K - 2
      · have hj_succ : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
        have hmem_P : P.midEdge 0 ∈ closedSeg (P.v ⟨j.val + 1, by omega⟩)
            (P.v (⟨j.val + 1, by omega⟩ + 1)) := by
          have hsucc : (⟨j.val + 1, by omega⟩ : Fin K) + 1 = ⟨(j + 1).val + 1, by omega⟩ :=
            Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)]; dsimp only; omega)
          rw [hsucc]; exact hmem
        rcases earCut_edge_inter_tri P hK hD hno (j := ⟨j.val + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega) (P.midEdge 0) hmem_P hm_tri with h | h
        · rw [h, (bary_self_p1 hDne).1] at hmA; norm_num at hmA
        · rw [h, (bary_self_p2 hDne).1] at hmA; norm_num at hmA
      · have hj' : j.val = K - 2 := by omega
        have hv1 : P'.v j = P.v (0 - 1) := by
          change P.v ⟨j.val + 1, _⟩ = P.v (0 - 1); congr 1; exact Fin.ext (by dsimp; omega)
        have hv2 : P'.v (j + 1) = P.v 1 := by
          rw [fin_add_one_eq_zero (by omega : j.val + 1 = K - 1)]
          change P.v ⟨0 + 1, _⟩ = P.v 1; congr 1
          exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
        rw [hv1, hv2] at hmem
        rcases hmem with ⟨s, _, hs⟩
        have hs' : P.midEdge 0 = (1 - s) • P.v (0 - 1) + s • P.v 1 := by
          rw [← hs]; ext <;> simp <;> ring
        rw [hs', baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1] at hmA
        norm_num at hmA
    obtain ⟨r₀, hr₀, hr₀_avoid⟩ :=
      P'.exists_margin_avoiding_edges isCompact_singleton Finset.univ hdisj
    set u := P.edge 0
    have hu_ne : u ≠ 0 := P.edge_ne_zero 0
    set Nu : ℝ := max ‖rightNormal u‖ 1
    have hNu : 0 < Nu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set cA := -baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) +
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - rightNormal u)
    set cB := -baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) +
      baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - rightNormal u)
    refine ⟨min (r₀ / (2 * Nu)) (1 / (4 * (|cA| + |cB| + 1))),
      lt_min (div_pos hr₀ (by positivity)) (div_pos one_pos (by positivity)), fun ε hε hε_lt ↦ ?_⟩
    have hm_eq : P.midEdge 0 = (1 - (1 / 2 : ℝ)) • P.v 0 + (1 / 2 : ℝ) • P.v 1 := by
      simp only [midEdge, zero_add]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    have hmA : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) = 1 / 2 := by
      rw [hm_eq, baryA_affine, (bary_self_p0 hDne).1, (bary_self_p1 hDne).1]; ring
    have hmB : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) = 1 / 2 := by
      rw [hm_eq, baryB_affine, (bary_self_p0 hDne).2.1, (bary_self_p1 hDne).2.1]; ring
    have hmC : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) = 0 := by
      rw [hm_eq, baryC_affine, (bary_self_p0 hDne).2.2, (bary_self_p1 hDne).2.2]; ring
    have hP'_mid : P'.polyCross (P.midEdge 0) = false :=
      earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno
        ⟨by linarith, by linarith, by linarith⟩
        (by linarith)
    have hP'_near : ∀ sgn : ℝ, |sgn| = 1 →
        P'.polyCross (P.midEdge 0 + (sgn * ε) • rightNormal u) = false := by
      intro sgn hsgn
      rw [← hP'_mid]; symm
      apply P'.polyCross_eq_of_seg_disjoint
      intro j
      apply Set.disjoint_left.mpr
      intro z hz_seg hz_j
      rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
      have hdist : dist z (P.midEdge 0) < r₀ := by
        have h1 : z - P.midEdge 0 = (t * (sgn * ε)) • rightNormal u := by
          rw [← hzt]; ext <;> simp <;> ring
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul,
          abs_of_nonneg ht0, abs_of_pos hε]
        have hεr : ε * Nu < r₀ := by
          have hlt1 : ε < r₀ / (2 * Nu) := lt_of_lt_of_le hε_lt (min_le_left _ _)
          have := (lt_div_iff₀ (by positivity : 0 < 2 * Nu)).mp hlt1
          nlinarith
        have hnr : ‖rightNormal u‖ ≤ Nu := le_max_left _ _
        have hte : t * ε ≤ ε := by nlinarith
        have : t * ε * ‖rightNormal u‖ ≤ ε * Nu :=
          mul_le_mul hte hnr (norm_nonneg _) (le_of_lt hε)
        linarith
      exact hr₀_avoid (P.midEdge 0) (Set.mem_singleton _) z hdist j (Finset.mem_univ j) hz_j
    have hu2 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      have := det2_rightNormal_neg hu_ne; rw [det2_rightNormal] at this; linarith
    constructor
    · -- Right side: `P.midEdge 0 + ε • rightNormal u` has `baryC < 0`!
      rw [polyCross_earCut P hK hD hno]
      have h1 : P'.polyCross (P.midEdge 0 + ε • rightNormal u) = false := by
        simpa using hP'_near 1 (by norm_num)
      have hC_neg : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 + ε • rightNormal u) < 0 := by
        have hcalc : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 + ε • rightNormal u) =
            -(ε * (u.1 ^ 2 + u.2 ^ 2)) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
          simp only [baryC, midEdge, zero_add, det2, rightNormal, u, edge,
            Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          congr 1; ring
        rw [hcalc]; exact div_neg_of_neg_of_pos (by nlinarith) hD
      rw [h1, triCross_eq_false_of_outside hD (fun h ↦ by linarith [h.2.2])]; rfl
    · -- Left side: `P.midEdge 0 - ε • rightNormal u` is strictly inside `T`!
      rw [polyCross_earCut P hK hD hno]
      have h1 : P'.polyCross (P.midEdge 0 - ε • rightNormal u) = false := by
        have := hP'_near (-1) (by norm_num)
        rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
      have hC_pos : 0 < baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - ε • rightNormal u) := by
        have hcalc : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - ε • rightNormal u) =
            (ε * (u.1 ^ 2 + u.2 ^ 2)) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
          simp only [baryC, midEdge, zero_add, det2, rightNormal, u, edge,
            Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          congr 1; ring
        rw [hcalc]; exact div_pos (mul_pos hε hu2) hD
      have hq_comb : P.midEdge 0 - ε • rightNormal u =
          (1 - ε) • P.midEdge 0 + ε • (P.midEdge 0 - rightNormal u) := by
        ext <;> simp <;> ring
      have hεc : ε * (|cA| + |cB| + 1) ≤ 1 / 4 := by
        have h1' : ε ≤ 1 / (4 * (|cA| + |cB| + 1)) :=
          le_of_lt (lt_of_lt_of_le hε_lt (min_le_right _ _))
        have hp : (0 : ℝ) < |cA| + |cB| + 1 := by positivity
        have := mul_le_mul_of_nonneg_right h1' (le_of_lt hp)
        rwa [show 1 / (4 * (|cA| + |cB| + 1)) * (|cA| + |cB| + 1) = 1 / 4 by
          field_simp [ne_of_gt hp]] at this
      have hA_pos : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - ε • rightNormal u) := by
        rw [hq_comb, baryA_affine]
        have : (1 - ε) * baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) +
            ε * baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - rightNormal u) =
            1 / 2 + ε * cA := by dsimp [cA]; rw [hmA]; ring
        rw [this]; have : -cA ≤ |cA| + |cB| + 1 := by linarith [neg_le_abs cA, abs_nonneg cB]
        nlinarith
      have hB_pos : 0 < baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - ε • rightNormal u) := by
        rw [hq_comb, baryB_affine]
        have : (1 - ε) * baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0) +
            ε * baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge 0 - rightNormal u) =
            1 / 2 + ε * cB := by dsimp [cB]; rw [hmB]; ring
        rw [this]; have : -cB ≤ |cA| + |cB| + 1 := by linarith [neg_le_abs cB, abs_nonneg cA]
        nlinarith
      rw [h1, triCross_eq_true_of_inside hD hA_pos hB_pos hC_pos]; rfl
  · by_cases him1 : i = 0 - 1
    · subst him1
      -- `midEdge P (0 - 1) = (1/2) • (p₂ + p₀)` has `baryA = 1/2 > 0`, avoids ALL edges of `P'`!
      have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin (K - 1))),
          Disjoint ({P.midEdge (0 - 1)} : Set Plane) (closedSeg (P'.v j) (P'.v (j + 1))) := by
        intro j _
        rw [Set.disjoint_singleton_left]
        intro hmem
        have hm_eq : P.midEdge (0 - 1) = (1 - (1 / 2 : ℝ)) • P.v (0 - 1) + (1 / 2 : ℝ) • P.v 0 := by
          simp only [midEdge, sub_add_cancel]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hmA : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) = 1 / 2 := by
          rw [hm_eq, baryA_affine, (bary_self_p2 hDne).1, (bary_self_p0 hDne).1]; ring
        have hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) := by
          refine ⟨by linarith, ?_, ?_⟩
          · rw [hm_eq, baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p0 hDne).2.1]; linarith
          · rw [hm_eq, baryC_affine, (bary_self_p2 hDne).2.2, (bary_self_p0 hDne).2.2]; linarith
        by_cases hj : j.val < K - 2
        · have hj_succ : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
          have hmem_P : P.midEdge (0 - 1) ∈ closedSeg (P.v ⟨j.val + 1, by omega⟩)
              (P.v (⟨j.val + 1, by omega⟩ + 1)) := by
            have hsucc : (⟨j.val + 1, by omega⟩ : Fin K) + 1 = ⟨(j + 1).val + 1, by omega⟩ :=
              Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)]; dsimp only; omega)
            rw [hsucc]; exact hmem
          rcases earCut_edge_inter_tri P hK hD hno (j := ⟨j.val + 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) (P.midEdge (0 - 1)) hmem_P hm_tri with h | h
          · rw [h, (bary_self_p1 hDne).1] at hmA; norm_num at hmA
          · rw [h, (bary_self_p2 hDne).1] at hmA; norm_num at hmA
        · have hj' : j.val = K - 2 := by omega
          have hv1 : P'.v j = P.v (0 - 1) := by
            change P.v ⟨j.val + 1, _⟩ = P.v (0 - 1); congr 1; exact Fin.ext (by dsimp; omega)
          have hv2 : P'.v (j + 1) = P.v 1 := by
            rw [fin_add_one_eq_zero (by omega : j.val + 1 = K - 1)]
            change P.v ⟨0 + 1, _⟩ = P.v 1; congr 1
            exact Fin.ext (by change 0 + 1 = (1 : Fin K).val; rw [h1v])
          rw [hv1, hv2] at hmem
          rcases hmem with ⟨s, _, hs⟩
          have hs' : P.midEdge (0 - 1) = (1 - s) • P.v (0 - 1) + s • P.v 1 := by
            rw [← hs]; ext <;> simp <;> ring
          rw [hs', baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1] at hmA
          norm_num at hmA
      obtain ⟨r₀, hr₀, hr₀_avoid⟩ :=
        P'.exists_margin_avoiding_edges isCompact_singleton Finset.univ hdisj
      set u := P.edge (0 - 1)
      have hu_ne : u ≠ 0 := P.edge_ne_zero (0 - 1)
      set Nu : ℝ := max ‖rightNormal u‖ 1
      have hNu : 0 < Nu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set cA := -baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) +
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1) - rightNormal u)
      set cC := -baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) +
        baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1) - rightNormal u)
      refine ⟨min (r₀ / (2 * Nu)) (1 / (4 * (|cA| + |cC| + 1))),
        lt_min (div_pos hr₀ (by positivity)) (div_pos one_pos (by positivity)), fun ε hε hε_lt ↦ ?_⟩
      have hm_eq : P.midEdge (0 - 1) = (1 - (1 / 2 : ℝ)) • P.v (0 - 1) + (1 / 2 : ℝ) • P.v 0 := by
        simp only [midEdge, sub_add_cancel]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      have hmA : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) = 1 / 2 := by
        rw [hm_eq, baryA_affine, (bary_self_p2 hDne).1, (bary_self_p0 hDne).1]; ring
      have hmB : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) = 0 := by
        rw [hm_eq, baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p0 hDne).2.1]; ring
      have hmC : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) = 1 / 2 := by
        rw [hm_eq, baryC_affine, (bary_self_p2 hDne).2.2, (bary_self_p0 hDne).2.2]; ring
      have hP'_mid : P'.polyCross (P.midEdge (0 - 1)) = false :=
        earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno
        ⟨by linarith, by linarith, by linarith⟩
          (by linarith)
      have hP'_near : ∀ sgn : ℝ, |sgn| = 1 →
          P'.polyCross (P.midEdge (0 - 1) + (sgn * ε) • rightNormal u) = false := by
        intro sgn hsgn
        rw [← hP'_mid]; symm
        apply P'.polyCross_eq_of_seg_disjoint
        intro j
        apply Set.disjoint_left.mpr
        intro z hz_seg hz_j
        rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
        have hdist : dist z (P.midEdge (0 - 1)) < r₀ := by
          have h1 : z - P.midEdge (0 - 1) = (t * (sgn * ε)) • rightNormal u := by
            rw [← hzt]; ext <;> simp <;> ring
          rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul,
            abs_of_nonneg ht0, abs_of_pos hε]
          have hεr : ε * Nu < r₀ := by
            have hlt1 : ε < r₀ / (2 * Nu) := lt_of_lt_of_le hε_lt (min_le_left _ _)
            have := (lt_div_iff₀ (by positivity : 0 < 2 * Nu)).mp hlt1
            nlinarith
          have hnr : ‖rightNormal u‖ ≤ Nu := le_max_left _ _
          have hte : t * ε ≤ ε := by nlinarith
          have : t * ε * ‖rightNormal u‖ ≤ ε * Nu :=
            mul_le_mul hte hnr (norm_nonneg _) (le_of_lt hε)
          linarith
        exact hr₀_avoid (P.midEdge (0 - 1)) (Set.mem_singleton _) z hdist j (Finset.mem_univ j) hz_j
      have hu2 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
        have := det2_rightNormal_neg hu_ne; rw [det2_rightNormal] at this; linarith
      constructor
      · rw [polyCross_earCut P hK hD hno]
        have h1 : P'.polyCross (P.midEdge (0 - 1) + ε • rightNormal u) = false := by
          simpa using hP'_near 1 (by norm_num)
        have hB_neg : baryB (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge (0 - 1) + ε • rightNormal u) < 0 := by
          have hcalc : baryB (P.v 0) (P.v 1) (P.v (0 - 1))
              (P.midEdge (0 - 1) + ε • rightNormal u) =
              -(ε * (u.1 ^ 2 + u.2 ^ 2)) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
            simp only [baryB, midEdge, sub_add_cancel, det2, rightNormal, u, edge, Prod.fst_add,
              Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            congr 1; ring
          rw [hcalc]; exact div_neg_of_neg_of_pos (by nlinarith) hD
        rw [h1, triCross_eq_false_of_outside hD (fun h ↦ by linarith [h.2.1])]; rfl
      · rw [polyCross_earCut P hK hD hno]
        have h1 : P'.polyCross (P.midEdge (0 - 1) - ε • rightNormal u) = false := by
          have := hP'_near (-1) (by norm_num)
          rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
        have hB_pos : 0 < baryB (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge (0 - 1) - ε • rightNormal u) := by
          have hcalc : baryB (P.v 0) (P.v 1) (P.v (0 - 1))
              (P.midEdge (0 - 1) - ε • rightNormal u) =
              (ε * (u.1 ^ 2 + u.2 ^ 2)) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
            simp only [baryB, midEdge, sub_add_cancel, det2, rightNormal, u, edge, Prod.fst_add,
              Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            congr 1; ring
          rw [hcalc]; exact div_pos (mul_pos hε hu2) hD
        have hq_comb : P.midEdge (0 - 1) - ε • rightNormal u =
            (1 - ε) • P.midEdge (0 - 1) + ε • (P.midEdge (0 - 1) - rightNormal u) := by
          ext <;> simp <;> ring
        have hεc : ε * (|cA| + |cC| + 1) ≤ 1 / 4 := by
          have h1' : ε ≤ 1 / (4 * (|cA| + |cC| + 1)) :=
            le_of_lt (lt_of_lt_of_le hε_lt (min_le_right _ _))
          have hp : (0 : ℝ) < |cA| + |cC| + 1 := by positivity
          have := mul_le_mul_of_nonneg_right h1' (le_of_lt hp)
          rwa [show 1 / (4 * (|cA| + |cC| + 1)) * (|cA| + |cC| + 1) = 1 / 4 by
            field_simp [ne_of_gt hp]] at this
        have hA_pos : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge (0 - 1) - ε • rightNormal u) := by
          rw [hq_comb, baryA_affine]
          have : (1 - ε) * baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) +
              ε * baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1) - rightNormal u) =
              1 / 2 + ε * cA := by dsimp [cA]; rw [hmA]; ring
          rw [this]; have : -cA ≤ |cA| + |cC| + 1 := by linarith [neg_le_abs cA, abs_nonneg cC]
          nlinarith
        have hC_pos : 0 < baryC (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge (0 - 1) - ε • rightNormal u) := by
          rw [hq_comb, baryC_affine]
          have : (1 - ε) * baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1)) +
              ε * baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge (0 - 1) - rightNormal u) =
              1 / 2 + ε * cC := by dsimp [cC]; rw [hmC]; ring
          rw [this]; have : -cC ≤ |cA| + |cC| + 1 := by linarith [neg_le_abs cC, abs_nonneg cA]
          nlinarith
        rw [h1, triCross_eq_true_of_inside hD hA_pos hB_pos hC_pos]; rfl
    · -- Non-ear edge `1 ≤ i.val ≤ K - 2`: `midEdge P i ∉ T`, so `triCross = false` nearby!
      have hi1 : 1 ≤ i.val := by
        have h0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
      have hi2 : i.val ≤ K - 2 := by
        have hmv : i.val ≠ K - 1 := fun h ↦ him1 (Fin.ext (by rw [h, hm1v])); omega
      set k : Fin (K - 1) := ⟨i.val - 1, by omega⟩
      have hmid_eq : P.midEdge i = P'.midEdge k := by
        simp only [midEdge]
        have hk1 : (k + 1).val = k.val + 1 := fin_add_one_val_of_lt (by dsimp [k]; omega)
        have hi_succ : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
        change (1 / 2 : ℝ) • (P.v i + P.v (i + 1)) =
          (1 / 2 : ℝ) • (P.v ⟨k.val + 1, _⟩ + P.v ⟨(k + 1).val + 1, _⟩)
        congr 2
        · congr 1; exact Fin.ext (by dsimp [k]; omega)
        · congr 1; exact Fin.ext (by dsimp only; rw [hi_succ, hk1]; dsimp [k]; omega)
      have hedge_eq : P.edge i = P'.edge k := by
        simp only [edge]
        have hk1 : (k + 1).val = k.val + 1 := fin_add_one_val_of_lt (by dsimp [k]; omega)
        have hi_succ : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
        change P.v (i + 1) - P.v i = P.v ⟨(k + 1).val + 1, _⟩ - P.v ⟨k.val + 1, _⟩
        congr 1
        · congr 1; exact Fin.ext (by dsimp only; rw [hi_succ, hk1]; dsimp [k]; omega)
        · congr 1; exact Fin.ext (by dsimp [k]; omega)
      -- `P.midEdge i ∉ T`:
      have hmid_not_tri : ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) := by
        intro htri
        have hmid_in : P.midEdge i ∈ closedSeg (P.v i) (P.v (i + 1)) := by
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [midEdge]; ext <;> simp <;> ring
        rcases earCut_edge_inter_tri P hK hD hno hi1 hi2 (P.midEdge i) hmid_in htri with h | h
        · have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          have hinter := P.hinter 0 i (fun h0 ↦ hi0 h0.symm)
          have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
          rw [h01] at hinter
          have hsub := Set.mem_inter hmem0 (h ▸ hmid_in)
          rw [hinter] at hsub
          split_ifs at hsub with ha hb
          · rw [← ha] at h
            have : P.v i = P.v (i + 1) := by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              simp only [midEdge, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                smul_eq_mul] at h1 h2
              exact Prod.ext (by linarith) (by linarith)
            exact P.hstep i this.symm
          · exact him1 (by rw [hb]; abel)
          · exact Set.notMem_empty _ hsub
        · have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
            ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
          have hinter := P.hinter (0 - 1) i (fun h0 ↦ him1 h0.symm)
          have hsub := Set.mem_inter hmem2 (h ▸ hmid_in)
          rw [hinter] at hsub
          split_ifs at hsub with ha hb
          · rw [sub_add_cancel] at ha; exact hi0 ha
          · rw [hb] at h
            have : P.v i = P.v (i + 1) := by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              simp only [midEdge, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                smul_eq_mul] at h1 h2
              exact Prod.ext (by linarith) (by linarith)
            exact P.hstep i this.symm
          · exact Set.notMem_empty _ hsub
      -- Since one of `baryA/B/C (P.midEdge i) < 0`, it stays `< 0` for all small `ε`!
      obtain ⟨δ', hδ', hExt_k⟩ := hP'_ccw.2 k
      have hneg : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) < 0 ∨
          baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) < 0 ∨
          baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) < 0 := by
        by_contra h; push Not at h; exact hmid_not_tri ⟨h.1, h.2.1, h.2.2⟩
      -- Unified linear perturbation margin for all 3 barycentric functions:
      set dA := |baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i + rightNormal (P.edge i)) -
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i)| + 1
      set dB := |baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i + rightNormal (P.edge i)) -
        baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i)| + 1
      set dC := |baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i + rightNormal (P.edge i)) -
        baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i)| + 1
      set m0 := max (-baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i))
        (max (-baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i))
             (-baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i)))
      have hm0 : 0 < m0 := by
        rcases hneg with h | h | h
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
        · exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨min δ' (m0 / (2 * (dA + dB + dC))),
        lt_min hδ' (div_pos hm0 (by positivity)), fun ε hε hε_lt ↦ ?_⟩
      have hε_δ' : ε < δ' := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_m : ε * (dA + dB + dC) < m0 / 2 := by
        have hlt1 : ε < m0 / (2 * (dA + dB + dC)) := lt_of_lt_of_le hε_lt (min_le_right _ _)
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (dA + dB + dC))).mp hlt1
        nlinarith
      have htri_false : ∀ sgn : ℝ, |sgn| = 1 →
          triCross (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge i + (sgn * ε) • rightNormal (P.edge i)) = false := by
        intro sgn hsgn
        apply triCross_eq_false_of_outside hD
        intro htri
        have hlin : ∀ (f : Plane → ℝ),
            (∀ a b t, f ((1 - t) • a + t • b) = (1 - t) * f a + t * f b) →
            f (P.midEdge i + (sgn * ε) • rightNormal (P.edge i)) =
            f (P.midEdge i) + (sgn * ε) *
              (f (P.midEdge i + rightNormal (P.edge i)) - f (P.midEdge i)) := by
          intro f hf
          have : P.midEdge i + (sgn * ε) • rightNormal (P.edge i) =
              (1 - sgn * ε) • P.midEdge i + (sgn * ε) • (P.midEdge i + rightNormal (P.edge i)) := by
            ext <;> simp <;> ring
          rw [this, hf]; ring
        have hA := hlin _ (baryA_affine (P.v 0) (P.v 1) (P.v (0 - 1)))
        have hB := hlin _ (baryB_affine (P.v 0) (P.v 1) (P.v (0 - 1)))
        have hC := hlin _ (baryC_affine (P.v 0) (P.v 1) (P.v (0 - 1)))
        have hbdA : |(sgn * ε) * (baryA (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge i + rightNormal (P.edge i)) -
            baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i))| ≤ ε * dA := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
          dsimp [dA]; nlinarith
        have hbdB : |(sgn * ε) * (baryB (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge i + rightNormal (P.edge i)) -
            baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i))| ≤ ε * dB := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
          dsimp [dB]; nlinarith
        have hbdC : |(sgn * ε) * (baryC (P.v 0) (P.v 1) (P.v (0 - 1))
            (P.midEdge i + rightNormal (P.edge i)) -
            baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i))| ≤ ε * dC := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
          dsimp [dC]; nlinarith
        have h1 : -baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) ≤ ε * dA := by
          linarith [htri.1, (abs_le.mp hbdA).2]
        have h2 : -baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) ≤ ε * dB := by
          linarith [htri.2.1, (abs_le.mp hbdB).2]
        have h3 : -baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.midEdge i) ≤ ε * dC := by
          linarith [htri.2.2, (abs_le.mp hbdC).2]
        have hmax_le : m0 ≤ ε * (dA + dB + dC) := by
          apply max_le (by nlinarith [show 0 < dB by positivity, show 0 < dC by positivity])
          apply max_le (by nlinarith [show 0 < dA by positivity, show 0 < dC by positivity])
          nlinarith [show 0 < dA by positivity, show 0 < dB by positivity]
        linarith
      constructor
      · rw [polyCross_earCut P hK hD hno]
        have h1 := htri_false 1 (by norm_num); simp only [one_mul] at h1
        rw [h1, Bool.xor_false, hmid_eq, hedge_eq]
        exact (hExt_k ε hε hε_δ').1
      · rw [polyCross_earCut P hK hD hno]
        have h1 := htri_false (-1) (by norm_num)
        rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h1
        rw [h1, Bool.xor_false, hmid_eq, hedge_eq]
        exact (hExt_k ε hε hε_δ').2

end SimplePoly

end Rwd
