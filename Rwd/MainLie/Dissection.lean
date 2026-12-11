/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.DissectionSupport

/-! # Ray-winding proof of positive polygon dissection -/

@[expose] public section

namespace Rwd.SimplePoly

open MainLie

private lemma earCut_glue {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hpos : 0 < det2 (P.edge (0 - 1)) (P.edge 0))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    (hgood : let _ : NeZero (K - 1) := ⟨by omega⟩
      CyclicGood id (List.ofFn (earCut P hK hD hno).edge)) :
    CyclicGood id (List.ofFn P.edge) := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set Q := earCut P hK hD hno
  let A := edgeRun P 1 (K - 2) (by omega)
  let e := P.v (0 - 1) - P.v 1
  let d := P.v 1 - P.v (0 - 1)
  let e0 := P.edge 0
  let em := P.edge (0 - 1)
  have he0 : e0 = P.v 1 - P.v 0 := by simp [e0, edge]
  have hem : em = P.v 0 - P.v (0 - 1) := by simp [em, edge]
  have hseq₁ : P.seq 1 = P.v 1 := by
    rw [P.seq_of_lt (by omega)]
    congr 1
    exact Fin.ext (by rw [fin_one_val (by omega)])
  have hseqₘ : P.seq (K - 1) = P.v (0 - 1) := by
    rw [P.seq_of_lt (by omega)]
    congr 1
    exact Fin.ext (by rw [fin_zero_sub_one_val (by omega)])
  have hqseq (t : ℕ) (ht : t < K - 1) : Q.seq t = P.seq (t + 1) := by
    rw [Q.seq_of_lt ht, P.seq_of_lt (by omega)]
    rfl
  have hA : vector id A = e := by
    simp only [A, vector, List.map_id_fun, id_eq]
    rw [edgeRun_sum, show 1 + (K - 2) = K - 1 by omega, hseq₁, hseqₘ]
  have hd : vector id [em, e0] = d := by
    simp only [vector_cons, vector_nil, id_eq, add_zero, he0, hem, d]
    abel
  have hqrun : edgeRun Q 0 (K - 2) (by omega) = A := by
    unfold A
    rw [edgeRun_eq_seq, edgeRun_eq_seq]
    congr 1
    funext j
    have hj := j.isLt
    simp only [zero_add]
    rw [hqseq _ (by omega), hqseq _ (by omega),
      show j.val + 1 = 1 + j.val by omega,
      show 1 + j.val + 1 = 1 + (1 + j.val) by omega]
  have hqlast : edgeRun Q (K - 2) 1 (by omega) = [d] := by
    rw [edgeRun_one, edge_eq_seq]
    change [Q.seq (K - 2 + 1) - Q.seq (K - 2)] = [d]
    rw [show K - 2 + 1 = K - 1 by omega, Q.seq_closed, hqseq _ (by omega), hqseq _ (by omega)]
    rw [show K - 2 + 1 = K - 1 by omega, hseq₁, hseqₘ]
  have hq : CyclicGood id (A ++ [d]) := by
    change CyclicGood id (List.ofFn Q.edge) at hgood
    rwa [edges_eq_runs Q (K - 2) 1 (by omega), hqrun, hqlast] at hgood
  have he : em + e0 + e = 0 := by rw [he0, hem]; dsimp [e]; abel
  have htri : CyclicGood id ([em, e0] ++ [e]) := cyclicGood_triangle (v := id) he hpos
  have htriangle : CyclicGood id (e :: [em, e0]) := cyclicGood_rotate htri
  have hout : CyclicGood id ((A ++ [em]) ++ [e0]) := by
    simpa only [List.append_assoc, List.singleton_append] using
      cyclicGood_append_of_cuts hq htriangle hd.symm hA.symm
  have hparent : List.ofFn P.edge = [e0] ++ (A ++ [em]) := by
    rw [edges_eq_runs P 1 (K - 1) (by omega),
      edgeRun_split_eq P 1 (K - 1) (K - 2) 1 (by omega) (by omega),
      edgeRun_one, edgeRun_one]
    have hfirst : (⟨0, by omega⟩ : Fin K) = 0 := rfl
    have hlast : (⟨1 + (K - 2), by omega⟩ : Fin K) = 0 - 1 := Fin.ext (by
      rw [fin_zero_sub_one_val (by omega)]
      dsimp
      omega)
    rw [hfirst, hlast]
  rw [hparent]
  exact cyclicGood_rotate (A := A ++ [em]) (B := [e0]) hout

private lemma diagSplit_glue {K : ℕ} [NeZero K] (P : SimplePoly K) (hK : 4 ≤ K)
    (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (ih : ∀ {M : ℕ} [NeZero M], M < K → ∀ (Q : SimplePoly M) (i : Fin M),
      (∀ j, lexLe (Q.v i) (Q.v j)) →
      0 < det2 (Q.edge (i - 1)) (Q.edge i) → CyclicGood id (List.ofFn Q.edge)) :
    CyclicGood id (List.ofFn P.edge) := by
  let _ : NeZero (m.val + 1) := ⟨by omega⟩
  let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
  let Q := splitLeft P hK hD hm2 hmhi hm_tri hm_max
  let R := splitRight P hK hD hm2 hmhi hm_tri hm_max
  let A := edgeRun P 0 m.val (by omega)
  let B := edgeRun P m.val (K - m.val) (by omega)
  let e := P.v m - P.v 0
  let d := P.v 0 - P.v m
  have hm := m.isLt
  have hqseq (t : ℕ) (ht : t ≤ m.val) : Q.seq t = P.seq t := by
    rw [Q.seq_of_lt (by omega), P.seq_of_lt (by omega)]
    rfl
  have hr0 : R.v 0 = P.v 0 := by simp [R, splitRight, ofInjectiveAndInter]
  have hrseq (t : ℕ) (ht : t ≤ K - m.val) : R.seq (t + 1) = P.seq (m.val + t) := by
    by_cases hh : t < K - m.val
    · rw [R.seq_of_lt (by omega), P.seq_of_lt (by omega)]
      dsimp [R, splitRight, ofInjectiveAndInter]
    · rw [show t + 1 = K - m.val + 1 by omega, show m.val + t = K by omega,
        R.seq_closed, P.seq_closed, R.seq_of_lt (by omega), P.seq_of_lt (by omega)]
      exact hr0
  have hp0 : P.seq 0 = P.v 0 := rfl
  have hpm : P.seq m.val = P.v m := P.seq_of_lt hm
  have hpend : P.seq (m.val + (K - m.val)) = P.v 0 := by
    rw [show m.val + (K - m.val) = K by omega, P.seq_closed, hp0]
  have hpa : vector id A = e := by
    simp only [A, vector, List.map_id_fun, id_eq]
    rw [edgeRun_sum, zero_add, hp0, hpm]
  have hpb : vector id B = d := by
    simp only [B, vector, List.map_id_fun, id_eq]
    rw [edgeRun_sum, hpend, hpm]
  have hql : Q.v (0 - 1) = P.v m := by
    change P.v ⟨(0 - 1 : Fin (m.val + 1)).val, _⟩ = P.v m
    congr 1
    exact Fin.ext (by rw [fin_zero_sub_one_val (by omega)]; omega)
  have hq0 : Q.v 0 = P.v 0 := rfl
  have hq1 : Q.v 1 = P.v 1 := by
    change P.v ⟨(1 : Fin (m.val + 1)).val, _⟩ = P.v 1
    congr 1
    exact Fin.ext (by rw [fin_one_val (by omega), fin_one_val (by omega)])
  have hr1 : R.v 1 = P.v m := by
    dsimp only [R, splitRight, ofInjectiveAndInter]
    rw [dite_eq_right (by rw [fin_one_val (by omega)]; decide)]
    congr 1
    exact Fin.ext (by
      change m.val + (1 : Fin (K - m.val + 1)).val - 1 = m.val
      rw [fin_one_val (by omega)]
      omega)
  have hrl : R.v (0 - 1) = P.v (0 - 1) := by
    dsimp only [R, splitRight, ofInjectiveAndInter]
    rw [dite_eq_right (by rw [fin_zero_sub_one_val (by omega)]; omega)]
    congr 1
    exact Fin.ext (by
      change m.val + (0 - 1 : Fin (K - m.val + 1)).val - 1 = (0 - 1 : Fin K).val
      rw [fin_zero_sub_one_val (by omega), fin_zero_sub_one_val (by omega)]
      omega)
  obtain ⟨hBaryB, hBaryC⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
  have hdet₁ : 0 < det2 (P.v 1 - P.v 0) (P.v m - P.v 0) := by
    have hdC : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v 1 - P.v 0) (P.v m - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryC
      congr 1
      simp [det2]
      ring
    rw [hdC] at hBaryC
    exact (div_pos_iff_of_pos_right hD).mp hBaryC
  have hdet₂ : 0 < det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) := by
    have hdB : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryB
      congr 1
      simp [det2]
      ring
    rw [hdB] at hBaryB
    exact (div_pos_iff_of_pos_right hD).mp hBaryB
  have hqmin : ∀ j, lexLe (Q.v 0) (Q.v j) := fun j => hmin ⟨j.val, by omega⟩
  have hqpos : 0 < det2 (Q.edge (0 - 1)) (Q.edge 0) := by
    simp only [edge, sub_add_cancel, zero_add, hq0, hq1, hql]
    rwa [det2_corner]
  have hrmin : ∀ j, lexLe (R.v 0) (R.v j) := by
    intro j
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      rw [hj', hr0]
      exact hmin 0
    · rw [hr0]
      dsimp only [R, splitRight, ofInjectiveAndInter]
      rw [dite_eq_right hj]
      exact hmin _
  have hrpos : 0 < det2 (R.edge (0 - 1)) (R.edge 0) := by
    simp only [edge, sub_add_cancel, zero_add, hr0, hr1, hrl]
    rwa [det2_corner]
  have hqgood := ih (by omega) Q 0 hqmin hqpos
  have hrgood := ih (by omega) R 0 hrmin hrpos
  have hqrun : edgeRun Q 0 m.val (by omega) = A := by
    unfold A
    rw [edgeRun_eq_seq, edgeRun_eq_seq]
    congr 1
    funext j
    have hj := j.isLt
    simp only [zero_add, hqseq (j.val + 1) (by omega), hqseq j.val (by omega)]
  have hqend : edgeRun Q m.val 1 (by omega) = [d] := by
    rw [edgeRun_one, edge_eq_seq]
    change [Q.seq (m.val + 1) - Q.seq m.val] = [d]
    rw [Q.seq_closed, hqseq _ (by omega), hqseq _ (by omega), hp0, hpm]
  have hqgood' : CyclicGood id (A ++ [d]) := by
    rwa [edges_eq_runs Q m.val 1 rfl, hqrun, hqend] at hqgood
  have hrrun : edgeRun R 1 (K - m.val) (by omega) = B := by
    unfold B
    rw [edgeRun_eq_seq, edgeRun_eq_seq]
    congr 1
    funext j
    have hj := j.isLt
    rw [show 1 + j.val + 1 = (j.val + 1) + 1 by omega, show 1 + j.val = j.val + 1 by omega,
      hrseq _ (by omega), hrseq _ (by omega)]
    rw [Nat.add_assoc]
  have hrfirst : edgeRun R 0 1 (by omega) = [e] := by
    rw [edgeRun_one, edge_eq_seq]
    change [R.seq 1 - R.seq 0] = [e]
    have h1 : R.seq 1 = P.v m := by simpa only [Nat.add_zero, hpm] using hrseq 0 (by omega)
    have h0 : R.seq 0 = P.v 0 := hr0
    rw [h1, h0]
  have hrgood' : CyclicGood id (e :: B) := by
    rwa [edges_eq_runs R 1 (K - m.val) (by omega), hrfirst, hrrun] at hrgood
  rw [edges_eq_runs P m.val (K - m.val) (by omega)]
  exact cyclicGood_append_of_cuts hqgood' hrgood' hpb.symm hpa.symm

private lemma cyclicGood_at_lexMin {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hpos : 0 < det2 (P.edge (0 - 1)) (P.edge 0))
    (ih : ∀ {M : ℕ} [NeZero M], M < K → ∀ (Q : SimplePoly M) (i : Fin M),
      (∀ j, lexLe (Q.v i) (Q.v j)) →
      0 < det2 (Q.edge (i - 1)) (Q.edge i) → CyclicGood id (List.ofFn Q.edge)) :
    CyclicGood id (List.ofFn P.edge) := by
  have hK := P.hK
  have hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
    simpa only [edge, sub_add_cancel, zero_add, det2_corner] using hpos
  by_cases h3 : K = 3
  · subst K
    have hlist : List.ofFn P.edge = [P.edge 0, P.edge 1, P.edge 2] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    have hsum := edgeRun_sum P 0 3 (by simp)
    rw [edgeRun_all, zero_add, P.seq_closed, sub_self, hlist] at hsum
    have hsum' : P.edge 0 + P.edge 1 + P.edge 2 = 0 := by
      simpa [add_assoc] using hsum
    have hdet : 0 < det2 (P.edge 0) (P.edge 1) := by
      have h21 : (0 - 1 : Fin 3) = 1 + 1 := rfl
      rw [h21] at hD
      simp only [edge, zero_add]
      convert hD using 1
      simp [det2]
      ring
    rw [hlist]
    exact cyclicGood_triangle (v := id) hsum' hdet
  · classical
    have hK4 : 4 ≤ K := by omega
    let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
      2 ≤ j.val ∧ j.val ≤ K - 2 ∧ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image
        (fun j => baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
      exact diagSplit_glue P hK4 hmin hD hmS.1 hmS.2.1 hmS.2.2
        (fun j hj2 hjhi hjtri => hm_max j (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj2, hjhi, hjtri⟩)) ih
    · have hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
          ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) := by
        intro j hj2 hjhi hjtri
        exact hS ⟨j, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          using And.intro hj2 (And.intro hjhi hjtri)⟩
      let _ : NeZero (K - 1) := ⟨by omega⟩
      let Q := earCut P hK4 hD hno
      obtain ⟨i, hi⟩ := Q.exists_lexMin
      rcases lt_or_gt_of_ne (Q.det2_ne_zero_of_lexMin hi) with hneg | hpos'
      · have hrevpos : 0 < det2 (Q.reverse.edge (i.rev - 1)) (Q.reverse.edge i.rev) := by
          rw [Q.det2_reverse_at_rev i]
          linarith
        have hrgood := ih (by omega) Q.reverse i.rev (Q.lexMin_reverse hi) hrevpos
        exact False.elim (earCut_reverse_not_cyclicGood P hK4 hmin hD hno hrgood)
      · exact earCut_glue P hK4 hpos hD hno (ih (by omega) Q i hi hpos')

/-- A simple polygon oriented positively at a lexicographic minimum has a preserved positive
bracketing from every boundary edge. The geometry uses only signed ray integrals and cuts. -/
theorem cyclicGood_edges_of_lexMin : ∀ {K : ℕ} [NeZero K] (P : SimplePoly K) {i : Fin K},
    (∀ j, lexLe (P.v i) (P.v j)) →
    0 < det2 (P.edge (i - 1)) (P.edge i) → CyclicGood id (List.ofFn P.edge) := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro _ P i hi hpos
    let Q := P.shift i
    have hmin : ∀ j, lexLe (Q.v 0) (Q.v j) := by
      simpa only [Q, shift, zero_add] using fun j : Fin K => hi (j + i)
    have hqpos : 0 < det2 (Q.edge (0 - 1)) (Q.edge 0) := by
      change 0 < det2 (P.v ((0 - 1 : Fin K) + 1 + i) - P.v (0 - 1 + i))
        (P.v (0 + 1 + i) - P.v (0 + i))
      have h1 : (0 - 1 : Fin K) + 1 + i = i := by abel
      have h2 : (0 - 1 : Fin K) + i = i - 1 := by abel
      have h3 : (0 : Fin K) + 1 + i = i + 1 := by abel
      simpa only [h1, h2, h3, zero_add, edge, sub_add_cancel,
        show (1 : Fin K) + i = i + 1 by abel] using hpos
    have hg := cyclicGood_at_lexMin Q hmin hqpos
      (fun {M} _ hM R j hj hR => ih M hM R hj hR)
    change CyclicGood id (List.ofFn (P.shift i).edge) at hg
    rw [edgeRun_shift] at hg
    rw [edges_eq_runs P i.val (K - i.val) (by omega)]
    exact cyclicGood_rotate hg

end Rwd.SimplePoly
