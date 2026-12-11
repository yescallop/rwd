/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Umlaufsatz.DiagSplit
public import Rwd.MainLie.Cycle
import Mathlib.Data.List.OfFn

/-!
# Positive dissection of a simple polygon

Cut at a lexicographic extreme using the certified ear and diagonal constructions. The
resulting smaller simple polygons retain positive orientation. Their positive words glue
along the two copies of the cut. The cyclic formulation permits any original boundary
edge to be omitted, regardless of the choice of extreme.
-/

@[expose] public section

namespace Rwd.SimplePoly

private lemma pos_lexMin_of_turning {K : ℕ} [NeZero K] (P : SimplePoly K) {i : Fin K}
    (hmin : ∀ j, lexLe (P.v i) (P.v j)) (ht : P.turningSum = 2 * Real.pi) :
    0 < det2 (P.edge (i - 1)) (P.edge i) := by
  rcases lt_or_gt_of_ne (P.det2_ne_zero_of_lexMin hmin) with hn | hp
  · have h := P.turningSum_eq_neg_two_pi_of_lexMin_neg hmin hn
    linarith [Real.pi_pos]
  · exact hp

private lemma rightExt_of_turning {K : ℕ} [NeZero K] (P : SimplePoly K)
    (ht : P.turningSum = 2 * Real.pi) : P.HasRightExt := by
  obtain ⟨i, hi⟩ := P.exists_lexMin
  have hpos := pos_lexMin_of_turning P hi ht
  refine (hasRightExt_shift P i).mp ((P.shift i).turningSum_and_rightExt ?_ ?_).2
  · simpa only [shift, zero_add] using fun j : Fin K => hi (j + i)
  · change 0 < det2 (P.v ((0 - 1 : Fin K) + 1 + i) - P.v (0 - 1 + i))
      (P.v (0 + 1 + i) - P.v (0 + i))
    have h1 : (0 - 1 : Fin K) + 1 + i = i := by abel
    have h2 : (0 - 1 : Fin K) + i = i - 1 := by abel
    have h3 : (0 : Fin K) + 1 + i = i + 1 := by abel
    simpa only [h1, h2, h3, zero_add, edge, sub_add_cancel,
      show (1 : Fin K) + i = i + 1 by abel] using hpos

private lemma ofFn_eq_append_of_val {α : Type*} {k a b : ℕ}
    (f : Fin k → α) (g : Fin a → α) (h : Fin b → α) (hab : k = a + b)
    (hg : ∀ i j, i.val = j.val → f i = g j)
    (hh : ∀ i j, i.val = a + j.val → f i = h j) :
    List.ofFn f = List.ofFn g ++ List.ofFn h := by
  apply List.ext_getElem
  · simpa using hab
  · intro i hi hj
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simpa using hia)]
      simp only [List.getElem_ofFn]
      exact hg _ _ rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      apply hh
      simp
      omega

private def edgeRun {K : ℕ} [NeZero K] (P : SimplePoly K)
    (start len : ℕ) (h : start + len ≤ K) : List Plane :=
  List.ofFn fun i : Fin len => P.edge ⟨start + i.val, by omega⟩

private lemma edgeRun_all {K : ℕ} [NeZero K] (P : SimplePoly K) :
    edgeRun P 0 K (by simp) = List.ofFn P.edge := by
  simp [edgeRun]

private lemma edgeRun_split {K : ℕ} [NeZero K] (P : SimplePoly K) (a m n : ℕ)
    (h : a + (m + n) ≤ K) :
    edgeRun P a (m + n) h =
      edgeRun P a m (by omega) ++ edgeRun P (a + m) n (by omega) := by
  unfold edgeRun
  apply ofFn_eq_append_of_val _ _ _ rfl <;> intro i j hj <;>
    apply congrArg P.edge <;> ext <;> simp <;> omega

private lemma edgeRun_one {K : ℕ} [NeZero K] (P : SimplePoly K)
    (a : ℕ) (h : a + 1 ≤ K) : edgeRun P a 1 h = [P.edge ⟨a, by omega⟩] := by
  simp [edgeRun, List.ofFn_succ]

private lemma edgeRun_sum {K : ℕ} [NeZero K] (P : SimplePoly K) (a m : ℕ)
    (h : a + m ≤ K) : (edgeRun P a m h).sum = P.seq (a + m) - P.seq a := by
  induction m with
  | zero => simp [edgeRun]
  | succ m ih =>
    rw [edgeRun_split P a m 1 h, List.sum_append, edgeRun_one, List.sum_singleton,
      ih (by omega)]
    have ht : a + m < K := by omega
    rw [show a + (m + 1) = a + m + 1 by omega, P.seq_succ ⟨a + m, ht⟩,
      P.seq_of_lt ht, edge]
    abel

private lemma edgeRun_shift {K : ℕ} [NeZero K] (P : SimplePoly K) (s : Fin K) :
    List.ofFn (P.shift s).edge =
      edgeRun P s.val (K - s.val) (by omega) ++ edgeRun P 0 s.val (by omega) := by
  have hshift (j : Fin K) : (P.shift s).edge j = P.edge (j + s) := by
    simp only [edge, shift]; congr 2; abel
  unfold edgeRun
  apply ofFn_eq_append_of_val _ _ _ (by omega)
  · intro i j hj
    rw [hshift]
    apply congrArg P.edge
    apply Fin.ext
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    simp
    omega
  · intro i j hj
    rw [hshift]
    apply congrArg P.edge
    apply Fin.ext
    rw [Fin.val_add, show i.val + s.val = K + j.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    simp

private lemma earCut_pos_turning {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) :
    let _ : NeZero (K - 1) := ⟨by omega⟩
    (earCut P hK hD hno).turningSum = 2 * Real.pi := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set Q := earCut P hK hD hno
  rcases Q.turningSum_eq_pm_two_pi with h | h
  · exact h
  · exfalso
    set R := Q.reverse
    have hRturn : R.turningSum = 2 * Real.pi := by
      change Q.reverse.turningSum = _
      rw [turningSum_reverse, h, neg_neg]
    set last : Fin (K - 1) := ⟨K - 2, by omega⟩
    have h0v : Q.v 0 = P.v 1 := by
      change P.v ⟨0 + 1, _⟩ = P.v 1
      congr 1
      exact Fin.ext (by change 1 = (1 : Fin K).val; rw [fin_one_val (by omega)])
    have hlv : Q.v last = P.v (0 - 1) := by
      change P.v ⟨K - 2 + 1, _⟩ = P.v (0 - 1)
      congr 1
      exact Fin.ext (by
        change K - 2 + 1 = (0 - 1 : Fin K).val
        rw [fin_zero_sub_one_val (by omega)]
        omega)
    have hs : last + 1 = 0 := fin_add_one_eq_zero (by dsimp [last]; omega)
    have hlrev : last.rev = 0 := Fin.ext (by rw [Fin.val_rev]; dsimp [last]; omega)
    have h0rev : (0 : Fin (K - 1)).rev = last := by rw [← hlrev, Fin.rev_rev]
    have hRv : R.v last = P.v 1 := by simp only [R, reverse, hlrev, h0v]
    have hR0 : R.v 0 = P.v (0 - 1) := by simp only [R, reverse, h0rev, hlv]
    set u := P.v (0 - 1) - P.v 1
    have he : R.edge last = u := by simp only [u, edge, hs, hR0, hRv]
    have hmid : R.midEdge last = (1 / 2 : ℝ) • (P.v 1 + P.v (0 - 1)) := by
      simp only [midEdge, hs, hRv, hR0]
    have hune : u ≠ 0 := he ▸ R.edge_ne_zero last
    obtain ⟨δ, hδ, hExt⟩ := rightExt_of_turning R hRturn last
    let q (ε : ℝ) := R.midEdge last - ε • rightNormal u
    have hDne := ne_of_gt hD
    have hm : R.midEdge last =
        (1 - (1 / 2 : ℝ)) • P.v 1 + (1 / 2 : ℝ) • P.v (0 - 1) := by
      rw [hmid]
      rw [smul_add, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    let fB (ε : ℝ) := baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (q ε)
    let fC (ε : ℝ) := baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (q ε)
    have hB : Continuous fB := by unfold fB baryB q det2; fun_prop
    have hC : Continuous fC := by unfold fC baryC q det2; fun_prop
    have hB0 : fB 0 = 1 / 2 := by
      dsimp only [fB, q]
      rw [zero_smul, sub_zero, hm, baryB_affine, (bary_self_p1 hDne).2.1,
        (bary_self_p2 hDne).2.1]
      ring
    have hC0 : fC 0 = 1 / 2 := by
      dsimp only [fC, q]
      rw [zero_smul, sub_zero, hm, baryC_affine, (bary_self_p1 hDne).2.2,
        (bary_self_p2 hDne).2.2]
      ring
    have hBat : ContinuousAt fB 0 := hB.continuousAt
    have hCat : ContinuousAt fC 0 := hC.continuousAt
    obtain ⟨δB, hδB, hBoundB⟩ := (Metric.continuousAt_iff.mp hBat) (1 / 2) (by norm_num)
    obtain ⟨δC, hδC, hBoundC⟩ := (Metric.continuousAt_iff.mp hCat) (1 / 2) (by norm_num)
    let ε : ℝ := min (δ / 2) (min (δB / 2) (δC / 2))
    have hp : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have heB : dist ε 0 < δB := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have heC : dist ε 0 < δC := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hqB : 0 < fB ε := by
      have hb := hBoundB heB
      rw [Real.dist_eq, hB0] at hb
      linarith [(abs_lt.mp hb).1]
    have hqC : 0 < fC ε := by
      have hc := hBoundC heC
      rw [Real.dist_eq, hC0] at hc
      linarith [(abs_lt.mp hc).1]
    have hqA : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (q ε) := by
      have hcalc : baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (q ε) =
          ε * (u.1 ^ 2 + u.2 ^ 2) / det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
        simp only [baryA, q, hmid, det2, rightNormal, u, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        congr 1
        ring
      rw [hcalc]
      have hu2 := det2_rightNormal_neg hune
      rw [det2_rightNormal] at hu2
      exact div_pos (mul_pos hp (by linarith)) hD
    have htrue := (hExt ε hp ((min_le_left _ _).trans_lt (by linarith))).2
    rw [he] at htrue
    change Q.reverse.polyCross (q ε) = true at htrue
    rw [polyCross_reverse] at htrue
    have hfalse : Q.polyCross (q ε) = false :=
      earCut_polyCross_eq_false_of_baryA_pos P hK hmin hD hno
        ⟨le_of_lt hqA, le_of_lt hqB, le_of_lt hqC⟩ hqA
    exact Bool.false_ne_true (hfalse.symm.trans htrue)


private lemma edge_eq_seq {K : ℕ} [NeZero K] (P : SimplePoly K) (i : Fin K) :
    P.edge i = P.seq (i.val + 1) - P.seq i.val := by
  rw [P.seq_succ i, P.seq_of_lt i.isLt]
  rfl

private lemma edgeRun_eq_seq {K : ℕ} [NeZero K] (P : SimplePoly K) (a m : ℕ)
    (h : a + m ≤ K) :
    edgeRun P a m h = List.ofFn (fun i : Fin m =>
      P.seq (a + i.val + 1) - P.seq (a + i.val)) := by
  unfold edgeRun
  congr 1
  funext i
  exact edge_eq_seq P ⟨a + i.val, by omega⟩

private lemma edges_eq_runs {K : ℕ} [NeZero K] (P : SimplePoly K) (a b : ℕ)
    (h : K = a + b) :
    List.ofFn P.edge = edgeRun P 0 a (by omega) ++ edgeRun P a b (by omega) := by
  unfold edgeRun
  apply ofFn_eq_append_of_val _ _ _ h <;> intro i j hj <;>
    apply congrArg P.edge <;> exact Fin.ext (by simpa using hj)

private lemma edgeRun_split_eq {K : ℕ} [NeZero K] (P : SimplePoly K) (a m b c : ℕ)
    (h : a + m ≤ K) (hm : m = b + c) :
    edgeRun P a m h = edgeRun P a b (by omega) ++ edgeRun P (a + b) c (by omega) := by
  subst m
  exact edgeRun_split P a b c h

open MainLie

private lemma det2_corner (p q r : Plane) :
    det2 (p - r) (q - p) = det2 (q - p) (r - p) := by
  simp [det2]
  ring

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
    (ih : ∀ {M : ℕ} [NeZero M], M < K → ∀ Q : SimplePoly M,
      Q.turningSum = 2 * Real.pi → CyclicGood id (List.ofFn Q.edge)) :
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
  have hr0 : R.v 0 = P.v 0 := by simp [R, splitRight]
  have hrseq (t : ℕ) (ht : t ≤ K - m.val) : R.seq (t + 1) = P.seq (m.val + t) := by
    by_cases hh : t < K - m.val
    · rw [R.seq_of_lt (by omega), P.seq_of_lt (by omega)]
      dsimp [R, splitRight]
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
    dsimp only [R, splitRight]
    rw [dite_eq_right (by rw [fin_one_val (by omega)]; decide)]
    congr 1
    exact Fin.ext (by
      change m.val + (1 : Fin (K - m.val + 1)).val - 1 = m.val
      rw [fin_one_val (by omega)]
      omega)
  have hrl : R.v (0 - 1) = P.v (0 - 1) := by
    dsimp only [R, splitRight]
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
  have hqt := Q.turningSum_and_rightExt
    (fun j => hmin ⟨j.val, by omega⟩) (by
      simp only [edge, sub_add_cancel, zero_add, hq0, hq1, hql]
      rwa [det2_corner])
  have hrt := R.turningSum_and_rightExt
    (fun j => by
      by_cases hj : j.val = 0
      · have hj' : j = 0 := Fin.ext hj
        rw [hj', hr0]
        exact hmin 0
      · rw [hr0]
        dsimp only [R, splitRight]
        rw [dite_eq_right hj]
        exact hmin _) (by
      simp only [edge, sub_add_cancel, zero_add, hr0, hr1, hrl]
      rwa [det2_corner])
  have hqgood := ih (by omega) Q hqt.1
  have hrgood := ih (by omega) R hrt.1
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
    (ih : ∀ {M : ℕ} [NeZero M], M < K → ∀ Q : SimplePoly M,
      Q.turningSum = 2 * Real.pi → CyclicGood id (List.ofFn Q.edge)) :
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
      have hturn := earCut_pos_turning P hK4 hmin hD hno
      exact earCut_glue P hK4 hpos hD hno (ih (by omega) (earCut P hK4 hD hno) hturn)

/-- The complementary boundary word at any side of a positively oriented simple polygon
admits an ordered binary bracketing with every split determinant strictly positive. -/
theorem cyclicGood_edges_of_turningSum : ∀ {K : ℕ} [NeZero K] (P : SimplePoly K),
    P.turningSum = 2 * Real.pi → CyclicGood id (List.ofFn P.edge) := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro _ P h
    obtain ⟨i, hi⟩ := P.exists_lexMin
    let Q := P.shift i
    have hmin : ∀ j, lexLe (Q.v 0) (Q.v j) := by
      simpa only [Q, shift, zero_add] using fun j : Fin K => hi (j + i)
    have hturn : Q.turningSum = 2 * Real.pi := by simpa [Q, turningSum_shift] using h
    have hg := cyclicGood_at_lexMin Q hmin (pos_lexMin_of_turning Q hmin hturn)
      (fun {M} _ hM R hR => ih M hM R hR)
    change CyclicGood id (List.ofFn (P.shift i).edge) at hg
    rw [edgeRun_shift] at hg
    rw [edges_eq_runs P i.val (K - i.val) (by omega)]
    exact cyclicGood_rotate hg

end Rwd.SimplePoly
