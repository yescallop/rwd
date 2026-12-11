/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Polygon
public import Rwd.MainLie.Ray
public import Rwd.MainLie.Cycle
import Mathlib.Data.List.OfFn

/-!
# Edge runs, positive bracketings and ear orientation

Signed crossing numbers add across a bracket split. If an empty ear left
a reversed daughter, its positive top triangle would contribute one at a
nearby ear point, where the actual daughter boundary contributes zero.
-/

@[expose] public section

namespace Rwd.SimplePoly

lemma ofFn_eq_append_of_val {α : Type*} {k a b : ℕ}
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

def edgeRun {K : ℕ} [NeZero K] (P : SimplePoly K)
    (start len : ℕ) (h : start + len ≤ K) : List Plane :=
  List.ofFn fun i : Fin len => P.edge ⟨start + i.val, by omega⟩

lemma edgeRun_all {K : ℕ} [NeZero K] (P : SimplePoly K) :
    edgeRun P 0 K (by simp) = List.ofFn P.edge := by
  simp [edgeRun]

lemma edgeRun_split {K : ℕ} [NeZero K] (P : SimplePoly K) (a m n : ℕ)
    (h : a + (m + n) ≤ K) :
    edgeRun P a (m + n) h =
      edgeRun P a m (by omega) ++ edgeRun P (a + m) n (by omega) := by
  unfold edgeRun
  apply ofFn_eq_append_of_val _ _ _ rfl <;> intro i j hj <;>
    apply congrArg P.edge <;> ext <;> simp <;> omega

lemma edgeRun_one {K : ℕ} [NeZero K] (P : SimplePoly K)
    (a : ℕ) (h : a + 1 ≤ K) : edgeRun P a 1 h = [P.edge ⟨a, by omega⟩] := by
  simp [edgeRun, List.ofFn_succ]

lemma edgeRun_sum {K : ℕ} [NeZero K] (P : SimplePoly K) (a m : ℕ)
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

lemma edgeRun_shift {K : ℕ} [NeZero K] (P : SimplePoly K) (s : Fin K) :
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

lemma edge_eq_seq {K : ℕ} [NeZero K] (P : SimplePoly K) (i : Fin K) :
    P.edge i = P.seq (i.val + 1) - P.seq i.val := by
  rw [P.seq_succ i, P.seq_of_lt i.isLt]
  rfl

lemma edgeRun_eq_seq {K : ℕ} [NeZero K] (P : SimplePoly K) (a m : ℕ)
    (h : a + m ≤ K) :
    edgeRun P a m h = List.ofFn (fun i : Fin m =>
      P.seq (a + i.val + 1) - P.seq (a + i.val)) := by
  unfold edgeRun
  congr 1
  funext i
  exact edge_eq_seq P ⟨a + i.val, by omega⟩

lemma edges_eq_runs {K : ℕ} [NeZero K] (P : SimplePoly K) (a b : ℕ)
    (h : K = a + b) :
    List.ofFn P.edge = edgeRun P 0 a (by omega) ++ edgeRun P a b (by omega) := by
  unfold edgeRun
  apply ofFn_eq_append_of_val _ _ _ h <;> intro i j hj <;>
    apply congrArg P.edge <;> exact Fin.ext (by simpa using hj)

lemma edgeRun_split_eq {K : ℕ} [NeZero K] (P : SimplePoly K) (a m b c : ℕ)
    (h : a + m ≤ K) (hm : m = b + c) :
    edgeRun P a m h = edgeRun P a b (by omega) ++ edgeRun P (a + b) c (by omega) := by
  subst m
  exact edgeRun_split P a b c h

open MainLie

lemma det2_corner (p q r : Plane) :
    det2 (p - r) (q - p) = det2 (q - p) (r - p) := by
  simp [det2]
  ring

end Rwd.SimplePoly

namespace Rwd.SimplePoly

open MainLie Fiber

/-- Count a leftward ray by negating both coordinates in the signed horizontal ray model. -/
noncomputable def negEdgeWind (q a b : Plane) : ℤ := edgeWind (-a) (-b) (-q)

lemma negEdgeWind_eq (q a b : Plane) :
    negEdgeWind q a b = segCross0 (q - a) (q - b) := by
  unfold negEdgeWind edgeWind
  rw [show -a - -q = q - a by abel, show -b - -q = q - b by abel]

lemma negEdgeWind_swap (q a b : Plane) :
    negEdgeWind q b a = -negEdgeWind q a b := by
  simp only [negEdgeWind_eq, segCross0_neg (q - a) (q - b)]

noncomputable def triWind (q a b c : Plane) : ℤ :=
  negEdgeWind q a b + negEdgeWind q b c + negEdgeWind q c a

lemma triWind_nonneg {q a b c : Plane} (h : 0 < det2 (b - a) (c - a)) :
    0 ≤ triWind q a b c := by
  simp only [triWind, negEdgeWind_eq]
  apply segCross0_tri_nonneg
  rw [show q - b - (q - a) = -(b - a) by abel, show q - c - (q - a) = -(c - a) by abel,
    det2_neg_left, det2_neg_right, neg_neg]
  exact h

lemma triWind_one {q a b c : Plane} (h₁ : 0 < det2 (b - a) (q - a))
    (h₂ : 0 < det2 (c - b) (q - b)) (h₃ : 0 < det2 (a - c) (q - c)) :
    triWind q a b c = 1 := by
  have heq (x y : Plane) : det2 (q - x) (q - y) = det2 (y - x) (q - x) := by
    simp [det2]
    ring
  simp only [triWind, negEdgeWind_eq]
  apply segCross0_tri_pos <;> rwa [heq]

/-- The signed ray count on the chain of steps in the word. -/
noncomputable def windOpen (q : Plane) (a : Plane) : List Plane → ℤ
  | [] => 0
  | b :: w => negEdgeWind q a (a + b) + windOpen q (a + b) w

/-- Close the chain by its oppositely directed chord. -/
noncomputable def wind (q a : Plane) (w : List Plane) : ℤ :=
  windOpen q a w + negEdgeWind q (a + vector id w) a

lemma windOpen_append (q a : Plane) (u v : List Plane) :
    windOpen q a (u ++ v) = windOpen q a u + windOpen q (a + vector id u) v := by
  induction u generalizing a with
  | nil => simp [windOpen]
  | cons x u ih => simp [windOpen, ih, add_assoc]

lemma wind_fork (q a : Plane) (u v : List Plane) :
    wind q a (u ++ v) = wind q a u + wind q (a + vector id u) v +
      triWind q a (a + vector id u) (a + vector id u + vector id v) := by
  simp only [wind, windOpen_append, vector_append, triWind, ← add_assoc]
  rw [negEdgeWind_swap q a (a + vector id u),
    negEdgeWind_swap q (a + vector id u) (a + vector id u + vector id v)]
  abel

lemma det2_offsets (a u v : Plane) :
    det2 (a + u - a) (a + u + v - a) = det2 u v := by
  rw [show a + u - a = u by abel, show a + u + v - a = u + v by abel,
    det2_add_right, det2_self, zero_add]

lemma wind_nonneg_of_positive {t : MainLie.Tree Plane} (h : Positive id t) (q a : Plane) :
    0 ≤ wind q a t.word := by
  induction h generalizing a with
  | leaf x =>
    simp [wind, windOpen, negEdgeWind_swap q a (a + x)]
  | @fork t u ht hu hd iht ihu =>
    simp only [Tree.word_fork, wind_fork]
    exact add_nonneg (add_nonneg (iht a) (ihu (a + vector id t.word)))
      (triWind_nonneg (by rwa [det2_offsets]))

lemma windOpen_ofFn_seq (q : Plane) (V : ℕ → Plane) (a m : ℕ) :
    windOpen q (V a) (List.ofFn fun i : Fin m =>
      V (a + i.val + 1) - V (a + i.val)) =
      chainWind (fun i => -V (a + i)) m (-q) := by
  induction m generalizing a with
  | zero => simp [windOpen, chainWind]
  | succ m ih =>
    rw [List.ofFn_succ, windOpen]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have hf : (fun i : Fin m => V (a + (i.val + 1) + 1) - V (a + (i.val + 1))) =
        (fun i : Fin m => V (a + 1 + i.val + 1) - V (a + 1 + i.val)) := by
      funext i
      congr 2 <;> omega
    rw [show V a + (V (a + 1) - V a) = V (a + 1) by abel, hf, ih]
    unfold chainWind
    rw [Finset.sum_range_succ']
    unfold negEdgeWind
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [Nat.add_comm, Nat.add_left_comm]

noncomputable def polygonWind {K : ℕ} [NeZero K] (P : SimplePoly K) (q : Plane) : ℤ :=
  chainWind (fun i => -P.seq i) K (-q)

lemma wind_eq_polygonWind {K : ℕ} [NeZero K] (P : SimplePoly K) (q : Plane) :
    wind q (P.seq 0) (edgeRun P 0 (K - 1) (by omega)) = P.polygonWind q := by
  have hK := P.hK
  have hv : vector id (edgeRun P 0 (K - 1) (by omega)) = P.seq (K - 1) - P.seq 0 := by
    simpa [vector] using edgeRun_sum P 0 (K - 1) (by omega)
  unfold polygonWind wind
  rw [hv, show P.seq 0 + (P.seq (K - 1) - P.seq 0) = P.seq (K - 1) by abel,
    edgeRun_eq_seq, windOpen_ofFn_seq]
  simp only [zero_add]
  have hsucc : K - 1 + 1 = K := by omega
  have hsplit :
      chainWind (fun i => -P.seq i) (K - 1 + 1) (-q) =
      chainWind (fun i => -P.seq i) (K - 1) (-q) + negEdgeWind q (P.seq (K - 1)) (P.seq K) := by
    rw [chainWind, Finset.sum_range_succ, chainWind, negEdgeWind, hsucc]
  rw [hsucc, P.seq_closed] at hsplit
  exact hsplit.symm

lemma closedSeg_neg_iff {a b z : Plane} :
    z ∈ closedSeg (-a) (-b) ↔ -z ∈ closedSeg a b := by
  have heq (t : ℝ) : -(-a + t • (-b - -a)) = a + t • (b - a) := by
    ext <;> simp <;> ring
  constructor
  · rintro ⟨t, ht, htz⟩
    exact ⟨t, ht, (heq t).symm.trans (congrArg Neg.neg htz)⟩
  · rintro ⟨t, ht, htz⟩
    change a + t • (b - a) = -z at htz
    rw [← heq] at htz
    exact ⟨t, ht, neg_injective htz⟩

lemma polygonWind_eq_of_seg_disjoint {K : ℕ} [NeZero K] (P : SimplePoly K) {a b : Plane}
    (h : ∀ i : Fin K, Disjoint (closedSeg a b) (closedSeg (P.v i) (P.v (i + 1)))) :
    P.polygonWind a = P.polygonWind b := by
  have hav : ∀ i < K, Disjoint (closedSeg (-a) (-b))
      (closedSeg (-(P.seq i)) (-(P.seq (i + 1)))) := by
    intro i hi
    rw [P.seq_of_lt hi, P.seq_succ ⟨i, hi⟩]
    exact Set.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp (h ⟨i, hi⟩) (closedSeg_neg_iff.mp hu) (closedSeg_neg_iff.mp hv)
  have he := chainWind_sub_eq (V := fun i => -P.seq i) hav
  simp only [P.seq_closed, sub_self] at he
  exact (sub_eq_zero.mp he).symm

lemma polygonWind_eq_zero_of_left {K : ℕ} [NeZero K] (P : SimplePoly K) (q : Plane)
    (h : ∀ i : Fin K, q.1 ≤ (P.v i).1) : P.polygonWind q = 0 := by
  unfold polygonWind chainWind
  apply Finset.sum_eq_zero
  intro i hi
  have hil := Finset.mem_range.mp hi
  change negEdgeWind q (P.seq i) (P.seq (i + 1)) = 0
  rw [P.seq_of_lt hil, P.seq_succ ⟨i, hil⟩, negEdgeWind_eq]
  apply segCross0_eq_zero_of_fst_nonpos <;> exact sub_nonpos.mpr (h _)

end Rwd.SimplePoly

namespace Rwd.SimplePoly

open MainLie

lemma earCut_segment_disjoint {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    {q : Plane} (hq_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) q)
    (hqA : 0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) q) :
    let _ : NeZero (K - 1) := ⟨by omega⟩
    ∀ i : Fin (K - 1), Disjoint (closedSeg (P.v 0) q)
      (closedSeg ((earCut P hK hD hno).v i) ((earCut P hK hD hno).v (i + 1))) := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  set P' := earCut P hK hD hno
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  change ∀ i : Fin (K - 1), Disjoint (closedSeg (P.v 0) q) (closedSeg (P'.v i) (P'.v (i + 1)))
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

lemma exists_wind_pos_near_chord {a o : Plane} {w : List Plane} (hg : Good id w)
    (hw : 2 ≤ w.length)
    (hside : 0 < det2 (a - (a + vector id w)) (o - (a + vector id w))) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      let q := s • o + (1 - s) • ((1 / 2 : ℝ) • (a + (a + vector id w)))
      0 < wind q a w := by
  obtain ⟨t, rfl, ht⟩ := hg
  cases ht with
  | leaf x => simp at hw
  | @fork l r hl hr hd =>
    let b := a + vector id l.word
    let c := b + vector id r.word
    have hc : a + vector id (Tree.fork l r).word = c := by
      simp only [Tree.word_fork, vector_append, c, b, add_assoc]
    have hdet : 0 < det2 (b - a) (c - a) := by
      simpa only [b, c, det2_offsets] using hd
    rw [hc] at hside
    obtain ⟨s, hs0, hs1, hprobe⟩ := exists_ear_probe hdet hside
    refine ⟨s, hs0, hs1, ?_⟩
    rw [hc]
    let q := s • o + (1 - s) • ((1 / 2 : ℝ) • (a + c))
    change 0 < wind q a (l.word ++ r.word)
    rw [wind_fork]
    have htri : triWind q a b c = 1 := triWind_one hprobe.1 hprobe.2.1 hprobe.2.2
    have hl' := wind_nonneg_of_positive hl q a
    have hr' := wind_nonneg_of_positive hr q b
    change 0 < wind q a l.word + wind q b r.word + triWind q a b c
    omega

lemma ear_probe_inside {o a c : Plane} (hD : 0 < det2 (c - o) (a - o))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let q := s • o + (1 - s) • ((1 / 2 : ℝ) • (a + c))
    InClosedTri o c a q ∧ 0 < baryA o c a q := by
  let m := (1 / 2 : ℝ) • (a + c)
  let q := s • o + (1 - s) • m
  change InClosedTri o c a q ∧ 0 < baryA o c a q
  have hm : m = (1 - (1 / 2 : ℝ)) • c + (1 / 2 : ℝ) • a := by
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    simp [m, smul_add, add_comm]
  have hq : q = (1 - s) • m + s • o := by
    exact add_comm _ _
  have hDne := ne_of_gt hD
  have hA : baryA o c a q = s := by
    rw [hq, baryA_affine, (bary_self_p0 hDne).1, hm, baryA_affine,
      (bary_self_p1 hDne).1, (bary_self_p2 hDne).1]
    ring
  have hB : baryB o c a q = (1 - s) / 2 := by
    rw [hq, baryB_affine, (bary_self_p0 hDne).2.1, hm, baryB_affine,
      (bary_self_p1 hDne).2.1, (bary_self_p2 hDne).2.1]
    ring
  have hC : baryC o c a q = (1 - s) / 2 := by
    rw [hq, baryC_affine, (bary_self_p0 hDne).2.2, hm, baryC_affine,
      (bary_self_p1 hDne).2.2, (bary_self_p2 hDne).2.2]
    ring
  exact ⟨⟨hA.symm ▸ hs0.le, hB.symm ▸ by linarith, hC.symm ▸ by linarith⟩, hA.symm ▸ hs0⟩

lemma reverse_seg_disjoint {K : ℕ} [NeZero K] (P : SimplePoly K) {a b : Plane}
    (h : ∀ i : Fin K, Disjoint (closedSeg a b) (closedSeg (P.v i) (P.v (i + 1)))) :
    ∀ i : Fin K, Disjoint (closedSeg a b) (closedSeg (P.reverse.v i) (P.reverse.v (i + 1))) := by
  intro i
  change Disjoint (closedSeg a b) (closedSeg (P.v i.rev) (P.v (i + 1).rev))
  rw [P.rev_add_one, closedSeg_comm (P.v i.rev)]
  simpa only [sub_add_cancel] using h (i.rev - 1)

/-- An ear cut cannot leave a negatively oriented child with a positive reverse bracketing. -/
lemma earCut_reverse_not_cyclicGood {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    (hg : let _ : NeZero (K - 1) := ⟨by omega⟩
      CyclicGood id (List.ofFn (earCut P hK hD hno).reverse.edge)) : False := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  let Q := earCut P hK hD hno
  let R := Q.reverse
  let last : Fin (K - 1) := ⟨K - 2, by omega⟩
  have hlastrev : last.rev = 0 := Fin.ext (by rw [Fin.val_rev]; dsimp [last]; omega)
  have h0rev : (0 : Fin (K - 1)).rev = last := by rw [← hlastrev, Fin.rev_rev]
  have hQ0 : Q.v 0 = P.v 1 := by
    change P.v ⟨0 + 1, _⟩ = P.v 1
    congr 1
    exact Fin.ext (by rw [fin_one_val (by omega)])
  have hQl : Q.v last = P.v (0 - 1) := by
    change P.v ⟨K - 2 + 1, _⟩ = P.v (0 - 1)
    congr 1
    exact Fin.ext (by
      change K - 2 + 1 = (0 - 1 : Fin K).val
      rw [fin_zero_sub_one_val (by omega)]
      omega)
  have hr0 : R.seq 0 = P.v (0 - 1) := by
    change Q.v (0 : Fin (K - 1)).rev = _
    rw [h0rev, hQl]
  have hrl : R.seq (K - 2) = P.v 1 := by
    rw [R.seq_of_lt (by omega)]
    change Q.v last.rev = _
    rw [hlastrev, hQ0]
  let w := edgeRun R 0 (K - 2) (by omega)
  have hw : 2 ≤ w.length := by
    simp only [w, edgeRun, List.length_ofFn]
    omega
  have hv : vector id w = P.v 1 - P.v (0 - 1) := by
    simpa [w, vector, hr0, hrl] using edgeRun_sum R 0 (K - 2) (by omega)
  have hclose : R.seq 0 + vector id w = P.v 1 := by rw [hv, hr0]; abel
  have hword : List.ofFn R.edge = w ++ R.edge last :: [] := by
    rw [edges_eq_runs R (K - 2) 1 (by omega), edgeRun_one]
  have hg' : Good id w := by
    change CyclicGood id (List.ofFn R.edge) at hg
    simpa only [List.nil_append] using hg w [] (R.edge last) hword
  have hside : 0 < det2 (R.seq 0 - (R.seq 0 + vector id w))
      (P.v 0 - (R.seq 0 + vector id w)) := by
    rw [hclose, hr0]
    convert hD using 1
    simp [det2]
    ring
  obtain ⟨s, hs0, hs1, hpositive⟩ := exists_wind_pos_near_chord hg' hw hside
  let q := s • P.v 0 + (1 - s) • ((1 / 2 : ℝ) • (R.seq 0 + (R.seq 0 + vector id w)))
  change 0 < wind q (R.seq 0) w at hpositive
  have hq : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) q ∧
      0 < baryA (P.v 0) (P.v 1) (P.v (0 - 1)) q := by
    dsimp only [q]
    rw [hclose, hr0]
    exact ear_probe_inside hD hs0 hs1
  have hav := earCut_segment_disjoint P hK hD hno hq.1 hq.2
  have hEq : R.polygonWind (P.v 0) = R.polygonWind q :=
    R.polygonWind_eq_of_seg_disjoint (Q.reverse_seg_disjoint hav)
  have hz : R.polygonWind (P.v 0) = 0 := by
    apply R.polygonWind_eq_zero_of_left
    intro i
    have hi := hmin ⟨i.rev.val + 1, by omega⟩
    exact hi.elim (fun h => h.le) (fun h => h.1.le)
  have hwind : wind q (R.seq 0) w = R.polygonWind q := by
    simpa only [w, show K - 1 - 1 = K - 2 by omega] using R.wind_eq_polygonWind q
  omega

end Rwd.SimplePoly
