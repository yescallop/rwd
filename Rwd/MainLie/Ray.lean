/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-!
# Elementary signed ray counts

Signed half-open crossings compute polygonal winding without turning angles.
A positive triangle contributes nonnegative flux, and contributes one at a
strict interior point. The edge coboundary controls displacement through a
segment disjoint from the boundary.
-/

@[expose] public section

namespace Rwd

namespace Fiber

/-- Signed crossing of the oriented segment `[p, q]` with the open positive `x`-axis
`(0, +∞) × {0}`, using the half-open `y`-interval convention (`≤ 0` vs `> 0`). -/
noncomputable def segCross0 (p q : Plane) : ℤ :=
  if p.2 ≤ 0 ∧ 0 < q.2 ∧ 0 < det2 p q then 1
  else if q.2 ≤ 0 ∧ 0 < p.2 ∧ det2 p q < 0 then -1
  else 0

lemma segCross0_neg (p q : Plane) : segCross0 q p = -segCross0 p q := by
  unfold segCross0
  have hswap : det2 q p = -det2 p q := det2_swap p q
  by_cases hp : p.2 ≤ 0 <;> by_cases hq : q.2 ≤ 0 <;> by_cases hd : 0 < det2 p q
  · simp [hp, hq, not_lt.mpr hp, not_lt.mpr hq]
  · simp [hp, hq, not_lt.mpr hp, not_lt.mpr hq]
  · have hq' : 0 < q.2 := not_le.mp hq
    have hdq : det2 q p < 0 := by linarith
    simp [hp, hq', hd, not_lt.mpr hp, not_le.mpr hq', hdq, not_lt.mpr hdq.le]
  · have hq' : 0 < q.2 := not_le.mp hq
    have hdq : ¬ det2 q p < 0 := by linarith
    simp [hp, hq', hd, not_lt.mpr hp, not_le.mpr hq', hdq]
  · have hp' : 0 < p.2 := not_le.mp hp
    have hdq : ¬ 0 < det2 q p := by linarith
    simp [hp', hq, not_le.mpr hp', not_lt.mpr hq, hdq, not_lt.mpr hd.le]
  · have hp' : 0 < p.2 := not_le.mp hp
    by_cases hd0 : det2 p q < 0
    · have hdq : 0 < det2 q p := by linarith
      simp [hp', hq, not_le.mpr hp', not_lt.mpr hq, hd0, hdq]
    · have hdq : ¬ 0 < det2 q p := by linarith
      simp [hp', hq, not_le.mpr hp', not_lt.mpr hq, hd0, hdq]
  · simp [not_le.mp hp, not_le.mp hq, hp, hq]
  · simp [not_le.mp hp, not_le.mp hq, hp, hq]

lemma segCross0_eq_zero_of_le (p q : Plane) (hp : p.2 ≤ 0) (hq : q.2 ≤ 0) :
    segCross0 p q = 0 := by
  unfold segCross0
  simp [not_lt.mpr hp, not_lt.mpr hq]

lemma segCross0_eq_zero_of_pos (p q : Plane) (hp : 0 < p.2) (hq : 0 < q.2) :
    segCross0 p q = 0 := by
  unfold segCross0
  simp [not_le.mpr hp, not_le.mpr hq]

/-- Explicit `x`-intercept of `[p, q]` when `p.2 ≤ 0 < q.2`. -/
private lemma xIntercept_mem_seg {p q : Plane} (hp : p.2 ≤ 0) (hq : 0 < q.2) :
    let t : ℝ := -p.2 / (q.2 - p.2)
    0 ≤ t ∧ t ≤ 1 ∧ ((1 - t) • p + t • q).1 = det2 p q / (q.2 - p.2) ∧
      ((1 - t) • p + t • q).2 = 0 := by
  have hden : 0 < q.2 - p.2 := by linarith
  have hne : q.2 - p.2 ≠ 0 := hden.ne'
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith), ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
    field_simp [hne]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hne]
    ring

/-- If two points `(x₁, 0)` and `(x₂, 0)` on the `x`-axis have `x₁ ≤ 0 < x₂`, then `0` is a
convex combination of them. -/
private lemma zero_convex_of_xAxis {a b : Plane} (ha2 : a.2 = 0) (hb2 : b.2 = 0)
    (ha1 : a.1 ≤ 0) (hb1 : 0 < b.1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) • a + s • b = 0 := by
  have hden : 0 < b.1 - a.1 := by linarith
  refine ⟨-a.1 / (b.1 - a.1), div_nonneg (by linarith) hden.le,
    (div_le_one hden).mpr (by linarith), ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
    field_simp [hden.ne']
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, ha2, hb2, mul_zero,
      add_zero]

/-- Core case of `segCross0_triangle`: `p.2 ≤ 0`, `q.2 > 0`, `r.2 > 0`. -/
private lemma segCross0_triangle_one_le {p q r : Plane}
    (hp : p.2 ≤ 0) (hq : 0 < q.2) (hr : 0 < r.2)
    (h0 : ∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • p + c1 • q + c2 • r ≠ 0) :
    segCross0 p q + segCross0 q r + segCross0 r p = 0 := by
  have hqr : segCross0 q r = 0 := segCross0_eq_zero_of_pos q r hq hr
  rw [hqr, add_zero]
  have hiff : 0 < det2 p q ↔ 0 < det2 p r := by
    have hcontra : ∀ {q' r' : Plane}, 0 < q'.2 → 0 < r'.2 →
        (∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
          c0 • p + c1 • q' + c2 • r' ≠ 0) →
        det2 p q' ≤ 0 → 0 < det2 p r' → False := by
      intro q' r' hq' hr' h0' hle hgt
      obtain ⟨tq0, tq1, hqx, hqy⟩ := xIntercept_mem_seg hp hq'
      obtain ⟨tr0, tr1, hrx, hry⟩ := xIntercept_mem_seg hp hr'
      set tq : ℝ := -p.2 / (q'.2 - p.2)
      set tr : ℝ := -p.2 / (r'.2 - p.2)
      set aq : Plane := (1 - tq) • p + tq • q'
      set ar : Plane := (1 - tr) • p + tr • r'
      have haq1 : aq.1 ≤ 0 := by
        rw [hqx]; exact div_nonpos_of_nonpos_of_nonneg hle (by linarith)
      have har1 : 0 < ar.1 := by
        rw [hrx]; exact div_pos hgt (by linarith)
      obtain ⟨s, hs0, hs1, hzero⟩ := zero_convex_of_xAxis hqy hry haq1 har1
      refine h0' ((1 - s) * (1 - tq) + s * (1 - tr)) ((1 - s) * tq) (s * tr)
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) ?_
      rw [← hzero]
      ext <;> simp only [aq, ar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    constructor
    · intro h1
      by_contra hle
      exact hcontra hr hq (fun c0 c1 c2 hc0 hc1 hc2 hsum heq =>
        h0 c0 c2 c1 hc0 hc2 hc1 (by linarith) (by rw [← heq]; abel)) (not_lt.mp hle) h1
    · intro h2
      by_contra hle
      exact hcontra hq hr h0 (not_lt.mp hle) h2
  rw [segCross0_neg p r]
  unfold segCross0
  by_cases hd : 0 < det2 p q
  · have hdr : 0 < det2 p r := hiff.mp hd
    simp [hp, hq, hr, hd, hdr]
  · have hdr : ¬ 0 < det2 p r := fun h => hd (hiff.mpr h)
    simp [hp, hq, hr, hd, hdr, not_lt.mpr hp]

/-- Core case of `segCross0_triangle`: `p.2 ≤ 0`, `q.2 ≤ 0`, `r.2 > 0`. -/
private lemma segCross0_triangle_two_le {p q r : Plane}
    (hp : p.2 ≤ 0) (hq : q.2 ≤ 0) (hr : 0 < r.2)
    (h0 : ∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • p + c1 • q + c2 • r ≠ 0) :
    segCross0 p q + segCross0 q r + segCross0 r p = 0 := by
  have hpq : segCross0 p q = 0 := segCross0_eq_zero_of_le p q hp hq
  rw [hpq, zero_add]
  have hiff : 0 < det2 q r ↔ 0 < det2 p r := by
    have hcontra : ∀ {p' q' : Plane}, p'.2 ≤ 0 → q'.2 ≤ 0 →
        (∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
          c0 • p' + c1 • q' + c2 • r ≠ 0) →
        det2 p' r ≤ 0 → 0 < det2 q' r → False := by
      intro p' q' hp' hq' h0' hle hgt
      obtain ⟨tp0, tp1, hpx, hpy⟩ := xIntercept_mem_seg hp' hr
      obtain ⟨tq0, tq1, hqx, hqy⟩ := xIntercept_mem_seg hq' hr
      set tp : ℝ := -p'.2 / (r.2 - p'.2)
      set tq : ℝ := -q'.2 / (r.2 - q'.2)
      set ap : Plane := (1 - tp) • p' + tp • r
      set aq : Plane := (1 - tq) • q' + tq • r
      have hap1 : ap.1 ≤ 0 := by
        rw [hpx]; exact div_nonpos_of_nonpos_of_nonneg hle (by linarith)
      have haq1 : 0 < aq.1 := by
        rw [hqx]; exact div_pos hgt (by linarith)
      obtain ⟨s, hs0, hs1, hzero⟩ := zero_convex_of_xAxis hpy hqy hap1 haq1
      refine h0' ((1 - s) * (1 - tp)) (s * (1 - tq)) ((1 - s) * tp + s * tq)
        (by nlinarith) (by nlinarith) (by nlinarith) (by ring) ?_
      rw [← hzero]
      ext <;> simp only [ap, aq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    constructor
    · intro h1
      by_contra hle
      exact hcontra hp hq h0 (not_lt.mp hle) h1
    · intro h2
      by_contra hle
      exact hcontra hq hp (fun c0 c1 c2 hc0 hc1 hc2 hsum heq =>
        h0 c1 c0 c2 hc1 hc0 hc2 (by linarith) (by rw [← heq]; abel)) (not_lt.mp hle) h2
  rw [segCross0_neg p r]
  unfold segCross0
  by_cases hd : 0 < det2 q r
  · have hdr : 0 < det2 p r := hiff.mp hd
    simp [hp, hq, hr, hd, hdr]
  · have hdr : ¬ 0 < det2 p r := fun h => hd (hiff.mpr h)
    simp [hp, hq, hr, hd, hdr, not_lt.mpr hp, not_lt.mpr hq]

/-- **Triangle Invariance**: if `0` does not lie in the closed triangle `conv{p, q, r}`, then
the signed crossings of its three edges with the positive `x`-axis sum to `0`. -/
theorem segCross0_triangle {p q r : Plane}
    (h0 : ∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • p + c1 • q + c2 • r ≠ 0) :
    segCross0 p q + segCross0 q r + segCross0 r p = 0 := by
  have hcyc1 : ∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • q + c1 • r + c2 • p ≠ 0 := fun c0 c1 c2 hc0 hc1 hc2 hsum heq =>
    h0 c2 c0 c1 hc2 hc0 hc1 (by linarith) (by rw [← heq]; abel)
  have hcyc2 : ∀ c0 c1 c2 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • r + c1 • p + c2 • q ≠ 0 := fun c0 c1 c2 hc0 hc1 hc2 hsum heq =>
    h0 c1 c2 c0 hc1 hc2 hc0 (by linarith) (by rw [← heq]; abel)
  by_cases hp : p.2 ≤ 0 <;> by_cases hq : q.2 ≤ 0 <;> by_cases hr : r.2 ≤ 0
  · rw [segCross0_eq_zero_of_le p q hp hq, segCross0_eq_zero_of_le q r hq hr,
      segCross0_eq_zero_of_le r p hr hp]; norm_num
  · exact segCross0_triangle_two_le hp hq (not_le.mp hr) h0
  · have h := segCross0_triangle_two_le hr hp (not_le.mp hq) hcyc2; omega
  · exact segCross0_triangle_one_le hp (not_le.mp hq) (not_le.mp hr) h0
  · have h := segCross0_triangle_two_le hq hr (not_le.mp hp) hcyc1; omega
  · have h := segCross0_triangle_one_le hq (not_le.mp hr) (not_le.mp hp) hcyc1; omega
  · have h := segCross0_triangle_one_le hr (not_le.mp hp) (not_le.mp hq) hcyc2; omega
  · rw [segCross0_eq_zero_of_pos p q (not_le.mp hp) (not_le.mp hq),
      segCross0_eq_zero_of_pos q r (not_le.mp hq) (not_le.mp hr),
      segCross0_eq_zero_of_pos r p (not_le.mp hr) (not_le.mp hp)]; norm_num

/-- Signed crossing of the rightward horizontal ray `R⁺(p) = {(t, p.2) : t > p.1}` with the
oriented segment `[u, v]`. -/
noncomputable def edgeWind (u v p : Plane) : ℤ :=
  segCross0 (u - p) (v - p)

private lemma convex_mem_closedSeg {a b : Plane} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • a + t • b ∈ closedSeg a b := by
  refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
  have hs' : s = 1 - t := by linarith
  rw [hs']
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- **Exact Coboundary Identity**: if the closed segments `[a, b]` and `[u, v]` are disjoint,
then the change in `edgeWind u v` from `a` to `b` telescopes to a boundary difference at `v` and
`u`. -/
theorem edgeWind_sub_eq {a b u v : Plane}
    (hdisj : Disjoint (closedSeg a b) (closedSeg u v)) :
    edgeWind u v b - edgeWind u v a =
      segCross0 (v - a) (v - b) - segCross0 (u - a) (u - b) := by
  have htri1 : segCross0 (u - a) (v - a) + segCross0 (v - a) (v - b) +
      segCross0 (v - b) (u - a) = 0 := by
    apply segCross0_triangle
    intro c0 c1 c2 hc0 hc1 hc2 hsum heq
    have hmem_ab : (c0 + c1) • a + c2 • b ∈ closedSeg a b :=
      convex_mem_closedSeg (by linarith) hc2 (by linarith)
    have hmem_uv : c0 • u + (c1 + c2) • v ∈ closedSeg u v :=
      convex_mem_closedSeg hc0 (by linarith) (by linarith)
    have hpt : (c0 + c1) • a + c2 • b = c0 • u + (c1 + c2) • v := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith
    exact Set.disjoint_left.mp hdisj hmem_ab (hpt ▸ hmem_uv)
  have htri2 : segCross0 (u - a) (v - b) + segCross0 (v - b) (u - b) +
      segCross0 (u - b) (u - a) = 0 := by
    apply segCross0_triangle
    intro c0 c1 c2 hc0 hc1 hc2 hsum heq
    have hmem_ab : c0 • a + (c1 + c2) • b ∈ closedSeg a b :=
      convex_mem_closedSeg hc0 (by linarith) (by linarith)
    have hmem_uv : (c0 + c2) • u + c1 • v ∈ closedSeg u v :=
      convex_mem_closedSeg (by linarith) hc1 (by linarith)
    have hpt : c0 • a + (c1 + c2) • b = (c0 + c2) • u + c1 • v := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith
    exact Set.disjoint_left.mp hdisj hmem_ab (hpt ▸ hmem_uv)
  have hneg1 : segCross0 (v - b) (u - a) = -segCross0 (u - a) (v - b) := segCross0_neg _ _
  have hneg2 : segCross0 (v - b) (u - b) = -segCross0 (u - b) (v - b) := segCross0_neg _ _
  have hneg3 : segCross0 (u - b) (u - a) = -segCross0 (u - a) (u - b) := segCross0_neg _ _
  unfold edgeWind
  omega

/-- Signed horizontal ray-casting count of `R⁺(p)` against a polygonal chain `V 0, V 1, …, V L`. -/
noncomputable def chainWind (V : ℕ → Plane) (L : ℕ) (p : Plane) : ℤ :=
  ∑ i ∈ Finset.range L, edgeWind (V i) (V (i + 1)) p

/-- Exact telescoping difference of `chainWind` across a segment `[a, b]` disjoint from every
edge of the chain. -/
theorem chainWind_sub_eq {V : ℕ → Plane} {L : ℕ} {a b : Plane}
    (hdisj : ∀ i < L, Disjoint (closedSeg a b) (closedSeg (V i) (V (i + 1)))) :
    chainWind V L b - chainWind V L a =
      segCross0 (V L - a) (V L - b) - segCross0 (V 0 - a) (V 0 - b) := by
  induction L with
  | zero => simp [chainWind]
  | succ k ih =>
    have hprev := ih (fun i hi => hdisj i (Nat.lt_succ_of_lt hi))
    have hlast := edgeWind_sub_eq (hdisj k (Nat.lt_succ_self k))
    simp only [chainWind, Finset.sum_range_succ] at hprev ⊢
    omega

end Fiber

end Rwd

namespace Rwd.Fiber

private lemma tri_nonneg_one_low {a b c : Plane}
    (h : 0 < det2 (b - a) (c - a)) (ha : a.2 ≤ 0) (hb : 0 < b.2) (hc : 0 < c.2) :
    0 ≤ segCross0 a b + segCross0 b c + segCross0 c a := by
  rw [segCross0_eq_zero_of_pos _ _ hb hc, add_zero, segCross0_neg a c]
  have hsign (hc' : 0 < det2 a c) : 0 < det2 a b := by
    have heq : det2 a b * (c.2 - a.2) - det2 a c * (b.2 - a.2) =
        -a.2 * det2 (b - a) (c - a) := by
      simp [det2]
      ring
    have hR := mul_nonneg (neg_nonneg.mpr ha) h.le
    have hL := mul_pos hc' (sub_pos.mpr (ha.trans_lt hb))
    by_contra! hh
    have hU := mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr (ha.trans hc.le))
    linarith
  by_cases hca : 0 < det2 a c
  · simp [segCross0, ha, hb, hc, hca, hsign hca]
  · by_cases hab : 0 < det2 a b <;> simp [segCross0, ha, hb, hc, hca, hab, not_lt.mpr ha]

private lemma tri_nonneg_two_low {a b c : Plane}
    (h : 0 < det2 (b - a) (c - a)) (ha : a.2 ≤ 0) (hb : b.2 ≤ 0) (hc : 0 < c.2) :
    0 ≤ segCross0 a b + segCross0 b c + segCross0 c a := by
  rw [segCross0_eq_zero_of_le _ _ ha hb, zero_add, segCross0_neg a c]
  have hsign (hc' : 0 < det2 a c) : 0 < det2 b c := by
    have heq : det2 b c * (c.2 - a.2) - det2 a c * (c.2 - b.2) =
        c.2 * det2 (b - a) (c - a) := by
      simp [det2]
      ring
    have hR := mul_pos hc h
    have hL := mul_pos hc' (sub_pos.mpr (hb.trans_lt hc))
    by_contra! hh
    have hU := mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr (ha.trans hc.le))
    linarith
  by_cases hca : 0 < det2 a c
  · simp [segCross0, ha, hb, hc, hca, hsign hca]
  · by_cases hbc : 0 < det2 b c <;>
      simp [segCross0, ha, hb, hc, hca, hbc, not_lt.mpr ha, not_lt.mpr hb]

private lemma tri_orient_cyc (a b c : Plane) :
    det2 (c - b) (a - b) = det2 (b - a) (c - a) := by
  simp [det2]
  ring

/-- A positive triangle contributes nonnegative winding, even when the ray is tied
at a vertex or its origin lies on the triangle boundary. -/
theorem segCross0_tri_nonneg {a b c : Plane} (h : 0 < det2 (b - a) (c - a)) :
    0 ≤ segCross0 a b + segCross0 b c + segCross0 c a := by
  have h₁ : 0 < det2 (c - b) (a - b) := (tri_orient_cyc a b c).symm ▸ h
  have h₂ : 0 < det2 (a - c) (b - c) := (tri_orient_cyc b c a).symm ▸ h₁
  by_cases ha : a.2 ≤ 0 <;> by_cases hb : b.2 ≤ 0 <;> by_cases hc : c.2 ≤ 0
  · simp [segCross0_eq_zero_of_le, ha, hb, hc]
  · exact tri_nonneg_two_low h ha hb (not_le.mp hc)
  · have hh := tri_nonneg_two_low h₂ hc ha (not_le.mp hb)
    omega
  · exact tri_nonneg_one_low h ha (not_le.mp hb) (not_le.mp hc)
  · have hh := tri_nonneg_two_low h₁ hb hc (not_le.mp ha)
    omega
  · have hh := tri_nonneg_one_low h₁ hb (not_le.mp hc) (not_le.mp ha)
    omega
  · have hh := tri_nonneg_one_low h₂ hc (not_le.mp ha) (not_le.mp hb)
    omega
  · have ha' := not_le.mp ha
    have hb' := not_le.mp hb
    have hc' := not_le.mp hc
    simp [segCross0_eq_zero_of_pos, ha', hb', hc']

/-- If the origin is strictly to the left of every directed side, the signed winding is one. -/
theorem segCross0_tri_pos {a b c : Plane}
    (hab : 0 < det2 a b) (hbc : 0 < det2 b c) (hca : 0 < det2 c a) :
    segCross0 a b + segCross0 b c + segCross0 c a = 1 := by
  have hspan := congrArg Prod.snd (det2_plucker a b c)
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hspan
  have hab' := not_lt_of_ge hab.le
  have hbc' := not_lt_of_ge hbc.le
  have hca' := not_lt_of_ge hca.le
  by_cases ha : a.2 ≤ 0 <;> by_cases hb : b.2 ≤ 0 <;> by_cases hc : c.2 ≤ 0
  all_goals
    simp [segCross0, ha, hb, hc, hab, hbc, hca, hab', hbc', hca',
      not_lt_of_ge, not_le.mp]
  · have hA := mul_nonpos_of_nonneg_of_nonpos hbc.le ha
    have hB := mul_nonpos_of_nonneg_of_nonpos hca.le hb
    have hC := mul_nonpos_of_nonneg_of_nonpos hab.le hc
    have ha0 : a.2 = 0 := by
      by_contra! hh
      have hh' := mul_neg_of_pos_of_neg hbc (lt_of_le_of_ne ha hh)
      linarith
    have hb0 : b.2 = 0 := by
      by_contra! hh
      have hh' := mul_neg_of_pos_of_neg hca (lt_of_le_of_ne hb hh)
      linarith
    simp [det2, ha0, hb0] at hab
  · have ha' := mul_pos hbc (not_le.mp ha)
    have hb' := mul_pos hca (not_le.mp hb)
    have hc' := mul_pos hab (not_le.mp hc)
    linarith

/-- A segment in the closed left half-plane has no crossing of the strictly positive ray. -/
theorem segCross0_eq_zero_of_fst_nonpos {a b : Plane}
    (ha : a.1 ≤ 0) (hb : b.1 ≤ 0) : segCross0 a b = 0 := by
  have hdet {u v : Plane} (hu : u.1 ≤ 0) (hv : v.1 ≤ 0) (hu₂ : u.2 ≤ 0) (hv₂ : 0 < v.2) :
      det2 u v ≤ 0 := by
    unfold det2
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hu hv₂.le
    have h₂ := mul_nonneg_of_nonpos_of_nonpos hu₂ hv
    linarith
  unfold segCross0
  split
  · rename_i h
    exact (not_lt_of_ge (hdet ha hb h.1 h.2.1) h.2.2).elim
  · split
    · rename_i h
      have h' := hdet hb ha h.1 h.2.1
      rw [det2_swap] at h'
      linarith [h.2.2]
    · rfl

end Rwd.Fiber

namespace Rwd

open Filter Set
open scoped Topology

/-- A point slightly toward o from the midpoint of edge c→a lies on the strict
left of every edge of the positive triangle a→b→c→a, if o is to the left of c→a. -/
theorem exists_ear_probe {a b c o : Plane} (h : 0 < det2 (b - a) (c - a))
    (ho : 0 < det2 (a - c) (o - c)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let q := t • o + (1 - t) • ((1 / 2 : ℝ) • (a + c))
      (0 < det2 (b - a) (q - a)) ∧ (0 < det2 (c - b) (q - b)) ∧
        (0 < det2 (a - c) (q - c)) := by
  let Q (t : ℝ) := t • o + (1 - t) • ((1 / 2 : ℝ) • (a + c))
  let f (t : ℝ) := det2 (b - a) (Q t - a)
  let g (t : ℝ) := det2 (c - b) (Q t - b)
  have hf : Continuous f := by unfold f Q det2; fun_prop
  have hg : Continuous g := by unfold g Q det2; fun_prop
  have hf0 : f 0 = det2 (b - a) (c - a) / 2 := by
    simp [f, Q, det2, smul_eq_mul]
    ring
  have hg0 : g 0 = det2 (b - a) (c - a) / 2 := by
    simp [g, Q, det2, smul_eq_mul]
    ring
  have hf' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hf.continuousAt.eventually
    (Ioi_mem_nhds (by rw [hf0]; linarith))
  have hg' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t := hg.continuousAt.eventually
    (Ioi_mem_nhds (by rw [hg0]; linarith))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds (by norm_num)
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, hft, hgt⟩ :=
    (h0.and ((h1.and (hf'.and hg')).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ht1, hft, hgt, ?_⟩
  change 0 < det2 (a - c) (Q t - c)
  have hlin : det2 (a - c) (Q t - c) = t * det2 (a - c) (o - c) := by
    simp [Q, det2, smul_eq_mul]
    ring
  rw [hlin]
  exact mul_pos ht ho

end Rwd
