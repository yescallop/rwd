/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Basic

/-!
# Elementary Signed Horizontal Ray-Casting on a Strip

This module develops a completely elementary (Jordan-Curve-Theorem-free, topology-free) signed
horizontal ray-casting invariant `chainWind` for polygonal chains in `ℝ²`:

1. `segCross0 p q : ℤ` counts the signed crossing of the oriented segment `[p, q]` with the open
   positive `x`-axis `(0, +∞) × {0}` using the half-open `y`-interval convention `[0, +∞)`.
2. `segCross0_triangle` proves `segCross0 p q + segCross0 q r + segCross0 r p = 0` whenever `0`
   does not lie in the closed triangle `conv{p, q, r}`.
3. `edgeWind_sub_eq` proves the exact coboundary identity
   `edgeWind u v b - edgeWind u v a = segCross0 (v - a) (v - b) - segCross0 (u - a) (u - b)`
   whenever the closed segments `[a, b]` and `[u, v]` are disjoint.
4. `chainWind_eq_of_strip` deduces that for any polygonal chain `V₀, …, V_L` whose endpoints lie
   outside an open horizontal strip `ℝ × (y_min, y_max)`, `chainWind V a = chainWind V b` for any
   segment `[a, b]` inside the strip that is disjoint from the chain.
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

/-- **Strip Invariance**: if `a, b` lie in the open strip `y_min < y < y_max`, the chain endpoints
`V 0` and `V L` lie outside `(y_min, y_max)`, and `[a, b]` is disjoint from every edge of the
chain, then `chainWind V L b = chainWind V L a`. -/
theorem chainWind_eq_of_strip {V : ℕ → Plane} {L : ℕ} {a b : Plane} {yMin yMax : ℝ}
    (ha : yMin < a.2 ∧ a.2 < yMax) (hb : yMin < b.2 ∧ b.2 < yMax)
    (hV0 : (V 0).2 ≤ yMin ∨ yMax ≤ (V 0).2)
    (hVL : (V L).2 ≤ yMin ∨ yMax ≤ (V L).2)
    (hdisj : ∀ i < L, Disjoint (closedSeg a b) (closedSeg (V i) (V (i + 1)))) :
    chainWind V L b = chainWind V L a := by
  have hdiff := chainWind_sub_eq hdisj
  have hz : ∀ w : Plane, w.2 ≤ yMin ∨ yMax ≤ w.2 → segCross0 (w - a) (w - b) = 0 := by
    rintro w (hw | hw)
    · exact segCross0_eq_zero_of_le _ _ (by simp; linarith) (by simp; linarith)
    · exact segCross0_eq_zero_of_pos _ _ (by simp; linarith) (by simp; linarith)
  rw [hz (V L) hVL, hz (V 0) hV0, sub_self] at hdiff
  omega

/-- **Chain Crossing Criterion**: if `a, b` lie in `(yMin, yMax)`, the chain endpoints `V 0, V L`
lie outside `(yMin, yMax)`, and `chainWind V L a ≠ chainWind V L b`, then `[a, b]` intersects
some edge `[V i, V (i + 1)]` of the chain. -/
theorem exists_inter_of_chainWind_ne {V : ℕ → Plane} {L : ℕ} {a b : Plane} {yMin yMax : ℝ}
    (ha : yMin < a.2 ∧ a.2 < yMax) (hb : yMin < b.2 ∧ b.2 < yMax)
    (hV0 : (V 0).2 ≤ yMin ∨ yMax ≤ (V 0).2)
    (hVL : (V L).2 ≤ yMin ∨ yMax ≤ (V L).2)
    (hne : chainWind V L a ≠ chainWind V L b) :
    ∃ i < L, ¬ Disjoint (closedSeg a b) (closedSeg (V i) (V (i + 1))) := by
  by_contra hall
  push Not at hall
  exact hne (chainWind_eq_of_strip ha hb hV0 hVL hall).symm

end Fiber

end Rwd
