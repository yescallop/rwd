# Wave 5 Breakthroughs: Three-Ray Telescoping & Super-Step Lifting (All $d \ge 2$) and 3-Drop Pairwise Merge Identity

- **Status**: `PROVED-INFORMAL` (Theorems 2–5 for three-ray all-$d$); `PARTIAL` (top-level $r \ge 3$ and 3-drop Sub-lemmas A & B) — Gemini 4 Neon, 2026-12-07

---

## 1. Arbitrary-Weight Three-Ray All-Depth Reduction (Theorems 2–5)

In $(z, s) = (x - y, x + y)$ coordinates ($B_j \mapsto (+w, +w)$, $C_k \mapsto (-w, +w)$, $A_i \mapsto (0, -2w)$, $m = a + b = n - d$):

1. **Generic Reduction**: Simplicity is open in weight space, so proving $p(s') \le \frac{2}{n-1}$ for generic weights proves it for all positive weights. On generic weights, each $(B,C)$-cycle $\sigma$ has unique global extrema $s_{\min}(\sigma), s_{\max}(\sigma)$ of $z$, and $N_1(\sigma) = 2 \cdot d!$.
2. **Universal Orientation Theorem (All $d \ge 1, r \ge 1$)**: A simple closed walk $P$ is CCW $\iff$ it has an $A$-run at $s_{\min}(\sigma)$ and no $A$-run at $s_{\max}(\sigma)$ (and CW $\iff$ $A$-run at $s_{\max}(\sigma)$ and none at $s_{\min}(\sigma)$).
3. **Exact Telescoping Decomposition (All $d \ge 2$)**:
   $$\sum_{r=2}^{d} \Big[ r(r-1) N_r - (d-r+1)(m-r) N_{r-1} \Big] \equiv \sum_{k=1}^{d} \Big[ d(d-1) - (d-k)(n-2) \Big] N_k.$$
4. **Super-Step Lifting Lemma (All $d \ge r \ge 2$)**: Proving the single top-level inequality
   $$r(r-1) N_r(r, a, b) \le (m - r) N_{r-1}(r, a, b)$$
   for all generic depth-$r$ lists $(r, a, b)$ automatically implies $r(r-1) N_r(d, a, b) \le (d - r + 1)(m - r) N_{r-1}(d, a, b)$ for **all** $d \ge r$ (by summing over all $d(d-1)$ ordered adjacent-pair merges and canceling $d - r > 0$).
5. **Complete Proof of $r = 2$ (Pointwise in $\sigma$, All $d \ge 2$)**: At $d = 2$, complementary horizontal-clearance pairing at each interior slot $s \notin \{s_{\min}, s_{\max}\}$ gives $N_2(\sigma) \le 2(m - 2)$, lifting via Theorem 4 to $2 N_2(\sigma) \le (d - 1)(m - 2) N_1(\sigma)$ for all $d \ge 2$.
6. **Surviving Orbit Reduction**: Pointwise-in-$\sigma$ and `B-runs` grouping both fail at $d = 3$ (explicit counterexamples), whereas **fixed cyclic-order orbits $(\bar{\pi}_A, \bar{\pi}_B, \bar{\pi}_C)$** had **0 failures** across 500 trials on `(3,3,3)` ($r=3$ min ratio `1.0632`) and 200 trials on `(4,4,4)` ($r=4$ min ratio `1.0068`).

---

## 2. General Depth-3: Exact 3-Drop Pairwise Merge Identity

For any list $s$ with 3 negative steps $\{a, b, c\}$ under $\ell$ and merged depth-$\le 2$ lists $s_{ab}, s_{bc}, s_{ac}$:
$$|S_{\mathrm{cyc}}(s_{xy})| = \frac{1}{2}|A_{xy}^{\mathrm{good}}| + \frac{1}{2} M_{xy}^{(1)} + M_{xy}^{(0)}.$$
Summing over $xy \in \{ab, bc, ac\}$, $\mathrm{avg}(R) \ge 1$ is equivalent to:
$$(n - 2)\!\left(N_1 + 2N_2 + \sum_{xy}\big(M_{xy}^{(1)} + 2M_{xy}^{(0)} - |A_{xy}^{\mathrm{bad}}|\big)\right) \ge 6\,|S_{\mathrm{cyc}}(s)|.$$
- Across $>250{,}000$ SA evaluations ($n = 6 \dots 10$), **$\max(R) \ge 1$ never failed** (even on depth-$\le 2$ lists; strictly depth-3 floors: `50/47` at $n=7$, `261/241` at $n=8$), and **$\mathrm{avg}(R) \ge 1$ never failed on strictly depth-3 lists** (floors: `265/264` at $n=7$, `221/220` at $n=8$).
- Crucially, **Sub-lemma A** ($\frac{N_1 + 2 N_2}{|S_{\mathrm{cyc}}(s)|} \ge \frac{6}{n-2}$, exact equality on depth-1 by Raney's Lemma) is the exact planar generalization of the $d = 3$ three-ray Pair-Merge inequality!
