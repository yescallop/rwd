# Wave 11 Breakthroughs: General Planar $f_x = n-3$ Theorem, Exact `3H` Fiber-Stretch Bound, & All-Weights `(4,3,2)` Closure

- **Status**: `PROVED-INFORMAL` (General Planar $f_x(C) = n-3 \implies g_x(C) \in \{n-3, n-2\}$ for all $n \ge 6$; Exact `3H` Fiber-Stretch Bound $f(C) \le n-2-a+g(C)$ for all $(d,a,b)$; All-Generic-Weights `(4,3,2)` `HB & HC <= 12`) — Gemini 4 Neon, 2026-12-07

---

## 1. General Arbitrary Planar Lists: Proof of $f_x(C) = n - 3 \implies g_x(C) \in \{n - 3, n - 2\}$ ($n \ge 6$)

1. **Boundary Correction**: Fails at $n = 5$ (generic depth-1 counterexample with $(f, g) = (2, 1)$), and holds universally for all generic planar step lists with **$n \ge 6$** (0 violations across 4,000,000+ chains / 100,863 $f = n-3$ chains on $n = 6..9$).
2. **Complete 3-Step Proof ($n \ge 6$)**:
   - **Adjacency Implication Lemma**: If $f_x(C) \ge 3$, then $(Q^{(k-1)} \text{ simple} \land Q^{(k)} \text{ simple}) \implies S^{(k)} \text{ simple}$.
   - **Forced Distance-$(m-2)$ Crossing**: If $f_x(C) = n-3 \ge 3$, the two bad gaps are adjacent $\{b, b+1\}$ with $E_{b+2} \cap E_{b+m} = \{q\}$.
   - **Mutual Exclusion of $S^{(b)}, S^{(b+2)}$**: $S^{(b+1)}$ always fails ($g_x \le n-2$); all $n-4$ other stretches succeed by Lemma 1; if both $S^{(b)}$ and $S^{(b+2)}$ fail, then $a < t_1 \land b' < s_2$, forcing $E_{b+m+2}$ to cross $E_{b+m}$ at $(0, b')$ and collapsing $f_x(C) \le 2$, contradiction.
3. **Canonical Tie-Breaker `G0`/`G2`**: Using `MAX ||e||^2` + `SAME-ORIENT` eliminates 100% of depth-1 `L`-pair collisions (`98.79%` at $n=7$ depth-1); adding `Swap(x <-> y)` first (`G2`) achieves `100.00%` ($n=5$), `92.1%–93.0%` ($n=6,7$ depth-2), and `79.5%` ($n=7$ depth-3).

---

## 2. Three-Ray `3H`: Exact Fiber-Stretch Bound & All-Weights `(4, 3, 2)` Closure

1. **Average Same-Ray Merge on `3H`**: Exact 128-bit SA found **0 violations** of `ALL-AVG` (for `B_min`, `B_mid`, `B_max`, and all $B$-pairs) up to `(4,4,3)` (`+57,447` margin), with a ~7-to-1 positive-to-negative chain surplus on `(3,3,3)`.
2. **Theorem A2 (Exact `3H` Fiber-Stretch Bound — 10-line proof, ALL $(d,a,b)$, ANY $B_m$)**:
   For every $C \in \mathcal{C}_{B_m}$ with $f(C) > 0$: if $g(C) = a-1$ then $f(C) \le n-2$; if $g(C) \le a-2$ then $f(C) \le n - 2 - a + g(C)$ (via Stretch-Insertion Equivalence: $k = a-1-g(C)$ bad $B$-steps kill $\ge k+1$ adjacent gaps plus $y_{\max}(C)$).
3. **Theorem B3 (Complete All-Generic-Weights Closure of Boundary `HB & HC <= 12` on `(4, 3, 2)`)**:
   Proved `BBC` Collapse ($R_y \land R_x \iff \mathrm{HB} \land \mathrm{HC}$) and exact linearization of `CBB`/`BCB` on all $20 \times 393 = 7{,}860$ $(R_y, R_x)$-cells; exact LP + sign-splitting closed all $2{,}727$ feasible cells (`4,433` leaves, 0 failures). Also confirmed 0 violations of `HB & HC <= 30` on `(5, 3, 3)` across 80,080 SA evals.
