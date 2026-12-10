# Wave 21: Exact Disproof of Universal $\bar{R} \le T$ & Per-Ray $\mathbb{E}[r_k] \le T_k$ + Lean-Verified Subset/Single-Step Adjacent-Split Reduction

- **Status**: `FORMALIZED` (`Rwd/ThreeRay/AdjacentSplit.lean` upgraded with `mul_sum_adjPairSubsetCount_eq` & `treatProb_le_of_sum_adjPairSubset`, 119 Lean files, standard axioms only); `DEAD-END` (universal $\bar{R} \le T(d,a,b)$ fails for $d \ge 9$ on `(d,2,2)` and at `(8,3,3)` for both `3H_CCW` and $S_{\text{cyc}}$; universal per-ray $\mathbb{E}[r_k] \le T_k$ fails at `(4,2,3)` and `(5,2,2)`); `IDEA` (Single-Smallest-Step $x_{\min}$ reduction $\mathbb{E}[p_{x_{\min}}] \ge \frac{2(n_{k^*}-1)}{n-2}$, 100.00% fiberwise pass on `tiny b_1`) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact Closed-Form Disproof of Universal $\bar{R} \le T$ and Per-Ray $\mathbb{E}[r_k] \le T_k$

Two independent exact C investigations converged on the exact same closed-form counterexample family `(d, 2, 2)` (equivalently `(2, 2, b)`) under strictly generic `B<<C<<A` / `giantB1` weights ($B_0 \approx W$, tiny $B_1, C_1$):

1. **Exact `(4,3,3)` equality anatomy (`|3H_CCW| = 32,256`, $\mathbb{E}[r_A] = 2.50000 = T_A$)**:
   Achieved in the single giant-$B_1$ limit ($B_1 = W - \varepsilon$, $B_2, B_3 = O(\varepsilon)$) across the 5 strict $(4,3)$-ballot patterns: at $a = 2$ split-inflation wins ($\mathbb{E}[r_A] > T_A$), at $a = 3$ split-inflation and the convex pattern `CCCAAAA` weight boost cancel to exact zero, and at $a \ge 4$ the convex boost wins.
2. **Per-ray bound $\mathbb{E}_{\text{3H}}[r_A] \le T_A$ fails at `(4,2,3)` and `(5,2,2)`**:
   - `(4,2,3)` `giantB1`: $\mathbb{E}_{\text{3H}}[r_A] = \frac{71}{31} = 2.29032 > \frac{16}{7} = 2.28571 = T_A$ (violated on all 12 orbits).
   - `(d,2,2)` `B<<C<<A`: $\mathbb{E}_{\text{3H}}[r_A] - T_A = \frac{(d-1)(d-4)}{(d+2)(d^2+2d+3)} > 0$ for all $d \ge 5$.
3. **Summed bound $\bar{R}(s) \le T(d,a,b)$ fails at `(9,2,2)` and `(8,3,3)` for BOTH `3H_CCW` and $S_{\text{cyc}}^{\text{CCW}}$**:
   - On `(d,2,2)` `B<<C<<A` ($d \ge 9$, e.g. `(9,2,2)`):
     $$T - \bar{R}_{\text{3H}} = \frac{-(d-1)(d-8)}{(d+2)(d^2+2d+3)} < 0, \qquad T - \bar{R}_{S_{\text{cyc}}} = \frac{-2(d-1)(d-8)}{(d+2)(d^2+d+4)} < 0.$$
   - On `(8,3,3)` `B<<C<<A`: $\bar{R}_{\text{3H}} = 8.34450 > 8.33333 = T(8,3,3)$.
   - **Structural cause**: With $q(s) = \frac{n-1}{2}p(s) \le 1$, the adjacent-split bijection gives $q(s) = \frac{n-T}{n-\bar{R}}\,\mathrm{avg}_{\text{same-ray}}\,q(s_{xy})$. Because $q(d,2,2) = 1 - \frac{2(d-1)}{(d+1)(d+2)}$ **increases** toward $1$ with $d$, averaging over all $\binom{d}{2}$ pairs on the largest ray gives $q(s) > \mathrm{avg}\,q(s_{xy})$, forcing $\bar{R}(s) > T(d,a,b)$ even though $p(s) \le \frac{2}{n-1}$ still holds comfortably.

---

## 2. Surviving Architecture & Lean 4 Formalization (`Rwd/ThreeRay/AdjacentSplit.lean`)

Restricting the Exact Adjacent-Split Bijection to **any nonempty subset** $E \subseteq \mathrm{orderedSameRayPairs}(s)$ — specifically, a **single ray $k^*$** (e.g. a minimum-weight or minimum-size ray, where $q(s_{xy})$ moves toward the $q = 1$ Raney boundary!) or the **$2(n_{k^*} - 1)$ ordered pairs incident to the single globally smallest step $x_{\min}$** — completely bypasses the $q$-inversion obstruction:

- **Mechanism A fiber diagnostic on `tiny b_1` ($x_{\min}$)**: While large $A$-steps suffer `f = 1, p = 0` rescue fibers, **100.00% of all non-empty fibers** of $b_1$ on `(4,3,3)` (4,464/4,464 fibers) and `(5,2,2)` (720/720 fibers) achieve the full maximum $p_{b_1}(\sigma) = 2(n_B - 1)$ with $f_{b_1}(\sigma) \le n - 2$ (`0` rescue fibers).
- **Lean 4 Verification (`Rwd/ThreeRay/AdjacentSplit.lean`)**: Added and verified `Rwd.ThreeRay.adjPairSubsetCount`, `Rwd.ThreeRay.mul_sum_adjPairSubsetCount_eq`, and `Rwd.ThreeRay.treatProb_le_of_sum_adjPairSubset` (`lake -q --wfail build Rwd` green, `check.py --sync` green at 119 Lean files, standard axioms `[propext, Classical.choice, Quot.sound]`, checkpointed 47 files to `last_green`).
- **Active Test**: Adversarial SA stress-testing the Single-Smallest-Step inequality $\mathbb{E}[p_{x_{\min}}(\pi)] \ge \frac{2(n_{k^*}-1)}{n-2}$ and minimum-weight-ray existence $\min_k(\mathbb{E}[r_k] - T_k) \le 0$ across `(3,3,3)`–`(6,2,2)` on both `3H_CCW` and $S_{\text{cyc}}^{\text{CCW}}$.
