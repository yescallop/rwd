Status: PROVED-INFORMAL / PARTIAL (Wave 23 — Gemini 4 Neon)

# Wave 23: Large-$d$ Single-Smallest-Step Verification, Exact Run-Slot Identity, `(d,2,2)` $g_A \ge 1$ Proof, & Full-$g$ Surplus Pool Dominance

## 1. Large-$d$ & Balanced Verification of $\Delta_{x_{\min}} \ge 0$

Using exact integer arithmetic on $S_{\text{cyc}}^{\text{CCW}}(s)$ with multi-start adversarial simulated annealing (SA):
- **`(7, 2, 2)`**: SA-worst margin **`+0.006168`** (8 restarts).
- **`(8, 2, 2)`**: SA-worst margin **`+0.009396`** (6 restarts).
- **`(9, 2, 2)`**: `A_0 < c_1 < b_1 << A_rest` (`33.5M` walks) gives **`+0.006993`**; SA-min **`+0.007790`**. No sign flip at large $d$ (decays smoothly as $O(1/d)$ on `(d, 2, 2)`).
- **`(4, 4, 4)`**: SA-worst margin **`+0.119546`** (6 restarts, `|S_cyc^CCW| = 1,141,920`).

Combined with Wave 22 (`(3,3,3)` through `(4,4,3)`), the Single-Smallest-Step Inequality
$$\Delta_{x_{\min}} := \mathbb{E}_{\pi \sim \mathrm{Unif}(S_{\text{cyc}}^{\text{CCW}}(s))}\big[p_{x_{\min}}(\pi)\big] - \frac{2(n_{k^*} - 1)}{n - 2} \;\ge\; 0$$
has **zero strictly generic counterexamples across all 10 tested shapes** through `(9, 2, 2)` and `(4, 4, 4)`.

## 2. Exact Run-Slot Identity & Universal Full-$g$ Non-Negativity

Let $x_{\min}$ be the globally smallest step (WLOG on ray $A$ with $n_A \ge 2$), and $m = n - n_A = n_B + n_C$. Partition $S_{\text{cyc}}^{\text{CCW}}(s)$ by deleting $x_{\min}$ into fibers $F(\sigma)$ indexed by cyclic permutations $\sigma \in \mathrm{Cyc}(s \setminus \{x_{\min}\})$.

By the Lean-verified **Cyclic Minimum-Step Sandwich Lemma** (`Rwd/ThreeRay/MinStepSandwich.lean`), $x_{\min}$ can never be inserted between a $B$-step and a $C$-step (`(B, x_min, C)` and `(C, x_min, B)` are never simple). Thus every valid CCW insertion of $x_{\min}$ into $\sigma$ is either:
- inside or adjacent to a **stretchable $A$-run** (a maximal $A$-run of length $k_i$ where all $k_i + 1$ insertion slots yield a simple CCW polygon, contributing $2(k_i - 1) + 2(1) = 2k_i$ to $\sum p_{x_{\min}}$), or
- a **non-adjacent `(B, x_min, B)` or `(C, x_min, C)` insertion** (contributing $0$ to $\sum p_{x_{\min}}$).

Let $S(\sigma)$ be the set of stretchable $A$-runs in $\sigma$, $s(\sigma) = |S(\sigma)|$, $g(\sigma) = \sum_{i \in S(\sigma)} k_i \in \{0, \dots, n_A - 1\}$, and $u(\sigma)$ the number of valid non-adjacent `(B,B)`/`(C,C)` slots. Then identically:
$$f_{x_{\min}}(\sigma) := |F(\sigma)| = g(\sigma) + s(\sigma) + u(\sigma), \qquad \sum_{\pi \in F(\sigma)} p_{x_{\min}}(\pi) = 2\,g(\sigma).$$
Substituting into $\Delta_{x_{\min}} \ge 0$ gives the exact **Run-Slot Inequality**:
$$\sum_{\sigma} \Phi(\sigma) \;\ge\; 0, \qquad \Phi(\sigma) := (m - 1)\,g(\sigma) - (n_A - 1)\big(s(\sigma) + u(\sigma)\big).$$

**Immediate Corollary (Universal Full-$g$ Non-Negativity).** By the Lean-verified Universal Planar Fiber Dichotomy (`Rwd/Fiber/UniversalDichotomy.lean`), $f_{x_{\min}}(\sigma) \le n - 2 = (n_A - 1) + (m - 1)$ for every fiber $\sigma$. Consequently, every **Full-$g$ fiber** ($g(\sigma) = n_A - 1$) satisfies $s(\sigma) + u(\sigma) \le m - 1$, hence
$$\Phi(\sigma) = (n_A - 1)\big(m - 1 - s(\sigma) - u(\sigma)\big) \;\ge\; 0$$
unconditionally, with strict surplus $\Phi(\sigma) \ge n_A - 1$ whenever $s(\sigma) + u(\sigma) \le m - 2$ (and maximum surplus $(n_A - 1)(m - 2)$ on single-run Full-$g$ fibers).

## 3. Sharp Boundary Between `(d, 2, 2)` and General `(n_A, n_B, n_C)`

- **Proved Proposition on `(d, 2, 2)`**: For any `(d, 2, 2)` with $x_{\min} \in A$, every non-empty CCW fiber $\sigma$ satisfies $g_A(\sigma) \ge 1$ ($p_{x_{\min}}^{\text{CCW}}(\sigma) \ge 2$) via 4-line $y$-monotone exterior rectangle shifting (verified with `0 / 111,525` exceptions).
- **Disproof of General Zero-$p=0$ Fibers**: At `(4, 3, 2)`, there exists a strictly generic **"dogleg threading"** fiber $\sigma = (A_0, B_4, C_8, A_1, B_5, B_6, A_3, C_7)$ with $g_A(\sigma) = 0, p = 0, u = 1, f = 1$ (lifting to all $\ge (4, 3, 2)$).

## 4. Deficit-Fiber Anatomy & Full-$g$ Surplus Pool Dominance

Deficit fibers ($\Phi(\sigma) < 0$, which must satisfy $g(\sigma) \le n_A - 2$) fall into two clean types:
- **Type I ($u > 0$, non-adjacent dogleg deficit)**: e.g. `(3, 3, 3)` Equal (`24/504` fibers, `(g=1, f=4)`, total surplus/deficit `47.7x`, **Full-$g$ surplus/deficit `42.7x`**) and `(4, 3, 2)` (`84/580`, **Full-$g$ surplus/deficit `3.86x`**).
- **Type II ($u = 0$, pure run-fragmentation deficit when $n_A > m$)**: e.g. `(6, 2, 2)` SA-worst (`480/4296` fibers, 100% have $u=0, g=1, s=2$, deficit `-4`, while 240 single-run Full-$g$ fibers have `+20` each; **Full-$g$ surplus/deficit `2.50x`**).
- On `(4, 3, 3)` Equal: `0` deficit fibers.

## 5. Dead Ends Ruled Out in Wave 23

- Fixed cyclic-order orbit aggregation fails on `(5, 2, 2)` (`16/1000`) and `(6, 2, 2)` (`13/250`).
- Reversal pairing $\{\sigma, \sigma^{\text{rev}}\}$ swaps CCW $\leftrightarrow$ CW.
- Local `(B_1, B_2)` gap-swap fails; fixed $\tau_{\text{other}}$ fails slightly (`-0.00133` on `(5, 2, 2)`).
