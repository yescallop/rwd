# Wave 17: 6 General Planar `Rwd/Fiber/` Lean 4 Modules Verified Green & `G_3ray` Layer 1 Closure

- **Status**: `FORMALIZED` (`Rwd/Fiber/SignedZeroSum.lean` & `Rwd/Fiber/AdjacencyImplication.lean`, completing 6 general planar modules under `Rwd/Fiber/`) / `PARTIAL` (`G_3ray` Layer 1 0-hop closure & source-demand bottleneck diagnosis) — Gemini 4 Neon, 2026-12-07

---

## 1. Lean 4 Formalization Milestone: 6 General Planar `Rwd/Fiber/` Modules (All Green)

Two more general-case, 100% JCT-free modules are now Lean-4-verified green and imported in `Rwd.lean` (`lake -q --wfail build Rwd` green, 117 Lean files, standard axioms only `[propext, Classical.choice, Quot.sound]`):

1. `Rwd/Fiber/SignedZeroSum.lean`:
   - `Rwd.Fiber.segCoboundary`: pure 1D affine 2-segment signed coboundary identity.
   - `Rwd.Fiber.lower_triangle_telescope` & `Rwd.Fiber.corner_term_eq`: lower-triangle telescoping sum and exact corner evaluation `= if 0 < β then 1 else 0`.
   - `Rwd.Fiber.dist_m_sub_one_signed_sum_zero`: **Signed Distance-$(m-1)$ Zero-Sum Theorem** ($\sum_{r=0}^{m-2} I_{\mathbb{Z}}(E_{r+1}, E_{r+m}) = 0$ for all $m \ge 3$ under no distance-$\le(m-2)$ crossings and $E_0 \cap E_{m-1} \ne \emptyset$), proving no unique second distance-$(m-1)$ crossing can exist.
2. `Rwd/Fiber/AdjacencyImplication.lean`:
   - `Rwd.Fiber.fiber_card_le_two_of_adj_simple_not_stretch` & `Rwd.Fiber.isSimpleStretch_of_adj_simple`: **Adjacency Implication Lemma** (Lemma 1 of Theorem 3, all $m \ge 4$, $n \ge 5$): whenever $f_x(C) \ge 3$, $(Q^{(k)} \text{ simple} \land Q^{(k+1)} \text{ simple}) \implies S^{(k)} \text{ simple}$, proved via interior propagation on $\Pi_k$ + `paraInt_chord_inter_edge`.

Combined with `RayCast.lean`, `PeriodicLift.lean`, `UniversalDichotomy.lean` (Theorem 1, $n \ge 4$), and `NonSimpleFiber.lean` (Theorem 2, $n \ge 5$), the repository now has a complete, JCT-free, general-depth Lean 4 planar fiber toolkit.

---

## 2. Track 2 Diagnostic (`G_3ray` 2-Layer Stratified Charging Across All 20 Instances)

1. **Stage 1 ($L_0$ Kernel Absorption) CLOSED at 0-hop (`20/20` instances)**:
   - Because no `3H` walk has $R(\sigma) = 4$ (`R4 = 0` on all 20 instances), setting $R_{\text{core}} = \{R(\sigma) \le 5\}$ achieves **100% coverage** of $L_0$ with 0-hop `1/deg_L0` max-load dropping monotonically with $n$: **`0.850–0.897`** on `(3,3,2)` $\to$ **`0.751–0.760`** on `(3,3,3)` $\to$ **`0.704–0.742`** on `(4,3,3)` $\to$ **`0.671–0.698`** on `(4,4,3)`.
2. **Exact Remaining Bottleneck for 0-hop / 1-hop Bulk (`L \setminus L_0`)**:
   - On skewed regimes (`1gia`, `geom`, `2gia`), RHS-only weights (`1/deg_in`, $\beta^{R(\sigma)}$) fail (`1.24–1.37` at 1-hop) because pure-bulk low-degree twin nodes (`deg_in = 2`, `R = 9`, `deg_L0 = 0`) are fed by low-degree LHS walks (`deg(pi) = 2–4` out of $P = 12$ due to $\mathcal{B}_{\text{low}}$ kills).
   - **Next**: Test source-demand-aware normalization by $D_0(\sigma) = \sum_{\pi' \sim \sigma} P / \deg(\pi')$ instead of raw `deg_in(sigma)`.
