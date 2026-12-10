# Wave 18 Milestone: `Rwd/Fiber/SignedZeroSum.lean` & `AdjacencyImplication.lean` Formalized + `G_3ray` 2-Layer Charging Analysis

- **Status**: `FORMALIZED` (`Rwd/Fiber/SignedZeroSum.lean` & `Rwd/Fiber/AdjacencyImplication.lean`) + `PARTIAL` (`G_3ray` Layer 1 0-hop closure & Layer 2 skewed twin diagnosis) — Gemini 4 Neon, 2026-12-07

---

## 1. Two More General Planar Fiber Modules Verified Green (`Rwd/Fiber/`, Now 6 Modules, 117 Lean Files Total)

Both modules compile with zero `sorry`, zero warnings under `lake -q --wfail build Rwd`, `python3 scripts/check.py --sync` green (`325 declarations, 117 Lean files`), standard axioms `[propext, Classical.choice, Quot.sound]`, and are checkpointed to `last_green`:

1. **`Rwd/Fiber/SignedZeroSum.lean`**: Complete 100% JCT-free formalization of:
   - `Rwd.Fiber.segCoboundary`: 2-segment signed coboundary identity $I_{\mathbb{Z}}([A,B],[C,D]) = (\rho_{\mathbb{Z}}(A,CD)-\rho_{\mathbb{Z}}(B,CD)) + (\lambda_{\mathbb{Z}}(C,AB)-\lambda_{\mathbb{Z}}(D,AB))$.
   - `Rwd.Fiber.lower_triangle_telescope` & `Rwd.Fiber.corner_term_eq`: exact telescoping over $0 \le j < i < m$ and corner term evaluation $= \mathbf{1}[\beta > 0]$.
   - `Rwd.Fiber.dist_m_sub_one_signed_sum_zero` & `Rwd.Fiber.exists_other_dist_m_sub_one_crossing`: the **Signed Distance-$(m-1)$ Zero-Sum Theorem** $\sum_{r=0}^{m-2} I_{\mathbb{Z}}(E_{r+1}, E_{r+m}) = 0$, ruling out a unique second distance-$(m-1)$ crossing.
2. **`Rwd/Fiber/AdjacencyImplication.lean`**: Complete 100% JCT-free formalization of **Theorem 3 Lemma 1** ($m \ge 4$, $n \ge 5$, arbitrary depth):
   - `Rwd.Fiber.fiber_card_le_two_of_adj_simple_not_stretch` & `Rwd.Fiber.isSimpleStretch_of_adj_simple`: if $Q^{(k)}, Q^{(k+1)}$ are both simple and $f_x(C) \ge 3$, then $S^{(k)}$ is simple (via 1D convex-exit propagation inside $\operatorname{int}(\Pi_k)$ + `paraInt_chord_inter_edge`).

---

## 2. Track 2 (`G_3ray` 2-Layer Explicit Charging Across 20/20 Instances)

Exact `__int128` 1D `3H` evaluation across `(3,3,2)`, `(3,3,3)`, `(4,3,3)`, `(4,4,3)` $\times$ 5 weight regimes (`unif`, `near`, `1gia`, `geom`, `2gia`):
- **Layer 1 ($L_0 \to \{R(\sigma) \le 5\}$) CLOSED at 0-hop on 20/20 instances**: No `3H` walk has $R(\sigma) = 4$ (`R4 = 0` on all 20 instances); setting $R_{\text{core}} = \{R(\sigma) \le 5\}$ gives 100% coverage of $L_0$ with 0-hop `1/deg_L0` max-load strictly decreasing with $n$: **`0.850–0.897`** (`(3,3,2)`) $\to$ **`0.751–0.760`** (`(3,3,3)`) $\to$ **`0.704–0.742`** (`(4,3,3)`) $\to$ **`0.671–0.698`** (`(4,4,3)`).
- **Layer 2 ($L \setminus L_0$) Bottleneck Diagnosis**: RHS-only 0-hop/1-hop rules (`1/deg`, $\beta^R$, rank-weighted) remain at `1.017–1.371` at 1-hop because on skewed regimes (`1gia`, `geom`, `2gia`) the worst bottleneck is a pure-bulk (`deg_L0 = 0`, `R = 8–9`, `deg_in = 2`) twin fed by low-degree bulk walks (`deg(pi) = 2–4` due to $\mathcal{B}_{\text{low}}$ kills). Source-demand-aware normalization $D_0(\sigma) = \sum_{\pi' \sim \sigma} P / \deg(\pi')$ is the next natural analytic test.
