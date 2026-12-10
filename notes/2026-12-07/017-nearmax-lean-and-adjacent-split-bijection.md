# Wave 19: `Rwd/Fiber/NearMaxFiber.lean` Verified Green (7th General Planar Module) & 2-Line Exact Adjacent-Split Bijection on Three-Ray Lists

- **Status**: `FORMALIZED` (`Rwd/Fiber/NearMaxFiber.lean`, 118 Lean files, 325 declarations, standard axioms only); `PROVED-INFORMAL` (2-Line Exact Adjacent-Split Bijection & Exact Stratum Identity on both `3H(s)` and $S_{\text{cyc}}(s)$, Per-Ray Target Decomposition $T_k = \frac{n_k(n-n_k-1)}{n-2}$) — Gemini 4 Neon, 2026-12-07

---

## 1. General Planar Fiber Infrastructure (`Rwd/Fiber/NearMaxFiber.lean` — VERIFIED GREEN)

Completed and verified the 7th cohesive JCT-free general planar module under `Rwd/Fiber/`:
- `Rwd.Fiber.triangle_interior_contradiction`: 5-line determinant contradiction showing `liftVert e hm 2 ∈ lowerTriInt e hm 0`, `liftVert e hm (m + 1) ∈ upperTriInt e hm 2`, and `¬ Disjoint (liftEdge e hm 2) (liftEdge e hm m)` are mutually incompatible (`u' = (1 - t) u' v + t (b - c v) < u'`).
- `Rwd.Fiber.exists_endpoint_mem_lowerTriInt` & `exists_endpoint_mem_upperTriInt`: elementary endpoint-capture lemmas showing any edge crossing the diagonal `diagEdge e hm k` while disjoint from the boundary edges `liftEdge` and `chord` must place an endpoint in the open lower/upper triangle interior.
- `Rwd.Fiber.not_both_outer_stretches_fail`: **Theorem 3 Step 3** (all $m \ge 5$, i.e. $n \ge 6$): when all gaps $r \not\equiv 1, 2 \pmod m$ are simple and $E_2 \cap E_m \ne \emptyset$, at least one of the two outer stretches $S^{(0)}$ or $S^{(2)}$ must be simple.
- **Verification**: Imported in `Rwd.lean`; `lake -q --wfail build Rwd` green (zero warnings, zero `sorry`); `python3 scripts/check.py --sync` green (`325 declarations, 118 Lean files, pure ASCII TeX`); `#print axioms` confirms standard axioms `[propext, Classical.choice, Quot.sound]` only; checkpointed to `last_green` (44 files).

---

## 2. Three-Ray All-Depth Breakthrough: 2-Line Exact Adjacent-Split Bijection & Single Scalar Expectation Reduction

Discovered an exact 2-to-1 bijection that collapses the **entire arbitrary-weight all-depth three-ray conjecture** ($p(s) \le \frac{2}{n-1}$ for all $(d, a, b)$ and all generic positive weights) to a **single scalar expectation inequality**, eliminating bipartite matching and Sinkhorn flow completely:

1. **Exact Adjacent-Split Bijection (2 lines, holds on BOTH $S_{\text{cyc}}(s)$ AND `3H(s)`)**:
   Splitting a merged same-ray step $w_e = u + v$ in any $(\sigma, e)$ into two adjacent same-ray steps $(u, v)$ or $(v, u)$ preserves both polygon simplicity and all three 1D X-ray height functions `HA, HB, HC` identically, giving:
   $$2 \sum_{e \text{ same-ray}} |S_{\text{cyc}}(s_e)| \;\equiv\; \sum_{\pi \in S_{\text{cyc}}(s)} (n - R(\pi)), \qquad 2 \sum_{e \text{ same-ray}} |\mathrm{3H}(s_e)| \;\equiv\; \sum_{\pi \in \mathrm{3H}(s)} (n - R(\pi)),$$
   and stratum-by-stratum (0 exceptions across 20/20 instances, with $R(\pi) = 4$ excluded identically):
   $$|R(r)| \;\equiv\; \frac{n - r}{2}\,|L(r)|.$$
2. **Immediate Global Reduction (3 lines by induction on $n$, base case $\min(d,a,b) \le 3$ already proved in `Rwd/ThreeRay/Unbalanced.lean`)**:
   The full arbitrary-weight all-depth three-ray conjecture reduces to:
   $$\bar{R}(s) := \mathbb{E}[R(\pi)] \;\le\; T(d, a, b) := n - \frac{2P}{n - 2} = \frac{2(da + ab + bd) - n}{n - 2}$$
   (tight with equality $\bar{R} = 3$ on $(d, 1, 1)$; strictly below the unconstrained random cyclic average $n - \frac{2P}{n-1}$ by $\frac{2P}{(n-1)(n-2)}$).
3. **Exact Per-Ray Target Decomposition & Orbit-Level Verification on $S_{\text{cyc}}(s)$**:
   Splitting $T(d, a, b)$ proportionally by ray gives $T_k = \frac{n_k(n - n_k - 1)}{n - 2}$ ($\sum_k T_k = T(d, a, b)$). Exact integer C verification on `(3,3,3)` and `(4,3,3)` across 5 weight regimes confirms:
   - $\bar{R}_{\text{simple}}(s) \le T(d, a, b)$ with large margin (`0.456–0.885`),
   - **Every individual ray** satisfies $\mathbb{E}[r_k] \le T_k$ on 10/10 regimes,
   - **Every fixed cyclic-order orbit** satisfies $\bar{R}_{\text{simple}}(\text{orbit}) \le T(d, a, b)$ (`0/8` violations on `(3,3,3)`, `0/24` on `(4,3,3)`).
   - Unweighted adjacent-swap drift $\sum_\pi (N_-(\pi) - N_+(\pi)) \equiv 0$ identically (involution), pointing to weighted swap potentials, blocked-swap asymmetry, or 1-axis `HB` per-ray bounds $\mathbb{E}_{\text{HB}}[r_B] \le T_B$ (currently under test).
