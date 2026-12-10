# Wave 10 Breakthroughs: $\mathcal{C}_x$-Chain Reformulation, Exact Depth-1 Bijection, & `3H` Boundary Proofs

- **Status**: `PROVED-INFORMAL` (Depth-1 Loner-Orbit Bijection; `3H` Universal Fiber Bound $d(Q) \le n-2$; Unique `BC`-Gap Corner Lemma; Exact Raney Decomposition; All-Weights `(3,2,2)` `HB & HC <= 6`; Universal Zero-Sum Anti-Symmetry for all $(a,b)$) — Gemini 4 Neon, 2026-12-07

---

## 1. Full-Generality All-Pairs Merging: $\mathcal{C}_x$-Chain Reformulation & 100% Matching

1. **Exact Depth-1 Loner-Orbit Bijection (0 mismatches in 6,924 orbits across $n = 5, 6, 7$)**:
   Partitioning $\mathrm{Cyc}(s_{xy})$ into $(n-3)!$ loner-insertion orbits $\mathcal{O}_{L'}(C)$ yields the exact orbit-by-orbit identity $B_{x \to y}(\mathcal{O}_{L'}(C)) = 2(n-2) - d^+ - d^- = U_{x \to y}(\sigma^+_C) + U_{x \to y}(\sigma^-_C)$, realized by single-edge loner relocation.
2. **Exact $\mathcal{C}_x$-Chain Reformulation**:
   For $C \in \mathcal{C}_x = \mathrm{Cyc}(s \setminus \{x\})$, let $f_x(C) \in \{0,\dots,n-2\}$ be the number of simple $x$-insertions and $g_x(C) \in \{0,\dots,n-1\}$ be the number of simple edge stretches $y \mapsto y+x$. Then:
   $$\sum_{x \neq y} (U_{x \to y} - B_{x \to y}) = \sum_{x \in s} \sum_{C \in \mathcal{C}_x} \Big((n-2) g_x(C) - (n-1) f_x(C)\Big).$$
   - The Sharp Non-Simple Fiber Theorem is literally $f_x(C) = n-2 \implies g_x(C) = n-1$ (zero contribution).
   - Empirically (>100,000 chains, 0 violations): $f_x(C) = n-3 \implies g_x(C) \in \{n-3, n-2\}$, and $g_x(C) < f_x(C)$ on only 1.6%–3.1% of chains.
   - Star-average around a fixed $x$ fails at $n=6$ (`0.9455`), so charging must change $x \mapsto x'$.
3. **100.00% Bipartite Matching**: In the 1-edge-move graph (`Same-pair OR x' = moved_e`), 100.00% of all bad contractions match into slack slots on every extremal ($n = 6, 7$, depth 2 & depth 3, both all-pairs and angularly-adjacent pairs).

---

## 2. Three-Ray `3H`: Fiber Bound, Average $v_{\min}$-Merge, & Boundary Theorems

1. **Direction 1 (`v_min`-Merging on `3H`)**:
   - Individual $v_{\min}$-merge fails on 5/500 trials of `(3,3,2)` (`654 > 648`), while **average $v_{\min}$-merge** had **0 violations** across 780+ trials up to `(4,3,3)`.
   - **Proved Lemma (Universal `3H` Fiber Bound)**: $d(Q) \le n - 2$ for every same-ray merge (3-line proof: inserting $B_m$ at $y_{\max}(Q)$ violates `HB`).
2. **Direction 2 (Boundary `HB & HC <= M(a,b)` on $(a+b-1, a, b)$)**:
   - Confirmed 0 violations up to `(6,4,3)` ($M=60$).
   - Proved **Unique `BC`-Gap Corner Lemma** (all $a,b$), **Exact Raney Decomposition** ($\#R_y = a M(a,b), \#R_x = b M(a,b)$), **Complete All-Weights `(3,2,2)` Proof** (`HB & HC <= 6`), and **Universal All-$(a,b)$ Zero-Sum Anti-Symmetry** $f_b(i,j,k) + f_c(i+b-1, j+1, k+b-1) \equiv 0$ on $P_0 = C^{b-1} B^{a-1}$, closing all $(a+1, a, 2)$ in the $A$-unseparated regime.
