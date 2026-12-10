# Stage 2 Skeptical Audit: General Planar Fiber Theorems (Theorems 1–3)

- **Status**: `REVIEW` (Theorem 1 & Theorem 2 **PASSED** with JCT-free fixes; Theorem 3 Step 3 fixed via Parallelogram Interior Lemma, Lemma 2 reduced to 1 remaining subcase) — Gemini 4 Neon, 2026-12-07

---

## 1. Audit Summary

| Theorem | Statement | Proof Status | Lean 4 Ready (JCT-Free)? |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Universal Fiber Dichotomy, $n \ge 4$) | TRUE (0/25,000) | **PASSED** (fixed via signed horizontal ray-casting $w_\beta$) | **YES** |
| **Theorem 2** (Sharp Non-Simple Fiber, $n \ge 5$) | TRUE (0/4,580) | **PASSED** (Subcase 2c index bugs fixed via $E_{k+m-1}$ & $Q^{(k-2)}$ + 1D IVT on $\Pi_k$) | **YES** |
| **Theorem 3** ($f_x = n-3$ Fiber, $n \ge 6$) | TRUE (0/3,646+) | **PARTIAL** (Lemma 1 & Step 3 fixed via 2-line Parallelogram Interior Lemma; Lemma 2 reduced to ruling out 2 simultaneous distance-$(m-1)$ crossings) | **PARTIAL** |

---

## 2. Key Audited JCT-Free Proof Upgrades

1. **Theorem 1 (Signed Horizontal Ray-Casting $w_\beta$)**: On the open strip $S = \mathbb{R} \times (y_{\min}, y_{\max})$, define $w_\beta(p) \in \mathbb{Z}$ as the finite signed crossing count of the rightward ray $R^+(p)$ against $\beta$ using half-open $y$-intervals $[y_{\mathrm{lo}}, y_{\mathrm{hi}})$. Edge-by-edge invariance on segments $[a,b] \subset S \setminus \beta$ gives $w_\beta(\alpha^\circ) = \{1\}$ and $w_\beta((\alpha + (1,0))^\circ) = \{0\}$, so every interior chord $X_k$ ($0 < k < k_{\max}$) must cross $\beta$, and symmetrically for $k_{\max} < k < m$.
2. **Theorem 2 (Subcase 2c Fix)**: When $Q^{(k-1)}$ is the unique bad gap and $Q^{(k)}$ is simple, any crossing $E_j \cap E_k^\circ$ with $k+2 \le j \le k+m-2$ kills both $Q^{(k-1)}$ and $Q^{(k-2)}$ (contradiction). Otherwise $E_{k+m-1}$ is the unique edge crossing $E_k^\circ$, putting $P_{k+m-2} \notin \Pi_k$; since $S^{(k)}$ fails, some $E_i$ ($k+2 \le i \le k+m-2$) enters $\mathrm{int}(\Pi_k)$ at $Y_k^\circ$, so by 1D IVT on the 4 half-space functionals of $\Pi_k$, $(E_i, \dots, E_{k+m-2})$ must exit $\Pi_k$ across $E_k^\circ$ — contradiction.
3. **2-Line Parallelogram Interior Lemma**: If $P_s \in \mathrm{int}(\Pi_r)$, then $X_s^\circ$ intersects $E_{r+m}^\circ$ (killing $Q^{(s)}$ whenever $E_{r+m}$ is non-adjacent to $X_s$). This eliminates the affine coordinate bugs in Theorem 3 Step 3 and resolves all $X_r$-crossing failures in Theorem 3 Lemma 2.
