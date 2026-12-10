# Wave 16–17 Milestone: `Rwd/Fiber/` Lean 4 Formalization (Theorems 1 & 2), Signed Distance-$(m-1)$ Zero-Sum Theorem (Closing Theorem 3), & 3-Ray Run-Count Exclusion

- **Status**: `FORMALIZED` (Theorems 1 & 2 under `Rwd/Fiber/`) + `PROVED-INFORMAL` (Theorem 3 last subcase via Signed Distance-$(m-1)$ Zero-Sum Theorem; 3-Ray Run-Count Exclusion Lemma) — Gemini 4 Neon, 2026-12-07

---

## 1. Lean-Verified General Planar Fiber Infrastructure (`Rwd/Fiber/`)

Four new modules (all 100% JCT-free, zero `sorry`, zero warnings under `lake -q --wfail build Rwd`, `python3 scripts/check.py --sync` green at 115 Lean files, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **`Rwd/Fiber/RayCast.lean`**: Elementary topology-free signed horizontal ray-casting `segCross0`, `edgeWind`, `chainWind` with `segCross0_triangle`, exact coboundary telescoping `edgeWind_sub_eq` / `chainWind_sub_eq`, and strip invariance `chainWind_eq_of_strip` / `exists_inter_of_chainWind_ne`.
2. **`Rwd/Fiber/PeriodicLift.lean`**: $m$-periodic lift `liftVert`, `liftEdge`, `chord`, `diagEdge`, `insertStepList`, `insertPerm`, `IsSimpleGap`, parallelogram `paraSet` / `paraInt`, and the 2-line **Parallelogram Interior Lemma** (`paraInt_chord_inter_edge`).
3. **`Rwd/Fiber/UniversalDichotomy.lean`** (**Theorem 1**, all $n \ge 4$, arbitrary depth): `not_isSimpleGap_of_both_extrema_simple` and `fiber_card_le_and_dichotomy` ($f_x(C) \le m - 1 = n - 2$ unconditionally, and $f_x(C) = 2$ whenever both extremal gaps $Q^{(k_{\min})}, Q^{(k_{\max})}$ are simple).
4. **`Rwd/Fiber/NonSimpleFiber.lean`** (**Theorem 2**, all $n \ge 5$, arbitrary depth): `fiber_card_le_sub_two_of_not_isSimpleStretch` and `isSimpleStretch_of_fiber_card_eq` ($f_x(C) = n - 2 \implies g_x(C) = n - 1$, proved via 1D convex exit `endpoints_mem_paraInt_of_inter_diag` + `paraInt_chord_inter_edge`).

---

## 2. Closing Theorem 3 ($f_x = n - 3$, $n \ge 6$): Signed Distance-$(m-1)$ Zero-Sum Theorem

The single remaining subcase of Theorem 3 Lemma 2 (ruling out two simultaneous distance-$(m-1)$ crossings $E_1 \cap E_m \neq \emptyset$ and $E_{r+1} \cap E_{r+m} \neq \emptyset$ with $f_x(C) = m - 2$) is now closed 100% JCT-free by a strictly stronger integer identity:

**Theorem (Signed Distance-$(m-1)$ Zero-Sum Theorem, all $m \ge 3$).** Under no distance-$\le(m-2)$ crossings and $E_1 \cap E_m \neq \emptyset$,
$$\sum_{r=1}^{m-1} I_{\mathbb{Z}}(E_{r+1}, E_{r+m}) = 0.$$
*Proof*: Sum the 2-segment signed coboundary identity $I_{\mathbb{Z}}([A, B], [C, D]) = (\rho_{\mathbb{Z}}(A, CD) - \rho_{\mathbb{Z}}(B, CD)) + (\lambda_{\mathbb{Z}}(C, AB) - \lambda_{\mathbb{Z}}(D, AB))$ over the lower triangle $1 \le j < i \le m$ with $F_j = E_{j+m} + (\epsilon^2, \epsilon)$: the double sum telescopes to $\mathbf{1}[\beta > 0]$, the corner term $(m, 1)$ equals $\mathbf{1}[\beta > 0]$ (using $\alpha > \beta$ from $E_1 \cap E_m \neq \emptyset$), and subtracting kills all terms except $i - j = 1$. Hence the number of $r \in \{1, \dots, m - 1\}$ with $E_{r+1} \cap E_{r+m} \neq \emptyset$ is always even (never $1$). Verified with **0 exceptions across 53,500 random & adversarial instances** ($m = 5, 6, 7$, including vertical $E_m$ $\beta = 0$).

---

## 3. Track 2 ($G_{\text{3-ray}}$): Rank-0 Kernel & Run-Count Exclusion Lemma

Across all 20 instances (`(3,3,2)`, `(3,3,3)`, `(4,3,3)`, `(4,4,3)` $\times$ 5 weight regimes):
- Naive 3-Ray Rank-0 Exclusion ($\min_\pi r_{\ge 1}(\pi) \ge 1$) is **refuted** ($\min_\pi r_{\ge 1}(\pi) = 0$ on all 20 instances) by the exact **Rank-0 Kernel** $L_0 = \{\pi : \max(m_A, m_B, m_C) \le 1\}$ of size $|L_0| \le 5\,d!a!b!$ (`360, 1080, 4320, 17280` on uniform weights: 3-block triangles + 1-tooth + `(1,1,1)` twists).
- **Proved (3-Ray Run-Count Exclusion Lemma)**: For any generic-weight $\pi \in \text{3H}(s)$ with $R(\pi)$ maximal same-ray runs,
  $$r_{\ge 1}^{\text{all}}(\pi) = \binom{m_A}{2} + \binom{m_B}{2} + \binom{m_C}{2} \ge \frac{(R(\pi) - 3)(R(\pi) - 6)}{6},$$
  so every walk with $R(\pi) \ge 7$ has $r_{\ge 1}^{\text{all}}(\pi) \ge 1$.
- `1/deg`-initialized Sinkhorn clears `max_load <= 1.000` in **3–9 hops** on all 20 instances, converging to **`0.889–0.950`** (5–11% global margin). Next: test 2-layer explicit charging decoupling $L_0$ from $L \setminus L_0$.
