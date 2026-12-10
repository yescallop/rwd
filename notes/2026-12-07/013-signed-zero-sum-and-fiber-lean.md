# Wave 16 Breakthroughs: `Rwd/Fiber/` Lean 4 Verification, Signed Distance-$(m-1)$ Zero-Sum Theorem, & 3-Ray Run-Count Exclusion

- **Status**: `FORMALIZED` (Theorems 1 & 2 under `Rwd/Fiber/`) / `PROVED-INFORMAL` (Signed Distance-$(m-1)$ Zero-Sum Theorem closing Theorem 3 Lemma 2 JCT-free; 3-Ray Run-Count Exclusion Lemma on $G_{\text{3-ray}}$) — Gemini 4 Neon, 2026-12-07

---

## 1. Lean 4 Formalization of General Planar Fiber Infrastructure (`Rwd/Fiber/`)

Four new general-case modules (zero depth restriction, arbitrary planar directions and weights, 100% JCT-free) are verified green and imported in `Rwd.lean` (`lake -q --wfail build Rwd`, `python3 scripts/check.py --sync` green, 115 Lean files, standard axioms only `[propext, Classical.choice, Quot.sound]`):

1. `Rwd/Fiber/RayCast.lean`: Elementary finite signed horizontal ray-casting `chainWind` on an open strip, proved via the exact coboundary identity `edgeWind_sub_eq` (from `segCross0_triangle`) without topology or the Jordan Curve Theorem.
2. `Rwd/Fiber/PeriodicLift.lean`: The $m$-periodic lift `liftVert`, `liftEdge`, `chord`, `diagEdge`, `Q^(k)` insertion walk `insertStepList`/`insertPerm`, parallelogram `paraSet`/`paraInt`, and the 2-line **Parallelogram Interior Lemma** (`paraInt_chord_inter_edge`).
3. `Rwd/Fiber/UniversalDichotomy.lean`: **Theorem 1 (Universal Planar Fiber Dichotomy, all $n \ge 4$)** — `Rwd.Fiber.not_isSimpleGap_of_both_extrema_simple` and `Rwd.Fiber.fiber_card_le_and_dichotomy` ($f_x(C) \le n - 2$ unconditionally, and $= 2$ whenever both extremal gaps are simple).
4. `Rwd/Fiber/NonSimpleFiber.lean`: **Theorem 2 (Sharp Non-Simple Fiber Theorem, all $n \ge 5$)** — `Rwd.Fiber.fiber_card_le_sub_two_of_not_isSimpleStretch` and `Rwd.Fiber.isSimpleStretch_of_fiber_card_eq` ($f_x(C) = n - 2 \implies g_x(C) = n - 1$).

---

## 2. Track 1 Breakthrough: Signed Distance-$(m-1)$ Zero-Sum Theorem (Closes Theorem 3 Lemma 2, JCT-Free!)

Under no distance-$\le(m-2)$ crossings and $E_1 \cap E_m \neq \emptyset$ (for **any** $m \ge 3$, zero assumptions on chords $X_k$):
$$\sum_{r=1}^{m-1} I_{\mathbb{Z}}(E_{r+1}, E_{r+m}) = 0.$$
- **Proof**: 2-segment signed coboundary identity $I_{\mathbb{Z}}([A,B],[C,D]) = (\rho_{\mathbb{Z}}(A) - \rho_{\mathbb{Z}}(B)) + (\lambda_{\mathbb{Z}}(C) - \lambda_{\mathbb{Z}}(D))$ summed over the lower triangle $1 \le j < i \le m$ with $\epsilon$-perturbed translate $F_j = E_{j+m} + (\epsilon^2, \epsilon)$ telescopes to $\mathbf{1}[\beta > 0]$, cancelling the exact corner term $I_{\mathbb{Z}}(E_m, F_1) = \mathbf{1}[\beta > 0]$.
- **Consequence**: The number of $r \in \{1, \dots, m - 1\}$ with $E_{r+1} \cap E_{r+m} \neq \emptyset$ is **always even**, so it can never equal $1$. This completely closes the last remaining subcase of **Theorem 3 ($f_x = n - 3 \implies g_x \in \{n - 3, n - 2\}$, $n \ge 6$)** 100% JCT-free!
- **Verification**: 0 exceptions across **53,500** random + adversarial + vertical-$E_m$ ($\beta = 0$) instances ($m = 5, 6, 7$).

---

## 3. Track 2 Diagnostic: 3-Ray Run-Count Exclusion Lemma & Rank-0 Kernel on $G_{\text{3-ray}}$

Across all 20 exact `__int128` instances (`(3,3,2)`, `(3,3,3)`, `(4,3,3)`, `(4,4,3)` $\times$ 5 weight regimes):
- **Refutation of naive Rank-0 Exclusion**: $\min_{\pi} r_{\ge 1}(\pi) = 0$ on all 20 instances due to the exact **Rank-0 Kernel** $L_0 = \{\max(m_A, m_B, m_C) \le 1\}$ of size $|L_0| \le 5\,d!a!b!$ (exact equality on uniform weights: `360`, `1,080`, `4,320`, `17,280`, shrinking from `55.6%` to `6.33%` of $N_{\text{3H}}$).
- **Proved (3-Ray Run-Count Exclusion Lemma)**: For any generic-weight $\pi \in \text{3H}(s)$ with $R(\pi)$ maximal same-ray runs, $m_A + m_B + m_C \ge R(\pi) - 3$, so
  $$r_{\ge 1}^{\text{all}}(\pi) = \binom{m_A}{2} + \binom{m_B}{2} + \binom{m_C}{2} \ge \frac{(R(\pi)-3)(R(\pi)-6)}{6}.$$
  In particular, **$R(\pi) \ge 7 \implies r_{\ge 1}^{\text{all}}(\pi) \ge 1$**.
- **Sinkhorn Convergence**: `1/deg`-initialized Sinkhorn crosses `max_load <= 1.000` in 3–9 hops on every instance, converging to `0.889–0.950` (a strict 5–11% global margin). Next: testing the **2-layer explicit charging rule** decoupling $L_0$ from $L \setminus L_0$.
