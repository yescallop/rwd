# Wave 4 Synthesis: General Depth-3 Pairwise Merging, Three-Ray $d=4$ Pair-Merge, and the `TwoThirds` Triple Bottleneck

- **Status**: `PARTIAL` (Gemini 4 Neon, 2026-12-07)
- **Context**: Immediately following Lean 4 verification of `Rwd.treatProb_le_of_three_descents_individual_drop` (`Rwd/DepthThree/IndividualDrop.lean`), three parallel Stage 1 explorations audited the remaining core general-case walls in `notes/FRONTIER.md`.

---

## 1. General Arbitrary Planar Depth-3 (Wall 1)

### Marked-Ray Neighbor-Cone Absorption
- Exact C/`__int128` enumeration + simulated annealing ($n = 7 \dots 11$) confirmed **$R_{\text{mult}} \ge 1$** (`>= 1.0459`) and **per-marking $R_{\max} \ge 1$** (`>= 1.0588`) survive all tested multiscale, clustered, many-short-rise, and forced single-marking (`nm = 1`) geometries.
- **New exact counterexamples to weaker variants**:
  - $n = 7$ (`nm = 7`, $S_{\text{cyc}} = 170$): `unwt = 50/51 < 1` and `outer_max = 16/17 < 1`.
  - $n = 8$ (`nm = 4`, $S_{\text{cyc}} = 976$): `unwt = 225/244 < 1` (middle ray $87/122$).
- **Exact winding-surplus + wall-crossing identity**:
  $$(n-2) S_{\text{cyc}}(s^{(r)}) - S_{\text{cyc}}(s) = W_{\text{surplus}}(r) + \Delta_{\text{wall}}(r), \qquad W_{\text{surplus}}(r) = 2 \sum_{P \in \mathcal{S}(s^{(r)})} w(P, -r) \ge 0.$$
  On the $n = 7$ counterexample, $\Delta_{\text{wall}}(r) < 0$ for **all 7 rays**, proving that homotopy wall-crossing alone cannot prove $R_{\max} \ge 1$.
- **Direct short-rise obstructions**: Slope-tilting $\ell$ cannot bound the number of short rises ($k_{\min}(s) = n - 4$ at `nm = 1`), and absorbing a short rise fails frequently ($\max_{r^* \text{ short}} R(r^*) < 1$ in 58/1893 trials at $n=7$, down to `0.8333`).

### Sharpest General Depth-3 Target: 3-Drop Pairwise Merging
Fix **any single** linear functional $\ell$ with 3 negative steps $\{a, b, c\}$ and form the 3 depth-$\le 2$ merged lists $s_{ab}, s_{bc}, s_{ac}$ of size $n - 1$ (replacing two drops with their vector sum).
- Across $>4{,}600$ exact random/multiscale trials + SA ($n = 6 \dots 9$), **$\max(T(s_{ab}), T(s_{bc}), T(s_{ac})) \ge T(s)$ had 0 failures** (and on strictly depth-3 lists stayed $\ge 1.0714$ at $n=7$, $\ge 1.0886$ at $n=8$, $\ge 1.1447$ at $n=9$).
- Proving $\max(T(s_{ab}), T(s_{bc}), T(s_{ac})) \ge T(s)$ (or a weighted combination $\le 2$) immediately closes **all general arbitrary planar depth-3 lists** via `Rwd/DepthTwo.lean`.

---

## 2. Arbitrary-Weight Three-Ray $d = 4$ & General $d$ (Wall 2)

- **Disproof of Theorem 1 neighbor-type inequality on unbalanced lists**: For $(4, 4, b)$ with globally smallest $A_1 = \epsilon$, the neighbor-type margin turns negative at **$(4, 4, 11)$** (`-0.5662`) and diverges as $-\Theta(b^2)$ as $b \to \infty$ (since $p_{AA}, p_{AX} = O(1/b)$ while $p_{CC} = 1 - O(1/b)$). In the balanced regime $d = a = b$, it still holds with large slack (`>= +11.02` at $(4,4,4)$).
- **Exact Pair-Merge Inequality** $\text{PM} = \frac{n-2}{d(d-1)}\mathbb{E}[d - r(P) \mid P \text{ simple}] \ge 1$:
  - **0 counterexamples** across all adversarial families, SA, balanced and unbalanced $(d, a, b)$, and `giant-BC_eqA` up to $(8, 8, 8)$ (global minimizer `giant-BC_eqA`: `PM = 1.1303` at $(4,4,4)$, `1.1030` at $(8,8,8)$).
  - **Complete elementary proof for $d = 2$** (pointwise in the $(B,C)$-cycle $\sigma$, via complementary horizontal-clearance pairing giving $N_2(\sigma) \le \frac{n-4}{2} N_1(\sigma)$).
  - **Tested obstructions for $d \ge 3$**: single $A$-run collapse, total collapse to $r=1$, and pointwise-in-$\sigma$ bounds all fail on `giant-BC` at $d \ge 3$.
  - **Exact $d = 4$ target**:
    $$(3n - 18) N_1 + (2n - 16) N_2 + (n - 14) N_3 \ge 12 N_4,$$
    which immediately closes **all arbitrary-weight $(4, a, b)$** by induction onto `Rwd/ThreeRay/Unbalanced.lean`.

---

## 3. Unconditional Exponent $< -2/3$ (Wall 3)

- **Exact Spitzer–CRP EGF law & 4 obstructions**: Any cycle-factor relaxation $m_r^{-\beta}$ gives $2n \cdot \mathbb{E}[\prod m_r^{-\beta}] \sim 2e^{\zeta(1+\beta)} n^{-\beta}$, while constant factors $c^H$ diverge as $n^{+c}$. Four obstructions block simple CRP relaxations: (i) pointwise counterexample `extremal_2return` ($q_{\text{Spitzer}}(C_1, P) = 1$ for $m_1 = n-2$), (ii) Brownian scale invariance (1D strip diverges; `q_adj`/`q_bbox` stall at $\Theta(1)$), (iii) non-injectivity of fixed-direction relaxations, (iv) shift-swallowing out-degree only $\Theta(\ln n)$.
- **Triple bottleneck in `Rwd/TwoThirds/Assembly.lean`**: Inspection of `five_term_to_log_cube` shows **all three** main terms meet at $k = n^{2/3}$:
  $$\frac{L^2}{k} \;\;+\;\; \left(\frac{k}{n}\right)^2 L^5 \;\;+\;\; \min_h\!\left(\frac{h}{n} + \frac{k L^5}{n h}\right) = \frac{L^2}{k} + \frac{k^2 L^5}{n^2} + \frac{2\sqrt{k}\,L^{5/2}}{n}.$$
  Hence upgrading the empty-gap exponent $(k/n)^2 \to (k/n)^r$ alone cannot break $n^{-2/3}$ without **simultaneously** improving the flagged-flank/captured-word balance $\sqrt{k}/n$ (at $k = n^{3/4}$, $\sqrt{k}/n = n^{-5/8} > n^{-2/3}$).
