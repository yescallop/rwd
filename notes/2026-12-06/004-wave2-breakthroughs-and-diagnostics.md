Status: PARTIAL / DIAGNOSTIC / PROVED-INFORMAL (Gemini 4 Neon, Wave 2 parallel research).

# Wave 2 Synthesis: `n^{-2/3}` Obstructions, Outer Marked-Ray Counterexamples, and the Three-Ray Pair-Merge Identity

- **Base commit**: `accf7ca57b84948de1395dbfddf0807b97aadfb6`
- **Tracks**: Wave 2B (unconditional exponent), Wave 2C (marked-ray absorption & $d=4$ three-ray). *(Wave 2A `individual_drop` breakthrough is recorded separately in `005`.)*

---

## 1. Wave 2B: Sharp Obstructions Blocking Naive `n^{-2/3}` Upgrades

### 1.1 Exact Structural Facts (Proved)
1. **General-position reduction is free for $p^*(n)$**: $p^*(n) = \sup_{s\text{ GP zero-sum}} p(s)$.
2. **Universal hull count**: Under general position, every chord $V_i \to V_{i+k}$ is a CCW hull edge with exact probability $\frac{1}{k(n-k)}$, giving $\mathbb{E}[H(\sigma)] = 2 H_{n-1}$ universally.
3. **General position is strictly necessary for `p_CH_order`**: On `3giant_exact1D` (zero $x$-jitter), `P_walk(CH_order)` stays at $\approx 0.32\text{--}0.36$ across $n = 20, 40, 80$; adding $10^{-5}$ $x$-jitter collapses it to $\Theta(\log n / n)$.

### 1.2 Four Obstructions Blocking Standard Spitzer–CRP Relaxations
Across 7 general-position adversarial families (`esqtin`, `3giant_killer`, `depth_sqrtn`, `multiscale`, `balanced_3ray`, `balanced_4ray`, `strip_collapse`), full `p_CH_order` obeys $n \cdot p_{\text{CH\_order}}(s) \le H_{n-1}$ (up to $n = 320$, $50\text{k}$ trials/point). However:
1. **No pointwise single-cycle decay**: On `3giant_killer` / `esqtin`, a giant cycle whose inward normal aligns with the tiny steps has $q_{\text{hull}}(C_r, Q) = 1$ even at $|C_r| = \Theta(n)$.
2. **Ewens constant-per-cycle barrier**: Even $q_{\text{hull}} \le c < 1$ per cycle gives $2n \cdot \mathbb{E}_{\mathrm{CRP}}[c^H] \sim \frac{2}{\Gamma(c)} n^c \to \infty$; $H = 3$ alone has $2n \cdot \mathbb{P}(H = 3) \sim (\log n)^2$.
3. **Finite-line outer approximations stall at $\Theta(1)$ on balanced lists**: `prev_next`, `bbox_xy`, `bbox_rot`, `top3_edges`, `top4_edges` all stay $\Omega(1)$ on `balanced_3ray`, `balanced_4ray`, `strip_collapse`.
4. **Finite-cycle subsets fail on opposite ends**: Top-$k$ cycles by cardinality blow up linearly on `esqtin`/`3giant_killer`/`depth_sqrtn`; top-$k$ cycles by Euclidean edge length (`L3`, `L4`) decay as $O(1/n)$ on giant-step/narrow-cone/`depth_sqrtn` lists but grow with $n$ on `balanced_3ray` ($0.504 \to 0.864$) and `strip_collapse` ($0.804 \to 1.472$).

### 1.3 Why Direct `TwoThirds` Upgrades Stall & Remaining Openings
- Pushing $(k/n)^2 \to (k/n)^3$ hits the `020-separated-return` obstruction (overlapping return arcs) and `esqtin`/`3giant_killer` (only one forced empty gap between giant steps). Pushing $L^2/k \to L^a/k^{1+\delta}$ fails on cone-concentrated lists where $k$-step aligned chains have $\Theta(1)$ 2D persistence.
- **Two surviving openings**:
  1. **Direct hull-arc winding bound on `P_walk(CH_order)`**: Writing $\sum_{r=1}^H d_r = W(\sigma) \cdot n$, `CH_order` is $W(\sigma) \in \{1, H-1\}$, avoiding the $2n$ CRP factor.
  2. **Hybrid Euclidean-vs.-balanced dichotomy**: Pair `L3` (which already gives $O(1/n)$ when $O(1)$ hull edges dominate) with 2D anticoncentration when step lengths are spread across $\Omega(n^\gamma)$ balanced steps.

---

## 2. Wave 2C Part 1: Outer Marked-Ray Absorption Falsified at $n = 7, 8, 9, 10$

- **Falsified**: $\max(T(s'_{k_1}), T(s'_{k_3})) \ge T(s)$ (at least one outer marked ray wins) **fails at every $n \in \{7, 8, 9, 10\}$**.
  - Exact integer counterexample at $n = 7$: $s_0=(-71,478), s_1=(-4435,4826), s_2=(-699,101), s_3=(-8949,-1989), s_4=(1367,-1723), s_5=(478,-389), s_6=(12309,-1304)$, marking $M = (4, 5, 6)$: $T(s) = 17/12$, $T(s'_4) = T(s'_6) = 4/3$ (ratio $16/17 \approx 0.9412$), while middle $T(s'_5) = 19/12$ (ratio $19/17 \approx 1.1176$).
  - Mechanism (all $n \ge 7$): 3 giant rays $\{k_1, k_3, s_{\mathrm{opp}}\}$ form a giant triangle while $k_2$ and all other rays are tiny; absorbing either giant outer ray inflates two tiny neighbors into a giant quadrilateral.
- **Also falsified**: Smallest $\|s_k\|$, smallest normal projection, shorter outer ray, smallest $\alpha_k + \beta_k$, smallest $\max(\alpha_k, \beta_k)$, and every fixed single-marking convex combination $(w, 1-2w, w)$ (fails at $n = 8$).
- **Still unbroken**: $\max_{k \in M} T(s'_k)/T(s) \ge 1.0588$ ($n=7..10$) and the **global multiplicity-weighted average** $R_{\mathrm{mult}} \ge 1.0714 \to 1.1034 \to 1.1703 \to 1.1954$ ($n=7,8,9,10$).

---

## 3. Wave 2C Part 2: Exact Pair-Merge Identity for All Arbitrary-Weight Three-Ray Lists $(d, a, b)$

For any arbitrary-weight three-ray list $(d, a, b)$ on $e_A = (1,0), e_B = (0,1), e_C = (-1,-1)$, merging $A_i, A_j$ into $A_i + A_j$ gives a $(d-1, a, b)$ list $s_{ij}$ with $C(s_{ij}) = \frac{1}{2} C_{\mathrm{adj}(i,j)}(s)$. Summing over all $\binom{d}{2}$ pairs yields the exact identity:
$$\frac{1}{\binom{d}{2}} \sum_{1 \le i < j \le d} \frac{T(s_{ij})}{T(s)} \;=\; \frac{n - 2}{d(d - 1)}\,\mathbb{E}\big[d - r(P) \;\big|\; P \text{ simple}\big],$$
where $r(P) \in \{1, \dots, d\}$ is the number of maximal contiguous $A$-runs in $P$. Thus pair-merge average monotonicity holds iff
$$\mathbb{E}\big[r(P) \;\big|\; P \text{ simple}\big] \;\le\; d - \frac{d(d - 1)}{n - 2}$$
(just $\frac{d(d-1)}{(n-1)(n-2)}$ below $\mathbb{E}_{\mathrm{unif}}[r(P)] = d - \frac{d(d-1)}{n-1}$).
- **Zero counterexamples** across all tested $(4, a, b)$ ($a, b \in 4..10$ and $(4,4,25)$) and $(5, 5, 5)$ under adversarial SA: merge-avg ratio $\ge 1.1464$, and even worst single-pair ratio $\min_{i<j} T(s_{ij})/T(s) \ge 1.056$.
- Proving $\mathbb{E}[r(P) \mid P \text{ simple}] \le d - \frac{d(d-1)}{n-2}$ would close **every** arbitrary-weight three-ray list $(d, a, b)$ for all $d \ge 4$ by induction to $(3, a, b)$ (or $(1, a, b)$).
