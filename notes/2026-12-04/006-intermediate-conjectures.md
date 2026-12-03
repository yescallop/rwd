Status: REVIEW (two Gemini 4 Neon handoffs, independently audited in this repository).

# Intermediate Conjectures Bridging Toward `Rwd.MainConjecture`

- **Target repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `74b213e7cdd7cd99630180762cc77b73ee8014c2` (base for both research rounds)
- **Core target**: `Rwd.MainConjecture` — for every integer $n \ge 3$ and every admissible closed planar step list $s \in \mathcal{A}_n$ (nonzero vectors $s_1, \dots, s_n \in \mathbb{R}^2 \setminus \{0\}$ with $\sum_{i=1}^n s_i = 0$), the simple-walk probability satisfies
  $$p(s) \;\le\; \frac{2}{n - 1}, \qquad \text{equivalently} \qquad (n - 1)\, p(s) \;\le\; 2.$$
- **Search outcome on `MainConjecture` itself**: No counterexample to `Rwd.MainConjecture` was found across exact enumerations ($n \le 9$), adversarial coordinate hill-climbing, and large-$n$ Monte Carlo stress tests ($n \le 200$).

---

## 1. Stock-Taking of the Verified Trunk & Known Obstructions

At commit `74b213e`, the sorry-free Lean 4 trunk (`Rwd/*.lean`) establishes:
- Exact $p^*(n) = 2/(n-1)$ for $n \in \{3, 4, 5, 6, 7, 8\}$ (`SmallCases`, `Seven`, `Eight`),
- Exact $p(s) \le 2/(n-1)$ for closed Tukey depth $d \le 2$ (`HalfPlane`, `DepthTwo`) and high depth $d \ge 4\sqrt{n \ln n}$ (`HighDepth`), reducing `MainConjecture` to $n \ge 9$ and $3 \le d \le \lfloor 4\sqrt{n \ln n}\rfloor$,
- Fixed-depth $O_d(1/n)$ bound $p(s) \le 2d(3 + \ln(d(d-1)))/(n-1)$ and unconditional asymptotic $p^*(n) \le 80(1 + \ln n)/\sqrt{n}$ (`LowDepth`),
- Supporting building blocks for sub-$\sqrt{n}$ bounds: exposure-free unique-cut lemma (`UniqueCut`), minimax Spitzer identity (`MinimaxSpitzer`), and centered planar bridge persistence (`CenteredBridge`).

Already-established obstructions from `notes/FRONTIER.md` ruled out:
1. Pure fiberwise downward-orbit, fixed-radius Cayley-ball, and unweighted symmetric move-graph charging at depth $d = 3$ (the unique-marking family $s_9^{(r)}$ hits orbit average $3/(n-1) - O(n^{-2})$),
2. Local open-subchain crossings, turning-number + bounded-window tests, and up to three strictly supporting edges (all stall at $\Omega(1/\sqrt{n})$ on multiscale/strip-collapse families),
3. Adaptive leverage/drift peeling on multiscale and strip-collapse lists.

### Notation Used Below

For $s \in \mathcal{A}_n$ and two distinct indices $i \ne j$ with $s_i + s_j \ne 0$, write $s / \{i, j\} \in \mathcal{A}_{n-1}$ for the **pair-contracted list** obtained by replacing $(s_i, s_j)$ with their vector sum $s_i + s_j$. Two distinct indices $i \ne j$ are **angularly adjacent** if they are consecutive in the cyclic ordering of the rays $\mathbb{R}_{>0} s_k$ around the origin (using a fixed tie order within each ray; any two labels on the same ray can be made consecutive by a suitable tie order). For a simple oriented cyclic walk $P$, let $C(P)$ denote the set of **converging same-side (`UniqueCut`) edges** $u$ of $P$, i.e., edges with predecessor $z$ and successor $v$ satisfying $-z \in \operatorname{cone}^\circ(u, v)$.

---

## 2. Surviving Battle-Tested Intermediate Conjectures

P1, P2, I1 and R3 are open. The tables include search results reported by the handoff. The bundled scripts reproduce selected fixtures and a Monte Carlo scaling run. The broader hill-climbing runs are reported evidence. Monte Carlo standard errors describe fixed-list estimates and do not correct for selection over the search.

### Conjecture P1 (Angularly-Adjacent Pair-Contraction Monotonicity)

**Statement.** *For every integer $n \ge 4$ and every non-collinear admissible closed step list $s \in \mathcal{A}_n$, there exists an angularly adjacent pair $\{i, j\}$ (with $s_i + s_j \ne 0$) such that*
$$(n - 1)\, p(s) \;\le\; (n - 2)\, p\bigl(s / \{i, j\}\bigr).$$

**Hypotheses & Degeneracy Conditions.**
- Requires $n \ge 4$ and $s$ non-collinear (for collinear $s$, $p(s) = 0$ by `Rwd.HalfPlane`, so the inequality holds trivially as $0 \le 0$ for any non-opposite pair).
- Non-collinearity guarantees at least $n - 2 \ge 2$ angularly adjacent pairs satisfy $s_i + s_j \ne 0$.
- Equality $(n-1)p(s) = (n-2)p(s/\{i,j\}) = 2$ is attained on the depth-1 maximizer $s^{(n)}$ (all $n \ge 4$) and on the depth-2 pentagon $s^{\mathrm{pent}}$ ($n = 5$).

**Exact Reduction to `Rwd.MainConjecture` (Proved).**
By induction on $n \ge 3$ (starting from $n = 3$ or the formalized $n = 8$ in `Rwd.Eight`): if $s \in \mathcal{A}_n$ ($n \ge 4$) is collinear, $p(s) = 0 \le 2/(n-1)$; otherwise Conjecture P1 produces an admissible $(n-1)$-step list $s' = s / \{i, j\} \in \mathcal{A}_{n-1}$ with $(n-1)p(s) \le (n-2)p(s') \le 2$ by the inductive hypothesis, hence $p(s) \le 2/(n-1)$.

**Proved infinitesimal comparison under genericity.**
Start with a closed $(n-1)$-step list $s'$ for which every rooted polygon has distinct vertices and no three collinear vertices. Fix an old label $a$ and a direction $v$ nonparallel to each old step. Form a closed $n$-step list $s_\varepsilon$ by replacing $s'_a$ by $s'_a-\varepsilon v$ and adding a new label $\varepsilon v$.

For sufficiently small positive $\varepsilon$, every nonsimple old cycle retains a transverse crossing under all insertions. For a simple old cycle $P'$, insert the new step between $z$ and $w$. Nonlocal edges stay disjoint by positive separation and old corners away from the insertion keep their signs. The two flanks at the insertion cross precisely when $-v$ lies in the open cone generated by $z,w$. Solve $-\varepsilon v=\lambda z+\mu w$ in the two flank vectors, with the same sign test for their perturbed versions and coefficients smaller than one for small $\varepsilon$. Let $F(P',v)$ count those forbidden corners. The signed shorter turns of the oriented simple polygon total $\pm2\pi$, so a generic direction $-v$ belongs to at least one of their cones. Averaging over cycles and insertion slots gives
\[
(n-1)p(s_\varepsilon)
 = (n-2)p(s')-\mathbb E[(F(P',v)-1)\mathbf1_{P'\text{ simple}}]
 \le (n-2)p(s').
\]
This also gives the limit as $\varepsilon\downarrow0$. Merging the new step with the compensated old step gives back $s'$. If the compensated label is chosen next to $v$ in angular order, it stays adjacent for small $\varepsilon$, giving P1 in this setting.

**Empirical Evidence & Tightest Near-Extremal Examples.**
Zero failures across all exact tests ($n = 4, 5, 6, 7, 8, 9$) and large-$n$ MC checks:

| Regime / Test Suite | Method | Min Ratio $\max_{\text{adj}} \frac{(n-2)p(s/\{i,j\})}{(n-1)p(s)}$ | Tightest Witness Details |
| :--- | :--- | :--- | :--- |
| $n = 4, 5, 6, 7$ unconstrained hill-climbing | Exact | $1.000000$ | Attained on $d = 1$ ($s^{(n)}$) and $n=5, d=2$ ($s^{\mathrm{pent}}$) |
| $n = 6, d \ge 2$ forced hill-climbing | Exact | $1.090909$ ($12/11$) | $(n-1)p = 11/6$, best adj $= 2$ |
| $n = 7, d \ge 3$ forced hill-climbing | Exact | $1.170213$ ($55/47$) | Depth-3 maximizer $(n-1)p = 47/30$ |
| $n = 8, d \ge 2$ forced hill-climbing | Exact | $1.034483$ ($30/29$) | Depth-2 list $(n-1)p = 29/15$, best adj $= 2$ |
| $n = 8, d \ge 3$ forced hill-climbing | Exact | $1.241379$ ($72/58$) | Depth-3 list $(n-1)p = 58/45$ |
| $n = 9$ tough families ($s_9$, `reg9`, `3ray333`, `strip9`, `opp11`) | Exact | $1.222222$ ($11/9$) | `3ray_333_asym`: $(n-1)p = 6/5$, best adj $= 22/15$ |
| `3ray_4_4_20` ($n=28, d=4$) | MC ($N = 150\text{k}$ / $30\text{k}$) | $1.273$ ($>7\sigma$ above $1$) | Base $0.9756 \pm 0.0130 \to$ best adj $1.2419 \pm 0.0320$ ($d'=3$) |
| `multiscale_n25` ($n=25, d=3$) | MC ($N = 150\text{k}$ / $30\text{k}$) | $1.291$ ($>10\sigma$ above $1$) | Base $1.3285 \pm 0.0142 \to$ best adj $1.7150 \pm 0.0349$ ($d'=2$) |
| `multiscale_n50` ($n=50, d=4$) | MC ($N = 150\text{k}$ / $30\text{k}$) | $1.252$ ($>6\sigma$ above $1$) | Base $1.2142 \pm 0.0197 \to$ best adj $1.5200 \pm 0.0485$ ($d'=3$) |

---

### Conjecture P2 (Depth-Dropping Contraction Monotonicity at $d \ge 3$)

**Statement.** *For every integer $n \ge 7$, every general-position admissible step list $s \in \mathcal{A}_n$ of closed Tukey depth $d \ge 3$, and **every** minimum-depth marking $M = \{i : \ell(s_i) > 0\}$ ($|M| = d$), there exists a pair $\{i, j\} \subset M$ ($i \ne j$) such that*
$$(n - 1)\, p(s) \;\le\; (n - 2)\, p\bigl(s / \{i, j\}\bigr).$$
*(Variant P2-Exist for $d = 2$: there exists **some** minimum-depth marking $M = \{i, j\}$ with $(n-1)p(s) \le (n-2)p(s/\{i,j\})$; note that universal-over-$M$ fails at $d = 2$, see Graveyard G3.)*

**Hypotheses & Degeneracy Conditions.**
- Requires $d \ge 3$ (hence $n \ge 7$ in general position) and general position (so $s / \{i, j\}$ remains non-degenerate; arbitrary $s$ reduces to general position via `exists_pos_treatProb_le_of_close`).
- Since $\ell(s_i) > 0$ and $\ell(s_j) > 0$, we automatically have $\ell(s_i + s_j) > 0$, so $s_i + s_j \ne 0$ and the number of steps with $\ell > 0$ drops from $d$ to $d - 1$. Thus $d_{\mathrm{closed}}(s / \{i, j\}) \le d - 1$ always.

**Exact Reduction (Proved).** At each depth, approximate degenerate inputs by generic lists of depth at most the original depth. If depth drops, use the already established lower-depth case. Otherwise apply P2 and the induction hypothesis to the merged list, including degenerate merged lists.
- **Settling depth $d = 3$ for all $n \ge 4$ in one step**: If Conjecture P2 holds for $d = 3$, then contracting $\{i, j\} \subset M$ yields $s' = s / \{i, j\}$ of closed Tukey depth $\le 2$. By `Rwd.DepthTwo` (already formalized in Lean), $(n-2)p(s') \le 2$, immediately giving $p(s) \le 2/(n-1)$ for all $n$ at depth $3$.
- **Full `MainConjecture`**: Induction on $d \ge 3$ starting from `Rwd.DepthTwo` ($d \le 2$) proves `Rwd.MainConjecture` for all $n$ and $d$.

**Empirical Evidence & Tightest Near-Extremal Examples.**
- Exact $n = 7, d \ge 3$ (30 adversarial hill-climbing restarts $\times$ 80 steps): `min(worst_M_best)` $= 1.063830$ ($50/47$).
- Exact $n = 8, d \ge 3$ (6 adversarial restarts $\times$ 20 steps + $s_8$): `min(worst_M_best)` $= 1.128964$; on $s_8$: `worst_M_best` $= 1.1613$.
- Exact $n = 9, d = 3$ ($s_9$): `worst_M_best` $= 1.3532$.
- Variant P2-Exist at $n = 6, d = 2$ (40 adversarial restarts $\times$ 100 steps): `min ratio` $= 1.090909$ ($12/11$).

---

### Conjecture I1 (Positive Angular-Adjacency Correlation)

**Statement.** *For every integer $n \ge 4$ and every non-collinear $s \in \mathcal{A}_n$ with $p(s) > 0$, there exists an angularly adjacent pair $\{i, j\}$ in the cyclic ray order of $s$ such that*
$$\mathbb{P}_s\bigl(P \text{ simple} \mid i, j \text{ adjacent in } P\bigr) \;\ge\; \frac{n - 1}{n - 2}\, p(s).$$

**Hypotheses & Degeneracy Conditions.**
- Requires $n \ge 4$, $s$ non-collinear, and $p(s) > 0$.
- Equality holds on $s^{(n)}$ (every pair of fan steps has $\mathbb{P}(P \text{ simple} \mid i, j \text{ adj}) = \frac{2}{n-2} = \frac{n-1}{n-2} p(s^{(n)})$) and on $s^{\mathrm{pent}}$ ($n = 5$).

**Role in Bridging to `MainConjecture`.**
Because every simple $n$-gon has $n$ adjacent edge pairs and each pair $\{i, j\}$ is adjacent with probability $2/(n-1)$, the global average satisfies $\frac{1}{\binom{n}{2}} \sum_{i < j} \mathbb{P}_s(P \text{ simple} \mid i, j \text{ adj}) = p(s)$ identically. Conjecture I1 asserts that angularly adjacent pairs carry at least a $\frac{n-1}{n-2}$ positive correlation factor over this average—the exact first half of the factorization $\frac{n-1}{n-2} p(s) \le \mathbb{P}_s(P \text{ simple} \mid i, j \text{ adj}) \le p(s / \{i, j\})$ of Conjecture P1. (Graveyard G5 defeats the simultaneous pair-level factorization. The first inequality remains conjectural.)

**Empirical Evidence & Tightest Near-Extremal Examples.**
- Unconstrained adversarial hill-climbing ($n = 5, 6, 7$): `min best_I` $= 1.000000$ (attained on $s^{(n)}$ and $s^{\mathrm{pent}}$).
- Forced-depth adversarial hill-climbing: $n = 5, d \ge 2$: $1.000000$; $n = 6, d \ge 2$: $1.200000$; $n = 7, d \ge 3$: $1.136364$ ($25/22$).

---

### Conjecture R3 (Sharp 3-Ray Necessary Sub-Conjecture)

**Statement.** *For every integer triple $(n_1, n_2, n_3)$ with $n_1, n_2, n_3 \ge 3$ ($n = n_1 + n_2 + n_3 \ge 9$) and all positive real lengths $A = (a_1, \dots, a_{n_1})$, $B = (b_1, \dots, b_{n_2})$, $C = (c_1, \dots, c_{n_3})$ with $\sum a_i = \sum b_j = \sum c_k = 1$, the 3-ray closed step list $s(A, B, C)$ on rays $(1, 0), (0, 1), (-1, -1)$ satisfies*
$$p\bigl(s(A, B, C)\bigr) \;<\; \frac{2}{n - 1},$$
*and for fixed $n_1 = n_2 = 3$, the bound is asymptotically sharp: $\sup_{A, B, C} (n - 1)\, p(s(A, B, C)) \to 2$ as $n_3 \to \infty$.*

**Scope of the slice.** The non-strict upper bound is a necessary consequence of `MainConjecture`. The proposed strictness and asymptotic sharpness are additional claims.
- By $\mathrm{GL}_2(\mathbb{R})$ invariance, any 3-ray step list is equivalent to $s(A, B, C)$, eliminating all continuous 2D angular geometry while retaining exact closed Tukey depth $d = \min(n_1, n_2, n_3)$ anywhere in $[3, \lfloor n/3 \rfloor]$ (including the $d \asymp \sqrt{n}$ intermediate-depth barrier).
- Unlike the 4-ray Manhattan slice $\{\pm e_1, \pm e_2\}$, where opposite-ray backtracking crushes $(n-1)p(s)$ toward $0$ (exact $13/45 = 0.289$ at $(2,2,2,2)$, MC $0.080 \pm 0.002$ at $(3,3,3,3)$, MC $0.0071 \pm 0.0007$ at $(3,3,3,15)$), the reported data suggest asymptotic sharpness at depth $d=3$ along the extreme-scale family $A = (1, 2, M)$, $B = (1, 3, M)$, $C = (1, 2, \dots, m-1, M)$ ($M \gg m^2$).

**Empirical Evidence.**
- Best value reported in the search over $(3,3,3)$ ($n=9,d=3$): $(n-1)p = 6/5 = 1.200000$ (e.g., $A = (1, 2, 1000)$, $B = (100, 101, 102)$, $C = (100, 103, 107)$).
- Large-$n$ MC scaling of extreme-scale $(3, 3, m)$ ($d = 3$) vs. depth-3 opposite-tail $(1,1)$ (`opp11`):
  - `3ray33m`: $n = 12$: $0.9875 \pm 0.0057$ ($N=300\text{k}$); $n = 18$: $1.2117 \pm 0.0080$ ($N=300\text{k}$); $n = 30$: $1.4739 \pm 0.0116$ ($N=300\text{k}$); $n = 50$: $1.6970 \pm 0.0231$ ($N=150\text{k}$); $n = 100$: $1.8520 \pm 0.0346$ ($N=150\text{k}$); $n = 200$: $1.9005 \pm 0.0790$ ($N=60\text{k}$).
  - `opp11` (for comparison): $n = 7$: $79/60 = 1.3167$ (exact); $n = 50$: $1.7699 \pm 0.0236$ ($N=150\text{k}$); $n = 100$: $1.9325 \pm 0.0354$ ($N=150\text{k}$); $n = 200$: $2.0464 \pm 0.0820$ ($N=60\text{k}$, within $0.6\sigma$ of $2.0$; proved $\le 2$ asymptotically by Track C `056`).
- Balanced 3-ray $(d, d, d)$ ($n = 3d$) decays rapidly: $(3,3,3)$: $1.0698$ (exact); $(4,4,4)$: $0.6375 \pm 0.0047$; $(5,5,5)$: $0.3421 \pm 0.0040$; $(6,6,6)$: $0.1948 \pm 0.0033$ ($N = 300\text{k}$ each).

---

## 3. Graveyard of Falsified Candidates

The bundled scripts reproduce the finite witnesses with integer segment tests and rational counts. The asymptotic part of G6 has a separate argument below.

| ID | Falsified Candidate | Exact Counterexample | Exact Violation | Lesson Learned |
| :--- | :--- | :--- | :--- | :--- |
| **G1** | Average all-pair contraction: $\frac{1}{|\mathcal{P}|}\sum (n-2)p(s/\{i,j\}) \ge (n-1)p(s)$ | $n=5, d=1$: `[(-26,16),(4,120),(-274,93),(79,27),(217,-256)]` | Base $2$, avg $19/10$, ratio $19/20 = 0.950$ | Contracting a depth-1 list along a non-fan pair can create a depth-2 list with $(n-2)p < 2$, dragging the average below $2$. |
| **G2** | Average angularly-adjacent contraction: $\frac{1}{n}\sum_{\text{adj}} (n-2)p(s/\{i,j\}) \ge (n-1)p(s)$ | $n=5, d=2$: `[(-258,-86),(-425,86),(265,-111),(161,111),(257,0)]` | Base $2$, avg $9/5$, ratio $9/10 = 0.900$ | Even restricting to angularly adjacent pairs, unweighted averaging still includes suboptimal contractions; existential/max selection is essential. |
| **G3** | Universal depth-dropping contraction at $d = 2$ (for *every* min-depth marking $M$) | $n=6, d=2$: `[(165,199),(-238,-54),(13,-3),(-178,150),(240,-112),(-2,-180)]` | Base $11/6$, marking $M=\{1,3\}$ gives $4/3$, ratio $8/11 = 0.727$ | At $d=2$, $|M|=2$ leaves only 1 pair, which can fail even while other min-depth markings ($\{1,5\}$, $\{0,3\}$) succeed at $2$ (ratio $12/11$). Universal-over-$M$ needs $d \ge 3$. |
| **G4** | Step-splitting monotonicity: splitting $u \to (\alpha u, (1-\alpha)u)$ gives $n\,p(s_{\text{split}}) \le (n-1)p(s)$ | $n=5 \to 6$: `[(-39,-27),(1,34),(0,-16),(39,-28),(-1,37)]`, split step 3 in ratio $1:9$ | Base $4/3 \to$ split $3/2$, ratio $9/8 = 1.125$ | Finite-ratio splitting allows the two pieces to separate and uncross previously tangled walks; monotonicity holds only in the $\varepsilon \to 0^+$ limit. |
| **G5** | Simultaneous pair-level factorization of P1: $\frac{n-1}{n-2}p(s) \le \mathbb{P}(\text{sim}\mid i,j\text{ adj}) \le p(s/\{i,j\})$ on the *same* pair | $n=7, d=2$: `[(-104,47),(112,-123),(-98,-32),(-130,223),(-140,87),(82,-183),(278,-19)]` | $\max_{\text{adj}}\min(r_I, r_{II}) = 25/26 = 0.962$  | Replacing $(s_i, s_j)$ by $s_i+s_j$ can introduce crossings with vertices inside the $(s_i, s_j)$ triangle, so P1 cannot be proved by naive local chord replacement alone. |
| **G6** | (a) Linear `UniqueCut` fraction $\mathbb{E}[\|C(P)\|\mid \text{sim}] \ge c n$, and (b) undeduplicated mark-`UniqueCut` sum $(n-1)\sum_{u \in M}\mathbb{P}(\text{sim}, u \in C(P)) \le 2$ | (a) Perturbed regular $n$-gons ($n=6,7,8$): $\mathbb{E}[\|C(P)\|\mid \text{sim}] \approx 1.20, 1.36, 1.33$. (b) $n=8, d=2$: `[(-25,1000),(-15,1001),(-5,1002),(5,1003),(15,1004),(25,1005),(50,-3008),(-50,-3007)]` | (a) $\mathbb{E}[\|C\|]/n \to 0$. (b) Base $341/180$, sum $= 38/15 = 2.533 > 2$ (and $\sum_{u \in M}\mathbb{P}(u \text{ supp})$ hits $71/30 = 2.367$ at $n=7, d=3$) | (a) Regular convex $m$-gons ($m\ge5$) have obtuse adjacent interior angles summing to $> \pi$, so edges *diverge* ($\|C(P)\| = 0$). (b) Two nearly parallel marks co-occur in $C(P)$ on the same walk, defeating undeduplicated sums over $M$. |
| **G7** | Charging ratio using cycles with exactly one nonadjacent intersection and no backtrack $N_0 / (N_0 + N_1) \le 2/(n-1)$ | $n=5, d=2$: $s^{\mathrm{pent}} = [(10,0),(3,10),(-8,6),(-8,-6),(3,-10)]$ | $N_0 = 12, N_1 = 10$, ratio $6/11 = 0.545 > 1/2$ (also $0.379 > 2/7$ on $s_8$, $0.386 > 1/4$ on $s_9$) | Simple walks cannot be charged solely against 1-crossing walks; multi-crossing walks must participate in any global charging scheme. |


---

For any fixed label $u$, a uniform full cyclic order is a uniform residual cycle and a uniform insertion slot for $u$. The verified unique-cut count bounds the probability that $u$ belongs to $C(P)$ and the full order is simple by $2/(n-1)$. Summing over the $n$ labels gives $\mathbb E[|C(P)|\mathbf1_{P\text{ simple}}]\le2n/(n-1)$.

For G6(a), use the standard maximizing list with two exceptional labels and $n-2$ identical bulk labels on the closing ray. In every simple cycle the exceptional labels are consecutive. No bulk label passes the $C(P)$ cone test: at a bulk interior or ending label the predecessor is on the bulk ray, while at the first bulk label the next vector is also bulk, making the open cone empty. Thus $\mathbb E[|C(P)|\mid P\text{ simple}]\le2$ for all $n\ge4$. Small generic closed perturbations still attain the depth-one bound and preserve exactly these simple orders. The bulk cone exclusions persist, including at the first bulk label where the cone becomes narrow and stays away from the reversed exceptional predecessor.

## 4. Round 2 Deep-Dive: Conjecture P2, Same-Ray I1, and `SEP-3Ray` on the 3-Ray Slice

### 4.1 Proved Structural Theorems on the 3-Ray Slice

1. **Exact Same-Ray Contraction Identity (Proved).**
   For a step list $s\in\mathcal A_n$ with $n\ge4$ and any two distinct indices $i \ne j$ lying on the **same ray** ($\det(s_i, s_j) = 0$, $s_i \cdot s_j > 0$), replacing an adjacent pair $(s_i, s_j)$ or $(s_j, s_i)$ with $s_i + s_j$ replaces two consecutive half-open segments by their disjoint union and preserves the geometric trajectory. Hence the map is a 2-to-1 bijection on simple walks:
   $$N_0^{\mathrm{adj}}(s; i, j) \;=\; 2\, N_0\bigl(s / \{i, j\}\bigr), \qquad \mathbb{P}_s\bigl(P \text{ simple} \mid i, j \text{ adjacent in } P\bigr) \;=\; p\bigl(s / \{i, j\}\bigr).$$
   In particular, there is **zero slack** ($p(s/\{i,j\}) - \mathbb{P}_s(P \text{ simple} \mid i, j \text{ adj}) = 0$ identically), so on any 3-ray list $s(A, B, C)$ ($n = n_1 + n_2 + n_3$, $n_1 \le n_2 \le n_3$, $m = n_2 + n_3$), **Conjecture P2 is 100% equivalent to Same-Ray I1** in a minimum-size ray $R_1$. Moreover, averaging over all $\binom{n_1}{2}$ pairs in $R_1$ gives the exact run-count identity:
   $$\frac{1}{\binom{n_1}{2}} \sum_{\{i, j\} \subset R_1} \frac{(n - 2)\, p(s / \{i, j\})}{(n - 1)\, p(s)} \;=\; \frac{n - 2}{n_1(n_1 - 1)}\, \mathbb{E}_s\bigl[T_1(P) \mid P \text{ simple}\bigr],$$
   where $T_1(P) = n_1 - r_1(P)$ is the number of same-ray adjacencies in $R_1$ and $r_1(P)$ is the number of maximal runs of $R_1$ in $P$. Thus average Same-Ray I1 in $R_1$ is equivalent to $\mathbb{E}_s[r_1(P) \mid P \text{ simple}] \le \frac{n_1(m - 1)}{n - 2}$ (the uniform expectation when one of the $m$ gaps of $\sigma \in \mathrm{Cyc}(R_2 \cup R_3)$ is forbidden).

2. **Depth-one counts and the first two cases of SEP-3Ray.** Write $m=|B|+|C|$ and normalize the three ray totals. Call the weights generic for the singleton calculation if the transverse bridge on the other two rays has no repeated cyclic heights. The exceptional equalities are finitely many proper linear hyperplanes in the space of weights on those rays.

   - When $|A|=1$, put the singleton horizontal to the left and all other steps strictly rightward, with opposite transverse signs on $B$ and $C$. An insertion is simple precisely at a strict global minimum or maximum of the cyclic transverse heights. The residual chain is strictly monotone horizontally, and a nonextreme cut meets the closing edge. Thus $p\le2/m$, with equality for generic weights. At ties equality can fail: $A=(1)$ and $B=C=(1/2,1/2)$ give $p=1/3<1/2$. Contracting one whole $A$-run and then expanding internally gives at most $2|A|!(m-1)!$ simple cycles with a single $A$-run, with equality for generic weights on $B,C$.
   - For $|A|=2$, same-ray merging reduces to $|A|=1$. If the merged list has normalized count $2$, the verified depth-two bound proves same-ray I1 for this pair. This covers generic weights. For tied weights, openness transfers the absolute upper bound but does not transfer an inequality between two counts that both change under perturbation.
   - For SEP with $r=2$, work first with generic weights. Among all placements of two $A$ labels, the single-run probability is $2/(m+1)$ and the two-run probability is $(m-1)/(m+1)$. The single-run conditional simplicity probability is $2/m$. Subtract its contribution from the depth-two bound $2/(m+1)$ and divide by the two-run probability. This gives $p_{\rm sep}\le 2(m-2)/(m(m-1))$. The SEP sampling uses a fixed finite set of cyclic placements, so openness under weight perturbations gives the same upper bound at ties.
   - If $|B|=1$, use the singleton argument with $B$ distinguished. At a strict transverse extremum the insertion splits a mixed $A,C$ transition, so it cannot split an $A,A$ adjacency. Generic weights give two simple insertions in each residual cycle. The separation condition is that the $r$ labels on $A$ occupy distinct gaps of the $m-1$ labels on $C$. This gives at most $2(m-2)!(m-1)_{\underline r}$ simple separated orders out of $(m-1)!(m)_{\underline r}$, where falling factorials count ordered assignments. Thus $p_{\rm sep}\le2(m-r)/(m(m-1))$, with equality for generic weights.

3. **3-Ray Turning-Number Parity & $r = m$ Vanishing (Proved).**
   In any simple 3-ray polygon $P$, contracting each maximal same-ray run yields a reduced polygon with $r_1, r_2, r_3 \ge 1$ edges on the 3 rays. After an invertible linear change to three equally spaced rays, every vertex turns by $\pm 2\pi/3$, so $L - R_{\mathrm{cw}} = \pm 3$ and $L + R_{\mathrm{cw}} = r_1 + r_2 + r_3$; hence **$r_1 + r_2 + r_3$ is always odd**. When $r = m$ and all $r$ steps of $A$ occupy distinct gaps of $\sigma$, every step of $B \cup C$ is isolated, forcing $r_1 = m$ and $r_2 + r_3 = m$, so $r_1 + r_2 + r_3 = 2m$ is even—impossible. Therefore $p_{\mathrm{sep}}(x_1, \dots, x_m; B, C) = 0$ identically for all $m \ge 2$.

### 4.2 Surviving Round-2 Conjectures on the 3-Ray Slice

- **Conjecture I1-3Ray (Min-Ray Same-Ray Adjacency Correlation — Even Stronger All-Pair Form).**
  *For every 3-ray list $s(A, B, C)$ with $n_1 \le n_2 \le n_3$ ($n_1 \ge 2$) and every pair $\{i, j\} \subset R_1$ (hence also the average and maximum over $R_1$), $(n - 1)p(s) \le (n - 2)p(s / \{i, j\})$.*
  - **Reduction**. This implies the same-ray version of P2 and the non-strict upper bound in R3.
  - **Empirical Evidence**: Zero failures across all exact tests at $n \in \{6, 7, 8, 9\}$ (including degenerate tied weights and adversarial hill-climbing: tightest `(3,3,3)` `min(worst_minray_min) = 133/118 = 1.1271`, `min(worst_minray_avg) = 7/6 = 1.1667`) and all 12 large-$n$ MC families up to $n = 56$ (`3,3,50 ext`: `min = 1.098`, `avg = 1.108`, `max = 1.115`, $N = 100\text{k}$).

- **Conjecture `SEP-3Ray` (Separated-Run Upper Bound).**
  *For every integer $m \ge 2$, every $1 \le r \le m$, and all positive lengths $A = (x_1, \dots, x_r)$, $B$, $C$ with $\sum A = \sum B = \sum C = 1$ and $|B| + |C| = m$,*
  $$p_{\mathrm{sep}}(x_1, \dots, x_r;\; B, C) \;\le\; \frac{2(m - r)}{m(m - 1)}.$$
  - **Reduction to the non-strict three-ray upper bound.** Condition on the unordered collection of internally ordered runs of $A$. Given this collection, the $B\cup C$ cycle is uniform and the runs are assigned uniformly to distinct gaps. Apply $p_{\rm sep}$ to the run sums. Averaging over the run collection (where $\mathbb{E}_{\mathrm{unif}}[r_1(P)] = \frac{n_1 m}{m + n_1 - 1}$) yields
    $$p(s) \;=\; \mathbb{E}_{\mathrm{unif}}[p_{\mathrm{sep}}] \;\le\; \frac{2}{m(m - 1)}\,\mathbb{E}_{\mathrm{unif}}[m - r_1(P)] \;=\; \frac{2}{m + n_1 - 1} \;=\; \frac{2}{n - 1}$$
    for **all** 3-ray lists and **all** depths $d = n_1$. Proving `SEP-3Ray` at $r = 3$ alone settles all depth-3 3-ray lists $(3, n_2, n_3)$ for all $n$.
  - **Empirical Evidence**: Already **proved** for $r = 1$, $r = 2$, $r = m$, and all depth-1 lists. Survived adversarial hill-climbing at `(3,2,2)` (sharp equality $1/6 = 1/6$ on `a=[7,1,52], b=[888,3], c=[4504,1018]`), `(3,2,3)` ($2/15 \le 1/5$), `(4,2,3)` (sharp equality $1/10 = 1/10$), and `(3,3,3)` ($1/10 \le 1/5$), plus large-$m$ MC checks up to $m = 27$ (`3,3,24 ext`: $0.0496 \pm 0.0008 \le 0.0684$, $N = 80\text{k}$).

### 4.3 Round-2 Graveyard Additions (G8–G10)

| ID | Falsified Candidate | Exact Counterexample | Exact Violation | Lesson Learned |
| :--- | :--- | :--- | :--- | :--- |
| **G8** | Fiberwise Same-Ray I1 ($\mathbb{E}[T_1 \mid \sigma, \text{sim}] \ge \frac{n_1(n_1-1)}{n-2}$) and fiberwise orbit bound ($p_{\mathrm{orb}}(\sigma) \le \frac{2}{n-1}$) on 3-ray lists at $d = 3$ | `(3,3,3)` eq-p: `a=[100,101,102], b=[100,103,107], c=[100,105,111]`, single fiber $\sigma = (B_0,B_1,B_2,C_2,C_1,C_0)$ | $p_{\mathrm{orb}}(\sigma) = 90/336 = 15/56 > 1/4$; $\mathbb{E}[T_1 \mid \sigma, \text{sim}] = 4/5 < 6/7$ | Even when all 3 marked steps are parallel on a single ray, pure fiberwise charging over $\sigma \in \mathrm{Cyc}(R_2 \cup R_3)$ fails at $d = 3$; proofs must average across $\sigma$. |
| **G9** | All-pair and average same-ray contraction monotonicity on an arbitrary ray | `(2,2,5)` ext: `a=[1,10000], b=[1,10001], c=[1,2,3,4,10000]` | Ray 2 (size 5): `min` $= 161/164 = 0.9817 < 1$, `avg` $= 0.9988 < 1$ (while Rays 0, 1 give $105/82 = 1.2805$) | The all-pair and average forms fail on the largest ray. Its best pair still improves, with ratio $42/41$. |
| **G10** | Unrestricted relative `SEP-3Ray` recurrence: $p_{\mathrm{sep}}(A; B, C) \le \frac{m-r}{m-r+1} \max_{i<j} p_{\mathrm{sep}}(A/\{i,j\}; B, C)$ | `(3,2,2)`: `a=[40,50,430], b=[18,4], c=[2996,26]` | $p_{\mathrm{sep}} = 1/6 > \frac{1}{2} \cdot \frac{2}{9} = 1/9$ (ratio $3/2$) | Naive one-step merging inside $A$ can fail when $r > \min(n_2, n_3)$, even though the absolute bound `SEP-3Ray` holds. |


## 5. Audit and reproduction

P1 reduces the conjecture by induction on length, P2 by induction on depth, and SEP by averaging over the run partition. The non-strict upper bound would leave the additional strictness and asymptotic-sharpness claims in R3 open. Same-ray merging is a two-to-one count over labeled oriented cycles, since both inverse orders trace the same segment. The identity gives the exact connection between conditioning on adjacency and contracting a pair on the three-ray slice.

Build the shared library in [the script directory](../scripts/intermediate-conjectures/) and run the checks:

```bash
gcc -Wall -Wextra -O3 -shared -fPIC rwd_core.c -o librwd_core.so
python3 verify_graveyard.py
python3 check_surviving.py
python3 check_3ray_round2.py
```

The four numerical scaling checks in the shipped harness are distinct from the longer runs summarized in the report. The fixed-fixture checks reproduce G1–G5 and G6(b)–G10. G6(a) has the explicit family above.
