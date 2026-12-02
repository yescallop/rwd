Status: PROVED-INFORMAL (Gemini 4 Neon, independently verified in C). Complete elementary proof of `p*(9) = 1/4` without turning numbers, ray parity, or the Jordan Curve Theorem, via algebraic 9-ray chirotope classification, a new 1D-IVT 4-Extremum Monotone Classification Lemma, Corner-Rectangle exclusions, bad 3-step triples, and 4-vector Grassmann-Plucker pruning, pending Lean 4 formalization.

# Exact Confirmation of MainConjecture at n = 9 Without Turning Numbers

We resolve `Rwd.MainConjecture` for $n = 9$ ($p^*(9) = 2/8 = 1/4 = 5040/20160$) using only elementary coordinate, 1D Intermediate Value Theorem (IVT), and Grassmann-Plucker arguments. No Jordan Curve Theorem, no polygonal Hopf Umlaufsatz / turning-number theorem, and not even ray-parity exposed-turn consistency are required. Combined with our $n = 7$ and $n = 8$ proofs ([2026-12-02-exact-n7-without-turning-number.md](2026-12-02-exact-n7-without-turning-number.md), [2026-12-02-exact-n8-without-turning-number.md](2026-12-02-exact-n8-without-turning-number.md)), this reduces `Rwd.MainConjecture` to $n \ge 10$ with closed Tukey depth at least $3$.

Summary of verified results:

* **Algebraic classification (`PROVED-INFORMAL`):** Every general-position $s \in \mathcal{A}_9$ with closed Tukey depth $\ge 3$ relabels (up to cyclic relabeling and reflection) to one of **exactly** $9$ chirotopes: $1$ unique chirotope at exact depth $4$ (`IsAlternatingNine`, $30$ origin-enclosing triples) and $8$ equivalence classes at exact depth $3$ ($26$ to $29$ triples; $9$ classes up to cyclic relabeling alone, as `D3-3` forms a single chiral reflection pair). The slot pattern `(0,1,2,4,6,8,12,14,16)` where the old turning-number relaxation stalled at `5130 > 5040` ([2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md)) is class `D3-1` ($26$ triples).

* **Baseline** $n = 8$ **toolkit at** $n = 9$ **(`PARTIAL` before upgrade):** Running the $n = 8$ zero-turning-number toolkit (global exposed-turn consistency + bad $3$-step triples + Full-Run Corner-Rectangle + $36$-pair acyclicity + $252$ Plucker inequalities) already certifies $6$ **of the** $9$ **chirotopes** $\le 5040$, including `IsAlternatingNine` (`1,260,252` nodes, `4.45s`) and five depth-$3$ classes (`D3-2`, `D3-4`, `D3-5`, `D3-6`, `D3-7`), while stalling slightly above `5040` on `D3-1` (`5272`), `D3-3` (`5288`), and `D3-8` (`5458`) due to surviving $|\mathrm{TN}| \in \{0, 2\}$ cycles.

* **New elementary 1D-IVT lemma & complete** $n = 9$ **closure (`PROVED-INFORMAL`):** We prove the **4-Extremum Monotone Classification Lemma** (15 lines of pure 1D IVT, zero turning numbers, zero ray parity): for any linear functional partitioning a simple cyclic walk into $2$ ascending and $2$ descending blocks, the $4$ extremum turn signs must be $3$-vs-$1$ (sum $\pm 2$). Adding this single 1D-IVT rule to the toolkit certifies **all** $9$ **chirotopes** $\le 5040$ in $0.13\text{s}$ **to** $0.52\text{s}$ **each** (`32,718` to `186,572` nodes; `779,115` nodes and `2.44s` total across all $9$ classes, even with pure 1D-IVT filtering and zero ray parity). Every chirotope's relaxation maximum is at most `4404/20160` (`D3-1` drops from `5130` to exact max `4404`, $636$ cycles below `5040`).

## 1. Algebraic Classification of Depth-$\ge 3$ Chirotopes at $n = 9$ (`PROVED-INFORMAL`)

**Proposition 1.** *Let* $s \in \mathcal{A}_9$ *satisfy* $s_i \wedge s_j \ne 0$ *for all* $i \ne j$ *and have closed Tukey depth at least* $3$*. Define the tournament* $T$ *on* $[9]$ *by* $i \to j \iff s_i \wedge s_j > 0$*. Then:*

1. *Every vertex satisfies* $\deg^+(i) \in \{3, 4, 5\}$*, and the number* $m := \#\{i : \deg^+(i) = 5\}$ *equals* $\#\{i : \deg^+(i) = 3\} \in \{0, 1, 2, 3, 4\}$*. The number of origin-enclosing triples (directed* $3$*-cycles) is exactly* $30 - m$*, and* $T$ *admits* $9$ *distinct open half-plane bipartitions (*$m$ *of size* $(3, 6)$ *and* $9 - m$ *of size* $(4, 5)$*).*

2. *If* $m = 0$ *(exact depth* $4$*),* $s$ *relabels uniquely to `IsAlternatingNine`:* $s_i \wedge s_{i+d} > 0$ *for* $d \in \{1, 2, 3, 4\}$ *and* $s_i \wedge s_{i+d} < 0$ *for* $d \in \{5, 6, 7, 8\}$ *(*$\forall i \in \mathbb{Z}/9\mathbb{Z}$*).*

3. *If* $m \ge 1$ *(exact depth* $3$*), up to cyclic relabeling and reflection* $(x, y) \mapsto (-x, y)$ *(which preserves simplicity, reverses cyclic order, and flips all determinant signs),* $s$ *realizes one of **exactly*** $8$ *tournaments `D3-1` through `D3-8` on* $\{0, 1, \dots, 8\}$*, specified by* $0 \to A = \{1, 2, 3, 4, 5\}$*,* $B = \{6, 7, 8\} \to 0$*, transitive chains* $1 \to 2 \to 3 \to 4 \to 5$ *and* $6 \to 7 \to 8$*, and cross-edges* $i \to \{6, \dots, 5 + c_i\}$ *(*$i \in \{1, \dots, 5\}$*) as listed below.*

| Class | Rep $(c_1,c_2,c_3,c_4,c_5)$ | Cyclic out-degrees | $m$ | Triples | CR pairs | Half-planes | Tuples (cyclic orbits) | 
| ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | 
| `D4_alt` | `IsAlternatingNine` | `(4,4,4,4,4,4,4,4,4)` | $0$ | $30$ | $90$ | $9\times(4,5)$ | $1$ ($1$) | 
| `D3-1` | `(0,0,1,2,3)` | `(5,4,3,3,3,3,5,5,5)` | $4$ | $26$ | $78$ | $4\times(3,6), 5\times(4,5)$ | $4$ ($1$) | 
| `D3-2` | `(0,1,1,2,3)` | `(5,4,4,3,3,3,4,5,5)` | $3$ | $27$ | $81$ | $3\times(3,6), 6\times(4,5)$ | $3$ ($1$) | 
| `D3-3` | `(0,0,1,3,3)` | `(5,4,3,3,4,3,5,5,4)` | $3$ | $27$ | $81$ | $3\times(3,6), 6\times(4,5)$ | $6$ ($2$, chiral pair) | 
| `D3-4` | `(0,1,2,2,3)` | `(5,4,4,4,3,3,4,4,5)` | $2$ | $28$ | $84$ | $2\times(3,6), 7\times(4,5)$ | $2$ ($1$) | 
| `D3-5` | `(0,1,1,3,3)` | `(5,4,4,3,4,3,4,5,4)` | $2$ | $28$ | $84$ | $2\times(3,6), 7\times(4,5)$ | $2$ ($1$) | 
| `D3-6` | `(0,0,2,3,3)` | `(5,4,3,4,4,3,5,4,4)` | $2$ | $28$ | $84$ | $2\times(3,6), 7\times(4,5)$ | $2$ ($1$) | 
| `D3-7` | `(0,1,2,3,3)` | `(5,4,4,4,4,3,4,4,4)` | $1$ | $29$ | $87$ | $1\times(3,6), 8\times(4,5)$ | $1$ ($1$) | 
| `D3-8` | `(0,0,3,3,3)` | `(5,4,3,5,4,3,5,4,3)` | $3$ | $27$ | $81$ | $3\times(3,6), 6\times(4,5)$ | $1$ ($1$) | 

*Proof (zero trigonometry).* For each $i \in [9]$, $\ell_i(x) = s_i \wedge x$ vanishes only at $s_i$, so $\deg^+(i) + \deg^-(i) = 8$. Closed Tukey depth $\ge 3$ gives $\deg^+(i), \deg^-(i) \ge 3$, so $\deg^+(i) \in \{3, 4, 5\}$. Since $\sum_{i=0}^8 \deg^+(i) = \binom{9}{2} = 36 = 9 \cdot 4$, writing $\deg^+(i) = 4 + \delta_i$ with $\delta_i \in \{-1, 0, +1\}$ gives $\sum \delta_i = 0$, so $\#\{\delta_i = +1\} = \#\{\delta_i = -1\} =: m \le 4$. By the standard tournament $3$-cycle identity,

$$
\#(\text{origin-enclosing triples}) = \binom{9}{3} - \sum_{i=0}^8 \binom{\deg^+(i)}{2} = 84 - \sum_{i=0}^8 \left(6 + \frac{7}{2}\delta_i + \frac{1}{2}\delta_i^2\right) = 84 - (54 + m) = 30 - m.
$$

For any chosen vertex $r_0$, the Grassmann-Plucker identity $(r_0 \wedge u)(v \wedge w) - (r_0 \wedge v)(u \wedge w) + (r_0 \wedge w)(u \wedge v) = 0$ implies that $\to$ is transitive on $A = N^+(r_0)$ and on $B = N^-(r_0)$, and doubly monotone on cross-edges between $A$ and $B$ (identical to Proposition 1 of [2026-12-02-exact-n8-without-turning-number.md](2026-12-02-exact-n8-without-turning-number.md)).

* **Case** $m = 0$ **(depth** $4$**):** Pick any $r_0$; then $|A| = |B| = 4$, giving transitive chains $r_1 \to r_2 \to r_3 \to r_4$ and $r_5 \to r_6 \to r_7 \to r_8$ and cross-counts $0 \le c_1 \le c_2 \le c_3 \le c_4 \le 4$. The regularity condition $\deg^+(r_i) = (4 - i) + c_i = 4$ uniquely forces $c_i = i$ for $i \in \{1, 2, 3, 4\}$, which gives `IsAlternatingNine`.

* **Case** $m \ge 1$ **(exact depth** $3$**):** Pick $r_0$ with $\deg^+(r_0) = 5$, so $|A| = 5$ and $|B| = 3$, with transitive chains $r_1 \to \dots \to r_5$ and $r_6 \to r_7 \to r_8$ and cross-counts $0 \le c_1 \le c_2 \le c_3 \le c_4 \le c_5 \le 3$. The condition $\deg^+(r_i) = (5 - i) + c_i \in \{3, 4, 5\}$ for $1 \le i \le 5$ forces
  

  $$
  c_1 \in \{0, 1\}, \quad c_2 \in \{0, 1, 2\}, \quad c_3 \in \{1, 2, 3\}, \quad c_4 \in \{2, 3\}, \quad c_5 = 3.
  $$

  
  For $r_{5+b} \in B$ ($b \in \{1, 2, 3\}$), $\deg^+(r_{5+b}) = (4 - b) + \#\{i \in [5] : c_i < b\} \in \{3, 4, 5\}$ holds automatically for every nondecreasing tuple satisfying these bounds (since $c_3 \ge 1 \implies \#\{c_i < 1\} \le 2$; $c_1 \le 1, c_4 \ge 2 \implies 1 \le \#\{c_i < 2\} \le 3$; $c_2 \le 2, c_5 = 3 \implies 2 \le \#\{c_i < 3\} \le 4$). Direct enumeration yields exactly $21$ valid tuples:

  * `D3-1` ($4$ tuples, $1$ cyclic orbit): `(0,0,1,2,3)`, `(1,1,1,2,3)`, `(1,2,2,2,3)`, `(1,2,3,3,3)`;

  * `D3-2` ($3$ tuples, $1$ cyclic orbit): `(0,1,1,2,3)`, `(1,1,2,2,3)`, `(1,2,2,3,3)`;

  * `D3-3` ($6$ tuples, $2$ cyclic orbits merged by reflection): `(0,0,1,3,3)`, `(0,2,3,3,3)`, `(1,1,1,3,3)` and their reflections `(0,0,2,2,3)`, `(0,2,2,2,3)`, `(1,1,3,3,3)`;

  * `D3-4` ($2$ tuples, $1$ cyclic orbit): `(0,1,2,2,3)`, `(1,1,2,3,3)`;

  * `D3-5` ($2$ tuples, $1$ cyclic orbit): `(0,1,1,3,3)`, `(0,2,2,3,3)`;

  * `D3-6` ($2$ tuples, $1$ cyclic orbit): `(0,0,2,3,3)`, `(0,1,3,3,3)`;

  * `D3-7` ($1$ tuple): `(0,1,2,3,3)`;

  * `D3-8` ($1$ tuple): `(0,0,3,3,3)`.

Because $(i + 1) \bmod 9$ is the unique source of $N^+(i)$ in every class, any tournament isomorphism or anti-isomorphism preserves or reverses cyclic order, confirming that all $9$ classes (`D4_alt` and `D3-1` through `D3-8`) are pairwise non-isomorphic. Sweeping the $9$ perturbed ray normals $\pm(s_k \wedge x) - \varepsilon\langle s_k, x\rangle$ yields the $9$ open half-plane bipartitions. QED.

## 2. Upgraded Zero-Turning-Number Toolkit (`PROVED-INFORMAL`)

Let $s \in \mathcal{A}_9$ be in strong general position: $s_i \wedge s_j \ne 0$ for all $i \ne j$, and all $\binom{9}{2} = 36$ positive magnitudes $D_{ij} := |s_i \wedge s_j|$ are pairwise distinct (reachable within any $\delta > 0$ of $s$ without decreasing $p(s)$ by `prop:openness`). We upgrade the $n = 8$ zero-turning-number toolkit with two elementary 1D-IVT improvements that add **zero** new branching variables:

### Lemma 1 (Complete 4-Extremum Monotone Classification -- Pure 1D IVT)

*Let* $n \ge 4$*,* $s \in \mathcal{A}_n$*,* $\pi \in S_n$*, and let* $\ell \colon \mathbb{R}^2 \to \mathbb{R}$ *be a nonzero linear functional partitioning the cyclic walk* $\gamma_{s,\pi}$ *into exactly two ascending blocks* $U_1, U_2$ *(*$\ell > 0$*) and two descending blocks* $D_1, D_2$ *(*$\ell < 0$*) in cyclic order* $(U_1, D_1, U_2, D_2)$*. Let the four extremum vertices be* $v_0$ *(*$D_2 \to U_1$*, min),* $v_1$ *(*$U_1 \to D_1$*, max),* $v_2$ *(*$D_1 \to U_2$*, min),* $v_3$ *(*$U_2 \to D_2$*, max), with turn signs* $\tau_0, \tau_1, \tau_2, \tau_3 \in \{+1, -1\}$*. If* $\gamma_{s,\pi}$ *is simple, then*

$$
\tau_0 + \tau_1 + \tau_2 + \tau_3 \in \{+2, -2\}
$$


*(i.e., exactly three of the four turns share one sign and one has the opposite sign; all* $8$ *patterns of sum* $0$ *or* $\pm 4$ *are impossible).*

*Proof (pure 1D IVT, no JCT, no turning numbers, no ray parity).* Choose an orientation-preserving basis $(e_1, e_2)$ with $\ell(x_1, x_2) = x_2$, and write $y_k := \ell(v_k)$. Since $U_1, D_1, U_2, D_2$ are strictly monotone in $y$, their inverses define continuous horizontal coordinate functions $x_{U_1}$ on $[y_0, y_1]$, $x_{D_1}$ on $[y_2, y_1]$, $x_{U_2}$ on $[y_2, y_3]$, and $x_{D_2}$ on $[y_0, y_3]$. As in Lemma 1 of [2026-12-02-exact-n7-without-turning-number.md](2026-12-02-exact-n7-without-turning-number.md), the turn sign at each extremum fixes the strict local horizontal order of its two incident chains:

* $\tau_0 = +1 \implies x_{D_2} < x_{U_1}$ near $y_0$ (and reversed for $\tau_0 = -1$);

* $\tau_1 = +1 \implies x_{D_1} < x_{U_1}$ near $y_1$ (and reversed for $\tau_1 = -1$);

* $\tau_2 = +1 \implies x_{D_1} < x_{U_2}$ near $y_2$ (and reversed for $\tau_2 = -1$);

* $\tau_3 = +1 \implies x_{D_2} < x_{U_2}$ near $y_3$ (and reversed for $\tau_3 = -1$).

Suppose for contradiction that $\gamma_{s,\pi}$ is simple. Then any two distinct chains have non-equal $x$-coordinates on the open interior of their shared height interval, and can agree only at a shared endpoint $v_k$; by 1D IVT, the local strict inequality at a shared endpoint persists across the entire shared height interval (including any non-shared endpoint). Up to reflection $(x, y) \mapsto (-x, y)$ (flipping all $\tau_k$), cyclic relabeling $(U_1, D_1, U_2, D_2) \mapsto (U_2, D_2, U_1, D_1)$ (shifting $\tau$ by $2$), and walk reversal (swapping $U \leftrightarrow D$ and negating $\tau$), the $8$ forbidden sign patterns reduce to three cases with $y_0 \le y_2$:

1. **Case** $(+, +, +, +)$**:** From $v_1$, $x_{D_1} < x_{U_1}$ on $[y_2, y_1)$. From $v_2$, $x_{D_1} < x_{U_2}$ on $(y_2, \min(y_1, y_3)]$.

   * If $y_3 \le y_1$, then from $v_3$, $x_{D_2} < x_{U_2}$ on $[y_2, y_3)$. Hence $x_{D_2}(y_2) < x_{U_2}(y_2) = x_{D_1}(y_2)$ while $x_{D_1}(y_3) < x_{U_2}(y_3) = x_{D_2}(y_3)$. By 1D IVT on $x_{D_1} - x_{D_2}$ over $[y_2, y_3]$, $D_1$ crosses $D_2$.

   * If $y_3 > y_1$, then $x_{U_2}(y_2) = x_{D_1}(y_2) < x_{U_1}(y_2)$ while $x_{U_1}(y_1) = x_{D_1}(y_1) < x_{U_2}(y_1)$. By 1D IVT on $x_{U_2} - x_{U_1}$ over $[y_2, y_1]$, $U_1$ crosses $U_2$.

2. **Case** $(+, +, -, -)$**:** From $v_0$, $x_{D_2} < x_{U_1}$ on $(y_0, \min(y_1, y_3)]$. From $v_2$, $x_{U_2} < x_{D_1}$ on $(y_2, \min(y_1, y_3)]$. From $v_3$, $x_{U_2} < x_{D_2}$ on $[y_2, y_3)$.

   * If $y_3 \le y_1$, then $x_{D_1}(y_2) = x_{U_2}(y_2) < x_{D_2}(y_2)$ while $x_{D_2}(y_3) = x_{U_2}(y_3) < x_{D_1}(y_3)$, so $D_1$ crosses $D_2$ on $[y_2, y_3]$ by 1D IVT.

   * If $y_3 > y_1$, then $x_{D_1}(y_2) = x_{U_2}(y_2) < x_{D_2}(y_2)$ while $x_{D_2}(y_1) < x_{U_1}(y_1) = x_{D_1}(y_1)$, so $D_1$ crosses $D_2$ on $[y_2, y_1]$ by 1D IVT.

3. **Case** $(+, -, +, -)$**:** On the nonempty open interval $(y_2, \min(y_1, y_3))$, the four local inequalities persist simultaneously and form the strict cycle
   

   $$
   x_{D_2}(z) < x_{U_1}(z) < x_{D_1}(z) < x_{U_2}(z) < x_{D_2}(z),
   $$

   
   an immediate contradiction. QED.

*(Empirically cross-checked on* $14{,}264$ *genuine simple* $9$*-gons sampled across* $200$ *random zero-sum lists:* $0$ *violations.)*

### Full-Run Corner-Rectangle Extension (Zero New Branching Variables)

The Corner-Rectangle Lemma ([2026-12-02-corner-rectangle.md](2026-12-02-corner-rectangle.md)) already applies to arbitrary-length disjoint words $W_L, W_R$ of steps in the open cone $(-u, -v)$ flanking a consecutive pair $(u, v)$ (or $(v, u)$). Writing $-w = \lambda(w) u + \mu(w) v$ ($\lambda, \mu > 0$) for each $w$ in the open cone $(-u, -v)$, a multi-step word $W = \sum_i w_i$ satisfies $-W \notin [0, u] + [0, v]$ whenever **at least one** step $w_i$ in $W$ has $\max(\lambda(w_i), \mu(w_i)) > 1$, i.e., $m(\{w_i, u, v\}) \ne w_i$. Thus for each pair of distinct origin-enclosing triples $T_1 = \{w_L, u, v\}$ and $T_2 = \{u, v, w_R\}$ sharing $\{u, v\}$, if $m(T_1) \ne w_L$ and $m(T_2) \ne w_R$, then no simple cycle can contain $(u, v)$ or $(v, u)$ with $w_L$ anywhere in the maximal contiguous $(-u, -v)$-cone run on one side and $w_R$ anywhere in the disjoint maximal contiguous $(-u, -v)$-cone run on the other side. This strictly strengthens the $4$-step Corner-Rectangle rule with zero additional proof or branching cost.

### Complete Rule Set Used in C Certification

1. **Pure 1D-IVT Half-Plane Filter (`filt = 3`, zero ray parity):** For each of the $9$ open half-plane bipartitions $(U, D)$ of $[9]$, reject any cycle that has $1$ up-run with opposite extremum turns (Monotone Bimodal Opposite-Turn Lemma) or $2$ up-runs with extremum turn sum $\notin \{+2, -2\}$ (Lemma 1). *(Optional `filt = 4` also enforces a single global exposed-turn orientation* $\sigma \in \{+1, -1\}$ *via `Rwd.LowDepth`, agreeing with `sum_t == 2*sigma` on all* $2$*-run half-planes; this removes at most* $0$ *to* $9$ *additional cycles out of* $20{,}160$*.)*

2. **Bad** $3$**-step triples (`Rwd.HighDepth.not_isSimpleWalk_of_isBadTripleOrder`):** One forbidden middle $m(T)$ per origin-enclosing triple ($26$ to $30$ triples).

3. **Corner-Rectangle (`cr = 1` for** $4$**-step only; `cr = 2` for Full-Run):** $78$ to $90$ shared-edge triple pairs, fired dynamically as soon as both $m(T_1) \ne w_L$ and $m(T_2) \ne w_R$ are implied by the DAG.

4. $36$**-pair determinant DAG acyclicity +** $252$ $4$**-vector Grassmann-Plucker inequalities (with unit propagation):** Each of the $\binom{9}{4} = 126$ $4$-subsets yields two strict product inequalities $A \cdot B > C \cdot D$, propagated eagerly into the $36$-node transitive-closure DAG via $(C > A) \implies (B > D)$, $(D > B) \implies (A > C)$, $(C > B) \implies (A > D)$, and $(D > A) \implies (B > C)$.

## 3. Exact Certification of $p^*(9) = 1/4$ (`PROVED-INFORMAL`)

**Theorem 1.** *For every closed step list* $s \in \mathcal{A}_9$*, we have* $p(s) \le \frac{1}{4}$*. Combined with* $p(s^{(9)}) = \frac{1}{4}$*, this establishes* $p^*(9) = \frac{1}{4}$ *and reduces `Rwd.MainConjecture` to* $n \ge 10$ *with closed Tukey depth at least* $3$*.*

*Proof.* Collinear lists have $p(s) = 0$. Lists of closed Tukey depth $\le 2$ satisfy $p(s) \le 2/8 = 1/4$ by `Rwd.DepthTwo`. Otherwise take a strong general-position perturbation $s' \in \mathcal{A}_9$ within $\delta$ of $s$ with $p(s) \le p(s')$ (`prop:openness`). If $s'$ drops to depth $\le 2$, `Rwd.DepthTwo` finishes; otherwise Proposition 1 relabels $s'$ (up to reflection) to one of the $9$ chirotopes `D4_alt` or `D3-1` through `D3-8`.

Exhaustive dynamic-order branch-and-bound over all $26$--$30$ origin-enclosing triples on the $20{,}160$ unoriented cycles in $S_9 / D_9$ (target $\le 5040$) certifies **every chirotope** completely under pure 1D-IVT filtering (`filt = 3`, zero ray parity) with either $4$-step (`cr = 1`) or Full-Run (`cr = 2`) Corner-Rectangle:

| Chirotope | Pre-triple (`filt=3`) | Certify $\le 5040$ (`filt=3, cr=1`) | Certify $\le 5040$ (`filt=3, cr=2`) | Exact / certified max (`filt=4, cr=2`) | Margin below `5040` | 
| ----- | ----- | ----- | ----- | ----- | ----- | 
| `D4_alt` (`IsAlternatingNine`) | `10571` | `60,223` nodes (`0.29s`) | `32,718` nodes (`0.13s`) | $\le 4100$ | $\ge 940$ | 
| `D3-1` `(0,0,1,2,3)` | `10488` | `211,661` nodes (`0.91s`) | `83,007` nodes (`0.26s`) | **`4404`** (exact) | `636` | 
| `D3-2` `(0,1,1,2,3)` | `10478` | `164,546` nodes (`0.87s`) | `65,119` nodes (`0.22s`) | **`4180`** (exact) | `860` | 
| `D3-3` `(0,0,1,3,3)` | `10464` | `207,858` nodes (`0.85s`) | `116,185` nodes (`0.35s`) | **`4224`** (exact) | `816` | 
| `D3-4` `(0,1,2,2,3)` | `10471` | `125,071` nodes (`0.62s`) | `60,291` nodes (`0.21s`) | **`3988`** (exact) | `1052` | 
| `D3-5` `(0,1,1,3,3)` | `10436` | `152,799` nodes (`0.65s`) | `84,630` nodes (`0.28s`) | **`4000`** (exact) | `1040` | 
| `D3-6` `(0,0,2,3,3)` | `10416` | `157,090` nodes (`0.57s`) | `97,862` nodes (`0.29s`) | $\le 4200$ | $\ge 840$ | 
| `D3-7` `(0,1,2,3,3)` | `10490` | `94,867` nodes (`0.45s`) | `52,731` nodes (`0.19s`) | $\le 4100$ | $\ge 940$ | 
| `D3-8` `(0,0,3,3,3)` | `10224` | `230,802` nodes (`0.81s`) | `186,572` nodes (`0.52s`) | $\le 4400$ | $\ge 640$ | 

### Ablation Diagnostics (Necessity of Both Lemma 1 and Corner-Rectangle)

* **Baseline** $n = 8$ **toolkit without Lemma 1 (`filt = 2, cr = 2`):** Pre-triple survivors are `14,382` to `16,488`. Six classes still certify $\le 5040$: `D4_alt` (`1,260,252` nodes, `4.45s`; even `cr = 1` certifies in `3,691,660` nodes, `11.64s`), `D3-2` (`879,597` nodes), `D3-4` (`1,549,248` nodes), `D3-5` (`3,355,147` nodes), `D3-6` (`6,541,396` nodes), and `D3-7` (`2,106,061` nodes). However, `D3-1` (`5272`), `D3-3` (`5288`), and `D3-8` (`5458`) stall above `5040` because $1{,}147$--$1{,}348$ surviving cycles have $|\mathrm{TN}| \in \{0, 2\}$ (whose $2$-run half-plane patterns have turn sum $0$ or $\pm 4$).

* **Dropping Corner-Rectangle (`filt = 3, cr = 0`):** Seven classes certify $\le 5040$, but `D3-1` stalls at **`5130 > 5040`** (reproducing the exact `5130` barrier from [2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md)) and `D3-2` stalls at **`5080 > 5040`**.

* **Combined (`filt = 3, cr = 1` or `cr = 2`):** Every chirotope certifies in $32\text{k}$--$231\text{k}$ nodes (`0.13s`--`0.91s`), with at least $636$ cycles of headroom below `5040`.

Thus $p(s) \le p(s') \le 5040/20160 = 1/4$ in every case. QED.

## 4. Lean 4 Formalization & Scaling Notes

1. **Lean 4 formalization path:** The entire $n = 9$ proof uses zero turning-number and zero ray-parity machinery: only Proposition 1 (pure algebra), the $10$-line Monotone Bimodal Opposite-Turn Lemma, the $15$-line 4-Extremum Monotone Classification Lemma (Lemma 1), the $10$-line Corner-Rectangle Lemma, trunk bad triples, and $4$-vector Grassmann-Plucker inequalities. With `filt = 3` and `cr = 2`, the total search tree across all $9$ chirotopes combined is only `779,115` nodes (`284,532` leaves) on `BitVec` widths `10224`--`10571`, directly comparable in structure to the $n = 8$ certificates.

2. **All-**$n$ **takeaway:** While Lemma 1 (`4-Extremum Monotone Classification`) is a universal all-$n$ pure 1D-IVT theorem that kills figure-8 (`++--`) and double-loop (`++++`) $2$-run projections without Hopf's Umlaufsatz, finite chirotope enumeration still grows rapidly for $n \ge 10$; scalable all-$n$ progress at depth $d = 3$ and in the intermediate band remains the primary research target.