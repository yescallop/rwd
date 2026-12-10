Status: PARTIAL / PROVED-INFORMAL (Theorem 1 + infinitesimal limit proved; finite-weight neighbor-type coupling open).

# Arbitrary-Weight Three-Ray Pair-Merge: Disproofs & Theorem 1 Blocking on $v_{\min}$

- **Base commit**: `accf7ca57b84948de1395dbfddf0807b97aadfb6`
- **Goal**: Close arbitrary-weight three-ray lists $(d, a, b)$ ($4 \le d \le a \le b$) by induction down to $(3, a, b)$ (Lean-verified in `Rwd/ThreeRay/Unbalanced.lean`).

---

## 1. Falsified Shortcuts
1. **Universal monotonicity $p_{r+1} \le p_r$ is false** even for $d = a = b$: on `EqA_GiantBC` (equal $A$, $1$ giant + tiny $B, C$), $p_{r+1}/p_r$ exceeds $1$ for $d \ge 7$ (`1.070` at $(7,5,5)$, `1.010` at $(8,8,8)$, `1.088` at $(9,9,9)$, `2.025` at $(10,6,6)$).
2. **Ordering $d \le a \le b$ is necessary for ray-$A$ merging**: `EqA_GiantBC` violates $\mathrm{merge\_ratio}_A \ge 1$ on $(4,2,2)$ (`0.9783`), $(5,2,2)$ (`0.9882`), $(6,3,3)$, $(8,4,4)$, $(10,5,5)$, whereas $\mathrm{mrg}_{\mathrm{ALL}}$ and $\mathrm{mrg}_{v_{\min}}$ had **0 counterexamples** across all tested $(d,a,b)$ (even $d > a$).
3. **Per-fiber $\pi_{BC}$ conditioning fails**: 10/120 fibers on Geometric/Multiscale $(4,3,3)$ violate $\mathbb{E}[r \mid \text{simple}, \pi_{BC}] \le 2.5$. (On the single-run fiber $\pi_{BC} = B^a C^b$ in the 1-giant + tiny-$A$ limit, $p_r = \frac{2(m-r)}{m(m-1)}$ attains exact equality $\mathbb{E}[r] = d - \frac{d(d-1)}{n-2}$.)
4. **Single adjacent edge swaps are insufficient**: 64%–82% of $R=5$ simple polygons on $(4,4,4)$ have zero run-decreasing adjacent swaps.

---

## 2. Proved: Theorem 1 (Local + Turning-Number Blocking on $v_{\min}$)

Normalize $\sum A_i = \sum B_j = \sum C_k = 1$, and let $v_{\min}$ be a globally smallest step across all $n = d + a + b$ steps; by $\mathrm{GL}_2(\mathbb{R})$ symmetry assume $v_{\min} = A_1$.

1. **Local Blocking Lemma**: In every simple polygon $P$ of $s$, $A_1$ is never immediately flanked by $(B, C)$ or $(C, B)$ ($C_{BC} = C_{CB} = 0$).
   *Proof*: In coordinates $e_A = (1,0), e_B = (0,1), e_C = (-1,-1)$, $B_j \to A_1 \to C_k$ forces $(0, w(B_j) - w(A_1)) \in B_j \cap C_k$ since $0 < w(A_1) \le \min(w(B_j), w(C_k))$; symmetrically $C_k \to A_1 \to B_j$ self-intersects at $(w(A_1), w(A_1))$. $\square$
2. **Turning-Number Blocking Lemma**: For every cyclic ordering $\pi_{-1}$ of $s \setminus \{A_1\}$, the set $V(\pi_{-1})$ of simple insertion gaps for $A_1$ satisfies $|V(\pi_{-1})| \le n - 2$ (if $\pi_{-1}$ has a $B \leftrightarrow C$ gap, it is blocked; otherwise all $B, C$ runs are flanked on both sides by $A$, forcing turning number $0 \ne \pm 1$ and $V(\pi_{-1}) = \emptyset$). $\square$
3. **Infinitesimal-Weight Limit**: When $w(A_1)$ is smaller than the minimum positive subset-sum gap of $s \setminus \{A_1\}$, $C_{\mathrm{adj}(1,j)}(s \mid \pi_{-1}) = 2 \ge \frac{2}{n-2}|V(\pi_{-1})|$ fiber-by-fiber, proving $T(s_{1j}) \ge T(s)$ for all $j \ge 2$.

## 3. Exact Finite-Weight Reduction

Because $C_{BC} = C_{CB} = 0$, $\operatorname{avg}_{j \ge 2} T(s_{1j}) \ge T(s)$ is **algebraically equivalent** to:
$$(a + b - 1)(d - 2)\, p_{AA} + (a + b - d)(a + b)\, p_{AX} \ge a(a - 1)\, p_{BB} + b(b - 1)\, p_{CC},$$
with a built-in LHS-vs-RHS coefficient margin of $2ab - (n - 2)$ (e.g. $46$ vs. $24$ on $(4,4,4)$). Across all 12 tested regimes, $\max(p_{BB}, p_{CC}) < p_{AA}$ held universally (`0.276`–`0.898`).
