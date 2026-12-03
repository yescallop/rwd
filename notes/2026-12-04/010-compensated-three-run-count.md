Status: PROVED-INFORMAL for the stated all-length subcase (Gemini 4 Neon handoff, independently checked and corrected). The unrestricted three-ray bound remains open.

# Compensated Three-Run Count on the Depth-Three Three-Ray Slice

- **Baseline commit**: `48f904582aac2edc2bd5e347a5f5b7505d6d4e1b`
- **Target**: Prove $p(s) \le 2/(n-1)$ for zero-sum three-ray step lists $s = s(A, B, C)$ with $|A| = 3$, $|B| = n_B \ge 3$, $|C| = n_C \ge 3$ ($m = n_B + n_C = n - 3 \ge 6$), and arbitrary positive step lengths (including repeated lengths and tied transverse heights).
- **Proved scope.** For arbitrary positive lengths, $p(s)\le2/(n-1)$ when $3\le n_B\le n_C\le7n_B-2$. For $n_C\le7n_B-6$ the separated three-run bound $q_3\le b_3$ also holds.
- **Remaining condition.** In the lopsided range a pooled bound on pairs of interior gaps on the larger ray suffices. The reduction below gives the required range of the hypothesis.
- **Reproduction.** Run the [exact checks and stress tests](../scripts/compensated-three-run-count/verify_compensated_three_run.py) with Python 3 and GCC. The script uses the existing integer segment checker from the intermediate-conjectures report and builds its shared library in temporary storage when needed.

## 1. Coordinate Model, Run Counts, and Transfer to Ties

By $\mathrm{GL}_2(\mathbb{R})$ invariance (the Lean theorem `Rwd.StepList.treatProb_mapLinear`), any zero-sum three-ray step list with $|A| = 3$, $|B| = n_B$, $|C| = n_C$ is equivalent to $s(A, B, C)$ with positive lengths $A = (a_1, a_2, a_3)$, $B = (b_1, \dots, b_{n_B})$, $C = (c_1, \dots, c_{n_C})$ normalized to $\sum a_i = \sum b_j = \sum c_k = 1$, placed on the rays:
- $A$-steps: $(-a_i, -a_i)$ in $(x, y)$,
- $B$-steps: $(+b_j, 0)$ in $(x, y)$,
- $C$-steps: $(0, +c_k)$ in $(x, y)$.

We work in coordinates $(u, v) = (x + y, x - y)$ and refer to orientation in these coordinates:
- Every $B$-step has $(\Delta u, \Delta v) = (+b_j, +b_j)$ (rightward, slope $+1$).
- Every $C$-step has $(\Delta u, \Delta v) = (+c_k, -c_k)$ (rightward, slope $-1$).
- Every $A$-step has $(\Delta u, \Delta v) = (-2a_i, 0)$ (strictly leftward horizontal, constant height $v$).

Let $m = n_B + n_C = n - 3$. A residual cyclic order $\sigma \in \mathrm{Cyc}(B \cup C)$ has $m$ cyclic gaps $g_0, \dots, g_{m-1}$. Because $\sum B - \sum C = 0$, the transverse height $v(g)$ of each gap $g$ is well-defined up to an additive constant and is independent of where $A$-steps are inserted. Call $(B, C)$ **generic** if for every $\sigma \in \mathrm{Cyc}(B \cup C)$, the $m$ gap heights $v(g_0), \dots, v(g_{m-1})$ are pairwise distinct. Non-generic $(B, C)$ lie in the finite union of proper hyperplanes $\sum_{j \in S} b_j = \sum_{k \in T} c_k$ ($(S, T) \notin \{(\emptyset, \emptyset), (B, C)\}$) inside the product simplex $\Delta_{n_B - 1} \times \Delta_{n_C - 1}$.

For the generic proofs below also assume that distinct disjoint nonempty
subsets on any one ray have unequal sums and that no nonempty proper subset
of $A$ has the same sum as a nonempty proper subset of $B$ or $C$. These
remove finitely many additional proper hyperplanes in the product simplex.
They exclude the equalities in the unimodal count and rotation argument.

For a fixed residual cycle $\sigma$, let $k = k(\sigma) \in \{1, \dots, \min(n_B, n_C)\}$ be the number of maximal $B$-runs (= number of maximal $C$-runs). Then $\sigma$ has:
- $2k$ **transition gaps** ($k$ local maxima $B \to C$ and $k$ local minima $C \to B$), including the unique global maximum $g_{\max}$ and global minimum $g_{\min}$ (for generic weights),
- $m - 2k$ **interior gaps** ($n_B - k$ of type $B \to B$, and $n_C - k$ of type $C \to C$).

Define the fiberwise simple counts on $\sigma$:
- $S_1(\sigma)$: number of gaps $g$ where inserting all of $A$ as one run gives a simple walk (out of $m$; all $3! = 6$ internal $A$-orders are equivalent, so $q_1(\sigma) = S_1(\sigma)/m$).
- $S_2(\sigma)$: number of simple two-run placements summed over all $\binom{m}{2}$ gap pairs, all $3$ partitions of $A$ into sizes $\{2, 1\}$, and both assignments of the two runs to the gap pair (ignoring the $2!$ internal orders of the size-2 run; out of $3m(m - 1)$, so $q_2(\sigma) = S_2(\sigma)/(3m(m - 1))$).
- $S_3(\sigma)$: number of simple three-run placements summed over all $\binom{m}{3}$ gap triples and all $6$ permutations of $A$ (out of $m(m - 1)(m - 2)$, so $q_3(\sigma) = S_3(\sigma)/(m(m - 1)(m - 2))$).

With $b_r = \frac{2(m-r)}{m(m-1)}$, for generic weights $S_1(\sigma)=2$
and $q_1=b_1$. The single leftward run must be at a transverse extremum
by Theorem A. At either extremum the other chain is strictly monotone in
$u$ and meets the horizontal connector only at its endpoints. The weights
of the run classes are those in the [original reduction](007-merge-induction-and-run-balance.md#a-weaker-target-than-bounding-every-three-run-class), so the compensated inequality $(m - 2)(q_3 - b_3) \le 6(b_2 - q_2)$ is identically equivalent to
$$
\mathbb{E}_\sigma\bigl[m(m - 1)\Delta(\sigma)\bigr] \le 0,
\qquad
m(m - 1)\Delta(\sigma) := S_3(\sigma) + 2 S_2(\sigma) - 2(m - 2)(m + 3).
$$

**Transfer from generic weights to arbitrary positive lengths (including repeated/tied lengths).**
Fix any $s(A, B, C)$ with arbitrary positive lengths normalized to $\sum A = \sum B = \sum C = 1$. For any simple cyclic order $\pi$ of $s$, contracting each maximal same-ray run produces a simple polygon $P_{\mathrm{red}}(\pi)$ with no consecutive parallel edges. Since non-adjacent edges of $P_{\mathrm{red}}(\pi)$ have strictly positive separation and adjacent edges are non-parallel, there exists $\varepsilon_\pi > 0$ such that every perturbation $(A', B', C')$ within $\varepsilon_\pi$ in the product simplex keeps $P_{\mathrm{red}}(\pi)$ simple; expanding each same-ray run back into positive-length collinear steps preserves simplicity. Taking $\varepsilon = \min_{\pi\text{ simple}} \varepsilon_\pi > 0$ yields $p(s(A, B, C)) \le p(s(A', B', C'))$ and $q_3(s(A, B, C)) \le q_3(s(A', B', C'))$ on the $\varepsilon$-neighborhood. If there are no simple cycles, the upper bounds are immediate. Because generic $(A', B', C')$ are dense in the product simplex, any upper bound $p(s') \le 2/(n - 1)$ or $q_3(s') \le b_3$ proved for generic weights transfers immediately to all positive step lengths, including repeated lengths and transverse ties. *(Note: the compensated inequality $(m - 2)(q_3 - b_3) \le 6(b_2 - q_2)$ itself does not transfer term-by-term to ties because $q_1, q_2, q_3$ can each drop at ties; the transfer applies to the resulting total bound $p(s) \le 2/(n - 1)$ and to $q_3 \le b_3$.)*

## 2. Reproduction and $k(\sigma)$-Stratification of G8

Reproducing the G8 witness $A = (100, 101, 102)$, $B = (100, 103, 107)$, $C = (100, 105, 111)$ ($m = 6$, $b_1 = 1/3$, $b_2 = 4/15$, $b_3 = 1/5$) across all $120$ residual cycles $\sigma \in \mathrm{Cyc}(B \cup C)$ reveals the exact role of $k(\sigma)$:

| Stratum $k(\sigma)$ | Count | $\overline{q_1}$ | $\overline{q_2}$ | $\overline{q_3}$ | $\overline{\Delta(\sigma)}$ | Fibers with $\Delta(\sigma) > 0$ |
| :--- | ---: | :--- | :--- | :--- | ---: | ---: |
| $k = 1$ (unimodal) | $36$ | $1/3$ | $4/15$ | $53/270$ | $-0.01481$ | $14$ (max $+1/5$ on G8 fiber) |
| $k = 2$ | $72$ | $1/3$ | $7/81$ | $4/135$ | $-1.76296$ | $0$ (max $-19/15$) |
| $k = 3$ | $12$ | $1/3$ | $0$ | $0$ | $-2.40000$ | $0$ (all $-12/5$) |
| **Pooled** | **$120$** | **$1/3$** | **$89/675$** | **$23/300$** | **$-1.30222$** | **$14$** |

The G8 fiber $\sigma = (B_0, B_1, B_2, C_2, C_1, C_0)$ has $k = 1$, zero two-run deficit ($S_2 = 24 = 6(m - 2)$), and three-run surplus $+6$ ($S_3 = 30 > 24$), giving $(q_1, q_2, q_3) = (1/3, 4/15, 1/4)$. Every $k \ge 2$ fiber in G8 has a massive two-run deficit ($S_2 \le 12$ at $k = 2$, $S_2 = 0$ at $k = 3$).

## 3. Proved Structural Theorems (Generic Weights)

### Theorem A (Extremum Dichotomy and Parity Decomposition)

*Let $(A, B, C)$ be generic and $\sigma \in \mathrm{Cyc}(B \cup C)$ have $k = k(\sigma)$ maximal $B$-runs. In every simple walk $P$ on $\sigma$ with $r \ge 1$ separated $A$-runs:*
1. *(Extremum Dichotomy)* $P$ is counterclockwise (CCW) if and only if $g_{\max}$ receives an $A$-run and $g_{\min}$ does not; $P$ is clockwise (CW) if and only if $g_{\min}$ receives an $A$-run and $g_{\max}$ does not. In particular, **exactly one** of $\{g_{\max}, g_{\min}\}$ receives an $A$-run.
2. *(Turning-Number Parity)* If $t$ of the $r$ chosen gaps are transition gaps, then $t$ is **odd**.
3. Consequently:
   - For $r = 2$, the second gap must be one of the $m - 2k$ interior gaps.
   - For $r = 3$, the other two gaps $\{g_1, g_2\} \subset \mathrm{Gaps}(\sigma) \setminus \{g_{\max}, g_{\min}\}$ are either **Type I** (both interior: $\binom{m - 2k}{2}$ pairs) or **Type II** (both non-global transition gaps: $\binom{2k - 2}{2}$ pairs).

**Proof.**
(1) Since $A$-steps preserve $v$ and gap heights are distinct, the global maximum height $v_{\max}$ of $P$ is attained uniquely along the edge/vertex at $g_{\max}$, and the entire polygon lies in $\{v \le v_{\max}\}$. If $g_{\max}$ receives an $A$-run, the top boundary moves leftward ($\Delta u < 0$) with the interior below (to its left), so $P$ is CCW; otherwise $P$ passes through $g_{\max}$ moving rightward ($B$ then $C$, $\Delta u > 0$) with the interior below (to its right), so $P$ is CW. Symmetrically at $v_{\min}$ (interior above), $g_{\min}$ receives an $A$-run iff $P$ is CW. Hence CCW $\iff (g_{\max} \text{ used}, g_{\min} \text{ unused})$ and CW $\iff (g_{\min} \text{ used}, g_{\max} \text{ unused})$.

(2) Contracting maximal same-ray runs gives a simple three-ray polygon with $r_A + r_B + r_C$ edges, which is odd by turning-number parity (`006-intermediate-conjectures.md`, §4.1(3)). Inserting $r$ separated $A$-runs sets $r_A = r$ and increases $r_B + r_C$ from $2k$ by $1$ for each interior gap used ($r - t$ times), so $r_A + r_B + r_C = r + 2k + (r - t) \equiv t \pmod 2$. Thus $t$ is odd. (3) follows immediately since $g_{\max}$ and $g_{\min}$ are transition gaps. $\square$

---

### Theorem B (Sharp Fiberwise Two-Run Bound and Global Deficit)

*For every generic $\sigma \in \mathrm{Cyc}(B \cup C)$ with $k = k(\sigma)$ maximal $B$-runs,*
$$
S_2(\sigma) \le 6\bigl(m - 2k(\sigma)\bigr),
\qquad
q_2(\sigma) \le \frac{2\bigl(m - 2k(\sigma)\bigr)}{m(m - 1)},
$$
*with equality whenever $k(\sigma) = 1$. Averaging over $\sigma \in \mathrm{Cyc}(B \cup C)$ gives*
$$
6(b_2 - q_2) \ge \frac{24(n_B - 1)(n_C - 1)}{m(m - 1)^2}.
$$

**Proof.**
Fix an interior gap $g$ of $\sigma$ at height $h = v(g) \in (v_{\min}, v_{\max})$ and a split $\{\alpha, \beta\}$ of $A$ ($\alpha + \beta = 1$). Starting from $g$, arrange that $g_{\max}$ precedes $g_{\min}$.
If needed, reverse traversal and reflect $u\mapsto -u$ as in Theorem C.
This keeps the heights, insertion lengths, and orientation labels, and
reverses the residual order. By Theorem A, only $4$ placements use $g$: $P_1 = (g_{\max} \leftarrow \alpha, g \leftarrow \beta)$, $P_2 = (g_{\max} \leftarrow \beta, g \leftarrow \alpha)$, $P_3 = (g_{\min} \leftarrow \alpha, g \leftarrow \beta)$, and $P_4 = (g_{\min} \leftarrow \beta, g \leftarrow \alpha)$. We show $P_1$ and $P_4$ cannot both be simple (by symmetry, neither can $P_2$ and $P_3$).

Let $t_{\mathrm{first}}$ be the first point on the forward arc $(g_{\max}, g_{\min})$ of $\sigma$ where $v(t_{\mathrm{first}}) = h$ (exists by IVT and lies in the interior of a $C$-step since gap heights are distinct). Place the left endpoint of $H_g$ (start of the step leaving $g$) at $(0, h)$ in both $P_1$ and $P_4$, so $H_g^{(1)} = [0, 2\beta] \times \{h\}$ and $H_g^{(4)} = [0, 2\alpha] \times \{h\}$. Let $L := W(g \to g_{\max}) + W(g_{\max} \to t_{\mathrm{first}})$ be the $u$-length of the forward arc of $\sigma$ from $g$ through $g_{\max}$ to $t_{\mathrm{first}}$.
- In $P_1$ (CCW): the forward arc from $t_{\mathrm{first}}$ to $g$ contains no $A$-runs, so $u$ increases strictly from $u_1(t_{\mathrm{first}}) = L - 2\alpha$ to $2\beta$. Since $t_{\mathrm{first}} \notin H_g^{(1)} = [0, 2\beta] \times \{h\}$, we must have $u_1(t_{\mathrm{first}}) < 0$, i.e., $L < 2\alpha$.
- In $P_4$ (CW): the forward arc from $g$ to $t_{\mathrm{first}}$ contains no $A$-runs, so $u$ increases strictly from $0$ to $u_4(t_{\mathrm{first}}) = L$. Since $t_{\mathrm{first}} \notin H_g^{(4)} = [0, 2\alpha] \times \{h\}$, we must have $u_4(t_{\mathrm{first}}) > 2\alpha$, i.e., $L > 2\alpha$.

Thus $P_1$ and $P_4$ are mutually exclusive. Summing at most $2$ simple walks per split across $3$ splits and $m - 2k$ interior gaps gives $S_2(\sigma) \le 6(m - 2k)$. When $k = 1$, $L = 2(v_{\max} - h)$ and $P_1$ is simple iff $L < 2\alpha$, $P_4$ iff $L > 2\alpha$, so equality holds. Finally, $k(\sigma) = \sum_{i=1}^m \mathbf{1}_{\sigma_i \in B, \sigma_{i+1} \in C}$ has expectation $\mathbb{E}[k] = \frac{n_B n_C}{m - 1}$, so $\mathbb{E}[k - 1] = \frac{(n_B - 1)(n_C - 1)}{m - 1}$ and $6(b_2 - q_2) = \frac{2}{m(m-1)}\mathbb{E}[6(m - 2) - S_2(\sigma)] \ge \frac{24}{m(m-1)}\mathbb{E}[k - 1]$. $\square$

---

### Theorem C (Universal `swap01` Bijection and Fiberwise Three-Run Bound)

*Let $(A, B, C)$ be generic, $\sigma \in \mathrm{Cyc}(B \cup C)$ have $k = k(\sigma)$ maximal $B$-runs, and $\{g_1, g_2\} \subset \mathrm{Gaps}(\sigma) \setminus \{g_{\max}, g_{\min}\}$ be any parity-valid pair (Type I or Type II) ordered so that $h_1 = v(g_1) < h_2 = v(g_2)$. For every permutation $(x, y, z)$ of $(a_1, a_2, a_3)$, the CCW walk*
$$
P_{\mathrm{CCW}} = (g_{\max} \leftarrow x,\; g_1 \leftarrow y,\; g_2 \leftarrow z)
$$
*and the CW walk*
$$
P_{\mathrm{CW}} = (g_{\min} \leftarrow y,\; g_1 \leftarrow x,\; g_2 \leftarrow z)
$$
*cannot both be simple. Consequently, at most $6$ of the $12$ three-run walks on $\{g_1, g_2\}$ are simple, and*
$$
S_3(\sigma) \le 6\left[\binom{m - 2k(\sigma)}{2} + \binom{2k(\sigma) - 2}{2}\right].
$$

**Proof.**
**Reduction to Order 1.** Along $\sigma$ starting forward from $g_1$, either $g_{\max}$ precedes $g_{\min}$ (**Order 1**) or $g_{\min}$ precedes $g_{\max}$ (**Order 2**). Applying the reflection $(x, y) \mapsto (-y, -x)$ (i.e., $(u, v) \mapsto (-u, v)$) while reversing the cyclic order of the walk preserves $A$-steps, swaps $B \leftrightarrow C$, preserves $v$ identically (keeping $g_{\max}, g_{\min}$ and $h_1 < h_2$ unchanged), preserves CCW/CW orientation, and reverses $\sigma$, reducing Order 2 bijectively to Order 1.

Assume Order 1. Let $p^*$ be the **first** point on the forward arc $(g_{\max}, g_{\min})$ of $\sigma$ with $v(p^*) = h_1$. Since gap heights are distinct, $p^*$ lies strictly in the interior of a $C$-edge, so $p^* \notin \{g_{\max}, g_{\min}, g_1, g_2\}$ and $v > h_1$ on $[g_{\max}, p^*)$. Place the left endpoint of $H_1$ at $(0, h_1)$ in both $P_{\mathrm{CCW}}$ and $P_{\mathrm{CW}}$, so $H_1^{\mathrm{CCW}} = [0, 2y] \times \{h_1\}$ and $H_1^{\mathrm{CW}} = [0, 2x] \times \{h_1\}$. Along the forward arc $(g_1, p^*)$ of $\sigma$, we pass $g_{\max}$ once and do not pass $g_{\min}$, while $g_2$ contributes the identical $-2z \cdot \mathbf{1}_{g_2 \in (g_1, p^*)}$ shift to both walks. Therefore:
$$
u_{\mathrm{CW}}(p^*) = u_{\mathrm{CCW}}(p^*) + 2x.
$$
We show that $P_{\mathrm{CCW}}$ simple $\implies u_{\mathrm{CCW}}(p^*) < 0$ (**Claim A**) and $P_{\mathrm{CW}}$ simple $\implies u_{\mathrm{CW}}(p^*) > 2x$ (**Claim B**), which contradict each other.

- **Case 1: $g_2 \in (g_1, p^*)$.**
  - *Claim A*: The forward arc $(p^*, g_1)$ has no $A$-runs in $P_{\mathrm{CCW}}$, so $u$ increases strictly from $u_{\mathrm{CCW}}(p^*)$ to $2y$. Since $p^* \notin H_1^{\mathrm{CCW}} = [0, 2y] \times \{h_1\}$, we get $u_{\mathrm{CCW}}(p^*) < 0$.
  - *Claim B*: Suppose for contradiction $P_{\mathrm{CW}}$ is simple and $u_{\mathrm{CW}}(p^*) < 0$. On $[g_1, p^*]$, the only $A$-run of $P_{\mathrm{CW}}$ is $H_2^{\mathrm{CW}}$ at $g_2$: $\alpha_1 = [g_1, g_2]$ increases strictly in $u$ from $(0, h_1)$ to $(W_1, h_2)$ ($W_1 > 0$), $H_2^{\mathrm{CW}} = [W_1 - 2z, W_1] \times \{h_2\}$, and $\alpha_2 = [g_2, p^*]$ increases strictly in $u$ from $(W_1 - 2z, h_2)$ to $(u_{\mathrm{CW}}(p^*), h_1)$, so $W_1 - 2z < u_{\mathrm{CW}}(p^*) < 0 < W_1$. Since $g_{\max} \in (g_1, p^*) \setminus \{g_2\}$:
    - If $g_{\max} \in \alpha_1$: since $h_1 < h_2 < v_{\max}$, by IVT there is $q \in (g_1, g_{\max})$ with $v(q) = h_2$ and $0 < u(q) < W_1$, whence $q \in (W_1 - 2z, W_1) \times \{h_2\} = H_2^{\mathrm{CW}}$, contradiction.
    - If $g_{\max} \in \alpha_2$: since $v_{\max} > h_2 > h_1$, by IVT there is $r \in (g_{\max}, p^*)$ with $v(r) = h_2$ and $W_1 - 2z < u(r) < u_{\mathrm{CW}}(p^*) < 0 < W_1$, whence $r \in H_2^{\mathrm{CW}}$, contradiction.
    Thus $u_{\mathrm{CW}}(p^*) > 2x$.

- **Case 2: $g_2 \in (p^*, g_1)$.**
  - *Claim B*: The forward arc $(g_1, p^*)$ has no $A$-runs in $P_{\mathrm{CW}}$, so $u$ increases strictly from $0$ to $u_{\mathrm{CW}}(p^*)$. Since $p^* \notin H_1^{\mathrm{CW}} = [0, 2x] \times \{h_1\}$, we get $u_{\mathrm{CW}}(p^*) > 2x$.
  - *Claim A*: Suppose for contradiction $P_{\mathrm{CCW}}$ is simple and $u_{\mathrm{CCW}}(p^*) > 2y$. In $P_{\mathrm{CCW}}$:
    - $\gamma_2 = [g_{\max}, p^*]$ is an unbroken $B,C$-chain in $\{v \ge h_1\}$ ending at $(u_{\mathrm{CCW}}(p^*), h_1)$.
    - $[p^*, g_1]$ has only one $A$-run $H_2^{\mathrm{CCW}} = [u_2 - 2z, u_2] \times \{h_2\}$ at $g_2$, with $\beta_1 = [p^*, g_2]$ increasing in $u$ from $u_{\mathrm{CCW}}(p^*)$ to $u_2$ (so $u_2 > u_{\mathrm{CCW}}(p^*) > 2y$) and $\beta_2 = [g_2, g_1]$ increasing in $u$ from $u_2 - 2z$ to $2y$ (so $u_2 - 2z < 2y$).
    Let $s_2 \in \gamma_2$ be the **last** point of $\gamma_2$ with $v(s_2) = h_2$. Since $u(s_2) < u_{\mathrm{CCW}}(p^*) < u_2$ and $s_2 \notin H_2^{\mathrm{CCW}}$, we have $u(s_2) < u_2 - 2z$. The sub-arc $\tilde{\gamma}_2 = [s_2, p^*]$ is the graph of a continuous function $f_1 : [u(s_2), u_{\mathrm{CCW}}(p^*)] \to [h_1, h_2]$ with $f_1(u) \in (h_1, h_2)$ on $(u(s_2), u_{\mathrm{CCW}}(p^*))$.
    Let $t_2 \in \beta_2$ be the **last** point of $\beta_2$ with $v(t_2) = h_2$, and $t_1 \in [t_2, g_1]$ be the **first** point after $t_2$ with $v(t_1) = h_1$. Then $\tilde{\beta}_2 = [t_2, t_1]$ is the graph of a continuous function $f_2 : [u(t_2), u(t_1)] \to [h_1, h_2]$ with $f_2(u(t_2)) = h_2$ and $f_2(u(t_1)) = h_1$. Since $u(s_2) < u_2 - 2z \le u(t_2) < u(t_1) \le 2y < u_{\mathrm{CCW}}(p^*)$, the domain $[u(t_2), u(t_1)]$ lies strictly inside $(u(s_2), u_{\mathrm{CCW}}(p^*))$. Thus $g(u) := f_1(u) - f_2(u)$ satisfies $g(u(t_2)) = f_1(u(t_2)) - h_2 < 0$ and $g(u(t_1)) = f_1(u(t_1)) - h_1 > 0$. By 1D IVT, $f_1(u^*) = f_2(u^*)$ for some $u^* \in (u(t_2), u(t_1))$, so $\tilde{\gamma}_2$ and $\tilde{\beta}_2$ intersect, contradiction. Thus $u_{\mathrm{CCW}}(p^*) < 0$.

Since $(x, y, z) \mapsto (y, x, z)$ is a bijection between the $6$ CCW and $6$ CW permutations, at most $6$ of the $12$ walks are simple. Summing over all $\binom{m - 2k}{2} + \binom{2k - 2}{2}$ parity-valid pairs gives the claimed bound on $S_3(\sigma)$. $\square$

---

### Theorem D (Exact Unimodal $k = 1$ Formula and Same-Ray Rotation Identity)

*Let $(A, B, C)$ be generic and $\sigma$ be a $k = 1$ residual cycle (with $v(g_{\min}) = 0$, $v(g_{\max}) = 1$). For any two interior gaps $\{g_1, g_2\}$ with heights $0 < h_{\min} < h_{\max} < 1$, the number of simple three-run walks out of $12$ is identically*
$$
F(h_{\min}, 1 - h_{\max}) = \sum_{i \ne j}\Bigl(\mathbf{1}_{a_j < h_{\min},\; a_i > 1 - h_{\max}} + \mathbf{1}_{a_j < 1 - h_{\max},\; a_i > h_{\min}}\Bigr) \le 6.
$$
*Moreover, for any pair of same-ray interior gaps (`(BB, BB)` or `(CC, CC)`), averaging over the $3$ cyclic rotations of the $3$ nonempty sub-blocks cut by $\{g_1, g_2\}$ yields **identically $4$**. Consequently,*
$$
\mathbb{E}_{\sigma \mid k = 1}\bigl[S_3(\sigma)\bigr] \le 2(m - 2)(m - 3) + 2(n_B - 1)(n_C - 1).
$$

**Proof.**
For a placement using $g_{\max}$ with weight $x$, root the walk at
$g_{\min}$ with $u=0$. At any height $v\in(0,1)$ off the insertion heights,
the rising and falling chains each have one point. Their $u$-coordinates
are $v-2R(v)$ and $-v+2D(v)$ respectively, where $R(v)$ and $D(v)$ sum
the inserted weights strictly below $v$ on the rising and falling
chains. The first expression follows by following the rising chain
forward, and the second by following the falling chain backward from
$g_{\min}$. Their difference is $2(v-R(v)-D(v))$ and is positive near
$0$ and $1$. At an insertion height only one chain has a horizontal
segment. The other chain misses that segment on the required side
exactly when the differences before and after the jump are both positive.
A zero or a sign change would produce a contact on an ordinary chain
segment or on the horizontal segment. The chains are individually
simple by monotonicity in height, with a single horizontal piece at each
used height. The maximum connector joins just the two top endpoints.

Consequently, with weights $y,z$ at $h_{\min},h_{\max}$, simplicity
is equivalent to $y<h_{\min}$ and $y+z<h_{\max}$, or
$y<h_{\min}$ and $x>1-h_{\max}$. The same argument with one interior
insertion proves the unimodal test used in Theorem B. Reflecting
$v\mapsto 1-v$ exchanges the roles of $h_{\min}$ and $1-h_{\max}$
for the opposite orientation, giving the two summands in $F$.

For a same-ray pair on $B$, the $3$ sub-blocks have sums $(x_1, x_2, x_3)$ with $x_1 + x_2 + x_3 = 1 = a_1 + a_2 + a_3$. Averaging $F$ over the $3$ cyclic rotations of $(x_1, x_2, x_3)$ yields $\frac{1}{3}\sum_{i \ne j}\sum_{p \ne q} \mathbf{1}_{a_j < x_p,\; a_i > x_q}$. Sorting $a_1 < a_2 < a_3$ and $x_1 < x_2 < x_3$, equality of sums forbids $a_r > x_r$ for all $r$ and $a_r < x_r$ for all $r$, leaving exactly $10$ feasible interleavings out of $\binom{6}{3} = 20$. For completeness, let $c_i$ be the number of $x$'s below $a_i$, in
increasing order of the $a_i$. The ten interleavings that pass the
coordinatewise test have
\[
(c_1,c_2,c_3)\in
\{(0,0,3),(0,1,3),(0,2,2),(0,2,3),(0,3,3),
(1,1,1),(1,1,2),(1,1,3),(1,2,2),(2,2,2)\}.
\]
For a fixed $i\ne j$ the number of ways to choose $p\ne q$ is
$(3-c_j)c_i-\max(0,c_i-c_j)$, since the subtracted labels lie strictly
between $a_j$ and $a_i$. Summing over the six ordered index pairs gives
$12$ for each listed triple, hence average $4$. Since `(BB, BB)` and `(CC, CC)` average to $4$ and the $(n_B - 1)(n_C - 1)$ mixed `(BB, CC)` pairs are each $\le 6$, we obtain $\mathbb{E}_{\sigma \mid k = 1}[S_3(\sigma)] \le 4\binom{m - 2}{2} + 2(n_B - 1)(n_C - 1) = 2(m - 2)(m - 3) + 2(n_B - 1)(n_C - 1)$. $\square$

---

### Theorem E (Proved All-Length Subcase of `MainConjecture` and `SEP-3Ray`)

*For every zero-sum three-ray step list $s = s(A, B, C)$ with $|A| = 3$, $|B| = n_B$, $|C| = n_C$, and arbitrary positive step lengths (including repeated lengths and transverse ties):*
1. *If $3 \le n_B \le n_C \le 7n_B - 2$ (equivalently $n_B, n_C \ge 3$ and $\max(n_B, n_C) \le 7\min(n_B, n_C) - 2$), then*
   $$p(s) \le \frac{2}{n - 1}.$$
   *In particular, this settles all balanced triples $(3, d, d)$ ($d \ge 3$) and all $(3, 3, n_C)$ with $3 \le n_C \le 19$ ($9 \le n \le 25$).*
2. *If $3 \le n_B \le n_C \le 7n_B - 6$, then `SEP-3Ray` at $r = 3$ holds: $q_3(s) \le \frac{2(m - 3)}{m(m - 1)}$.*

**Proof.**
By the openness transfer (§1), it suffices to prove the bounds for generic weights. Let $m = n_B + n_C$ and $t = n_B n_C$. For a uniform residual cycle $\sigma \in \mathrm{Cyc}(B \cup C)$, the run count $k = \sum_{i=1}^m I_i$ ($I_i = \mathbf{1}_{\sigma_i \in B, \sigma_{i+1} \in C}$) has exact moments
$$
\mathbb{E}[k] = \frac{t}{m - 1},
\qquad
\mathbb{E}[k(k - 1)] = \frac{n_B(n_B - 1)n_C(n_C - 1)}{(m - 1)(m - 2)} = \frac{t(t - m + 1)}{(m - 1)(m - 2)}.
$$
For the first moment the probability of a prescribed ordered $B,C$
adjacency in a rooted cyclic word is $t/[m(m-1)]$. In the second factorial
moment two positions sharing a label cannot both contribute. There are
$m(m-3)$ ordered selections of disjoint adjacency positions, each with
probability $a(a-1)b(b-1)/[m(m-1)(m-2)(m-3)]$, where $a=n_B$ and $b=n_C$.
By Theorems B and C, for every generic $\sigma$:
$$
S_3(\sigma) + 2 S_2(\sigma) - 2(m - 2)(m + 3) \le (m^2 + 7m + 30) - 12(m + 4)k + 24 k^2.
$$
Taking expectations and multiplying by $(m - 1)(m - 2) > 0$ gives the convex quadratic in $t$:
$$
Q(m, t) := 24 t^2 - 12(m^2 + 2m - 6) t + (m - 1)(m - 2)(m^2 + 7m + 30).
$$
Since $Q(m, t)$ is convex in $t$ and $t \le m^2 / 4$, we check both endpoints:
- At $t = m^2 / 4$: $Q(m, m^2/4) = -\frac{1}{2}(m - 2)^2(m^2 + 8m - 30) < 0$ for all $m \ge 6$.
- If $6 \le m \le 21$, then $n_B \ge 3$ implies $t \ge 3(m - 3)$, and direct evaluation confirms $Q(m, 3(m - 3)) \le -432 < 0$ for all $6 \le m \le 21$.
- If $m \ge 21$ and $n_C \le 7n_B - 3$, then $n_B \ge \frac{m + 3}{8}$, so $t \ge t_0(m) := \frac{(m + 3)(7m - 3)}{64}$. Setting $m = v + 21$ ($v \ge 0$),
  $$512\, Q(v + 21, t_0(v + 21)) = -13 v^4 - 1360 v^3 - 43616 v^2 - 541952 v - 2187264 < 0.$$
Hence $Q(m, t) < 0$ for all $3 \le n_B \le n_C \le 7n_B - 3$. The same convexity check with $n_C = 7n_B - 2$ holds for all $n_B \ge 4$ (at $n_B = a + 4, a \ge 0$: $Q = -104 a^4 - 1504 a^3 - 7144 a^2 - 12560 a - 5328 < 0$). For the single remaining boundary pair $(n_B, n_C) = (3, 19)$ ($m = 22$), subtracting the $k = 1$ improvement from Theorem D reduces $\mathbb{E}[m(m - 1)\Delta(\sigma)]$ below $0$. Among the $\binom m{n_B}$ binary words in rooted slots, exactly $m$ place all the $B$ labels in one cyclic interval. Thus $\Pr(k=1)=m/\binom m{n_B}$. At $(3,19)$ the original bound is $124/35$ and the subtraction is $\Pr(k=1)((n_B-1)(n_B-2)+(n_C-1)(n_C-2))=22/5$.

For (2), Theorem C alone yields $Q_{\mathrm{sep}}(m, t) = 24 t^2 - 12(m^2 - 2) t + (m - 1)(m - 2)(m^2 + 7m + 6)$, which is negative at $t = m^2/4$, negative at $t = 3(m - 3)$ for $6 \le m \le 18$, and satisfies $512\, Q_{\mathrm{sep}}(v + 18, \frac{(v+24)(7v+120)}{64}) = -13 v^4 - 832 v^3 - 19136 v^2 - 186368 v - 638976 < 0$ for all $v \ge 0$. $\square$

---

### Theorem F (Conditional reduction to larger-ray interior pairs)

Write $a=n_B\le b=n_C$. Suppose that for each list in a specified population
range the average count on $(CC,CC)$ pairs is at most $4$, over all pairs
and residual cycles. Here a cycle is weighted proportionally to its number
$\binom{b-k}{2}$ of such pairs. At every such $(a,b)$ with $b\ge7a-5$,
this implies $q_3<b_3$ for generic lengths and hence $q_3\le b_3$ for all
positive lengths. The exact total bound follows at those populations by
Theorem B and the transfer in Section 1.

Indeed, this assumption lowers the bound in Theorem C on the mean of
$S_3$ by $\mathbb E[(b-k)(b-k-1)]$. Write $D=(m-1)(m-2)$ and $t=ab$.
Subtracting this contribution in the numerator of the separated-run estimate
gives
\[
N=Q_{\mathrm{sep}}(m,t)-D b(b-1)+(2b-1)t(m-2)-t(t-1),
\]
using $\mathbb E[k^2]=t(t-1)/D$. Substitute $a=3+u$,
$b=7a-5+v$, with $u,v\ge0$. Grouped by powers of $v$, this is
\[
\begin{aligned}
N={}&-48888-93382u-66729u^2-21140u^3-2505u^4\\
 &-(10100+14498u+6924u^2+1100u^3)v\\
 &-(696+672u+162u^2)v^2-(16+8u)v^3<0.
\end{aligned}
\]
Thus the pooled test for $b>7a-2$ would finish the total exact bound. For
the separated three-run bound on the entire slice, the pooled test for
$b\ge7a-5$ would suffice, together with Theorem E. This reduction only
requires improvement for pairs on the larger ray.

## 4. Graveyard of Falsified Intermediate Claims (C1–C7)

All counterexamples below are reproduced with exact integer/rational arithmetic in `notes/scripts/compensated-three-run-count/verify_compensated_three_run.py`:

| ID | Falsified Intermediate Claim | Exact Counterexample | Exact Violation | Lesson |
| :--- | :--- | :--- | :--- | :--- |
| **C1** | $\mathbb{E}[q_3 \mid k = 1] \le b_3$ | $(3,3,3)$: $A=[5,14,148], B=[56,41,9758], C=[110,1055,6]$ | $\mathbb{E}[q_3 \mid k=1] = 19/90 > 1/5$ | Mixed `(BB, CC)` pairs on $k = 1$ can exceed $4$; compensation across $k \ge 2$ is still needed. |
| **C2** | Single-fiber $\Delta(\sigma) \le 0$ for all $k \ge 2$ | $(3,3,14)$ ($m=17$, $k=2$): $A=[330,335,335], B=[500,499,1], C=[1..13, 909]$ | $S_2 = 78$, $S_3 = 474$, $m(m-1)\Delta = +30 > 0$ | Even at $k = 2$, a single residual fiber can violate the compensated bound for large $m$. |
| **C3** | Global-valley width bound $2y < L_{\mathrm{val}}(h_1)$ for CCW 3-run walks | $(3,6,4)$: $A=[750,200,50], B=[100,81,81,81,19,638], C=[91,79,78,752]$ | $L_{\mathrm{val}}(95) = 190 \le 400 = 2y$, yet CCW is simple | A wide shallow valley can host $H_1$ while $g_{\min}$ sits in a narrow deep valley; Theorem C avoids $L_{\mathrm{val}}$ via direct $u$-coordinate IVT. |
| **C4** | Fixed $C$-split `(CC, CC)` average $\le 4$ at $k = 2$ | $(3,3,5)$, split $(4,1)$: $A=[331,330,330], B=[500,499,1], C=[8,1,5,7,900]$ | Split $(4,1)$ avg $= 22/5 = 4.4 > 4$ | Pooling across all $k = 2$ $C$-splits restores $4.000000$ ($(4.4 + 3.6)/2 = 4$). |
| **C5** | Unanchored 3-arc rotation sum $\le 12$ | $(3,3,5)$: $A=[9056,3012,327], B=[2,5955,404], C=[821,448,34,15,30]$ | Orbit counts $[4, 6, 4]$, sum $= 14 > 12$ | Anchoring at a tiny $B$-block lets a giant $B$-block move with `arc1`. |
| **C6** | Heaviest-$B$-block (`B_heavy`) 3-arc rotation sum $\le 12$ | $K = 50$ nearly equal $B$-blocks, $A=[9056,3012,327]$ | Orbit counts $[4, 6, 4]$, sum $= 14 > 12$ | Holds on $9{,}493$ random orbits at $k \le 5$, but fails when $B_{\mathrm{heavy}} < A_{\min}$. |
| **C7** | $(k + 2)$-orbit cyclic rotation of $C$-blocks around fixed $B$-blocks and gap markers | $(3,3,5)$: $A=[456,32,1365], B=[8581,10,45], C=[8,3,192,49,54]$ | Orbit sum $22/5 = 4.4 > 4$ | Rotating $C$-blocks past tiny $B$-blocks over-weights arcs between tiny $B$'s. |


The bundled script reproduces the G8 stratification, the interleaving
counts, five exact tied or nearly tied cases, and C1–C7. Its fixed-seed
test checked 1,936 eligible gap pairs at $(n_B,n_C)=(4,4)$ with no
violations of Theorem C. The wider searches described in the original
handoff were not bundled.
