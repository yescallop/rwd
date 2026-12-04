Status: REVIEW (Gemini 4 Neon, independently audited). The $k=2$ bound and the transition lemmas are PROVED-INFORMAL. The original forward-return relaxation fails, and the extended relaxation remains open.

# Homotopy Transitions of the Forward-Return Orbit Sum

- **Baseline commit**: `1f730e959835393f7f172f3c72bc2bbb55465a73`
- **Context**: Continues the audited [pooled count beyond three runs](013-pooled-count-beyond-three-runs.md), which reduced the depth-three three-ray slice of `Rwd.MainConjecture` to bounding $\sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CCW}}(\sigma) \le 2|\mathcal{O}(B, C)| = 6\binom{k+2}{3}$ on fixed-cyclic-order orbits $\mathcal{O}(B, C)$ of size $k\binom{k+2}{2} = 3\binom{k+2}{3}$, and proposed the 1D forward-return relaxation $N_{\mathrm{fwd}}(\sigma) = \#\{(x, y, z) \in \mathrm{Perm}(A) : x > C_1(\sigma),\; y < C_2^{\mathrm{fwd}}(\sigma),\; z < C_3^{\mathrm{fwd}}(\sigma)\}$.
- **Main outcomes**:
  1. **Complete proof at $k = 2$ (Theorem 1)**: $\sum_{\sigma \in \mathcal{O}(B, C)} N_{\mathrm{fwd}}(\sigma) \le 24$ holds for all generic $(A, B, C)$ (hence $M_2 \le 4$ for all positive weights), via an exact partition of $\mathcal{O}(B, C)$ into four disjoint triples $\mathcal{T}_0 \sqcup \dots \sqcup \mathcal{T}_3$ and an explicit collision-free injection paying for all positive homotopy jumps using already-created deficits.
  2. **All-$k$ $r = 1$ invariance of $N_{\mathrm{fwd}}$ (Theorem 2)**: At every transverse-height equality $B(S) = C(T)$ with $|T| - |S| = 1$, $\Delta N_{\mathrm{fwd}}(\sigma) = 0$ on every cycle $\sigma \in \mathcal{O}(B, C)$.
  3. **Exact falsification of $N_{\mathrm{fwd}} \le 2|\mathcal{O}|$ for all $k \ge 3$ (Theorem 3)**: The first-crossing homotopy mechanism exposes exact generic counterexamples at $k = 3$ ($62/60$), $k = 4$ ($124/120$), and $k = 5$ ($214/210$). On every witness, the **true simple counts stay strictly below target** (CCW $= 56/60, 116/120, 190/210$; full pooled means $M_3 = 16/5 = 3.2$, $M_4 = 52/15 = 3.4667$).
  4. **Repaired 1D relaxation $N_{\mathrm{ext}}$ and all-$k$ $r = 0$ monotonicity (Theorems 4–5)**: Adding the missing 1D necessary condition $x > C_1^{\mathrm{ext}}(\sigma)$ (tracking the first return of $\gamma_3$ to $v(g_1)$ when $v(g_2) < v(g_1)$) yields a strictly tighter proved upper bound $c_{\mathrm{CCW}}(\sigma) \le N_{\mathrm{ext}}(\sigma)$ that eliminates every $r = 0$ positive jump ($\Delta N_{\mathrm{ext}}(\sigma) \le 0$ on every cycle at every $r = 0$ crossing for all $k \ge 2$) and survives all adversarial searches at $k = 3, 4, 5$.
- **Reproduction**: Run `python3 notes/scripts/forward-return-orbit-transitions/verify_orbit_transitions.py` (requires Python 3 and GCC).

---

## 1. Homotopy Setup and Hyperplane Classification

Fix generic positive weights $A = (a_1, a_2, a_3)$ and $C = (c_0, \dots, c_{k+1})$ with $\sum A = \sum C = 1$ and fixed cyclic orders $B = (b_0, \dots, b_{k-1})$, $C = (c_0, \dots, c_{k+1})$. Relabel cyclically so $b_0^* = \max_j b_j^*$, and consider the **radial homotopy**
$$
B(t) = \bigl(1 - t(1 - b_0^*),\; t b_1^*,\; \dots,\; t b_{k-1}^*\bigr), \qquad t \in (0, 1].
$$
For $t > 0$ sufficiently small, $\max_{j \ge 1} b_j(t) < \min_i c_i$, so by Theorem 3 of `013-pooled-count-beyond-three-runs.md`,
$$
S_k(B(t)) := \sum_{\sigma \in \mathcal{O}(B(t), C)} N_{\mathrm{fwd}}(\sigma) = 6\binom{k+2}{3}.
$$
The counts are constant between height equalities. Write a wall as
$B(S)=C(T)$ using the arc excluding $b_0$, and put $r=|T|-|S|$.
The relevant equalities are between two local maxima, between an empty
gap and a local maximum, or between the two empty gaps. From a $B\to C$
maximum to another such maximum, $r$ counts the empty gaps of the arc,
so $r\in\{0,1,2\}$. A first-return wall compares an empty gap with a
later maximum before the next empty gap, so the forward arc has $r=0$
and its complement has $r=2$. A wall comparing the two empty gaps has
$r=1$ in either direction. Walls at other pairs of gaps do not affect
these tests. We consider generic crossings, where a wall can affect
multiple cycles but unrelated height equations do not coincide.

---

## 2. Exact $r = 1$ Invariance of $N_{\mathrm{fwd}}$ for All $k \ge 2$

### Theorem 2 (Exact $r = 1$ Invariance of $N_{\mathrm{fwd}}$)
*For every $k \ge 2$ and every generic crossing of a transverse-height hyperplane $B(S) = C(T)$ with $|T| - |S| = 1$ ($r = 1$), **every individual cycle** $\sigma \in \mathcal{O}(B, C)$ satisfies $\Delta N_{\mathrm{fwd}}(\sigma) = 0$.*

**Proof.**
Let $W$ be a contiguous sub-arc of $\sigma$ with $B$-steps $S$ and $C$-steps $T$ ($|T| = |S| + 1$), starting at gap $M_1$ and ending at gap $M_2$.

First, a first-return cutoff $C_2^{\mathrm{fwd}}$ or $C_3^{\mathrm{fwd}}$ can change only when the height of an empty $C \to C$ gap ($g_1$ or $g_2$) equals the height of a $B \to C$ local maximum inside $\gamma_2$ or $\gamma_3$. Because no empty gap lies strictly inside $\gamma_2$ or $\gamma_3$, the sub-arc between that $C \to C$ gap and that $B \to C$ gap is strictly alternating ($|T| = |S|$, $r = 0$, or its complement with $r = 2$). At equality of the two empty heights no first return can enter or leave through the terminal empty gap, which is approached along a descending $C$-step. Hence no first-return cutoff changes at an $r=1$ wall while the global maximum stays fixed.

Therefore $N_{\mathrm{fwd}}(\sigma)$ can change only if $M_1$ and $M_2$ are tied for the global maximum $g_{\max}$ (so $M_1, M_2$ are both $B \to C$ transitions). In this case the peak-to-peak arc $W$ and its complement each contain one empty gap. Split $W$ at $g_{\mathrm{in}}$ into $\alpha_1$ ($C$-sum $u_1$) and $\alpha_2$ ($C$-sum $u_2$), and split $W^c$ at $g_{\mathrm{out}}$ into $\beta_1$ ($C$-sum $w_1$) and $\beta_2$ ($C$-sum $w_2$), so $u_1 + u_2 + w_1 + w_2 = 1$. Let $u_2^* \le u_2$ be the first-return $C$-sum of $\alpha_2$ to $v(g_{\mathrm{in}})$ (finite since $v(M_2) \approx v(M_1) > v(g_{\mathrm{in}})$), and $w_2^* \le w_2$ be the first-return $C$-sum of $\beta_2$ to $v(g_{\mathrm{out}})$ (finite since $v(M_1) > v(g_{\mathrm{out}})$).
- Before crossing ($g_{\max} = M_1$): $(C_1, C_2^{\mathrm{fwd}}, C_3^{\mathrm{fwd}}) = (u_1, u_2^*, w_2^*)$.
- After crossing ($g_{\max} = M_2$): $(C_1', C_2'^{\mathrm{fwd}}, C_3'^{\mathrm{fwd}}) = (w_1, w_2^*, u_2^*)$.

Swapping $y \leftrightarrow z$ maps $\{y < u_2^*,\; z < w_2^*\}$ bijectively onto $\{y < w_2^*,\; z < u_2^*\}$. Moreover, whenever $y < u_2^* \le u_2$ and $z < w_2^* \le w_2$, we automatically have
$$
x = 1 - y - z > 1 - u_2 - w_2 = u_1 + w_1 > \max(u_1, w_1),
$$
so both $x > u_1$ and $x > w_1$ hold automatically. Thus $\Delta N_{\mathrm{fwd}}(\sigma) = 0$. $\square$

---

## 3. Complete Proof of the $k = 2$ Orbit Inequality (Theorem 1)

At $k = 2$, $B = (1 - b_1, b_1)$ with $b_1 \in (0, 1/2)$ is a single parameter. Naive monotonicity fails: for $A = [100001, 350003, 549996]$, $C = [400007, 50011, 150013, 399969]$, crossing $b_1 = c_0 = 0.400007$ increases $S_2(b_1)$ from $16$ to $18$ ($\Delta = +2$), and positive jumps of up to $+6$ (at $r = 0$) and $+2$ (at $r = 2$) occur in random trials. Nevertheless, cumulative gains are always paid for by deficits already created.

### Theorem 1 (Exact $k = 2$ Forward-Return Orbit Bound)
*For all generic $A = (a_1, a_2, a_3)$, $B = (b_0, b_1)$, $C = (c_0, c_1, c_2, c_3)$ with $\sum A = \sum B = \sum C = 1$,*
$$
\sum_{\sigma \in \mathcal{O}(B, C)} N_{\mathrm{fwd}}(\sigma) \le 24 = 2|\mathcal{O}(B, C)|.
$$
*Consequently, $M_2(A, B, C) \le 4$ for all generic and tied positive weights.*

**Proof.**
Without loss of generality $b_1 < 1/2 < b_0 = 1 - b_1$. Partition the $12$ cycles of $\mathcal{O}(B, C)$ into four pairwise disjoint triples $\mathcal{T}_0 \sqcup \mathcal{T}_1 \sqcup \mathcal{T}_2 \sqcup \mathcal{T}_3$, where $\mathcal{T}_i$ consists of the $3$ cycles in which $b_1$ sits in gap $i$ (immediately after $c_i$):
- $\sigma_1^{(i)}$ ($b_0$ in gap $i+3$): `b0 c_i b1 c_{i+1} [g1] c_{i+2} [g2] c_{i+3}`.
- $\sigma_2^{(i)}$ ($b_0$ in gap $i+2$): `b0 c_{i+3} [g1] c_i b1 c_{i+1} [g2] c_{i+2}`.
- $\sigma_3^{(i)}$ ($b_0$ in gap $i+1$): `b0 c_{i+2} [g1] c_{i+3} [g2] c_i b1 c_{i+1}`.

Let $U := \{i \in \mathbb{Z}_4 : c_i < b_1\}$ (a downward-closed subset of $\mathbb{Z}_4$ under the ordering of $c_i$). By Theorem 2, all $r = 1$ crossings ($b_1 = c_{i+3} + c_i$ on $\sigma_2^{(i)}$) contribute $\Delta = 0$. Tracking the remaining $r = 0$ crossings ($b_1 = c_i$) and the at-most-one $r = 2$ crossing ($b_0 = c_m$, possible only if the unique largest $c_m$ satisfies $c_m > 1 - b_1 > 1/2$, which forces $U = \mathbb{Z}_4 \setminus \{m\}$):
1. At $b_1 > c_i$ ($i \in U$):
   - $\sigma_1^{(i)}$ moves $(C_1, C_2^{\mathrm{fwd}}, C_3^{\mathrm{fwd}})$ from $(c_i + c_{i+1}, \infty, c_{i-1})$ to $(c_{i+1}, \infty, c_{i-1})$, gaining $G_i := \{(x, y, z) : c_{i+1} < x < c_i + c_{i+1},\; z < c_{i-1}\}$.
   - $\sigma_2^{(i)}$ drops $C_2^{\mathrm{fwd}}$ from $\infty$ to $c_i$, losing $L_{2, i} := \{(x, y, z) : x > c_{i-1},\; y > c_i,\; z < c_{i+2}\}$.
   - $\sigma_3^{(i)}$ drops $C_3^{\mathrm{fwd}}$ from $c_i + c_{i+1}$ to $c_i$, losing $L_{3, i} := \{(x, y, z) : x > c_{i+2},\; c_i < z < c_i + c_{i+1}\}$.
2. If $c_m > 1 - b_1$ (WLOG $m = 3$, so $U = \{0, 1, 2\}$ and $b_1 > c_0 + c_1 + c_2$), at $b_0 < c_3$:
   - $\sigma_1^{(0)}$ raises $C_3^{\mathrm{fwd}}$ from $c_3$ to $c_3 + c_0$, gaining $G_1^* := \{(x, y, z) : x > c_1,\; c_3 < z < c_3 + c_0\}$.
   - $\sigma_2^{(1)}$ raises $C_2^{\mathrm{fwd}}$ from $c_3$ to $\infty$, gaining $G_2^* := \{(x, y, z) : x > c_2,\; y > c_3,\; z < c_1\}$.
   - $\sigma_3^{(2)}$ flips $g_{\max}$ from $b_0$ to $b_1$, raising $C_1$ from $c_0$ to $c_3 + c_0$, losing $L_3^* := \{(x, y, z) : c_0 < x < c_3 + c_0,\; z < c_2\}$.

Hence
$$
S_2(b_1) - 24 = \sum_{i \in U} \bigl(|G_i| - |L_{2, i}| - |L_{3, i}|\bigr) + \mathbf{1}_{c_3 > 1 - b_1}\bigl(|G_1^*| + |G_2^*| - |L_3^*|\bigr).
$$
We exhibit an explicit collision-free injection $\Phi$ from the gain set into the loss set.

**Part A (Injection of $\bigsqcup_{i \in U} G_i$ into $\bigsqcup_{i \in U} (L_{2, i} \sqcup L_{3, i})$)**:
For $(i; x, y, z)$ with $i \in U$ and $(x, y, z) \in G_i$ (so $c_{i+1} < x < c_i + c_{i+1}$, $z < c_{i-1}$, and $y = 1 - x - z > c_{i+2}$):
- **Case A1 ($x > c_i$)**: map to $(i, L_3;\; y, z, x) \in L_{3, i}$.
- **Case A2 ($x < c_i$ and $y > c_i$)**: then $c_{i+1} < x < c_i \implies i + 1 \in U$ (downward closure). Map to $(i+1, L_2;\; y, x, z) \in L_{2, i+1}$. Note its second coordinate satisfies $y' = x < c_i$.
- **Case A3 ($x < c_i$ and $y < c_i$)**: then $c_{i+2} < y < c_i \implies i + 2 \in U$, and $y = 1 - x - z > 1 - c_i - c_{i-1} = c_{i+1} + c_{i+2}$.
  - If $z > c_{i+1}$: map to $(i+2, L_2;\; z, y, x) \in L_{2, i+2}$ (note $y' = y > c_{i+1}$ and $z' = x > c_{i+1}$).
  - If $z < c_{i+1}$: map to $(i+2, L_2;\; x, y, z) \in L_{2, i+2}$ (note $y' = y > c_{i+1}$ and $z' = z < c_{i+1}$).

*Disjointness*: Case A1 lands in $L_3$. In any $(j, L_2; x', y', z')$, Case A2 (from $j-1$) has $y' < c_{j-1}$, whereas Case A3 (from $j-2$) has $y' = y > c_{j-1} + c_j > c_{j-1}$. Within Case A3, the two subcases are separated by $z' > c_{j-1}$ vs $z' < c_{j-1}$. Each branch is a fixed permutation of $(x, y, z)$, hence injective.

**Part B (Extension to $G_1^* \sqcup G_2^*$ when $c_3 > 1 - b_1 > 1/2$, $U = \{0, 1, 2\}$)**:
Note that in Part A, nothing maps into $L_{2, 0}$ (since $3 \notin U$ and $c_3 > c_2$ forbids Case A3 from $i = 2$), and every image in $L_{2, 2}$ has $y' < \max(c_0, c_1) < 1/2$, while every image in $L_{3, 2}$ has $z' > c_3 > 1/2$.
- For $(x, y, z) \in G_1^*$ ($x > c_1$, $c_3 < z < c_3 + c_0$, hence $x, y < 1/2 < c_3$):
  - **B1 ($y < c_0$)**: map to $(2, L_2;\; x, z, y) \in L_{2, 2}$ (disjoint from Part A since $y' = z > 1/2$).
  - **B2 ($y > c_0$ and $x < c_2$)**: map to $(0, L_2;\; z, y, x) \in L_{2, 0}$ (100% unused by Part A).
  - **B3 ($y > c_0$ and $x > c_2$)**: map to $(2, L_3;\; z, y, x) \in L_{3, 2}$ (disjoint from Part A since $z' = x < 1/2 < c_3$; note $z' = x > c_1$ and $x' = z < c_3 + c_0$).
- For $(x, y, z) \in G_2^*$ ($x > c_2$, $y > c_3 > 1/2$, $z < c_1$, hence $x, z < 1/2 < c_3$):
  - **B4 ($y < c_3 + c_0$ and $z < c_2$)**: map to $(L_3^*;\; y, x, z) \in L_3^*$ (100% unused by Parts A and B1–B3).
  - **B5 ($y < c_3 + c_0$ and $z > c_2$)**: map to $(2, L_3;\; y, x, z) \in L_{3, 2}$ (disjoint from Part A since $z' = z < 1/2 < c_3$; disjoint from B3 since $z' = z < c_1$ while B3 has $z' > c_1$).
  - **B6 ($y > c_3 + c_0$)**: map to $(2, L_3;\; y, z, x) \in L_{3, 2}$ (disjoint from Part A since $z' = x < 1/2 < c_3$; disjoint from B5 since $x' = y > c_3 + c_0$; and disjoint from B3 since B3 has $x'<c_3+c_0$).

Thus $S_2(b_1) \le 24$ for all generic $(A, B, C)$. $\square$

---

## 4. Exact Falsification of the Unrestricted Forward-Return Bound

Why does the $k = 2$ mechanism fail for $N_{\mathrm{fwd}}$ at $k \ge 3$? Consider the **very first** $r = 0$ crossing from the dominating-$B$ regime:
$$
B = (1 - b_1 - (k-2)\varepsilon,\; b_1,\; \varepsilon_2,\; \dots,\; \varepsilon_{k-1}),
\qquad
\varepsilon_j < c_0 = \min_i c_i < b_1 < c_{\text{2nd}}.
$$
At $b_1 = c_0 + \delta$, the cycles in $\mathcal{O}(B, C)$ containing $(c_0, b_1)$ split into:
- **$\binom{k}{2}$ Gain cycles** ($b_0$ immediately before $c_0$, and $\{e_1, e_2\}$ chosen arbitrarily among the other $k$ gaps): $g_{\max}$ flips from $b_0$ to $b_1$, dropping $C_1$ from $c_0 + X_1$ to $X_1$.
- **$k - 1$ Type-2 Loss cycles** ($b_0$ at gap $-2$, $g_1$ at gap $-1$, $g_2$ among $k - 1$ remaining gaps): $C_2^{\mathrm{fwd}}$ drops from $\infty$ to $c_0$, with $C_1 = c_{k+1}$.
- **$1$ Type-3 Loss cycle** ($b_0$ at gap $-3$, $g_1$ at $-2$, $g_2$ at $-1$): $C_3^{\mathrm{fwd}}$ drops from $c_0 + X$ to $c_0$.

At $k = 2$, $\binom{2}{2} = 1 < 2$, so the $2$ loss cycles pay for the $1$ gain cycle. For $k \ge 3$, $\binom{k}{2} \ge k$: making $c_{k+1} > \max(A)$ blocks all $k - 1$ Type-2 loss cycles ($x > c_{k+1}$ is impossible!), leaving only $1$ Type-3 loss cycle against $\binom{k}{2}$ gain cycles!

### Theorem 3 (Exact Counterexamples to the $N_{\mathrm{fwd}}$ Orbit Inequality at $k = 3, 4, 5$)
The forward-return relaxation $\sum_{\sigma \in \mathcal{O}(B, C)} N_{\mathrm{fwd}}(\sigma) \le 6\binom{k+2}{3}$ is **false** at $k = 3, 4, 5$, while the **true simple counts** remain strictly below target (all verified in exact `int64` arithmetic with `ties == 0` in `verify_orbit_transitions.py`):

| $k$ | Target $2|\mathcal{O}|$ | Exact Witness $(A, B, C)$ (sum $= 10^8$) | $N_{\mathrm{fwd}}$ | $N_{\mathrm{ext}}$ | True CCW | True CW | Full Pooled $M_k$ |
| :-: | :-: | :--- | :-: | :-: | :-: | :-: | :-: |
| $3$ | $60$ | $A=[9933310, 36985073, 53081617]$, $B=[93455697, 6487043, 57260]$, $C=[5725360, 7248727, 8163131, 11032746, 67830036]$ | **$62$** ($> 60$) | $58$ | $56$ | $40$ | $16/5 = 3.2000$ |
| $4$ | $120$ | $A=[55259364, 9555699, 35184937]$, $B=[94971751, 4938020, 45111, 45118]$, $C=[4510424, 5365617, 7414715, 5697543, 6989309, 70022392]$ | **$124$** ($> 120$) | $118$ | $116$ | $92$ | $52/15 = 3.4667$ |
| $5$ | $210$ | $A=[28369228, 27683819, 43946953]$, $B=[90904316, 8866829, 76278, 76285, 76292]$, $C=[7627185, 14632287, 12240732, 10253039, 10106474, 14658814, 30481469]$ | **$214$** ($> 210$) | $200$ | $190$ | $190$ | — |

**What these counterexamples rule out**: They rule out proving $\sum_{\mathcal{O}} c_{\mathrm{CCW}} \le 2|\mathcal{O}|$ via the 3-inequality forward-return relaxation $N_{\mathrm{fwd}}$ for any $k \ge 3$. They do **not** refute $\sum_{\mathcal{O}} c_{\mathrm{CCW}} \le 2|\mathcal{O}|$ or $M_k \le 4$: on all three witnesses, the false positives on the gain cycles fail simplicity because $b_0$ (inside $\gamma_3$) rises above $v(g_1)$ and intersects $A_1$.

---

## 5. The Repaired 1D Relaxation $N_{\mathrm{ext}}$ and All-$k$ $r = 0$ Monotonicity

### Theorem 4 (Extended 1D Necessary Condition $C_1^{\mathrm{ext}}$)
*Let $(A, B, C)$ be generic and $\sigma \in \mathcal{R}_k(B, C)$ with $(g_{\max}, g_1, g_2)$ cutting $\sigma$ into $\gamma_1, \gamma_2, \gamma_3$. Define*
$$
C_1^{\mathrm{ext}}(\sigma) :=
\begin{cases}
C_1(\sigma) + C_{\mathrm{after}}(s^*_{\mathrm{first}} \to g_{\max}) & \text{if } v(g_2) < v(g_1), \\
C_1(\sigma) & \text{if } v(g_2) > v(g_1),
\end{cases}
$$
*where (when $v(g_2) < v(g_1)$) $s^*_{\mathrm{first}}$ is the first point along $\gamma_3$ where $v = v(g_1)$ (which always exists on a $B$-step since $v(g_{\max}) > v(g_1)$), and $C_{\mathrm{after}}(s^*_{\mathrm{first}} \to g_{\max})$ is the sum of $C$-step lengths on $\gamma_3$ strictly after $s^*_{\mathrm{first}}$. Then every simple CCW placement $(g_{\max} \leftarrow x,\; g_1 \leftarrow y,\; g_2 \leftarrow z)$ satisfies*
$$
x > C_1^{\mathrm{ext}}(\sigma), \qquad y < C_2^{\mathrm{fwd}}(\sigma), \qquad z < C_3^{\mathrm{fwd}}(\sigma).
$$
*Hence $c_{\mathrm{CCW}}(\sigma) \le N_{\mathrm{ext}}(\sigma) := \#\{(x, y, z) \in \mathrm{Perm}(A) : x > C_1^{\mathrm{ext}}(\sigma),\; y < C_2^{\mathrm{fwd}}(\sigma),\; z < C_3^{\mathrm{fwd}}(\sigma)\}$.*

**Proof.**
Place $g_{\max}$ at $(0, 0)$ as in Theorem 2 of `013`. When $v(g_2) > v(g_1)$, the bound is $x > C_1(\sigma)$. Suppose $v(g_2) < v(g_1)$, and let $s^*_{\mathrm{first}} \in \gamma_3$ be the first point on $\gamma_3$ with $v(s^*_{\mathrm{first}}) = v(g_1)$. Write $c_{\mathrm{pre}} := C(g_2 \to s^*_{\mathrm{first}})$ and $c_{\mathrm{after}} := C(s^*_{\mathrm{first}} \to g_{\max}) = C_3 - c_{\mathrm{pre}}$. Since $\gamma_3$ starts at $v(g_2) < v(g_1)$ and moves continuously, its first return to $v(g_2)$ strictly precedes $s^*_{\mathrm{first}}$, so $z < C_3^{\mathrm{fwd}}(\sigma) \le c_{\mathrm{pre}} < C_2 + c_{\mathrm{pre}} = 1 - C_1 - c_{\mathrm{after}}$. In $(x, y)$ coordinates, $A_1$ lies along $v = v(g_1)$ spanning $y_{\mathrm{coord}} \in [C_1 - x - y,\; C_1 - x]$, while $s^*_{\mathrm{first}}$ has $v = v(g_1)$ and $y_{\mathrm{coord}}(s^*_{\mathrm{first}}) = -c_{\mathrm{after}}$. Since $z < 1 - C_1 - c_{\mathrm{after}} \iff C_1 - (1 - z) < -c_{\mathrm{after}} \iff C_1 - x - y < -c_{\mathrm{after}}$, the point $s^*_{\mathrm{first}}$ lies strictly above the bottom endpoint of $A_1$. Because $s^*_{\mathrm{first}} \notin A_1$, it must lie strictly above the top endpoint of $A_1$: $-c_{\mathrm{after}} > C_1 - x$, i.e., $x > C_1 + c_{\mathrm{after}} = C_1^{\mathrm{ext}}(\sigma)$. $\square$

### Theorem 5 (Exact $r = 0$ Monotonicity of $N_{\mathrm{ext}}$ for All $k \ge 2$)
*Along any generic radial homotopy $B(t)$, at every $r = 0$ hyperplane $B(S) = C(T)$ ($|S| = |T|$, $0 \notin S$, $B(S)$ increasing across $C(T)$), **every individual cycle** $\sigma \in \mathcal{O}(B, C)$ satisfies $\Delta N_{\mathrm{ext}}(\sigma) \le 0$.*

**Proof.**
Let $W$ be the strictly alternating sub-arc $(T, S)$ between $M_{\mathrm{in}}$ and $M_{\mathrm{out}}$, with $v(M_{\mathrm{out}}) - v(M_{\mathrm{in}})$ flipping from $-\delta$ to $+\delta$.
1. On cycles where $M_{\mathrm{in}} \in \{g_1, g_2\}$ (first-return cutoffs): $C_2^{\mathrm{fwd}}$ or $C_3^{\mathrm{fwd}}$ can only decrease, and if $M_{\mathrm{out}}$ rises above $v(g_1)$ inside $\gamma_3$, $C_1^{\mathrm{ext}}$ can only increase. Hence $\Delta N_{\mathrm{ext}}(\sigma) \le 0$.
2. On cycles where $g_{\max}$ flips from $M_{\mathrm{in}}$ to $M_{\mathrm{out}}$: cut the complementary arc $(M_{\mathrm{out}}, M_{\mathrm{in}})$ at $\{g_1, g_2\}$ into $\alpha_1, \alpha_2, \alpha_3$ with $C$-sums $c_1', c_2', c_3'$.
   - *If $v(g_2) < v(g_1)$*: before crossing, $M_{\mathrm{in}} = g_{\max}$ and $C_1^{\mathrm{ext}} = C(T) + c_1' + c_{\mathrm{after}}$, where $c_{\mathrm{after}}$ is the $C$-sum on $\alpha_3$ after its first return to $v(g_1)$. After crossing, $M_{\mathrm{out}} = g_{\max}$ and $M_{\mathrm{in}}$ sits on $\gamma_3' = \alpha_3 \cup W$ at height $v(M_{\mathrm{out}}) - \delta > v(g_1)$, so the first return to $v(g_1)$ on $\gamma_3'$ is the identical point on $\alpha_3$, and the $C$-sum after it is $c_{\mathrm{after}} + C(T)$. Thus $C_1'^{\mathrm{ext}} = c_1' + (c_{\mathrm{after}} + C(T)) = C_1^{\mathrm{ext}}$, while $C_2^{\mathrm{fwd}}$ and $C_3^{\mathrm{fwd}}$ are unchanged; hence $\Delta N_{\mathrm{ext}}(\sigma) = 0$.
   - *If $v(g_2) > v(g_1)$*: then $\gamma_2 = \alpha_2$ must return to $v(g_1)$ before $g_2$, so $C_2^{\mathrm{fwd}} \le c_2'$, while $C_3'^{\mathrm{fwd}} = C_3^{\mathrm{fwd}} \le c_3'$. Any $(x, y, z)$ with $y < c_2'$ and $z < c_3'$ automatically satisfies $x = 1 - y - z > 1 - c_2' - c_3' = C(T) + c_1' = C_1^{\mathrm{ext}}(\text{before})$, so $\Delta N_{\mathrm{ext}}(\sigma) = 0$. $\square$

---

## 6. Evidence for $N_{\mathrm{ext}}$ and Remaining Steps

Across all tested regimes (with `ties == 0`):
- **All three $N_{\mathrm{fwd}}$ counterexamples** drop strictly below target under $N_{\mathrm{ext}}$: $58/60$ ($k=3$), $118/120$ ($k=4$), $200/210$ ($k=5$).
- **Targeted first-crossing ($r = 0$) and $r = 1$ crossing stress tests**: $0$ violations of $N_{\mathrm{ext}} \le 2|\mathcal{O}|$ across $1{,}150$ first-crossing trials ($k = 3, 4, 5$) and $800$ targeted $r = 1$ crossing trials ($k = 3, 4$).
- **Adversarial simulated annealing on $N_{\mathrm{ext}}$** ($120 \times 400$ steps at $k = 3, 4$; $40 \times 250$ steps at $k = 5$): max $= 2|\mathcal{O}|$, **$0$ violations** (and $0$ false negatives $c_{\mathrm{CCW}} > N_{\mathrm{ext}}$).
- **Radial homotopy transition profile of $N_{\mathrm{ext}}$**: At $k = 2$ ($126$ traces) and $k = 3$ ($91$ traces), **$0$ positive jumps at $r = 0$** (Theorem 5), while positive jumps can occur at $r = 1$ (when $v(M_{\mathrm{in}})$ drops below $v(g_1)$, turning off the $C_{\mathrm{after}}$ boost in $C_1^{\mathrm{ext}}$) and $r = 2$ (when $b_0$ drops below $C_3$ or $C_2$).

### Remaining Steps
1. **Analyze $r = 1$ and $r = 2$ positive jumps of $N_{\mathrm{ext}}$**: Every $r = 1$ positive jump of $N_{\mathrm{ext}}$ occurs only when a local max on $\gamma_3$ drops below $v(g_1)$, which requires an earlier $r = 0$ crossing to have already created a deficit. Extending the $k = 2$ deficit-charging injection to pay for $r = 1$ and $r = 2$ gains of $N_{\mathrm{ext}}$ at $k \ge 3$ is the direct next step.
2. **Test whether $N_{\mathrm{ext}} \le 2|\mathcal{O}|$ holds universally or admits a higher-order ($r = 1$ or multi-crossing) counterexample** at $k \ge 3$ (and if needed, include the backward-return bounds $y < C_1^{\mathrm{bwd}}, z < C_2^{\mathrm{bwd}}$).
3. **Formalization**: Theorem 1 ($k = 2$ exact orbit proof) and Theorems 2, 4, 5 (all-$k$ transition theorems) are completely elementary and ready for Lean 4 formalization once paired with a general-$k$ closure.

The bundled checks reproduce F1–F5, the three failing orbits, the $k=2$ jump and injection checks, and sampled wall transitions. The larger searches reported in the handoff do not supply proof of the extended orbit inequality.
