# Exact $2/(n-1)$ Bound for Three Descents, Two Short Rises, and Opposite Tall-Rise Tails $(1, 1)$

- **Repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `74b213e7cdd7cd99630180762cc77b73ee8014c2`
- **Status**: PROVED-INFORMAL (Gemini 4 Neon handoff, independently checked in this repository). The parallel-secondary corollary is part of the integration audit.

---

## 1. Main Theorem

**Theorem 1 (Two-Short-Rise Opposite-Tail $(1, 1)$ Exact Bound).**
*Set $G := 5 \times 10^{13}$ and*
$$M_2 := 2618(2G + 4) + 1218 = 261{,}800{,}000{,}000{,}011{,}690 \;<\; 2.62 \times 10^{17}.$$
*Let $s$ be an admissible closed planar step list of length $n = m + 3$ with $m \ge M_2$ admitting a linear height coordinate $y$ in which:*
1. *exactly three labels $u, L, U$ are strictly descending ($u_y, L_y, U_y < 0$), with $\delta_L := -L_y > 0$, $\delta_U := -U_y > 0$, $\delta_{\max} := \max(\delta_L, \delta_U)$, and **distinct** secondary inverse slopes $\sigma(L) < \sigma(U)$ (where $\sigma(v) := v_x / v_y$);*
2. *exactly two rising labels $z_1, z_2$ (the **short rises**) satisfy $0 < (z_1)_y, (z_2)_y \le \delta_{\max}$, while all remaining $m - 2$ rising labels $R_1, \dots, R_{m-2}$ (the **tall rises**) satisfy $(R_j)_y > \delta_{\max}$;*
3. *the strict tall-rise tail counts satisfy*
   $$l := \#\{\text{tall } R : \sigma(R) < \sigma(L)\} = 1, \qquad h := \#\{\text{tall } R : \sigma(R) > \sigma(U)\} = 1.$$

*Then*
$$p(s) \le \frac{2}{n - 1}.$$
*The threshold $M_2$ is completely uniform over all eligible heights, lengths, and slopes, including height equalities ($(z_r)_y = \delta_L, \delta_U, \delta_{\max}$), centered secondaries ($\det(u, L + U) = 0$), and arbitrary slope ties among rises or with $u, L, U$.*

---

## 2. Two-Stage Rank-Preserving Perturbation and Normalization

Fix a Cartesian coordinate system $(x, y)$ in which $y$ is the given height coordinate (`Rwd.StepList.treatProb_mapLinear` in `Rwd/Symmetries.lean`). Set $H := -u_y > 0$ and $D := \delta_L + \delta_U \le 2\delta_{\max}$. Closedness $\sum_{v \in s} v = 0$ gives
$$H = \sum_{j=1}^{m-2} (R_j)_y + (z_1)_y + (z_2)_y - D > (m - 2)\delta_{\max} - 2\delta_{\max} = (m - 4)\delta_{\max}.$$
In particular, for every $m \ge 10$ we have $H > 6\delta_{\max} \ge 3D > D$.

Let $E_-$ be the unique tall rise with $\sigma(E_-) < \sigma(L)$ and $E_+$ be the unique tall rise with $\sigma(E_+) > \sigma(U)$. All remaining $m - 4$ tall rises (the **bulk tall rises**) satisfy $\sigma(L) \le \sigma(R) \le \sigma(U)$.

### Lemma 1 (Exact Rank-Preserving Generic Non-Centered Perturbation)
*Let $s$ satisfy the hypotheses of Theorem 1 with $m \ge 10$. Then there exists an admissible closed step list $s'$ of length $n = m + 3$ such that:*
1. $p(s) \le p(s')$;
2. *every label of $s'$ has the exact same $y$-coordinate as in $s$ (preserving $u_y, L_y, U_y < 0$, $(R_j)_y > \delta_{\max}$, and $0 < (z_1)_y, (z_2)_y \le \delta_{\max}$, including any height equalities);*
3. *$\det(u', L' + U') \ne 0$, and all $n$ inverse slopes $\sigma'(v)$ are pairwise distinct;*
4. *the strict tall-rise tail counts $(l', h') = (1, 1)$ are preserved verbatim:*
   $$\sigma'(E_-) < \sigma'(L) < \sigma'(R_{\text{bulk}}) < \sigma'(U) < \sigma'(E_+)$$
   *for every bulk tall rise $R_{\text{bulk}} \notin \{E_-, E_+\}$.*

**Proof.**
By `Rwd.StepList.exists_pos_treatProb_le_of_close` (`Rwd/DepthTwo.lean`), choose $\delta > 0$ such that every admissible closed `StepList n` $s'$ within $\ell_\infty$-distance $\delta$ of $s$ satisfies $p(s) \le p(s')$.

**Stage 1 (Break boundary slope ties of bulk tall rises).**
Let $\mathcal{T}_L := \{\text{bulk tall } R : \sigma(R) = \sigma(L)\}$ and $\mathcal{T}_U := \{\text{bulk tall } R : \sigma(R) = \sigma(U)\}$, which are disjoint since $\sigma(L) < \sigma(U)$. Choose $\eta > 0$ with $\eta < \frac{\delta}{2(m + 2)}$ and $\frac{\eta}{R_y} < \sigma(U) - \sigma(L)$ for all $R \in \mathcal{T}_L \cup \mathcal{T}_U$. Define $x^{(1)}_v := x_v + \Delta^{(1)}_v$ (keeping all $y_v$ fixed) by:
- $\Delta^{(1)}_R = +\eta$ for $R \in \mathcal{T}_L$, $\Delta^{(1)}_R = -\eta$ for $R \in \mathcal{T}_U$;
- $\Delta^{(1)}_v = 0$ for $u, L, U, z_1, z_2$ and all other bulk tall rises;
- with $S_1 := (|\mathcal{T}_L| - |\mathcal{T}_U|)\eta$ (so $|S_1| \le (m - 4)\eta < \delta/2$), set $\Delta^{(1)}_{E_-} = -S_1$, $\Delta^{(1)}_{E_+} = 0$ if $S_1 \ge 0$, and $\Delta^{(1)}_{E_+} = -S_1$, $\Delta^{(1)}_{E_-} = 0$ if $S_1 < 0$.

Then $\sum_v \Delta^{(1)}_v = 0$, every $y_v \ne 0$ is unchanged, $\|s^{(1)} - s\|_\infty \le \max(\eta, |S_1|) < \delta / 2$, and every bulk tall rise satisfies $\sigma^{(1)}(E_-) < \sigma^{(1)}(L) < \sigma^{(1)}(R_{\text{bulk}}) < \sigma^{(1)}(U) < \sigma^{(1)}(E_+)$ strictly.

**Stage 2 (Generic non-centered perturbation).**
Inside $V_n := \{\Delta x \in \mathbb{R}^n : \sum_{i=1}^n \Delta x_i = 0\}$, the strict tall-rise slope inequalities hold on an open ball $V_n \cap (-\delta_2, \delta_2)^n$ ($0 < \delta_2 \le \delta / 2$). The equation $\det(u', L' + U') = 0$ has coefficient $0$ on all rising coordinates and $-D \ne 0$ on $\Delta x_u$; each pairwise slope equality $y_k x'_j - y_j x'_k = 0$ ($j \ne k$) has coefficient $0$ on any third coordinate $r \notin \{j, k\}$ ($n \ge 4$) and nonzero coefficients $y_k, -y_j$. Each defines a proper affine hyperplane in $V_n$, so their finite union has empty interior. Picking $\Delta^{(2)} \in V_n \cap (-\delta_2, \delta_2)^n$ outside this union and setting $s' := s^{(1)} + (\Delta^{(2)}, 0)$ satisfies $\|s' - s\|_\infty < \delta$ and (1)–(4). $\square$

**Normalization.**
Replace $s$ by $s'$. If $s'$ is collinear (`Rwd/HalfPlane.lean`) or satisfies `HasClosedDepthTwo` (`Rwd/DepthTwo.lean`), then $p(s) \le p(s') \le 2/(n - 1)$ immediately. Otherwise shear $(x, y) \mapsto (x - \sigma'(u')y, y)$ so $u = (0, -H)$ ($\sigma(u) = 0$) and reflect horizontally if needed so $w := L_x + U_x > 0$ (preserving $p(s')$, all heights, $u = (0, -H)$, and $l = h = 1$, while swapping $L \leftrightarrow U$ and $E_- \leftrightarrow E_+$). Thus
$$u = (0, -H), \qquad \sigma(E_-) < \sigma(L) < \sigma(R_{\text{bulk}}) < \sigma(U) < \sigma(E_+), \qquad w := L_x + U_x > 0,$$
with all $n$ inverse slopes pairwise distinct. Only two positions of $\sigma(u) = 0$ are possible:
- **Position A:** $\sigma(L) < 0 < \sigma(U)$ ($L_x > w > 0 > U_x$), where $-(E_-)_x > L_x > w$ and $(E_+)_x > -U_x > 0$;
- **Position B:** $\sigma(L) < \sigma(U) < 0$ ($L_x > 0$, $U_x > 0$, $L_x + U_x = w$), where $-(E_-)_x > L_x > 0$, $-(E_-)_x > U_x > 0$, and every bulk tall rise $R_{\text{bulk}}$ satisfies $-(R_{\text{bulk}})_x > U_x$, hence $-(E_-)_x - (R_{\text{bulk}})_x > L_x + U_x = w$.

---

## 3. Raw-Deletion Law, Four-Rises Test, and Universal Slot Bounds

By `Rwd.StepList.treatProb_eq_cyclicOrdering_ratio` (`Rwd/Symmetries.lean`), conditioning a uniform residual cycle $\rho$ (cyclic order of the $m + 2$ labels other than $u$) on the induced cyclic order $\pi$ of the $m$ rises $\{R_1, \dots, R_{m-2}, z_1, z_2\}$ gives $m(m + 1)$ equally likely placements of $(L, U)$ per $\pi$ ($2m$ together placements and $m(m - 1)$ ordered distinct-gap pairs $(i, j)$):
$$p(s') = \frac{2}{n - 1} + \frac{1}{(n - 1) m (m + 1)} \, \mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right].$$
To prove $p(s') \le 2/(n - 1)$, it suffices to prove $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$.

### Lemma 2 (Central-Arc Dichotomy, Four-Rises Test, and Universal Slot Bounds)
*Assume $m \ge 10$, $u = (0, -H)$, $m - 2$ tall rises $> \delta_{\max}$, and $2$ short rises $z_1, z_2 \in (0, \delta_{\max}]$. Translate any simple residual open path to start at $(0, 0)$ and end at $(0, H)$.*
1. **Central-arc dichotomy:** *The last visit to $y = 0$ strictly precedes the first visit to $y = H$ (since total drop is $D < H$). The open subpath between them (the **central arc**) avoids $u = \{0\} \times [0, H]$ and hence lies entirely in $\{x > 0\}$ (**left-odd**) or entirely in $\{x < 0\}$ (**right-odd**) by 1D IVT.*
2. **Four-rises test:** *Every vertex $v$ with at least $4$ rises strictly before it and at least $4$ rises strictly after it lies strictly on the central arc ($x(v) > 0$ for left-odd, $x(v) < 0$ for right-odd).*
3. **Universal slot bounds:** *Call a slot **nonlocal** if moving forward from it encounters at least $2$ tall rises before any secondary and moving backward encounters at least $2$ tall rises before any secondary. At most $2$ nonlocal slots succeed (unique strict global min/max of $x$). Consequently:*
   - *every residual cycle $\rho$ satisfies $S(\rho) \le 18$ (surplus $S - 2 \le 16$);*
   - *at any close-placement index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $\{z_1, z_2\}$, together placements have $S \le 7$, neighboring placements have $S \le 8$, and the four close placements at $i$ have combined surplus $\le 22$;*
   - *at any close-placement index $i$ whose $7$-rise neighborhood contains $z_1$ or $z_2$ (at most $14$ indices $i$ per $\pi$), the four close placements at $i$ have combined surplus $\le 4 \cdot 16 = 64$.*

**Proof.**
1. Identical to `003-one-short-rise-one-one.md` Lemma 3(1) (total drop $D < H$).
2. Any $4$ rises contain at least $4 - 2 = 2$ tall rises, whose combined height exceeds $2\delta_{\max} \ge D$. Thus every point at or after $v$ has height $> 0$, and every point at or before $v$ has height $< H$, placing $v$ strictly on the central arc.
3. At a nonlocal slot, every proper nonempty prefix either stops before both secondaries (purely rising, height $\ge \min((z_1)_y, (z_2)_y) > 0$) or passes $\ge 2$ tall rises (height $> 2\delta_{\max} - D \ge 0$); symmetrically every proper nonempty suffix has height $> 0$. Thus every vertex other than the cut lies strictly on the central arc, forcing unique strict global extremality of $x$ ($\le 2$ nonlocal cuts). Walking backward from a secondary $t \in \{L, U\}$ before hitting the other secondary, at most $4$ slots (immediately before $t$, and after $1, 2,$ or $3$ rises) can precede $2$ tall rises, because any $4$ rises contain at least $2$ tall rises. Across both secondaries, at most $8$ slots fail the forward condition and at most $8$ fail the backward condition, giving $S(\rho) \le 2 + 8 + 8 = 18$. When $\{z_1, z_2\} \cap \{R_{i-2}, \dots, R_{i+4}\} = \emptyset$, all rises within edge-distance $2$ of $\{L, U\}$ are tall, leaving at most $5$ local slots for together placements ($S \le 7$) and $6$ for neighboring placements ($S \le 8$), combined surplus $\le 2(5) + 2(6) = 22$. $\square$

---

## 4. Two-Short-Rise Coupled Pair Theorem

We first state the exact separation hypotheses under which the pairing $(t, z_r) \leftrightarrow (z_r, t)$ yields $S_1 + S_2 \le 4$ in the presence of the second short rise $z' := z_{3-r}$.

### Theorem 2 (Coupled Short-Rise Pair Bound with a Second Short Rise)
*Fix $r \in \{1, 2\}$, write $z := z_r$ and $z' := z_{3-r}$, and fix a secondary $t \in \{L, U\}$ (with other secondary $t'$). Consider two residual cycles — **Cycle 1** containing $(R_{-1}, t, z, R_1)$ (count $S_1$) and **Cycle 2** containing $(R_{-1}, z, t, R_1)$ (count $S_2$) — that are identical outside $\{t, z\}$. Assume the following four **separation hypotheses**:*
1. *(Tall flanks of $\{t, z\}$): Both rises $R_{-1}, R_1$ flanking $\{t, z\}$ are tall ($> \delta_{\max}$); in particular $z' \notin \{R_{-1}, R_1\}$.*
2. *(Tall flanks of $t'$): Both rises $R_c, R_d$ flanking $t'$ are tall ($> \delta_{\max}$); in particular $z' \notin \{R_c, R_d\}$.*
3. *(Two-tall-rise separation): Each of the two cyclic arcs between $\{t, z\}$ and $t'$ contains at least $2$ tall rises (so $R_{-1}, R_1, R_c, R_d$ are four distinct tall rises).*
4. *(External outer tall rise): If $t_x > 0$, then $E_- \notin \{R_{-1}, R_1\}$; if $t_x < 0$, then $E_+ \notin \{R_{-1}, R_1\}$.*

Under hypotheses (1)–(3) alone, $S_1\le3$ and $S_2\le3$. With (4) also imposed, $S_1+S_2\le4$. The second short rise $z'$ can occur anywhere within the two separating arcs.

**Proof.**
**Step 1 (Uniform height positivity and block exclusion in the presence of $z'$).**
Let $W$ be any proper nonempty contiguous substring of Cycle 1 (or Cycle 2) that contains at least one rise and is not equal to $(t, z)$ or $(z, t)$:
- If $W$ contains neither $t$ nor $t'$, then $W$ consists solely of rises, so $W_y \ge \min((z_1)_y, (z_2)_y) > 0$.
- If $W$ contains $t'$ only, then $W$ contains $R_c$ or $R_d$ (both $> \delta_{\max} \ge \delta_{t'}$ by (2)), so $W_y > 0$.
- If $W$ contains $t$ only, then since $W \notin \{(t, z), (z, t)\}$ and $W$ contains a rise, $W$ must contain $R_{-1}$ or $R_1$ (both $> \delta_{\max} \ge \delta_t$ by (1)), so $W_y > 0$.
- If $W$ contains both $t$ and $t'$, then $W$ traverses one of the two cyclic arcs between $\{t, z\}$ and $t'$, which contains $\ge 2$ tall rises by (3), so $W_y > 2\delta_{\max} - D \ge 0$.

Consequently, if $z_y > \delta_t$, then $(t, z)$ and $(z, t)$ also have strictly positive height, so every flanking rise of $t$ and $t'$ exceeds its drop; block exclusion over $\{Q_0(t), Q_1(t)\}$, $\{Q_0(t'), Q_1(t')\}$, and singleton slots gives $S_1 \le 2$ and $S_2 \le 2$ (as in `058` Theorem 2 Case 1), hence $S_1 + S_2 \le 4$.

Assume henceforth that $0 < z_y \le \delta_t$. Partition the slots of Cycle 1 into $\mathcal{B}_1 := \{A, B, C\}$ (with $B = A + t$, $C = A + t + z$), $\{Q_0(t'), Q_1(t')\}$, and remaining singleton slots (including the two slots adjacent to $z'$); symmetrically partition Cycle 2 with $\mathcal{B}_2 := \{A, B', C\}$ ($B' = A + z$, $C = A + z + t$). By the height-positivity check above, for any cut in any block $\mathcal{B}$, every vertex outside $\mathcal{B}$ lies strictly on the central arc. Hence **block exclusion** holds in both cycles: at most one block supplies left-odd cuts and at most one supplies right-odd cuts. For the pointwise bound, the local argument of [058, Theorem 2](../2026-12-03/058-one-short-rise.md) now applies: a crossing in the four-edge chain confines all cuts to that block; if the chain is embedded, the two outer increasing arcs stay strictly ordered throughout the overlap band and force opposite senses at $A$ and $B$ (or at the reversed slots in Cycle 2). The height-positivity check ensures that the level returns used in these tests are the first and last returns in the full residual path. The singleton block around $t'$ either confines all cuts to its two slots (if defective) or supplies at most one cut per sense. Block exclusion therefore gives $S_1\le3$ and $S_2\le3$ using only (1)–(3).

**Step 2 (Proof of $S_1 + S_2 \le 4$).**
Suppose for contradiction that $S_1 + S_2 \ge 5$. Since $S_1, S_2 \le 3$, reversing the cyclic order of steps $(v_1, \dots, v_n) \mapsto (v_n, \dots, v_1)$ if needed (central inversion $(x, y) \mapsto (-x, -y)$ traversed backward, which preserves all step vectors, slopes, $E_-, E_+$, separation hypotheses (1)–(4), and simplicity while swapping Cycle 1 $\leftrightarrow$ Cycle 2 and $R_{-1} \leftrightarrow R_1$), assume without loss of generality that $S_1 = 3$ and $S_2 \ge 2$. Then $\{Q_0(t'), Q_1(t')\}$ cannot be defective (else $S_1 \le 2$), so every external block supplies at most $1$ cut per sense. Put $\tilde{t} := t + z$ and $P_1 := (R_{-1}, t, z, R_1)$, $P_2 := (R_{-1}, z, t, R_1)$.

- **Case A ($P_1$ has a self-intersection):** Neither $R_{-1} \cap z$ nor $t \cap R_1$ can occur (else slot $C$ or slot $A$ fails in Cycle 1, forcing $S_1 \le 2$). Thus $R_{-1} \cap R_1 \ne \emptyset$ is the unique self-intersection of $P_1$, all three slots $A, B, C$ succeed in Cycle 1, and in Cycle 2 the same intersection $R_{-1} \cap R_1 \ne \emptyset$ confines all cuts to $\{A, B', C\}$.
  - *Height equality and endpoint contacts:* Since $(R_{-1})_y, (R_1)_y > \delta_t$, the common height band of $R_{-1}$ and $R_1$ is $[y(C), y(A)]$. At $z_y = \delta_t$, $y(C) = y(A)$ and $x(C) - x(A) = (\sigma(z) - \sigma(t))\delta_t \ne 0$, so $R_{-1} \cap R_1 = \emptyset$, impossible. Thus $z_y < \delta_t$ strictly. An endpoint contact at $y(A)$ would put $A \in R_1$ (making $u$ touch the nonincident edge $R_1$ at slot $A$, contradicting that $A$ succeeds); symmetrically, contact at $y(C)$ puts $C \in R_{-1}$ (contradicting that $C$ succeeds). Hence $R_{-1}$ and $R_1$ cross strictly inside $(y(C), y(A))$, so $\sigma(\tilde{t})$ lies strictly between $\sigma(R_{-1})$ and $\sigma(R_1)$.
  - By horizontal reflection if needed, assume $\sigma(R_{-1}) < \sigma(\tilde{t}) < \sigma(R_1)$. Since $\sigma(t) = \frac{\delta_t - z_y}{\delta_t}\sigma(\tilde{t}) + \frac{z_y}{\delta_t}\sigma(z)$ is a strict convex combination of $\sigma(\tilde{t})$ and $\sigma(z)$:
    - If $\sigma(z) < \sigma(t) < \sigma(\tilde{t})$: on $[y(C), y(A)]$ in $P_1$, $x(t) - x(R_1)$ is $< 0$ at $y(A)$ and $z_y(\sigma(t) - \sigma(z)) > 0$ at $y(C)$, so $t \cap R_1 \ne \emptyset$ by 1D IVT, killing $A$ in Cycle 1, contradiction.
    - If $\sigma(\tilde{t}) < \sigma(t) < \sigma(z)$: on $[y(C), y(A)]$ in $P_2$, $x(t) - x(R_{-1})$ is $z_y(\sigma(z) - \sigma(t)) > 0$ at $y(A)$ and $x(C) - x(R_{-1}(y(C))) < 0$ at $y(C)$, so $R_{-1} \cap t \ne \emptyset$, killing $C$ in Cycle 2. If $\sigma(R_1) < \sigma(t)$, then on $[y(A), y(B')]$ in $P_2$ (spanned by $R_1$ since $y(B') - y(C) = \delta_t < (R_1)_y$), $x(z) - x(R_1)$ is $< 0$ at $y(A)$ and $\delta_t(\sigma(t) - \sigma(R_1)) > 0$ at $y(B')$, so $z \cap R_1 \ne \emptyset$, killing $A$ in Cycle 2 and giving $S_2 \le 1$, contradiction. If $\sigma(R_1) > \sigma(t)$, then $B$ succeeding in Cycle 1 is forced left-odd ($x(R_{-1}(y(B))) > x(B)$), placing $C = B + z$ strictly on $B$'s central arc (by Step 1) and forcing $z_x > 0$; yet at $B'$ in Cycle 2, $x(R_1(y(B'))) > x(B')$ forces $B'$ left-odd while $A = (-z_x, H - z_y)$ lies strictly on $B'$'s central arc (by Step 1) with $x(A) = -z_x < 0$, forcing $B'$ right-odd. Thus $B'$ fails in Cycle 2, giving $S_2 \le 1$, contradiction.

- **Case B ($P_1$ is embedded):** On $[y(B), y(A)]$, Arc 1 ($R_{-1}$) and Arc 3 ($z \cup R_1$) are disjoint, so $f(y) := x_3(y) - x_1(y)$ has constant strict sign. By horizontal reflection if needed (flipping $f \mapsto -f$, $t_x \mapsto -t_x$, and $E_- \leftrightarrow E_+$, preserving hypothesis (4)), assume $f > 0$ on $[y(B), y(A)]$.
  - By Step 1, $A$ is forced left-odd, while $B$ and $C$ are both forced right-odd. Since $S_1 = 3$ and block exclusion allows $\le 1$ left-odd cut and $\le 2$ right-odd cuts, **both $B$ and $C$ succeed as right-odd cuts in Cycle 1**.
  - $B$ right-odd places $C = B + z$ on $B$'s central arc, forcing $z_x < 0$.
  - $C$ right-odd (shifted so $C = (0, H)$) puts $B = (-z_x, H - z_y)$ in $\{x > 0, y \in (0, H)\}$; for $t$ not to hit $u = \{0\} \times [0, H]$ on $[H - z_y, H] \subset (0, H]$, its $y = H$ crossing $x(t(H)) = z_y(\sigma(t) - \sigma(z))$ must be $> 0$, forcing $\sigma(z) < \sigma(t)$.
  - *Height equality check:* If $z_y = \delta_t$, then $f(y(A)) = x(C) - x(A) = \delta_t(\sigma(z) - \sigma(t)) < 0$, contradicting $f > 0$. Thus $z_y < \delta_t$ strictly, giving $\sigma(z) < \sigma(t) < \sigma(\tilde{t}) < \min(\sigma(R_{-1}), \sigma(R_1))$.
  - In $P_2$, $x(t) - x(R_{-1})$ is $< 0$ at $y(A)$ and $> 0$ at $y(C)$, so $R_{-1} \cap t \ne \emptyset$ confines all cuts of Cycle 2 to $\{A, B'\}$, and both $A$ and $B'$ are forced **left-odd** in Cycle 2.
  - Pick any succeeding cut $v \in \{A, B'\}$ of Cycle 2 (exists since $S_2 \ge 2$). Every external vertex $w$ (outside $\{A, B, B', C\}$) lies strictly on the central arc of both $v$ (left-odd) and $C$ (right-odd), giving $x(v) < x(w) < x(C)$.
    - If $t_x \le 0$: $x(C) = x(B') + t_x \le x(B')$ and $x(C) = x(A) + t_x + z_x < x(A)$, contradicting $x(v) < x(w) < x(C)$.
    - If $t_x > 0$: $\sigma(t) < 0$, and by hypothesis (4) $E_- \notin \{R_{-1}, R_1\}$, so both endpoints $P_{\text{start}}, P_{\text{end}}$ of $E_-$ are external vertices (even if $z'$ is adjacent to $E_-$!). Hence $-(E_-)_x = x(P_{\text{start}}) - x(P_{\text{end}}) < x(C) - x(v) \le \max(t_x, t_x + z_x) = t_x$, contradicting $-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(t)\delta_t = t_x$.

Every case yields a contradiction, so $S_1 + S_2 \le 4$. $\square$

---

## 5. Exact Placement Partition, Multiplicities, and Non-Close Expectation Bounds

Fix a rising cyclic order $\pi$ of the $m$ rises $\{R_1, \dots, R_{m-2}, z_1, z_2\}$ ($m \ge 10$), with $m$ cyclic gaps indexed by $\mathbb{Z}/m\mathbb{Z}$ (gap $i$ immediately after $\pi_i$). Let $i_1, i_2 \in \mathbb{Z}/m\mathbb{Z}$ ($i_1 \ne i_2$) be the indices of $z_1, z_2$ in $\pi$, and write
$$Z_1 := \{i_1 - 1, i_1\}, \qquad Z_2 := \{i_2 - 1, i_2\}, \qquad Z := Z_1 \cup Z_2.$$
Note $|Z| = 4$ when $d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) \ge 2$, and $|Z| = 3$ when $d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) = 1$ ($z_1, z_2$ adjacent in $\pi$).

Partition all $m(m + 1)$ placements of $(L, U)$ on $\pi$ into **four pairwise disjoint classes**:
1. **Close placements $\mathcal{C}(\pi)$**: the $2m$ together placements and $2m$ neighboring placements ($d_{\mathbb{Z}/m\mathbb{Z}}(i, j) = 1$). Exact multiplicity: **$4m$**.
2. **Good (separated tall-flanked) placements $\mathcal{G}_2(\pi)$**:
   $$\mathcal{G}_2(\pi) := \{(i, j) : d_{\mathbb{Z}/m\mathbb{Z}}(i, j) \ge 2,\; i \notin Z,\; j \notin Z\}.$$
   *Separation check:* For any $(i, j) \in \mathcal{G}_2(\pi)$, both flanks of $L$ and both flanks of $U$ are tall ($i, j \notin Z$). The forward arc from gap $i$ to gap $j$ consists of $\pi_{i+1}, \dots, \pi_j$; since $d(i, j) \ge 2$, $i + 1 \ne j$, and since $i, j \notin Z$, both $\pi_{i+1}$ and $\pi_j$ are tall, giving **at least $2$ distinct tall rises** in the forward arc (and symmetrically in the backward arc). Hence every $(i, j) \in \mathcal{G}_2(\pi)$ satisfies $S(i, j) \le 2$ (and `058` Lemma 3(1), 3(3) apply verbatim).
3. **Pairable short-rise-adjacent placements $\mathcal{A}_2(\pi)$**:
   - If $d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) = 1$: set $\mathcal{A}_2(\pi) := \emptyset$.
   - If $d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) \ge 2$: let $\mathcal{A}_2(\pi)$ consist of all nonneighboring placements $(i, j)$ in which one secondary $t$ lies in $Z_r = \{i_r - 1, i_r\}$ for some $r \in \{1, 2\}$ and the other secondary $t'$ lies outside $Z \cup \{i_r - 2, i_r + 1\}$.
   *Separation check:* Since $d(i_1, i_2) \ge 2$, both flanks $\pi_{i_r - 1}, \pi_{i_r + 1}$ of $\{t, z_r\}$ are tall; since $t' \notin Z$, both flanks of $t'$ are tall; since $t' \notin \{i_r - 2, i_r - 1, i_r, i_r + 1\}$, the first tall rise leaving $\{t, z_r\}$ and the last tall rise entering $t'$ are distinct in both cyclic directions, giving $\ge 2$ tall rises in both arcs. Thus separation hypotheses (1)–(3) of Theorem 2 hold! Moreover, the map swapping $t$ between $i_r - 1$ (order $(t, z_r)$) and $i_r$ (order $(z_r, t)$) while fixing $\pi$ and $t'$ is a **free involution on $\mathcal{A}_2(\pi)$ within the same rising cycle $\pi$**!
4. **Excluded non-close placements $\mathcal{E}_2(\pi)$**: all remaining nonneighboring placements ($m(m - 3) - |\mathcal{G}_2(\pi)| - |\mathcal{A}_2(\pi)|$).

### Lemma 3 (Exact Multiplicity and Expectation Bounds on $\mathcal{A}_2, \mathcal{E}_2, \mathcal{G}_2$)
*In both Position A and Position B, for all $m \ge 10$:*
1. $\mathbb{E}_\pi\!\left[\sum_{(i, j) \in \mathcal{A}_2(\pi)} (S - 2)\right] \le \frac{16(m - 4)}{m - 1} < 16.$
2. $\mathbb{E}_\pi\!\left[\sum_{(i, j) \in \mathcal{E}_2(\pi)} (S - 2)\right] \le 256 + \frac{2(96m - 320)}{m - 1} < 448.$
3. $\mathbb{E}_\pi\!\left[\sum_{(i, j) \in \mathcal{G}_2(\pi)} (2 - S)\right] \ge \frac{2(m - 7)(m - 4)}{m - 1} = 2m - 20 + \frac{36}{m - 1} > 2m - 20.$
*Consequently,*
$$\mathbb{E}_\pi\!\left[\sum_{\mathcal{A}_2 \cup \mathcal{E}_2 \cup \mathcal{G}_2} (S - 2)\right] < 484 - 2m.$$

**Proof.**
1. **Bound on $\mathcal{A}_2$:** On each fixed $\pi$ with $d(i_1, i_2) \ge 2$, pair $(i_r - 1, j') \leftrightarrow (i_r, j')$ (for $t = L$) and $(j', i_r - 1) \leftrightarrow (j', i_r)$ (for $t = U$) inside $\mathcal{A}_2(\pi)$. By Theorem 2, each pair has combined surplus $(S_1 - 2) + (S_2 - 2) \le 0$ unless the exceptional outer tall rise ($E_-$ if $t_x > 0$, $E_+$ if $t_x < 0$) lies in $\{\pi_{i_r - 1}, \pi_{i_r + 1}\}$. For each of the $4$ choices of $(r, t) \in \{1, 2\} \times \{L, U\}$, that adjacency event has probability $\frac{2}{m - 1}$ in a uniform rising cycle $\pi$; when it occurs, there are at most $m - 4$ choices of $j'$ and each of the $2$ orders has $S-2\le1$ by the pointwise part of Theorem 2, contributing at most $2(m - 4)$. Summing over $(r, t)$ gives $\mathbb{E}_\pi[\sum_{\mathcal{A}_2} (S - 2)] \le 4 \cdot \frac{2}{m - 1} \cdot 2(m - 4) = \frac{16(m - 4)}{m - 1} < 16$.

2. **Bound on $\mathcal{E}_2$:**
   - *Case I ($d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) \ge 2$):* A nonneighboring placement $(i, j)$ outside $\mathcal{G}_2(\pi) \cup \mathcal{A}_2(\pi)$ either has $i \in Z$ and $j \in Z$ (one in $Z_1$, one in $Z_2$: at most $2 \cdot 2 \cdot 2 = 8$ placements) or has one secondary in $Z_r$ and the other in $\{i_r - 2, i_r + 1\} \setminus Z$ (for each $r \in \{1, 2\}$ and $t \in \{L, U\}$, at most $2$ placements: $(i_r - 1, i_r + 1)$ and $(i_r, i_r - 2)$, totaling $\le 8$ placements). Thus $|\mathcal{E}_2(\pi)| \le 16$, and Lemma 2(3) ($S - 2 \le 16$) gives $\sum_{\mathcal{E}_2(\pi)} (S - 2) \le 16 \cdot 16 = 256$.
   - *Case II ($d_{\mathbb{Z}/m\mathbb{Z}}(i_1, i_2) = 1$):* Occurs with exact probability $\frac{2}{m - 1}$. Here $|Z| = 3$ (three consecutive gaps), $\mathcal{A}_2(\pi) = \emptyset$, and $\mathcal{E}_2(\pi) = \{(i, j) : d(i, j) \ge 2,\; i \in Z \text{ or } j \in Z\}$ has exact cardinality $3(m - 3) + 3(m - 3) - 2 = 6m - 20$ (exact multiplicity check: $|\mathcal{G}_2(\pi)| = (m - 4)(m - 5)$, and $4m + (6m - 20) + (m - 4)(m - 5) = m(m + 1)$). Charging $S - 2 \le 16$ gives $\sum_{\mathcal{E}_2(\pi)} (S - 2) \le 16(6m - 20) = 96m - 320$, whose contribution to the expectation is $\frac{2}{m - 1}(96m - 320) < 192$.
   Summing Cases I and II yields $\mathbb{E}_\pi[\sum_{\mathcal{E}_2} (S - 2)] < 256 + 192 = 448$.

3. **Saving on $\mathcal{G}_2$:** There are $m - 4$ bulk tall rises. In Position A, $m_- + m_+ = m - 4$ gives $2m_-$ ordered pairs $(E_-, R), (R, E_-)$ ($\sigma(R) < 0$) bracketing $\sigma(L)$ on the negative side of $0$ and $2m_+$ ordered pairs $(E_+, R), (R, E_+)$ ($\sigma(R) > 0$) bracketing $\sigma(U)$ on the positive side of $0$. In Position B, all $m - 4$ bulk tall rises have $\sigma(R) < 0$, giving $2(m - 4)$ ordered pairs bracketing $\sigma(L)$ on the negative side of $0$. Each of the $2(m - 4)$ qualifying ordered pairs of distinct tall rises appears adjacently in $\pi$ with probability $\frac{1}{m - 1}$; its tall-tall gap $i$ avoids $Z$ automatically and leaves at least $m - 3 - |Z| \ge m - 7$ good gaps $j \notin \{i - 1, i, i + 1\} \cup Z$. Each such $(i, j) \in \mathcal{G}_2(\pi)$ saves $\ge 1$ (and when both $i$ and $j$ are defective brackets simultaneously, $S(i, j) = 0$ saves $2 = 1 + 1$, with no overcounting). Hence $\mathbb{E}_\pi[\sum_{\mathcal{G}_2} (2 - S)] \ge \frac{2(m - 7)(m - 4)}{m - 1} = 2m - 20 + \frac{36}{m - 1} > 2m - 20$. $\square$

---

## 6. Close-Placement Estimate in All Three Cases and Proof of Theorem 1

On a rising cycle $\pi$, set $v_r := (\pi_r)_x$ ($\sum_{r=0}^{m-1} v_r = -w$), $X_k - X_{k-1} = v_k$ ($X_{k+m} = X_k - w$), and centered gap coordinates $F_0 = 0$, $F_r - F_{r-1} = v_r + w/m$ ($F_m = 0$). Let $K_- := \#\{k : F_k \le \min F + w\}$ and $K_+ := \#\{k : F_k \ge \max F - w\}$.

### Lemma 4 (Near-Extremal Close Surplus, Small-Ball Bound, and Wrong-Sense Rarity)
*Assume $m \ge 10$ and $w > 0$ (Position A or Position B).*
1. **Near-extremal close surplus:** *On every rising cycle $\pi$,*
   $$\sum_{\mathcal{C}(\pi)} (S - 2) \le 1952 + 154(K_- + K_+).$$
2. **Boolean-chain small-ball bound:** *If $g$ is the maximum size of a disjoint matching of rising pairs with $|v_{b_t} - v_{a_t}| \ge w/8$, then*
   $$154\,\mathbb{E}_\pi[K_- + K_+] < 616\sqrt{17}\,(g + 1)^{-1/4} m.$$
3. **Middle-sector crossings & wrong-sense rarity:** *At any index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $\{z_1, z_2, E_-, E_+\}$ and satisfies $|v_r| < w/4$, `056` Lemma 7(1)–(2) hold verbatim ($|UL(i)| \le 3$ in $\{-1, 0, 1\}$, $|LU(i)| \le 3$ in $\{1, 2, 3\}$, neighboring $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd). Moreover, on any $\pi$, at most $120$ indices $i$ admit any of the $8$ wrong-sense cut types (at most $11$ per each of the $4$ together types, and at most $19$ per each of the $4$ neighboring types).*

**Proof.**
1. Fix a global minimizer $j_{\min}$ and maximizer $j_{\max}$ of $F$. At any index $i$ at cyclic distance $> 8$ from $\{j_{\min}, j_{\max}\}$ whose $7$-rise neighborhood avoids $\{z_1, z_2, E_-, E_+\}$, all $7$ local rises are tall and lie in $(\sigma(L), \sigma(U))$, and every local gap $k \in \{i - 1, i, i + 1, i + 2\}$ lies at cyclic distance $\ge 9 - 2 = 7 \ge 4$ from $j_{\min}, j_{\max}$. By the **four-rises test** (Lemma 2(2)), $j_{\min}$ and $j_{\max}$ lie strictly on the central arc, so the proof of `056` Lemma 6(1) applies verbatim in both Position A and Position B: any positive close surplus at $i$ forces some local gap $k \in \{i - 1, i, i + 1, i + 2\}$ into $K_- \cup K_+$. Charging $\le 64$ to the $\le 14$ indices containing $z_1$ or $z_2$ in their $7$-rise neighborhood ($896$), and $\le 22$ to the remaining $\le 14 + 34 + 7(K_- + K_+)$ affected indices ($1056 + 154(K_- + K_+)$), yields $1952 + 154(K_- + K_+)$.
2. Purely a 1D inequality on $v_0, \dots, v_{m-1}$ (`056` Lemma 6(2) with $\gamma = 1/8$, $M_{\text{ch}} = 17$).
3. When $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $\{z_1, z_2, E_-, E_+\}$, all $7$ local rises are tall and lie in $(\sigma(L), \sigma(U))$, so all local crossings and level returns in `056` Lemma 7(1)–(2) use only tall rises and hold verbatim. For wrong-sense rarity, compare two indices that admit the same wrong-sense type. A fixed exterior slot type has a fixed offset from $i$ to a rising-only gap. Write $P,Q$ for the corresponding uncentered coordinates at the two indices in forward order. At cyclic distance at least six for together placements and at least ten for neighboring placements, each distant gap has at least four rises on either side of the cut. Thus both distant gaps are on their respective central arcs. A right-odd cut before the cluster would give $Q+w<P$ and $P<Q$. A left-odd cut after the cluster would give $Q>P$ and $P-w>Q$. Here the $w$ adjustment comes from passing both secondary steps, or from the uncentered period $-w$ in the wrapped comparison. Both pairs of inequalities are impossible. Fixing one index per type confines the others to the radius-five or radius-nine cyclic neighborhood, giving bounds $11$ and $19$ per type and $4(11)+4(19)=120$ in total. $\square$

### Lemma 5 (Coupled Together-Order Exclusion via the Four-Rises Test)
*Assume $g < G$ and every unmarked rise (outside the $\le 2G$ matching endpoints and $\{z_1, z_2, E_-, E_+\}$) satisfies $|v_r| < w/4$.*
1. **Position A ($\sigma(L) < 0 < \sigma(U)$):** *Call $i$ **ordinary** if $\{R_{i-2}, \dots, R_{i+4}\}$ avoids all marked rises, $E_- \notin \{R_{i-4}, \dots, R_{i+6}\}$, and $i$ is not among the $\le 120$ rare wrong-sense indices. Then at every ordinary $i$, both neighboring placements have $S \le 2$ and*
   $$|UL(i)| + |LU(i)| - 4 \le \mathbf{1}_{(R_i)_x (R_{i+1})_x < 0}.$$
2. **Position B ($\sigma(L) < \sigma(U) < 0$):** *Call $\pi$ **typical** if $E_-$ is adjacent on at least one side to a bulk tall rise $R^*$; let $P^* = (R_{k_1}, R_{k_2})$ ($k_2 = k_1 + 1$) be one such $2$-edge subpath. On a typical $\pi$, call $i$ **ordinary** if $\{R_{i-2}, \dots, R_{i+4}\}$ avoids all marked rises, $\{R_{k_1}, R_{k_2}\} \cap \{R_{i-4}, \dots, R_{i+6}\} = \emptyset$, and $i$ is not among the $\le 120$ rare wrong-sense indices. Then at every ordinary $i$, both neighboring placements have $S \le 2$ and*
   $$|UL(i)| + |LU(i)| - 4 \le 0.$$

**Proof.**
In both positions, neighboring $S \le 2$ holds at every ordinary $i$ by Lemma 4(3).
1. **Position A:** As in the [one-short-rise exclusion](003-one-short-rise-one-one.md#7-close-placement-surplus-and-proof-of-theorem-1), at an ordinary index $|UL(i)|\le2+\mathbf{1}_{(R_i)_x<0}$ and $|LU(i)|\le2+\mathbf{1}_{(R_{i+1})_x<0}$. These give the claim unless both abscissas are negative. If $(R_i)_x < 0$, $(R_{i+1})_x < 0$, and $|UL(i)| + |LU(i)| \ge 5$, then $(U, L)$ has a left-odd cut at slot $-1$ or $0$ (coordinate $\ge X_i$) and $(L, U)$ has a right-odd cut at slot $2$ or $3$ (coordinate $\le X_i + w$). Writing $E_- = R_k$ in the forward lift $i < k < i + m$, avoiding $\{R_{i-4}, \dots, R_{i+6}\}$ gives $i + 7 \le k \le i + m - 5$.
   - The end of $E_-$ (gap $k$, coordinate $X_k + w$) has $\ge 7 \ge 4$ rises after slot $-1$/$0$ and $\ge (i + m - 1) - (i + m - 5) = 4$ rises before slot $-1$/$0$; Lemma 2(2) gives $X_k + w > X_i$.
   - The start of $E_-$ (gap $k - 1$, coordinate $X_{k-1} + w$) has $\ge 5 \ge 4$ rises after slot $2$/$3$ and $\ge 6 \ge 4$ rises before slot $2$/$3$; Lemma 2(2) gives $X_{k-1} < X_i$.
   Combining yields $-(E_-)_x = X_{k-1} - X_k < w$, contradicting $-(E_-)_x > L_x > w$.
2. **Position B:** Every bulk tall rise has $(R_r)_x < 0$. If $|UL(i)| + |LU(i)| \ge 5$, then $(U, L)$ has a left-odd cut at coordinate $\ge X_i$ and $(L, U)$ has a right-odd cut at coordinate $\le X_i + w$. Avoiding $\{R_{i-4}, \dots, R_{i+6}\}$ gives $i + 7 \le k_1 < k_2 = k_1 + 1 \le i + m - 5$.
   - The end of $R_{k_2}$ (gap $k_2$) has $\ge 8 \ge 4$ rises after slot $-1$/$0$ and $\ge 4$ rises before slot $-1$/$0$, giving $X_{k_2} + w > X_i$.
   - The start of $R_{k_1}$ (gap $k_1 - 1$) has $\ge 5 \ge 4$ rises after slot $2$/$3$ and $\ge 6 \ge 4$ rises before slot $2$/$3$, giving $X_{k_1 - 1} < X_i$.
   Combining yields $-(E_-)_x - (R^*)_x = X_{k_1 - 1} - X_{k_2} < w$, contradicting $-(E_-)_x - (R^*)_x > L_x + U_x = w$. $\square$

### Completion of the Proof of Theorem 1
Set $G := 5 \times 10^{13}$, so $616^4 \cdot 17^2 = 41{,}612{,}201{,}365{,}504 < G + 1$ and $616\sqrt{17}(G + 1)^{-1/4} < 1$. By Lemma 3, $\mathbb{E}_\pi[\sum_{\mathcal{A}_2 \cup \mathcal{E}_2 \cup \mathcal{G}_2} (S - 2)] < 484 - 2m$. Let $g$ be the maximum size of a disjoint matching of rising pairs with $|v_{b_t} - v_{a_t}| \ge w/8$.

- **Case 1 ($g \ge G$):** By Lemma 4(1)–(2), $\mathbb{E}_\pi[\sum_{\mathcal{C}} (S - 2)] < 1952 + m$. Total expected surplus is $< 2436 - m \le 0$ for all $m \ge 2436$.
- **Case 2 ($g < G$, some unmarked rise has $|v_j| \ge w/4$):** Mark the $\le 2G$ matching endpoints plus $\{z_1, z_2, E_-, E_+\}$ ($k \le 2G + 4$ marked rises). All unmarked rises share a common sign with $|v_j| > w/8$ and (for $m \ge 16$) $|v_j + w/m| > w/16$, so partitioning the $m$ gaps into $k$ monotone blocks puts $\le 17$ gaps of each block in $K_-$ and $\le 17$ in $K_+$, giving $K_- + K_+ \le 34(2G + 4)$ deterministically. By Lemma 4(1), $\sum_{\mathcal{C}} (S - 2) \le 1952 + 5236(2G + 4)$, so total expected surplus is
  $$< 5236(2G + 4) + 2436 - 2m \le 0 \qquad \text{for all } m \ge M_2 := 2618(2G + 4) + 1218.$$
- **Case 3 ($g < G$, every unmarked rise has $|v_j| < w/4$):**
  - *Position A:* On every $\pi$, at most $14$ indices contain $z_1$ or $z_2$ in their $7$-rise neighborhood (surplus $\le 64$ each, total $\le 896$), and at most $7(2G + 2) + 4 + 120$ other indices are non-ordinary (surplus $\le 22$ each, total $\le 154(2G + 2) + 2728$). By Lemma 5(1), ordinary indices contribute at most the number of sign changes of $(R_i)_x$ around $\pi$, which is $\le m$. Total expected surplus is $< 154(2G + 2) + 4108 - m \le 0$ for all $m \ge 154(2G + 2) + 4108 < M_2$.
  - *Position B:* A rising cycle $\pi$ is atypical iff both neighbors of $E_-$ in $\pi$ belong to $\{E_+, z_1, z_2\}$ ($3 \cdot 2 = 6$ ordered pairs), which occurs with exact probability $\frac{6}{(m - 1)(m - 2)}$. On any atypical cycle, $\sum_{\mathcal{C}} (S - 2) \le 14 \cdot 64 + (m - 14) \cdot 22 = 22m + 588$, contributing at most $\frac{6(22m + 588)}{(m - 1)(m - 2)} \le 1$ (for all $m \ge 159$) to the expectation. On every typical cycle, Lemma 5(2) gives $\le 0$ at every ordinary index, while non-ordinary indices contribute at most $896 + 22[7(2G + 2) + 5 + 120] = 154(2G + 2) + 3646$. Total expected surplus is $< 154(2G + 2) + 4131 - 2m \le 0$ for all $m \ge 77(2G + 2) + 2066 < M_2$.

In all cases $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$ for all $m \ge M_2$, proving $p(s) \le p(s') \le 2/(n - 1)$. $\blacksquare$

---

## 7. Parallel secondary slopes

The same threshold applies if $\sigma(L)=\sigma(U)=s_0$. In this case, the tall-rise tail condition puts every bulk tall rise exactly at slope $s_0$. Keep all heights fixed and change the secondary slopes to $s_0-\eta$ and $s_0+\eta$ by changing their horizontal components. Compensate the resulting horizontal sum on $E_-$. For all sufficiently small $\eta>0$, the two outer tall rises retain their strict signs relative to the new secondary slopes, and all bulk tall rises lie strictly between the new slopes. The list stays closed and arbitrarily close to the original. Openness of simplicity therefore gives $p(s)\le p(s_\eta)$ for small enough $\eta$. Apply Theorem 1 to $s_\eta$ with the same $m$, $\delta_{\max}$ and tail ranks.

## 8. Dependency Audit & Reproduction

| Component | Source | Status |
| :--- | :--- | :--- |
| $\mathrm{GL}_2(\mathbb{R})$ invariance, cyclic ratio, collinear & depth-2 bounds, openness | `Rwd/Symmetries.lean`, `Rwd/HalfPlane.lean`, `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk |
| Two-stage exact $(1, 1)$ perturbation ($\sigma(L) < \sigma(U)$) | Lemma 1 | Proved above |
| Four-rises test & universal $S \le 18$ bound | Lemma 2 | Proved above |
| Two-short-rise Coupled Pair Theorem ($S_1 + S_2 \le 4$) | Theorem 2 | Proved above and stress-tested by the reproduction script |
| Exact 4-way partition & expectation bounds ($\mathcal{A}_2 < 16$, $\mathcal{E}_2 < 448$, $\mathcal{G}_2 > 2m - 20$) | Lemma 3 | Proved above and stress-tested by the reproduction script |
| Near-extremal $K_\pm$, Boolean-chain small-ball, wrong-sense rarity ($\le 120$) | `056` Lemmas 6–7 + Lemma 4 | Proved above |
| Coupled together-order exclusion (Pos A via $E_-$, Pos B via $(E_-, R^*)$, four-rises test) | Lemma 5 | Proved above and stress-tested by the reproduction script |

Run `python3 notes/scripts/two-short-rise-one-one/verify.py` (exact integer / `Fraction` arithmetic, zero external dependencies) to check all constants, multiplicity identities, threshold inequalities, all $720$ labeled rising cycles on each of five $n = 10$ full-partition and pairing fixtures (covering both $d(z_1, z_2) = 1$ and $d(z_1, z_2) \ge 2$, height equalities, Positions A & B, and centered $w = 0$), and two $n = 17$ coupled together-order exclusion fixtures.
