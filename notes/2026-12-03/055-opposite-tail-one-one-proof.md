Status: PROVED-INFORMAL (Gemini 4 Neon, independently checked in this repository).

# Exact $2/(n-1)$ Bound for Depth-Three Opposite-Tail Rank $(1,1)$ Lists

- **Repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `d41ef4ac7735111011d24697b986a51749bb36bb`
- **Track**: Track C (depth-three individual-drop frontier; closes the remaining opposite-tail rank $(1,1)$ family left open by `notes/2026-12-03/021-one-one-angular-remainder.md` and `notes/2026-12-03/039-three-descents-cubic-error.md`)

## 1. Theorem Statement

**Theorem.** Let $s$ be a closed planar list of length $n = m + 3$ with exact closed Tukey depth $3$. Suppose that in some Cartesian coordinate system $(x, y)$ there are three strictly descending labels $u, t_1, t_2$ ($y < 0$) and $m$ strictly rising labels $R_1, \dots, R_m$ ($y > 0$) satisfying:

1. **Individual-drop height threshold**: $(R_j)_y > \max(-t_{1y}, -t_{2y})$ for every $j \in \{1, \dots, m\}$.
2. **Opposite tail ranks $(1,1)$**: Defining the inverse slope $\sigma(v) := v_x / v_y$, exactly one rising label $E_-$ satisfies $\sigma(E_-) < \min(\sigma(t_1), \sigma(t_2))$ and exactly one rising label $E_+$ satisfies $\sigma(E_+) > \max(\sigma(t_1), \sigma(t_2))$ (the remaining $m - 2$ rising labels lie in $[\min(\sigma(t_1), \sigma(t_2)), \max(\sigma(t_1), \sigma(t_2))]$).
3. **Between-secondaries distinguished slope**: $\min(\sigma(t_1), \sigma(t_2)) \le \sigma(u) \le \max(\sigma(t_1), \sigma(t_2))$.
4. **Nonzero transverse secondary drift**: $t_1 + t_2$ has nonzero transverse component relative to $u$, i.e., $\det(u, t_1 + t_2) \ne 0$.

Then there exists an explicit absolute constant $M_0$ (independent of all step lengths and slopes; e.g., $M_0 = 5236(2G + 2) + 1064 < 6 \times 10^{17}$ with $G = 5 \times 10^{13}$) such that for all $m \ge M_0$,
$$p(s) \le \frac{2}{n - 1}.$$

In particular, combined with `021-one-one-angular-remainder.md` and `003-centered-secondary-clusters.md`, this removes the remaining $O(1)$ discrepancy in the Track C raw-deletion budget for opposite tail ranks $(1,1)$.

---

## 2. Overview of the Proof & Resolution of the $O(1)$ Discrepancy

Under raw deletion of $u$, each fixed rising cyclic order $\pi$ has $m(m+1)$ placements of the two secondary descents $L, U$ ($4m$ close placements and $m(m-3)$ nonneighboring placements). Letting $S$ be the number of simple reinsertion slots for $u$ in a residual cycle, the cyclic-ordering ratio identity (`Rwd.StepList.treatProb_eq_cyclicOrdering_ratio`) gives
$$p(s) = \frac{2}{n - 1} + \frac{1}{(n - 1) m (m + 1)} \, \mathbb{E}_\pi \!\left[ \sum_{\text{placements}} (S - 2) \right].$$
It therefore suffices to prove $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$ for all $m \ge M_0$.

In the prior relay drafts (`039` and `021`), the nonneighboring placements save at least $2(m-2)(m-3)/(m-1) > 2m - 8$ in expectation via singleton bracket defects (`006`), while in the small-projection regime (Subcase 2b below, where all unmarked rises satisfy $|f(R)| < w/4$), the individual together-placement bounds $|UL(i)| \le 3$ and $|LU(i)| \le 3$ from `017` yielded a combined close surplus of up to $2(m - p_+) + O(1)$, where $p_+$ is the number of rises with positive transverse increment. When $p_+ = O(1)$, this left an $O(1)$ discrepancy against the $2m - 8$ separated saving.

The key new ingredient is **Lemma 8 (Coupled Together-Order Exclusion via $E_-$)**: after normalizing $u = (0, -H)$ and reflecting so $w := L_x + U_x > 0$, the lower exceptional rise necessarily satisfies
$$-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(L)\delta_L = L_x = w - U_x > w.$$
At any ordinary gap $i$ (whose 7-rise neighborhood is unmarked and which avoids the $O(1)$ rare wrong-sense indices), if both adjacent rises have negative transverse increment ($(R_i)_x < 0$ and $(R_{i+1})_x < 0$), then $(U, L)$ and $(L, U)$ **cannot both** use an exterior slot: a left-odd cut of $(U, L)$ at slot $-1$ or $0$ forces $x \ge X_i$ to lie strictly left of the end of $E_-$, while a right-odd cut of $(L, U)$ at slot $2$ or $3$ forces $x \le X_i + w$ to lie strictly right of the start of $E_-$, yielding $X_k + w > X_i > X_{k-1}$ and hence $-(E_-)_x < w$, a contradiction. Consequently, at every ordinary gap $i$,
$$|UL(i)| + |LU(i)| - 4 \le \mathbf{1}_{(R_i)_x (R_{i+1})_x < 0}.$$
Summing over all ordinary gaps on any rising cycle yields at most $2\min(p_+, m - p_+) \le m$ (and at most $\frac{m^2}{2(m-1)}$ on average), leaving a linear margin of at least $m - O(1)$ against the $2m - 8$ separated saving.

---

## 3. Complete Self-Contained Proof

### Lemma 1 (Normalization and Passage from Ties to Generic Slopes)

*Without loss of generality, to prove $p(s) \le 2/(n-1)$ for all $m \ge M_0$ under the hypotheses of the Theorem, it suffices to prove the bound for closed lists $s'$ with $u = (0, -H)$ ($H > 0$), secondary descents $L = (L_x, -\delta_L)$ and $U = (U_x, -\delta_U)$ ($\delta_L, \delta_U > 0$), and $m$ rises $R_1, \dots, R_m$ satisfying:*
1. $(R_j)_y > \max(\delta_L, \delta_U)$ *for all* $j$;
2. $w := L_x + U_x > 0$, $L_x > w > 0$, *and* $U_x < 0$ *(so $\sigma(L) < 0 = \sigma(u) < \sigma(U)$)*;
3. *strict slope inequalities:*
   $$\sigma(E_-) < \sigma(L) < \sigma(R) < \sigma(U) < \sigma(E_+), \qquad \sigma(R) \ne 0 \quad (\forall R \notin \{E_-, E_+\});$$
4. $-(E_-)_x > L_x > w$.

*(Notice that exact Tukey depth 3 is not needed after passing to the generic list $s'$.)*

**Proof.** Label the secondaries $L, U$ so that $\sigma(L) \le \sigma(U)$. We cannot have $\sigma(L) = \sigma(U) = \sigma(u)$, for then $L, U, u$ would all be parallel and $\det(u, L+U) = 0$, contradicting hypothesis 4. Hence $\sigma(L) < \sigma(U)$ strictly.

By $\mathrm{GL}_2(\mathbb{R})$ invariance of $p(s)$ (`Rwd.StepList.treatProb_mapLinear`), apply the unit-determinant shear $(x, y) \mapsto (x - \sigma(u)y, y)$. This preserves all $y$-coordinates, closedness, and $\det(u, L+U) \ne 0$, shifts every slope by $-\sigma(u)$, and maps $u$ to $(0, -H)$ with $H = -u_y > 0$ and $\sigma(u) = 0$. Now $\sigma(L) \le 0 \le \sigma(U)$ with $\sigma(L) < \sigma(U)$, and $w := L_x + U_x \ne 0$.

To remove all slope ties, invoke openness of simplicity (`Rwd.StepList.exists_pos_treatProb_le_of_close`): there exists $\epsilon > 0$ such that every closed list $s'$ within $\ell_\infty$-distance $\epsilon$ of $s$ satisfies $p(s) \le p(s')$. Shrink $\epsilon$ if necessary so that
$$\epsilon < \frac{1}{4}\min\!\Big(|w|, \; (\sigma(L) - \sigma(E_-))(E_-)_y, \; (\sigma(E_+) - \sigma(U))(E_+)_y, \; (\sigma(U) - \sigma(L))\min(\delta_L, \delta_U, \min_j (R_j)_y)\Big).$$
Choose the perturbation small enough to preserve all existing strict slope comparisons. Perturb **only the $x$-coordinates** (keeping all $y$-coordinates fixed, so $(R_j)_y > \max(\delta_L, \delta_U)$ holds unchanged) by choosing $0 < \eta_2 \ll \eta_1 \ll \epsilon / (m + 2)$:
- Set $\Delta x_u = 0$ (so $\sigma'(u) = 0$).
- If $\sigma(L) = 0$, set $\Delta x_L = +\eta_1$ (making $\sigma'(L) = -\eta_1/\delta_L < 0$); otherwise $\Delta x_L = 0$.
- If $\sigma(U) = 0$, set $\Delta x_U = -\eta_1$ (making $\sigma'(U) = +\eta_1/\delta_U > 0$); otherwise $\Delta x_U = 0$. (Since $\sigma(L) < \sigma(U)$, at most one of $\sigma(L), \sigma(U)$ is $0$.)
- For each bulk rise $R \notin \{E_-, E_+\}$:
  - if $\sigma(R) = \sigma(L)$, set $\Delta x_R = +\eta_2$ (if $\sigma(L) = 0$, this makes $\sigma'(R) > 0 > \sigma'(L)$; if $\sigma(L) < 0$, this makes $\sigma'(L) < \sigma'(R) < 0$);
  - if $\sigma(R) = \sigma(U)$, set $\Delta x_R = -\eta_2$ (symmetrically $\sigma'(R) < \sigma'(U)$ and $\sigma'(R) \ne 0$);
  - if $\sigma(R) = 0$ and $\sigma(L) < 0 < \sigma(U)$, set $\Delta x_R = +\eta_2$ (so $0 < \sigma'(R) < \sigma'(U)$);
  - otherwise set $\Delta x_R = 0$.
- Let $S_\Delta$ be the sum of all $\Delta x$ assigned above ($|S_\Delta| \le \eta_1 + m\eta_2 < \epsilon / 2$). To preserve closedness ($\sum \Delta x = 0$), if $S_\Delta > 0$, set $\Delta x_{E_-} = -S_\Delta$ and $\Delta x_{E_+} = 0$ (strictly decreasing $\sigma(E_-)$, so $\sigma'(E_-) < \sigma(E_-) < \sigma'(L)$); if $S_\Delta \le 0$, set $\Delta x_{E_+} = -S_\Delta \ge 0$ and $\Delta x_{E_-} = 0$ (increasing $\sigma(E_+)$, so $\sigma'(E_+) \ge \sigma(E_+) > \sigma'(U)$).

The resulting closed list $s'$ lies within $\epsilon$ of $s$, satisfies $p(s) \le p(s')$, has $w' = L'_x + U'_x \ne 0$, and satisfies all strict slope inequalities in item 3. If $w' < 0$, apply the horizontal reflection $(x, y) \mapsto (-x, y)$ (which preserves $u$, $y$-coordinates, and $p(s')$, negates all slopes, swaps $L \leftrightarrow U$ and $E_- \leftrightarrow E_+$, and flips $w' \mapsto -w' > 0$). Finally, since $\sigma(E_-) < \sigma(L) < 0$ and $(E_-)_y > \delta_L$,
$$-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(L)\delta_L = L_x = w - U_x > w. \qquad \square$$

From now on we work with a normalized generic list as in Lemma 1, with $m \ge 6$ and $D := \delta_L + \delta_U$. Note that
$$H = \sum_{j=1}^m (R_j)_y - D > m \max(\delta_L, \delta_U) - D \ge (m - 2)\max(\delta_L, \delta_U) \ge 4\max(\delta_L, \delta_U) \ge 2D > D.$$

---

### Lemma 2 (Central-Arc Sign, Two-Rises Test, and Universal Slot Bounds)

*Consider any residual cycle (cyclic order of $\{L, U, R_1, \dots, R_m\}$) and any slot where inserting $u = (0, -H)$ yields a simple closed polygon. Translate the residual open path so that it starts at $(0, 0)$ (bottom of $u$) and ends at $(0, H)$ (top of $u$).*

1. **Central-arc dichotomy**: *The first visit to height $y = H$ strictly follows the last visit to height $y = 0$. The open subpath between them (the **central arc**) lies entirely in $\{x > 0\}$ (call the insertion **left-odd**) or entirely in $\{x < 0\}$ (call it **right-odd**).*
2. **Two-rises test**: *Every vertex $v$ of the residual open path that has at least two rising steps strictly before it and at least two rising steps strictly after it lies strictly on the central arc. In particular, $x(v) > 0$ for left-odd and $x(v) < 0$ for right-odd.*
3. **Universal slot bounds**: *Call a slot **nonlocal** if the two edges immediately before it and the two edges immediately after it are all rises. At most one nonlocal slot can be left-odd (the strict global minimum of $x$ on the residual cycle) and at most one can be right-odd (the strict global maximum of $x$). Consequently:*
   - *every together placement has $S \le 2 + 5 = 7$ (at most 5 local slots);*
   - *every neighboring placement has $S \le 2 + 6 = 8$ (at most 6 local slots);*
   - *every residual cycle has $S \le 2 + 8 = 10$;*
   - *the four close placements at any fixed index $i$ have combined surplus over $8$ at most $2(7-2) + 2(8-2) = 22$.*

**Proof.**
1. Any subpath from a visit to $y = H$ to a later visit to $y = 0$ must drop by at least $H$, impossible since the total drop of all descending steps in the residual path is $D < H$. Thus the last visit to $y = 0$ strictly precedes the first visit to $y = H$. Every point of the open central arc has $0 < y < H$ and avoids the closed segment $u = \{0\} \times [0, H]$ by simplicity, so by connectedness (1D IVT on $x(t)$) it lies entirely in $\{x > 0\}$ or entirely in $\{x < 0\}$.
2. If $v$ has at least two rises before it, then every point on the path at or after $v$ has height at least $2\max(\delta_L, \delta_U) - D > 0$, so $v$ strictly follows the last visit to $y = 0$. Symmetrically, if $v$ has at least two rises after it, every point at or before $v$ has height $< H$, so $v$ strictly precedes the first visit to $y = H$.
3. At a nonlocal slot, every proper nonempty prefix either consists of one rise (height $> 0$) or contains the first two rises (total rise $> D$, hence height $> 0$); symmetrically every proper nonempty suffix has height $> 0$. Thus every vertex other than the cut vertex lies on the central arc, forcing a left-odd (resp. right-odd) nonlocal cut to be the unique strict global minimum (resp. maximum) of $x$ on the residual cycle. Counting slots within distance 2 of $\{L, U\}$ gives 5 local slots for together placements ($R_{i-1}, R_i, U, L, R_{i+1}, R_{i+2}$), 6 for neighboring placements ($R_{i-1}, R_i, U, R_{i+1}, L, R_{i+2}$), and at most 8 in general. $\square$

---

### Lemma 3 (Nonneighboring Placements: $S \le 2$ and Expected Saving $> 2m - 8$)

*On any rising cycle $\pi$:*
1. *Every nonneighboring placement of $L$ and $U$ (distinct gaps separated by at least two rises in both cyclic directions) satisfies $S \le 2$.*
2. *Averaged over a uniformly random rising cycle $\pi$, the nonneighboring placements satisfy*
   $$\mathbb{E}_\pi \!\left[ \sum_{\text{nonneigh}} (2 - S) \right] \ge \frac{2(m - 2)(m - 3)}{m - 1} = 2m - 8 + \frac{4}{m - 1} > 2m - 8.$$

**Proof.** This audits and self-contains `031-separated-secondary-gaps.md` and `006-distinguished-slope-deficits.md`.

In a nonneighboring placement, every nonempty proper prefix or suffix of the residual open path that contains at least one rise has strictly positive height (if it contains one descent, one rise exceeds $\max(\delta_L, \delta_U)$; if it contains both descents, it must also contain at least two rises, exceeding $D$). Hence:
- At a slot between two rises, every other vertex lies on the central arc.
- At a slot adjacent to a singleton descent $t \in \{L, U\}$ (vertices $Q_0$ before $t$ and $Q_1 = Q_0 + t$ after $t$), every vertex outside $\{Q_0, Q_1\}$ lies on the central arc.

Thus, for each sense (left-odd or right-odd), at most one run (empty or singleton) can supply cuts: if two distinct runs supplied left-odd cuts at $v, v'$, each would lie on the other's central arc, giving $x(v) < x(v')$ and $x(v') < x(v)$, a contradiction.

Now examine a singleton run $(b, t, c)$ with bounding rises $b, c$ and drop $\delta_t = -t_y < \min(b_y, c_y)$. Over the open height interval $(y(Q_1), y(Q_0))$ of length $\delta_t$, $b$ and $c$ are graphs of $x$ over $y$:
- at $y = y(Q_0)$, $b$ is at $x(Q_0)$ and $c$ is at $x(Q_0) + (\sigma(c) - \sigma(t))\delta_t$;
- at $y = y(Q_1)$, $c$ is at $x(Q_1)$ and $b$ is at $x(Q_1) + (\sigma(t) - \sigma(b))\delta_t$.

Hence $b$ and $c$ intersect inside $(y(Q_1), y(Q_0))$ if and only if $\sigma(t)$ lies strictly between $\sigma(b)$ and $\sigma(c)$ (a **defective** singleton).
- If $(b, t, c)$ is **embedded** (say $\sigma(b), \sigma(c) > \sigma(t)$): at $Q_0$, the crossing of $c$ at $y = y(Q_0)$ is at $x(Q_0) + (\sigma(c) - \sigma(t))\delta_t > x(Q_0)$ and is the last visit to $y(Q_0)$, so $Q_0$ can only be left-odd; at $Q_1$, the crossing of $b$ at $y = y(Q_1)$ is at $x(Q_1) + (\sigma(t) - \sigma(b))\delta_t < x(Q_1)$ and, after lifting the incoming flank by the period, is the first visit to $y(Q_1) + H$, so $Q_1$ can only be right-odd. (Reverse signs if $\sigma(b), \sigma(c) < \sigma(t)$.) Thus an embedded singleton supplies at most one cut per sense.
- If $(b, t, c)$ is **defective**, $b$ and $c$ intersect, so every simple cut must lie in $\{Q_0, Q_1\}$ (forcing $S \le 2$; if both singletons are defective, $S = 0$). Furthermore:
  - If $\sigma(b) < \sigma(t) < \sigma(c)$, both $Q_0$ and $Q_1$ force left-odd cuts. At $Q_0$, $b$ is the last step of the residual path and approaches $(0, H)$ from the central arc $\{x > 0\}$, requiring $b_x < 0$ (i.e., $\sigma(b) < 0$); at $Q_1$, $c$ is the first step and leaves $(0, 0)$ into $\{x > 0\}$, requiring $c_x > 0$ (i.e., $\sigma(c) > 0$).
  - Symmetrically, if $\sigma(b) > \sigma(t) > \sigma(c)$, both $Q_0$ and $Q_1$ force right-odd cuts, with $Q_0$ requiring $\sigma(b) > 0$ and $Q_1$ requiring $\sigma(c) < 0$.

Therefore, if $(b, t, c)$ is defective and $\sigma(b), \sigma(c)$ have the **same sign**, then at most one of $Q_0, Q_1$ can succeed, giving $S \le 1$ (saving $\ge 1$).

In our $(1,1)$ list, let $m_-$ (resp. $m_+$) be the number of bulk rises with $R_x < 0$ (resp. $R_x > 0$), so $m_- + m_+ = m - 2$.
- Any gap adjacent to $E_-$ whose other rise $R$ has $R_x < 0$ is a same-sign bracket of $\sigma(L)$, saving $\ge 1$ for $L$ there and $U$ in any of the $m - 3$ nonneighboring gaps.
- Any gap adjacent to $E_+$ whose other rise $R$ has $R_x > 0$ is a same-sign bracket of $\sigma(U)$, saving $\ge 1$ for $U$ there and $L$ in any of the $m - 3$ nonneighboring gaps.
- Whenever both occur simultaneously in a nonneighboring placement, both singletons are defective so $S = 0$, saving $2 = 1 + 1$; thus the two indicator savings add without overcounting.

In a uniform rising cycle, each of the $2m_-$ ordered pairs $(E_-, R), (R, E_-)$ ($R_x < 0$) and $2m_+$ ordered pairs $(E_+, R), (R, E_+)$ ($R_x > 0$) appears as an adjacent pair with probability $1/(m-1)$, yielding
$$\mathbb{E}_\pi \!\left[ \sum_{\text{nonneigh}} (2 - S) \right] \ge \frac{(2m_- + 2m_+)(m - 3)}{m - 1} = \frac{2(m - 2)(m - 3)}{m - 1} = 2m - 8 + \frac{4}{m - 1} > 2m - 8. \qquad \square$$

---

### Lemma 4 (Interior-Slot Support and Near-Extremal Close Surplus)

*On a fixed rising cycle $\pi$, let $v_r := (R_{\pi(r)})_x$ and define the periodic centered gap coordinates $F_0, \dots, F_{m-1}$ by $F_0 = 0$ and $F_r - F_{r-1} = v_r + w/m$ (so $F_m = 0$). Let*
$$K_- := \#\{k \in \mathbb{Z}/m\mathbb{Z} : F_k \le \min F + w\}, \qquad K_+ := \#\{k \in \mathbb{Z}/m\mathbb{Z} : F_k \ge \max F - w\}.$$
*Then the close-placement surplus on $\pi$ satisfies*
$$\sum_{\text{close}} (S - 2) \le 22\big[7 \cdot 2 + 34 + 7(K_- + K_+)\big] = 1056 + 154(K_- + K_+).$$

**Proof.** This audits `003-centered-secondary-clusters.md` and `019-near-extremal-secondary-drift.md`.

At most $7 \cdot 2 = 14$ indices $i$ have $E_-$ or $E_+$ in their 7-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$; each contributes at most $22$ by Lemma 2.

At any remaining index $i$, all seven rises $R_{i-2}, \dots, R_{i+4}$ satisfy $\sigma(L) < \sigma(R) < \sigma(U)$. We check that every **interior slot** (splitting the short cluster from the first secondary through the second) requires strict global extremality of $x$ on the residual cycle:
- **Slot 1 of $(U, L)$**: The residual path starts with $L, R_{i+1}, \dots, R_i, U$. After $L + R_{i+1}$, height is $(R_{i+1})_y - \delta_L > 0$ and increases monotonically until the final step $U$. The unique zero-crossing on $R_{i+1}$ is at $x = (\sigma(R_{i+1}) - \sigma(L))\delta_L > 0$, and the unique $H$-crossing on $R_i$ is at $x = (\sigma(U) - \sigma(R_i))\delta_U > 0$. Thus the entire open path lies in $\{x > 0\}$, forcing a strict global minimum of $x$ (left-odd).
- **Slot 1 of $(L, U)$**: Symmetrically, the zero-crossing on $R_{i+1}$ is at $(\sigma(R_{i+1}) - \sigma(U))\delta_U < 0$ and the $H$-crossing on $R_i$ is at $(\sigma(L) - \sigma(R_i))\delta_L < 0$, forcing a strict global maximum of $x$ (right-odd).
- **Slot 1 of $(U, R_{i+1}, L)$** (between $U$ and $R_{i+1}$): The path starts with $R_{i+1}, L, R_{i+2}, \dots, R_i, U$. Since $(R_{i+1})_y > \delta_L$, every vertex after the start has height $> 0$; the only $H$-crossing is on $R_i$ at $x = (\sigma(U) - \sigma(R_i))\delta_U > 0$, forcing a strict global minimum (left-odd).
- **Slot 2 of $(U, R_{i+1}, L)$** (between $R_{i+1}$ and $L$): The path starts with $L, R_{i+2}, \dots, R_i, U, R_{i+1}$. The unique zero-crossing is on $R_{i+2}$ at $x = (\sigma(R_{i+2}) - \sigma(L))\delta_L > 0$, and since $(R_{i+1})_y > \delta_U$, every vertex before the end has height $< H$, forcing a strict global minimum (left-odd).
- **Slots 1 and 2 of $(L, R_{i+1}, U)$**: By edge-order reversal, both force strict global maxima (right-odd).

Combining with Lemma 2(3), in every close placement at such an index $i$, all nonlocal and interior slots together contribute at most $2$ cuts. Any surplus over $2$ therefore requires a **local exterior slot** (which sits at an underlying rising gap $k$ within cyclic distance $\le 3$ of $i$, outside the secondary cluster).

Let $j_{\min}, j_{\max}$ be global minimizer and maximizer indices of $F$. If $j_{\min}$ is at cyclic distance $> 8$ from $i$, then $j_{\min}$ is at least two rises away from the cut in both directions and hence lies on the central arc by Lemma 2(2). In the forward lift from $k$ to $j_{\min}$ (traversing $d \in \{1, \dots, m-1\}$ rises),
$$x_{\text{res}}(j_{\min}) - x_{\text{res}}(\text{cut}) = (F_{j_{\min}} - F_k) - \frac{w d}{m} + \epsilon w,$$
where $\epsilon \in \{0, 1\}$ indicates whether the secondary cluster lies between $k$ and $j_{\min}$. Since $|-wd/m + \epsilon w| < w$, a left-odd cut ($x_{\text{res}}(j_{\min}) > x_{\text{res}}(\text{cut})$) forces $F_k < F_{j_{\min}} + w$, so $k$ lies in the $K_-$ band. Symmetrically, a right-odd cut with $j_{\max}$ at distance $> 8$ from $i$ forces $k$ into the $K_+$ band.

At most $17 + 17 = 34$ indices $i$ lie within distance $\le 8$ of $j_{\min}$ or $j_{\max}$, and each gap $k$ in $K_- \cup K_+$ is within distance $\le 3$ of at most $7$ indices $i$. Charging at most $22$ to each affected index gives the bound. $\square$

---

### Lemma 5 (Boolean-Chain Small-Ball Bound)

*Suppose there exist $g$ disjoint pairs $\{a_t, b_t\}$ of rising labels with $|v_{b_t} - v_{a_t}| \ge \gamma w$ ($\gamma > 0$). Then for $m \ge 6$,*
$$\frac{\mathbb{E}_\pi[K_\pm]}{m} \le \sqrt{\frac{7\pi}{6}} \, \sqrt{1 + \lfloor 2/\gamma \rfloor} \, (g + 1)^{-1/4} < 2 \sqrt{1 + \lfloor 2/\gamma \rfloor} \, (g + 1)^{-1/4}.$$

**Proof.** This audits `019-near-extremal-secondary-drift.md` and `029-secondary-drift-scales.md`.

Choose $I, J \in \mathbb{Z}/m\mathbb{Z}$ independently and uniformly. When both $I, J$ lie in the $K_-$ band (conditional probability $(K_-/m)^2$), $|F_J - F_I| \le w$. Unconditionally, the forward arc $A$ from $I$ to $J$ has length $L \sim \mathrm{Unif}\{0, \dots, m-1\}$ and is a uniformly random $L$-subset of $\{1, \dots, m\}$. Replacing $L$ by $L' \sim \mathrm{Unif}\{0, \dots, m\}$ multiplies the probability of each length $\ell \le m-1$ by $\frac{m}{m+1}$, so
$$\mathbb{E}_\pi\!\left[\left(\frac{K_-}{m}\right)^2\right] \le \frac{m+1}{m} \Pr\!\left(\left|\sum_{r \in A'} (v_r + w/m)\right| \le w\right).$$
Generate $A'$ by drawing $p \sim \mathrm{Unif}[0, 1]$ and including each label independently with probability $p$ (since $\int_0^1 \binom{m}{\ell} p^\ell(1-p)^{m-\ell}\,dp = \frac{1}{m+1}$). Given $p$, let $Z$ be the number of the $g$ disjoint pairs with exactly one member in $A'$, so $Z \sim \mathrm{Binomial}(g, q)$ with $q = 2p(1-p)$. Condition on $p$, on all labels outside those $Z$ pairs, and on which $Z$ pairs are hit once. The remaining $Z$ choices are independent fair coins $\xi \in \{0, 1\}^Z$ where flipping $\xi_t: 0 \to 1$ increases the sum by $|v_{b_t} - v_{a_t}| \ge \gamma w$. Along any maximal chain $C$ in $\{0, 1\}^Z$, at most $M := 1 + \lfloor 2w / (\gamma w) \rfloor = 1 + \lfloor 2/\gamma \rfloor$ points fall in $[-w, w]$. Averaging over a uniformly random maximal chain $C$ (which hits layer $k$ with probability $1/\binom{Z}{k} \ge 1/\binom{Z}{\lfloor Z/2 \rfloor}$) gives
$$\Pr(|S_{\text{sum}}| \le w \mid Z) \le M \cdot 2^{-Z}\binom{Z}{\lfloor Z/2 \rfloor} \le M \sqrt{\frac{2}{Z + 1}}$$
For the binomial estimate, put $a_k=4^{-k}\binom{2k}{k}$. Induction gives
$a_k^2\le 1/(k+1)$, since $a_0=1$, $a_{k+1}/a_k=(2k+1)/(2k+2)$, and
$(2k+1)^2(k+2)\le4(k+1)^3$. At $Z=2k$ this is enough, and at
$Z=2k+1$ the central mass is at most $a_k\le\sqrt{2/(Z+1)}$.

By Cauchy–Schwarz and the exact binomial identity $\mathbb{E}[(Z+1)^{-1}] = \frac{1-(1-q)^{g+1}}{(g+1)q} \le \frac{1}{(g+1)q}$,
$$\mathbb{E}\!\left[\sqrt{\frac{2}{Z+1}} \,\Big|\, p\right] \le \sqrt{\frac{2}{(g+1)q}} = \frac{1}{\sqrt{(g+1)p(1-p)}}.$$
Integrating $\int_0^1 [p(1-p)]^{-1/2}\,dp = \pi$ and applying Jensen's inequality ($\mathbb{E}[K_-/m] \le \sqrt{\mathbb{E}[(K_-/m)^2]}$) yields, for $m \ge 6$,
$$\frac{\mathbb{E}_\pi[K_-]}{m} \le \sqrt{\frac{7\pi}{6}} \sqrt{M} (g+1)^{-1/4} < 2\sqrt{M}(g+1)^{-1/4}.$$
The same proof applies to $K_+$. $\square$

---

### Lemma 6 (Middle-Sector Crossing Bounds for Together and Neighboring Placements)

*Fix a rising cycle $\pi$ and an index $i$ whose 7-rise neighborhood $R_{i-2}, \dots, R_{i+4}$ lies entirely in the middle sector $\sigma(L) < \sigma(R) < \sigma(U)$ and satisfies $|(R_r)_x| < w/4$.*

1. **Together placements**:
   - *In $(U, L)$ at gap $i$, every simple cut must lie in $\{\text{slot } -1, \text{slot } 0, \text{slot } 1\}$ (between $R_{i-1}$ and $L$). In particular, $|UL(i)| \le 3$. Slot $1$ can only be left-odd. If slot $0$ is left-odd, then $(R_i)_x < 0$.*
   - *In $(L, U)$ at gap $i$, every simple cut must lie in $\{\text{slot } 1, \text{slot } 2, \text{slot } 3\}$ (between $L$ and $R_{i+2}$). In particular, $|LU(i)| \le 3$. Slot $1$ can only be right-odd. If slot $2$ is right-odd, then $(R_{i+1})_x < 0$.*
2. **Neighboring placements**:
   - *In $(U, R_{i+1}, L)$ (with slot $0$ before $U$ and slot $3$ after $L$), we have $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd.*
   - *In $(L, R_{i+1}, U)$, we have $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd.*

**Proof.** This audits `017-middle-sector-close-crossings.md` and `021-one-one-angular-remainder.md`.

1. **Together $(U, L)$**: Look backward from $P_0$ (end of $R_i$, start of $U$) along $(R_{i-1}, R_i)$. Since $(R_{i-1})_y + (R_i)_y > D$, the incoming two-rise path is a graph $x_{\text{inc}}(y)$ on $[y(P_0) - D, y(P_0)]$. Since $\sigma(R_{i-1}), \sigma(R_i) < \sigma(U)$, moving downward along $U$ keeps $x_{\text{desc}}(y) < x_{\text{inc}}(y)$ throughout $[y(P_0) - \delta_U, y(P_0))$. At $y = y(P_0) - D$, $x_{\text{desc}}(y(P_0) - D) = x(P_0) + w$, whereas $|x_{\text{inc}}(y(P_0) - D) - x(P_0)| \le |(R_i)_x| + |(R_{i-1})_x| < w/2$. By 1D IVT, $L$ crosses $R_{i-1} \cup R_i$ strictly inside $L$. Breaking this intersection requires cutting in $\{\text{slot } -1, \text{slot } 0, \text{slot } 1\}$, giving $|UL(i)| \le 3$. Slot $1$ is interior and left-odd by Lemma 4. If slot $0$ is left-odd, the residual path begins with $U, L$ and then rises monotonically to $(0, H)$, ending with $R_i$; thus the start of $R_i$ lies on the central arc $\{x > 0\}$, forcing $(R_i)_x < 0$. Reversing edge order gives the symmetric assertions for $(L, U)$.

2. **Neighboring $(U, B, L)$** (writing $A = R_i, B = R_{i+1}, C = R_{i+2}$): Every slot outside $\{0, 1, 2, 3\}$ is between two rises and has every proper nonempty prefix/suffix of height $> 0$, hence requires strict global extremality of $x$. Slots $1$ and $2$ are interior and force strict global minima of $x$ (Lemma 4). If slot $3$ is right-odd, every vertex outside $\{0, 1, 2\}$ lies on the central arc (since $A_y + B_y > D$ keeps the start of $A$ below $H$), while measuring from slot $0$ at $x = 0$ gives $x(\text{slot } 3) = w + B_x > 3w/4 > \max(0, U_x, w + B_x - L_x) = \max(x(0), x(1), x(2))$; thus slot $3$ is a strict global maximum of $x$.

   Finally, suppose slot $0$ is left-odd (start at $(0, 0)$). Then $B$ crosses $y = 0$ at $x = (\sigma(B) - \sigma(U))\delta_U < 0$, and $L$ ends at $(w + B_x, B_y - D)$ with $w + B_x > 3w/4$.
   - If $B_y > D$, the crossing on $B$ at $x < 0$ is the last zero, contradicting left-odd.
   - If $B_y = D$, the arch from that crossing ($x < 0$) to the end of $L$ ($x > 0$) stays in $\{0 < y < H\}$ and crosses $u$, contradicting simplicity.
   - If $B_y < D$, $L$ crosses $y = 0$ at a point $q$ with $x(q) < 0$ (otherwise the arch crosses $u$ or repeats $(0, 0)$). Since $A_y > \max(\delta_L, \delta_U) > D - B_y$, $A$ spans $[B_y - D, 0]$ with $x_A(0) = 0 > x(q)$ and $|x_A(B_y - D)| < |A_x| < w/4 < w + B_x = x_L(B_y - D)$. By 1D IVT, $L$ crosses $A$ in $(B_y - D, 0)$, so every simple cut lies in $\{0, 1, 2\}$. Since slots $1, 2$ are both strict global minima, at most one can succeed, giving $S \le 2$.

   Combining these facts, $(U, B, L)$ has $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd. Reversing edge order yields the same for $(L, B, U)$. $\square$

---

### Lemma 7 (Rarity of Wrong-Sense Cuts on a Fixed Rising Cycle)

*On any fixed rising cycle $\pi$:*
1. *Right-odd cuts at slot $0$ of $(U, L)$ occur at at most $7$ indices $i$; the same bound $7$ holds for right-odd at slot $-1$ of $(U, L)$, left-odd at slot $2$ of $(L, U)$, and left-odd at slot $3$ of $(L, U)$ (at most $28$ indices in total).*
2. *Left-odd cuts at slot $3$ of $(U, R_{i+1}, L)$ occur at at most $17$ indices $i$; the same bound $17$ holds for right-odd at slot $0$ of $(U, R_{i+1}, L)$ and the two symmetric types in $(L, R_{i+1}, U)$ (at most $68$ indices in total).*

**Proof.** Let $X_0, X_1, \dots$ be the unadjusted rising-only prefix sums ($X_k - X_{k-1} = (R_k)_x$, $X_{k+m} = X_k - w$).
1. Suppose $0 \le i < j < m$ have cyclic distance $\ge 4$ and both admit a right-odd cut at slot $0$ of $(U, L)$. At placement $i$, slot $0$ is at $X_i$ and the distant gap $j$ (at least two rises from the cut in both directions, hence central by Lemma 2(2)) is at $X_j + w$, giving $X_j + w < X_i$. At placement $j$, slot $0$ is at $X_j$ and the distant gap $i + m$ is at $X_{i+m} + w = X_i$, giving $X_i < X_j$. Adding yields $w < 0$, contradiction. Thus all such indices lie within cyclic distance $\le 3$ of a single index (at most $7$ indices). Replacing $(i, j)$ by $(i-1, j-1)$ handles slot $-1$ of $(U, L)$; reversing the inequalities handles left-odd at slot $2$ ($X_i < X_j$ and $X_j + w < X_i$) and slot $3$ ($X_{i+1} < X_{j+1}$ and $X_{j+1} + w < X_{i+1}$) of $(L, U)$.
2. For neighboring placements, two indices at cyclic distance $> 8$ compare distant central base gaps (after $B$ for left-odd at slot $3$, giving $X_{i+1} < X_{j+1}$ and $X_{j+1} + w < X_{i+1}$; before $B$ for right-odd at slot $0$, giving $X_j + w < X_i$ and $X_i < X_j$), again contradicting $w > 0$. Thus each type occurs at at most $17$ indices. $\square$

---

### Lemma 8 (Coupled Together-Order Exclusion via $E_-$)

*On a fixed rising cycle $\pi$, call an index $i$ **ordinary** if:*
- *none of $R_{i-2}, \dots, R_{i+4}$ is $E_-, E_+$, or any rise with $|(R_r)_x| \ge w/4$;*
- *$i$ is not among the $\le 96$ rare wrong-sense indices of Lemma 7.*

*Then at every ordinary index $i$:*
1. *Both neighboring placements at $i$ satisfy $S \le 2$.*
2. *The two together placements satisfy*
   $$|UL(i)| + |LU(i)| - 4 \le \mathbf{1}_{(R_i)_x (R_{i+1})_x < 0}.$$

**Proof.** Assertion 1 is immediate from Lemmas 6(2) and 7(2).

For assertion 2, Lemma 6(1) and Lemma 7(1) imply that every cut of $(U, L)$ lies in $\{\text{slot } -1, \text{slot } 0, \text{slot } 1\}$ and is left-odd, with $|UL(i)| \le 2 + \mathbf{1}_{(R_i)_x < 0}$; and every cut of $(L, U)$ lies in $\{\text{slot } 1, \text{slot } 2, \text{slot } 3\}$ and is right-odd, with $|LU(i)| \le 2 + \mathbf{1}_{(R_{i+1})_x < 0}$.
- If $(R_i)_x > 0$ and $(R_{i+1})_x > 0$, then $|UL(i)| \le 2$ and $|LU(i)| \le 2$, so $|UL(i)| + |LU(i)| - 4 \le 0$.
- If $(R_i)_x (R_{i+1})_x < 0$, then $|UL(i)| + |LU(i)| - 4 \le 3 + 2 - 4 = 1$.
- **Critical case: $(R_i)_x < 0$ and $(R_{i+1})_x < 0$.** Suppose for contradiction that $|UL(i)| + |LU(i)| \ge 5$. Since $|UL(i)| \le 3$ and $|LU(i)| \le 3$, we must have $|UL(i)| \ge 2$ and $|LU(i)| \ge 2$.
  - Because slot $1$ is a single slot, $|UL(i)| \ge 2$ forces $(U, L)$ to have a **left-odd** cut at slot $-1$ (coordinate $X_{i-1} = X_i - (R_i)_x > X_i$) or slot $0$ (coordinate $X_i$). In either case, the cut vertex has $x$-coordinate $\ge X_i$.
  - Similarly, $|LU(i)| \ge 2$ forces $(L, U)$ to have a **right-odd** cut at slot $2$ (coordinate $X_i + w$) or slot $3$ (coordinate $X_i + w + (R_{i+1})_x < X_i + w$). In either case, the cut vertex has $x$-coordinate $\le X_i + w$.
  - Let $E_- = R_k$ in the forward lift $i < k < i + m$. Since $E_- \notin \{R_{i-2}, \dots, R_{i+4}\}$, we have $i + 5 \le k \le i + m - 3$.
    - The end of $E_-$ (coordinate $X_k + w$) has at least five rises after slot $-1$ ($R_i, R_{i+1}, \dots, R_k$) and at least two rises before slot $-1$ ($R_{i+m-2}, R_{i+m-1}$), so it lies on the central arc for both slot $-1$ and slot $0$ of $(U, L)$. The left-odd cut therefore gives
      $$X_k + w > X_i.$$
    - The start of $E_-$ (coordinate $X_{k-1} + w$) has at least three rises after slot $3$ ($R_{i+2}, \dots, R_{k-1}$) and at least four rises before slot $2$ ($R_k, \dots, R_{i+m}$), so it lies on the central arc for both slot $2$ and slot $3$ of $(L, U)$. The right-odd cut therefore gives
      $$X_{k-1} + w < X_i + w, \quad \text{i.e.,} \quad X_{k-1} < X_i.$$
  - Combining the two inequalities yields $X_k + w > X_i > X_{k-1}$, so
    $$(E_-)_x = X_k - X_{k-1} > -w,$$
    contradicting Lemma 1(4) ($-(E_-)_x > L_x > w$).

Hence $|UL(i)| + |LU(i)| \le 4$ whenever $(R_i)_x < 0$ and $(R_{i+1})_x < 0$, completing the proof. $\square$

---

### Proof of the Main Theorem

By Lemma 1, normalize $s$ to a generic-slope list with $u = (0, -H)$ and $w > 0$. Set $\gamma := 1/8$ (so $1 + \lfloor 2/\gamma \rfloor = 17$) and
$$G := 5 \times 10^{13}, \qquad M_0 := 5236(2G + 2) + 1064 < 6 \times 10^{17}.$$
Let $g$ be the maximum size of a disjoint matching of rising pairs $\{a_t, b_t\}$ with $|v_{b_t} - v_{a_t}| \ge w/8$.

- **Case 1: $g \ge G$.**
  By Lemmas 4 and 5,
  $$\mathbb{E}_\pi\!\left[\sum_{\text{close}} (S - 2)\right] \le 1056 + 154 \cdot 2 \cdot 2\sqrt{17}\,(G + 1)^{-1/4} m = 1056 + 616\sqrt{17}\,(G + 1)^{-1/4} m.$$
  Since $616^4\cdot 17^2 < G + 1$, $\mathbb{E}_\pi[\sum_{\text{close}} (S - 2)] \le m + 1056$. Subtracting the separated saving $> 2m - 8$ (Lemma 3) gives
  $$\mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right] < 1064 - m \le 0 \qquad (\forall m \ge 1064).$$

- **Case 2: $g < G$.**
  Mark the endpoints of a maximal disjoint matching at threshold $w/8$ together with $E_-$ and $E_+$, yielding at most $2G + 2$ marked rises. All unmarked rises lie in the middle sector and have $v$-values in an interval of length $< w/8$.

  - **Subcase 2a: Some unmarked rise has $|v_j| \ge w/4$.**
    Then every unmarked rise has the same sign and $|v_j| > w/4 - w/8 = w/8$. For $m \ge 16$, $w/m \le w/16$, so every unmarked rise has centered increment $|v_j + w/m| > w/16$ of common sign. On any rising cycle, each of the at most $2G + 2$ unmarked runs is strictly monotone in $F$ with step size $> w/16$, so it contributes at most $1 + \lfloor w / (w/16) \rfloor = 17$ gaps to $K_-$ and at most $17$ to $K_+$. Thus $K_- + K_+ \le 34(2G + 2)$ deterministically on every rising cycle. By Lemma 4 and Lemma 3,
    $$\mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right] < 1056 + 154 \cdot 34(2G + 2) - (2m - 8) = 5236(2G + 2) + 1064 - 2m \le 0$$
    for all $m \ge M_0$.

  - **Subcase 2b: Every unmarked rise has $|v_j| < w/4$.**
    On any rising cycle $\pi$, at most $7(2G + 2)$ indices have a marked rise in $\{R_{i-2}, \dots, R_{i+4}\}$, and at most $96$ indices are rare wrong-sense indices (Lemma 7). By Lemma 2(3), these non-ordinary indices contribute at most $22[7(2G + 2) + 96] = 154(2G + 2) + 2112$ to the close surplus.

    At every ordinary index $i$, Lemma 8 gives neighboring surplus $\le 0$ and together surplus $\le \mathbf{1}_{(R_i)_x(R_{i+1})_x < 0}$. Since the number of sign changes around any cyclic order of $m$ nonzero numbers is at most $2\min(p_+, m - p_+) \le m$ (and $\frac{2p_+(m-p_+)}{m-1} \le \frac{m^2}{2(m-1)}$ on average), every rising cycle satisfies
    $$\sum_{\text{close}} (S - 2) \le m + 154(2G + 2) + 2112.$$
    Subtracting the expected separated saving $> 2m - 8$ (Lemma 3) yields
    $$\mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right] < 154(2G + 2) + 2120 - m \le 0$$
    for all $m \ge M_0$ (as $M_0 > 154(2G + 2) + 2120$).

In every case, $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$ for all $m \ge M_0$, so $p(s) \le 2/(n-1)$. $\blacksquare$

---

## 4. Accounting for the Two Known Obstructions (`013` and `023`)

Both obstructions archived in Track C are obstructions to **overly coarse intermediate relaxations**, not to the probability bound $p(s) \le 2/(n-1)$ or to the averaged raw-deletion inequality $\mathbb{E}_\pi[\sum(S-2)] \le 0$:

1. **Four same-sense cuts (`notes/2026-12-03/013-four-same-sense-cuts.md`)**:
   - In the $m = 10$ witness, $L = (40, -10)$, $U = (-43, -10)$, $u = (6, -131)$ give $w = f(L + U) = -513$ ($|w|/4 = 128.25$), whereas $f(R_0) = 1156$, $f(R_1) = -4382$, $f(R_2) = 1418$ all violate $|f(R)| < |w|/4$ by a wide margin.
   - Thus the displayed gap is outside the ordinary-gap estimate in Subcase 2b.
   - Moreover, even in `013` itself, gap $0$ has $(|UL|, |LU|) = (0, 4)$ (combined surplus $0$), and across the full rising cycle the together surplus is $-19$, the neighboring surplus is $-25$, the separated surplus is $-23$, and the total surplus $\sum(S-2)$ is $-67$.

2. **Two rare rises spanning the transverse range (`notes/2026-12-03/023-opposite-tail-drift-obstruction.md`)**:
   - In the `023` family ($L = (4, -2), U = (-2, -2), u = (0, 4-3m)$, $E_- = (-8, 3), E_+ = (6, 3)$, and bulk $|x_i| < 1/m$), $K_- + K_+ = m$ on every rising cycle, defeating the coarse band bound of `019`/`029`.
   - For sufficiently large $m$, the bulk rises in this family satisfy the small-projection condition of Subcase 2b. Lemma 8 resolves it directly: at ordinary gaps with two negative adjacent rises, $(U, L)$ and $(L, U)$ cannot both use exterior cuts because $-(E_-)_x = 8 > w = 2$. In our exact-arithmetic checks, the `023` family at $m = 6$ (exhaustively over all $5! = 120$ rising cycles) has average total surplus $-31.05$ and maximum single-cycle surplus $-24$; at $m = 8$ the displayed cycle has total surplus $-42$; and the extreme $p_+ = 2$ variant at $m = 10$ has total surplus $-62$.

---

## 5. Dependency Audit Table

| Component | Source in Repository (`d41ef4a`) | Audit Status in This Note |
| :--- | :--- | :--- |
| $\mathrm{GL}_2(\mathbb{R})$ invariance `treatProb_mapLinear` | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Cyclic ordering ratio `treatProb_eq_cyclicOrdering_ratio` | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Openness of simplicity `exists_pos_treatProb_le_of_close` | `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk |
| Central-arc sign (pure 1D-IVT, no Jordan Curve Theorem) | `016-last-level-slope-test.md` | Re-proved directly in Lemma 2 |
| Universal $10$-slot bound ($7$ together, $8$ neighboring) | `031-separated-secondary-gaps.md` | Re-proved and tightened in Lemma 2(3) |
| Nonneighboring $S \le 2$ & saving $> 2m - 8$ | `031`, `006-distinguished-slope-deficits.md` | Re-proved in Lemma 3 |
| Interior-slot support & near-extremal $K_\pm$ bound | `003`, `019-near-extremal-secondary-drift.md` | Re-proved in Lemma 4 |
| Boolean-chain small-ball bound ($\gamma = 1/8$) | `019`, `029-secondary-drift-scales.md` | Re-proved with explicit constants in Lemma 5 |
| Middle-sector close crossings & wrong-sense rarity | `017-middle-sector-close-crossings.md`, `021` | Re-proved in Lemmas 6–7 |
| Coupled $(U, L)/(L, U)$ exclusion via $-(E_-)_x > w$ | **New in this note** | Proved in Lemma 8; verified in Python |

---

## 6. Reproducible Computational Checks

Running `python3 notes/scripts/opposite-tail-one-one/verify.py` from the repository root (exact integer arithmetic only, zero external dependencies) verifies:
- All explicit proof constants ($\gamma = 1/8$, $M = 17$, $G = 5 \times 10^{13}$, $M_0 = 5236(2G+2) + 1064 < 6 \times 10^{17}$);
- The `013` witness ($m = 10$: gap $0$ has $(|UL|, |LU|) = (0, 4)$, $|f(R_0)| > |w|/4$, total surplus $-67$);
- Exhaustive verification of all $120$ rising cycles of the `023` family at $m = 6$ (average surplus $-31.05$, max $-24$);
- The `023` ($m = 8$), extreme $p_+ = 2$ ($m = 10$), and tiny-$|U_x|$ ($m = 12$) instances, plus $25$ deterministic random adversarial instances ($10 \le m \le 15$), checking the slot counts in Lemmas 2 and 3 and the together-order bounds in Lemmas 6 and 8.
