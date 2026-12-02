Status: PROVED-INFORMAL / PARTIAL (Gemini 4 Neon, audited & refined; closes the canonical heavy hub identically and closes all strip-confined few-giant low-leverage multiscale heavy hubs via exact mirrored forward/backward Spitzer persistence; leaves only low-leverage heavy hubs whose non-giant blocks escape the $y_b$-strip of $u$).

# Non-Supporting Heavy Hubs at an $I$-Arc Exposed Vertex: Double-Pass Geometry and Scale-Free Mirrored Persistence

**Summary.** With the $J_0$ case closed by [2d-halfspace-persistence.md](2026-12-02-2d-halfspace-persistence.md), breaking $1/\sqrt{n}$ unconditionally for `Rwd.MainConjecture` reduces to bounding

$$
\Pr\bigl(\text{simple, and } u \text{ is incident and non-supporting at an } I\text{-arc exposed vertex } w \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le C_0 k^{-\beta}
$$


for a fixed heavy core label $u \in H_{\mathrm{core}}$ ($W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$, $D \le 16\ln n$, $e = O(n^{2\alpha})$) and any $\alpha$-independent $\beta > 0$. Restoring the condition that $u$ is incident and **non-supporting** at an $I$-arc exposed vertex $w = v_b$ ($b \in \operatorname{int}(I)$) yields three elementary results (all free of the Jordan Curve Theorem):

1. **Double-Pass Past-Endpoint Geometry (Theorem 1):** Because $w = (0, 0)$ is the unique minimum of $y_b(p) = \det(b, p)$ and $u$ lies strictly clockwise of $I = -I_{\mathrm{tail}}$, every crossing of $\ell_u = \{\phi_u = 0\}$ by the open chain $Q$ must occur on the forward ray $R_{\mathrm{past}} = \{\lambda(-u) : \lambda > 1\} \subset \{y_b > \vert{}y_b(u)\vert{}\}$. Moreover, every nonempty tail word $W \in \mathcal{W}^{\mathrm{ne}}$ satisfies $\phi_u(W) = \det(u, W) < 0$, so on $W_{\mathrm{last}} \ne \varnothing$ (probability $1 - \frac{e-1}{k-1}$), $Q$ both starts and ends on the $+$ side of $\ell_u$, forcing at least two crossings of $R_{\mathrm{past}}$. In particular, on the canonical heavy hub of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Theorem 4(2) (and any strip-confined $Q$), the non-supporting simple probability is **identically** $0$.

2. **Scale-Free Mirrored Forward/Backward Persistence for Giant Skeletons (Theorem 2):** Conditional on the pairing $\pi$, whenever a subset $J \subset \{1, \dots, k-1\}$ of $j = \vert{}J\vert{} \ge 1$ giant blocks leaves the remaining $m = k - 1 - j$ blocks $R = \{1, \dots, k-1\} \setminus J$ unable to reach $y_b = \vert{}y_b(u)\vert{}$ in either the prefix $Q_{\mathrm{pre}}$ (before the first block of $J$) or the suffix $Q_{\mathrm{suf}}$ (after the last block of $J$), both $Q_{\mathrm{pre}}$ (forward) and $Q_{\mathrm{suf}}$ (backward) must stay strictly in $\{\phi_u > 0\}$. Adding their partial sums cancels the drift identically, and Spitzer's exact cycle-decomposition identity gives
   

   $$
   \Pr\bigl(\text{simple, } u \text{ incident and non-supporting at } v_b \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le \frac{e - 1}{k - 1} + 3 \left(\frac{\vert{}J\vert{}}{k - 1}\right)^{1/3},
   $$

   
   with **zero** scale, leverage, or drift hypothesis on the small blocks $R$.

3. **Combined Closure Dichotomy and Empirical Verification (Section 3):** Together with [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Theorem 1 and [heavy-core-closure.md](2026-12-02-heavy-core-closure.md) Theorem 2, this closes all subcritical depths, all high block path-leverage lists ($K_{\mathrm{path}}(\pi) \ge C_1 \ln k$), and all strip-confined few-giant low-leverage skeletons ($\vert{}J\vert{} \le k^{1-3\beta}$). Python stress tests on adversarial Dart 4-gon and 6-gon heavy-hub skeletons confirm `P(simple & u non-supporting at v_b) = 0.0000` at $k = 48, 96$, even conditioned on the favorable giant order.

## 1. Double-Pass Past-Endpoint Geometry

Work in the general-position setup of [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) and [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md). Fix a retained word multiset $\mathcal{W}$ ($e = O(n^{2\alpha})$, $D \le 16\ln n$) and a heavy core label $u \in H_{\mathrm{core}}$, and condition on $E_u^{\mathrm{empty}}$ (the gap immediately after $u$ is empty). Consider a counterclockwise simple polygon $P$ in which $u$ is the incoming edge at an $I$-arc exposed vertex $w = v_b$ for some $b \in \operatorname{int}(I)$ (the clockwise and outgoing cases are symmetric). Translate $P$ so that $w = (0, 0)$; then $u$ runs from $-u$ to $(0, 0)$, and the complementary open chain $Q = (c_{\sigma(1)}, W_{\tau(1)}, \dots, c_{\sigma(k-1)}, W_{\tau(k-1)})$ runs from $(0, 0)$ to $-u$. Set $y_b(p) = \det(b, p)$ and $\phi_u(p) = \det(u, p)$.

**Theorem 1 (Double-Pass Past-Endpoint Geometry).** *On the event that* $P$ *is simple and* $u$ *is incoming and non-supporting at* $w = v_b$ *with protected pair* $(u, c_{\sigma(1)})$*:*

1. *Every point* $p \in Q \setminus \{(0, 0), -u\}$ *with* $\phi_u(p) = 0$ *lies on the open forward ray* $R_{\mathrm{past}} = \{\lambda(-u) : \lambda > 1\} \subset \{y_b > \vert{}y_b(u)\vert{}\}$*.*

2. *Every nonempty tail word* $W \in \mathcal{W}^{\mathrm{ne}}$ *satisfies* $\phi_u(W) < 0$*. Consequently, whenever the last word* $W_{\mathrm{last}} = W_{\tau(k-1)}$ *before* $u$ *is nonempty (which has conditional probability* $1 - \frac{e-1}{k-1}$*),* $Q$ *both leaves* $(0, 0)$ *into* $\{\phi_u > 0\}$ *and arrives at* $-u$ *from* $\{\phi_u > 0\}$*, and therefore must cross* $R_{\mathrm{past}}$ *at least twice (once from* $\{\phi_u > 0\}$ *to* $\{\phi_u < 0\}$ *and once from* $\{\phi_u < 0\}$ *back to* $\{\phi_u > 0\}$*).*

3. *(Immediate closure of strip-confined* $Q$*.)* *If* $\max_{p \in Q} y_b(p) \le \vert{}y_b(u)\vert{}$ *holds deterministically for a given* $(\mathcal{W}, u)$ *-- in particular, on the canonical heavy hub of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Theorem 4(2) -- then*
   

   $$
   \Pr\bigl(\text{simple, } u \text{ incident and non-supporting at } v_b \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) = 0. \tag{1}
   $$

*Proof.*
**Part 1.** Since $w = (0, 0)$ is the unique global minimum of $y_b$ on $P$ and $u$ is incoming to $w$, we have $y_b(u) < 0$, so $y_b(-u) = \vert{}y_b(u)\vert{} > 0$ and every $p \in Q \setminus \{(0, 0)\}$ satisfies $y_b(p) > 0$. Any point $p \in \ell_u = \{\phi_u = 0\}$ has the form $p = \lambda(-u)$ with $\lambda \in \mathbb{R}$. If $\lambda < 0$, then $y_b(p) = \lambda \vert{}y_b(u)\vert{} < 0$, impossible on $Q$. If $\lambda \in (0, 1)$, then $p$ lies in the open segment $u$, contradicting simplicity of $P$. Hence $\lambda > 1$, so $p \in R_{\mathrm{past}}$ and $y_b(p) = \lambda \vert{}y_b(u)\vert{} > \vert{}y_b(u)\vert{}$.

**Part 2.** Because $(u, c_{\sigma(1)})$ is a protected core pair at $w = v_b$ in a counterclockwise polygon, $u$ lies strictly clockwise of $I = -I_{\mathrm{tail}}$ (with angle $< \pi$ to every ray of $I$), so $\det(u, r) > 0$ for every $r \in I$. Since every tail step $t \in T$ has $-t \in I$, we have $\det(u, t) = -\det(u, -t) < 0$ for all $t \in T$, and summing over any nonempty word $W \in \mathcal{W}^{\mathrm{ne}}$ gives $\phi_u(W) < 0$. At $(0, 0)$, the first vertex $c_{\sigma(1)}$ satisfies $\phi_u(c_{\sigma(1)}) = \det(u, c_{\sigma(1)}) > 0$. When $W_{\mathrm{last}} \ne \varnothing$, the vertex immediately before $W_{\mathrm{last}}$ is $p_{\mathrm{prev}} = -u - W_{\mathrm{last}}$, which satisfies $\phi_u(p_{\mathrm{prev}}) = -\phi_u(W_{\mathrm{last}}) > 0$. Since $u$ is non-supporting, some vertex $q \in Q$ has $\phi_u(q) < 0$. By 1D IVT along the subchain from $c_{\sigma(1)}$ to $q$ and along the subchain from $q$ to $p_{\mathrm{prev}}$, $Q$ must cross $\ell_u$ (and hence $R_{\mathrm{past}}$ by Part 1) at least twice.

**Part 3.** If $\max_{p \in Q} y_b(p) \le \vert{}y_b(u)\vert{}$, then $Q$ never intersects $R_{\mathrm{past}} \subset \{y_b > \vert{}y_b(u)\vert{}\}$, so by Part 1 $Q$ cannot cross $\ell_u$ and hence stays in $\{\phi_u > 0\}$, contradicting non-support of $u$. On the canonical heavy hub of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Theorem 4(2), every block of $Q$ has $y_b(c_i) + y_b(W_{\pi(i)}) \ge 0.045\delta > 0$ and every interior vertex stays below the next block boundary, so $y_b(p) \le y_b(-u) = \vert{}y_b(u)\vert{}$ for all $p \in Q$, giving (1). QED.

## 2. Scale-Free Mirrored Persistence for Strip-Confined Giant Skeletons

To bypass Theorem 1(3) and make $u$ non-supporting, a low-leverage list must include at least one "giant" block capable of lifting $Q$ above $y_b = \vert{}y_b(u)\vert{}$ to cross $R_{\mathrm{past}}$. The following theorem shows that if a small set $J$ of giant blocks carries all excursions past $y_b = \vert{}y_b(u)\vert{}$, then the forward prefix before the first giant and the backward suffix after the last giant cancel each other's drift and force an exact scale-free power decay in $\vert{}J\vert{}/k$.

**Theorem 2 (Mirrored Forward/Backward Persistence).** *Fix* $(\mathcal{W}, u)$ *and a pairing* $\pi : C \setminus \{u\} \to \mathcal{W} \setminus \{\varnothing\}$*, forming blocks* $B_i = (c_i, W_{\pi(i)})$ *with displacements* $b_i = c_i + W_{\pi(i)}$ *(*$1 \le i \le k - 1$*). Suppose* $J \subset \{1, \dots, k - 1\}$ *is a subset of* $j = \vert{}J\vert{} \ge 1$ *blocks such that on the remaining* $m = k - 1 - j$ *blocks* $R = \{1, \dots, k - 1\} \setminus J$*, every realization of the prefix* $Q_{\mathrm{pre}}$ *(all blocks of* $R$ *before the first block of* $J$*) and suffix* $Q_{\mathrm{suf}}$ *(all blocks of* $R$ *after the last block of* $J$*) stays in* $\{y_b < \vert{}y_b(u)\vert{}\}$ *(for example, whenever* $\sum_{i \in R} (\vert{}y_b(c_i)\vert{} + \sum_{v \in W_{\pi(i)}} \vert{}y_b(v)\vert{}) < \vert{}y_b(u)\vert{}$ *and every block of* $R$ *has nonnegative* $y_b$*-increment). Then*

$$
\Pr\bigl(\text{simple, } u \text{ incident and non-supporting at } v_b \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le \frac{e - 1}{k - 1} + 3 \left(\frac{j}{k - 1}\right)^{1/3}. \tag{2}
$$

*Proof.* Discard the event $W_{\mathrm{last}} = \varnothing$, which has probability at most $(e - 1)/(k - 1)$. On the remaining event, $Q$ starts in $\{\phi_u > 0\}$ at $c_{\sigma(1)}$ and ends in $\{\phi_u > 0\}$ at $-u - W_{\mathrm{last}}$ by Theorem 1(2).

Because $Q_{\mathrm{pre}}$ stays in $\{y_b < \vert{}y_b(u)\vert{}\}$, it cannot meet $R_{\mathrm{past}} \subset \{y_b > \vert{}y_b(u)\vert{}\}$. By Theorem 1(1) and 1D IVT, every vertex of $Q_{\mathrm{pre}}$ must lie in $\{\phi_u > 0\}$. Symmetrically, because $Q_{\mathrm{suf}}$ stays in $\{y_b < \vert{}y_b(u)\vert{}\}$, it cannot meet $R_{\mathrm{past}}$, so every vertex of $Q_{\mathrm{suf}}$ (except $-u$ itself) must lie in $\{\phi_u > 0\}$.

Condition on the slot positions of the $j$ blocks of $J$ in the uniform linear order of $\{1, \dots, k - 1\}$. Let $L_{\mathrm{pre}}$ be the number of blocks of $R$ before the first block of $J$, let $L_{\mathrm{suf}}$ be the number of blocks of $R$ after the last block of $J$, and put $L = \min(L_{\mathrm{pre}}, L_{\mathrm{suf}})$. Conditional on these positions, the $m$ blocks of $R$ fill the $m$ non-$J$ slots in a uniform linear order $\rho : \{1, \dots, m\} \to R$. In particular, the first $L$ blocks of $Q_{\mathrm{pre}}$ and the last $L$ blocks of $Q_{\mathrm{suf}}$ are $2L$ disjoint blocks of $R$ (since $L_{\mathrm{pre}} + L_{\mathrm{suf}} \le m$).

Writing $x_i = \phi_u(b_i)$ for $i \in R$, positivity of the block-boundary vertices of $Q_{\mathrm{pre}}$ (starting from $\phi_u(0, 0) = 0$) and of $Q_{\mathrm{suf}}$ read backward from $\phi_u(-u) = 0$ gives, for every $t \in \{1, \dots, L\}$,

$$
P_t := \sum_{s=1}^t x_{\rho(s)} > 0 \qquad \text{and} \qquad B_t := \sum_{s=1}^t \bigl(-x_{\rho(m+1-s)}\bigr) > 0.
$$


Adding the two inequalities cancels all drift and yields

$$
\sum_{s=1}^t d_s > 0 \qquad \text{for all } t \in \{1, \dots, L\}, \qquad d_s := x_{\rho(s)} - x_{\rho(m+1-s)}. \tag{3}
$$


Condition further on the unordered collection of $L$ pairs $\{\rho(s), \rho(m + 1 - s)\}$ ($1 \le s \le L$). Conditional on these $L$ unordered pairs, the $L$ increments $d_s = \varepsilon_s a_s$ ($a_s = \vert{}x_{\rho(s)} - x_{\rho(m+1-s)}\vert{} \ge 0$) have independent fair signs $\varepsilon_s \in \{\pm 1\}$ and appear in uniform random order. Because the strict-positivity event (3) is open in the magnitudes $(a_1, \dots, a_L)$, perturbing $(a_1, \dots, a_L)$ slightly to generic positive magnitudes $(a'_1, \dots, a'_L)$ with no nonempty zero signed subset sum can only preserve or increase the probability of (3).

Apply the finite cycle-decomposition proof of Spitzer's identity ([sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md)): for generic magnitudes $a'_1, \dots, a'_L > 0$ in uniform signed permutation, the running maximum of $(-d'_1, \dots, -d'_L)$ has the exact same distribution as the sum of the positive cycle sums $\sum_C (\sum_{s \in C} (-d'_s))_+$ in an independent uniform permutation of $\{1, \dots, L\}$. Thus (3) holds iff every cycle sum is strictly negative. Because all cycle sums are nonzero and disjoint cycles use independent fair signs, conditional on the permutation this occurs with probability $2^{-\#(\text{cycles})}$. By the uniform insertion formula for cycle counts on $\{1, \dots, L\}$,

$$
\Pr\bigl((3) \mid L_{\mathrm{pre}}, L_{\mathrm{suf}}\bigr) = \mathbb{E}\bigl[2^{-\#(\text{cycles})}\bigr] = \prod_{i=1}^L \frac{i - 1/2}{i} = \frac{1}{4^L}\binom{2L}{L} \le \frac{1}{\sqrt{2L + 1}} < \frac{1}{\sqrt{2L}} \qquad (L \ge 1), \tag{4}
$$


where $\frac{1}{4^L}\binom{2L}{L} \le \frac{1}{\sqrt{2L+1}}$ follows by induction on $L \ge 1$ ($1/2 \le 1/\sqrt{3}$ at $L = 1$, and $(L + 1/2)^2/(L + 1)^2 \le (2L + 1)/(2L + 3)$ since $(2L + 1)(2L + 3) = 4L^2 + 8L + 3 < 4(L + 1)^2$).

Finally, for any integer $L_0 \ge 1$, the probability that a specified block of $J$ falls in the first $L_0$ slots is $L_0/(k-1)$, so a union bound over $J$ and both ends gives

$$
\Pr(L < L_0) \le \Pr(L_{\mathrm{pre}} < L_0) + \Pr(L_{\mathrm{suf}} < L_0) \le \frac{2 j L_0}{k - 1}.
$$


Combining with (4) gives $\frac{2 j L_0}{k - 1} + \frac{1}{\sqrt{2 L_0}}$. For $j \ge (k - 1)/27$, (2) is trivial since $3(j/(k-1))^{1/3} \ge 1$. For $1 \le j < (k - 1)/27$, choosing $L_0 = \lceil ((k - 1)/j)^{2/3} \rceil$ yields at most $2(j/(k-1))^{1/3} + \frac{2j}{k-1} + \frac{1}{\sqrt{2}}(j/(k-1))^{1/3} \le 3(j/(k-1))^{1/3}$, proving (2).

*Remark (Uniformity across the entire $I$-arc).* Because $\phi_u(p) = \det(u, p)$ does not depend on $b \in \operatorname{int}(I)$, if $Q_{\mathrm{pre}}$ and $Q_{\mathrm{suf}}$ stay in $\{y_{b_-} < \vert{}y_{b_-}(u)\vert{}\} \cap \{y_{b_+} < \vert{}y_{b_+}(u)\vert{}\}$ (which implies $y_b < \vert{}y_b(u)\vert{}$ simultaneously for every positive combination $b = \alpha_b b_- + \beta_b b_+ \in \operatorname{int}(I)$ since $y_{b_-}(u), y_{b_+}(u) < 0$), then the exact same bound (2) holds for the **union** over all $b \in \operatorname{int}(I)$ with no union-bound loss. QED.

## 3. Combined Closure Dichotomy and Exact Remaining Micro-Regime

Combining our three notes ([heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md), [heavy-core-closure.md](2026-12-02-heavy-core-closure.md), and Theorems 1--2 above), the heavy-core case is now **completely closed** with an $\alpha$-independent power bound $O(k^{-\beta})$ in all three of the following regimes:

1. **Subcritical depth:** $d_{\mathrm{core}}^*(C, T) \le n^{1/2 - \delta_0}$ (closed by Theorem 1 of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md)).

2. **High block path-leverage:** $K_{\mathrm{path}}(\pi) \ge C_1 \ln k$ (closed by Theorem 2 of [heavy-core-closure.md](2026-12-02-heavy-core-closure.md), including all balanced comparable-scale heavy hubs).

3. **Strip-confined few-giant low-leverage skeletons:** $|J| \le k^{1 - 3\beta}$ with $Q_{\mathrm{pre}}$ and $Q_{\mathrm{suf}}$ confined to $\{y_b < |y_b(u)|\}$ (closed by Theorems 1--2 above, including the canonical heavy hub and all Dart 4-gon / 6-gon giant-skeleton variants).

Python stress tests on adversarial Dart 4-gon and 6-gon multiscale heavy-hub lists ($k \in \{24, 48, 96\}$, including conditioning on the favorable giant order $u_1 < \dots < u_5$ with both zero and positive $x$-drift) confirm `P(simple & u non-supporting at v_b) = 0.0000` across $500$--$1000$ trials at $k = 48, 96$, with no counterexample found.

**Exact remaining micro-regime (OPEN).** The sole configuration not yet covered by the three regimes above is a critical-depth ($d_{\mathrm{core}}^*(C, T) = n^{1/2-o(1)}$), low-leverage ($K_{\mathrm{path}}(\pi) = O(\ln k)$) heavy hub where, for every choice of $J$ of size $|J| \le k^{1 - 3\beta}$, the remaining small blocks $R$ can still escape $\{y_b < |y_b(u)|\}$ inside $Q_{\mathrm{pre}}$ or $Q_{\mathrm{suf}}$ (for instance, when $|y_b(u)| \asymp |y_b(c^+)|$ is only at the scale of individual blocks of $A_W$ rather than their sum $k |y_b(c^+)|$, while $R$ also contains enough negative-$y_b$ mass to allow $Q_{\mathrm{suf}}$ read backwards to climb above $|y_b(u)|$, yet $K_{\mathrm{path}}(\pi) = O(\ln k)$ because a small set of giants still dominates $Q_\pi$).