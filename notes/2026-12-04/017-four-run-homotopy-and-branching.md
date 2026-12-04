Status: REVIEW (Gemini 4 Neon, independently audited). The transition lemmas and the bound under the stated arc inequalities are PROVED-INFORMAL. The unrestricted bound $M_4 \le 4$ remains open.

# Four-Run Pooled Count: Universal $N_{\mathrm{ext}}$ Transition Invariance, Certified No-$(r \ge 1)$-Wall Region, and Branching Diagnosis

- **Handoff base commit**: `9667756f509378d6c5c994a8f4e32ec4319b70c7`
- **Target**: Prove $M_4 \le 4$ on normalized zero-sum three-ray step lists with labeled populations $(|A|, |B|, |C|) = (3, 4, 6)$ (all four $B$ labels isolated, $|\mathcal{R}_4| = 43{,}200$, target $\le 172{,}800$; sufficient reduced target: $\le 60$ words in `WORDS_720` passing `dbl + noAB`, or $\le 120$ in every $\mathcal{O}(B, C)$ passing $N_{\mathrm{ext}}$). By Theorem 5.1 of `015-four-run-pooled-count.md`, $M_4 \le 4$ settles both $p(s) \le 2/(n-1)$ and `SEP-3Ray` for every $(3, 4, b)$ list ($b \ge 4$), including ties.
- **Reproducibility**:
  - Reproduce `015` baseline fixtures (all 4 checks pass):
    ```bash
    python3 notes/scripts/four-run-pooled-count/verify_four_run.py
    ```
  - Reproduce all new exact rational wall checks, key witnesses, and No-$(r \ge 1)$-Wall certified region checks (pure Python 3 stdlib, zero external dependencies):
    ```bash
    python3 notes/scripts/four-run-pooled-proof/verify_four_run_progress.py
    ```
  - Targeted C adversarial SA stress tester on `N_ext` and `N_ext_even` at $k = 3, 4$ (up to $500{,}000$ proposals and $1{,}000$ starting evaluations per objective and size):
    ```bash
    gcc -O3 notes/scripts/four-run-pooled-proof/attack_next_r1.c -lm -o attack_next_r1 && ./attack_next_r1
    ```

---

## 1. Universal Transition Invariance of $N_{\mathrm{ext}}$ for All $k \ge 2$

Recall from `014-forward-return-orbit-transitions.md` (Theorem 4) that for any generic $(A, B, C)$ on a fixed-cyclic-order orbit $\mathcal{O}(B, C)$ of size $k\binom{k+2}{2} = 3\binom{k+2}{3}$, every simple CCW placement $(g_{\max} \leftarrow x,\; g_1 \leftarrow y,\; g_2 \leftarrow z)$ satisfies
$$
x > C_1^{\mathrm{ext}}(\sigma), \qquad y < C_2^{\mathrm{fwd}}(\sigma), \qquad z < C_3^{\mathrm{fwd}}(\sigma),
$$
where $C_1^{\mathrm{ext}}(\sigma) = C_1(\sigma) + C_{\mathrm{after}}(s^*_{\mathrm{first}} \to g_{\max})$ when $v(g_2) < v(g_1)$ and $C_1^{\mathrm{ext}}(\sigma) = C_1(\sigma)$ when $v(g_2) > v(g_1)$. Let $N_{\mathrm{ext}}(\sigma)$ count all $6$ permutations of $A$ satisfying these three inequalities, and $N_{\mathrm{ext}}^{\mathrm{even}}(\sigma)$ count the $3$ even permutations (fixed cyclic order $\pi_A$).

Along the radial homotopy $B(t) = (1 - t(1 - b_0^*),\; t b_1^*,\; \dots,\; t b_{k-1}^*)$ ($t \in (0, 1]$, where $b_0^* = \max_j b_j^*$), Theorem 5 of `014` proved $\Delta N_{\mathrm{ext}}(\sigma) \le 0$ at every $r = 0$ wall. The total count is invariant at every peak-flip wall ($r = 0, 1, 2$) and at every empty-gap-tie wall ($v(g_1) = v(g_2)$), and classify all possible positive jumps of $N_{\mathrm{ext}}$ across all $k \ge 2$.

### Theorem 1 (Universal Peak-Flip and Empty-Gap-Tie Invariance of $N_{\mathrm{ext}}$)

*For every $k \ge 2$, every generic $(A, B, C)$, and every individual cycle $\sigma \in \mathcal{O}(B, C)$:*
1. *(All peak-flip walls: $r \in \{0, 1, 2\}$)* At every generic transverse-height equality $v(M_1) = v(M_2)$ between two tied global maxima $M_1, M_2$ of $\sigma$,
   $$
   \Delta N_{\mathrm{ext}}(\sigma) = 0.
   $$
   (For $r = 0$ and $r = 2$, even each individual permutation $(x, y, z)$ is preserved, so $\Delta N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) = 0$ as well.)
2. *(Empty-gap-tie walls: $v(g_1) = v(g_2)$)* At every generic crossing where $v(g_1)$ and $v(g_2)$ exchange order while $g_{\max}$ remains fixed,
   $$
   \Delta N_{\mathrm{ext}}(\sigma) = 0 \qquad \text{and} \qquad \Delta N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) = 0.
   $$

**Proof.**
**(1) Peak-flip walls.** Write $W = (M_1, M_2)$ and $W^c = (M_2, M_1)$ for the two complementary arcs between the tied maxima.
- *$r = 0$ and $r = 2$*: One of $\{W, W^c\}$ contains $0$ empty gaps and the other contains both $\{g_1, g_2\}$. Theorem 5(2) of `014` proved that crossing from the $0$-gap arc's start to its end gives $\Delta N_{\mathrm{ext}}(\sigma) = 0$ **with exact equality on every individual permutation $(x, y, z)$**; crossing in the opposite direction ($r = 2$) is the exact reverse and therefore also gives $\Delta N_{\mathrm{ext}}(\sigma) = \Delta N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) = 0$.
- *$r = 1$*: Each of $W$ and $W^c$ contains one empty gap ($g_{\mathrm{in}} \in W$, $g_{\mathrm{out}} \in W^c$), splitting $W$ into $C$-sums $(u_1, u_2)$ and $W^c$ into $(w_1, w_2)$ with $u_1 + u_2 + w_1 + w_2 = 1$, and first-return cutoffs $u_2^* \le u_2$ on $W$ and $w_2^* \le w_2$ on $W^c$ (as in Theorem 2 of `014`). Both maxima are strictly higher than either empty gap at a generic peak flip. Thus the first returns lie on the portions of $W$ and $W^c$ after their respective empty gaps and before their terminal maxima, on both sides of the wall. Their $C$-distances stay fixed at a generic crossing.
  - Before crossing ($g_{\max} = M_1$): $C_2^{\mathrm{fwd}} = u_2^*$ and $C_3^{\mathrm{fwd}} = w_2^*$. If $v(g_{\mathrm{out}}) < v(g_{\mathrm{in}})$, the first point $s^* \in W^c$ after $g_{\mathrm{out}}$ reaching $v(g_{\mathrm{in}})$ strictly follows the first return to $v(g_{\mathrm{out}})$ (at $C$-distance $w_2^*$). The two hits can occur on the same $B$-step, so $C_{\mathrm{after}}(s^* \to M_1) \le w_2 - w_2^*$. Thus any $(x, y, z)$ with $y < u_2^* \le u_2$ and $z < w_2^*$ automatically satisfies
    $$
    x = 1 - y - z > 1 - u_2 - w_2^* = u_1 + w_1 + (w_2 - w_2^*) \ge u_1 + C_{\mathrm{after}}(s^* \to M_1) = C_1^{\mathrm{ext}}(\text{before}).
    $$
    If $v(g_{\mathrm{out}}) > v(g_{\mathrm{in}})$, $C_1^{\mathrm{ext}}(\text{before}) = u_1 < u_1 + w_1 < x$ is likewise automatic.
  - Symmetrically, after crossing ($g_{\max} = M_2$), $C_2'^{\mathrm{fwd}} = w_2^*$, $C_3'^{\mathrm{fwd}} = u_2^*$, and $x > C_1'^{\mathrm{ext}}(\text{after})$ is automatic whenever $y < w_2^*$ and $z < u_2^*$. Swapping $y \leftrightarrow z$ gives a bijection between the surviving permutations before and after crossing, so $\Delta N_{\mathrm{ext}}(\sigma) = 0$.

**(2) Empty-gap-tie walls ($v(g_1) = v(g_2)$).** Suppose $v(g_2) = v(g_1) - \delta$ ($\delta \to 0^+$) with $g_{\max}$ fixed and no other height ties. Because $\gamma_2$ enters $g_2$ along a descending $C$-step from strictly above $v(g_2) = v(g_1) - \delta$, for sufficiently small $\delta$, $\gamma_2$ must attain $v(g_1)$ strictly before $g_2$, so $C_2^{\mathrm{fwd}} \le C_2$. On $\gamma_3$, for sufficiently small $\delta$, the first return $s^*_{\mathrm{first}}$ to $v(g_1)$ lies on the **identical $B$-step** as the first return to $v(g_2)$, so $c_{\mathrm{pre}}(g_2 \to s^*_{\mathrm{first}}) = C_3^{\mathrm{fwd}}$ and $C_{\mathrm{after}}(s^*_{\mathrm{first}} \to g_{\max}) = C_3 - C_3^{\mathrm{fwd}}$. Hence any $(x, y, z)$ satisfying $y < C_2^{\mathrm{fwd}} \le C_2$ and $z < C_3^{\mathrm{fwd}}$ automatically satisfies
$$
x = 1 - y - z > 1 - C_2 - C_3^{\mathrm{fwd}} = C_1 + (C_3 - C_3^{\mathrm{fwd}}) = C_1^{\mathrm{ext}}\bigl(v(g_2) < v(g_1)\bigr) \ge C_1 = C_1^{\mathrm{ext}}\bigl(v(g_2) > v(g_1)\bigr).
$$
Thus the surviving set of permutations is unchanged identically across the wall: $\Delta N_{\mathrm{ext}}(\sigma) = \Delta N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) = 0$. $\square$

### Theorem 2 (Necessary Conditions for Positive Jumps of $N_{\mathrm{ext}}$)

*Along any generic radial homotopy $B(t)$ ($t \in (0, 1]$) for any $k \ge 2$:*
1. *On any cycle $\sigma \in \mathcal{O}(B, C)$ where $b_0$ remains the global maximum $g_{\max}(\sigma)$, $N_{\mathrm{ext}}(\sigma)$ (and $N_{\mathrm{ext}}^{\mathrm{even}}(\sigma)$) is **monotone non-increasing** in $t$ across every wall ($r = 0, 1, 2$).*
2. *Consequently, $\Delta N_{\mathrm{ext}}(\sigma) > 0$ can occur **only** on a cycle where $b_0 \ne g_{\max}(\sigma)$ (so $g_{\max}(\sigma)$ has already flipped away from $b_0$) and $b_0$ lies in the forward arc $(g_i, M]$ from an empty gap $g_i$ to a local maximum $M$, causing $v(M) - v(g_i)$ to decrease across $0$ at an $r = 1$ or $r = 2$ wall.*

**Proof.** For the total count, by Theorem 1 every peak-flip wall ($r = 0, 1, 2$) and every $v(g_1) = v(g_2)$ wall has $\Delta N_{\mathrm{ext}}(\sigma) = 0$. The only remaining walls are height equalities $v(M) = v(g_i)$ between a local maximum $M$ and an empty gap $g_i \in \{g_1, g_2\}$ while $g_{\max}$ stays fixed. On the forward arc $(g_i, M]$:
- If $b_0 \notin (g_i, M]$ (which holds automatically whenever $b_0 = g_{\max}(\sigma)$, since $(g_i, M]$ cannot pass through $g_{\max}$!), then every $B$-step in $(g_i, M]$ is $t b_j^*$ ($j \ge 1$), so $v(M) - v(g_i)$ is **strictly increasing** in $t$. Crossing $0$ upward can only activate a return cutoff (lowering $C_2^{\mathrm{fwd}}$ or $C_3^{\mathrm{fwd}}$, or raising $C_1^{\mathrm{ext}}$), whence $\Delta N_{\mathrm{ext}}(\sigma) \le 0$.
- Therefore $\Delta N_{\mathrm{ext}}(\sigma) > 0$ requires $b_0 \in (g_i, M]$ (hence $b_0 \ne g_{\max}(\sigma)$), so the $b_0$-free complementary arc $(M, g_i]$ goes from a local maximum to an empty gap and contains $0$ or $1$ other empty gap, giving $|T| - |S| \in \{1, 2\}$ ($r = 1$ or $r = 2$). $\square$

---

## 2. A Region with No $r \ge 1$ Crossings

### Theorem 3 (Certified No-$(r \ge 1)$-Wall Region for All $k \ge 2$)

*Fix any $k \ge 2$ and any generic $(A, B, C)$ with $b_0 = \max_j b_j$. If for every contiguous arc $S \subseteq \{1, \dots, k - 1\}$ and every cyclic arc $T \subset \mathbb{Z}_{k+2}$ with $|T| = |S| + 1$ we have $B(S) < C(T)$, then*
$$
\sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CCW}}(\sigma) \le \sum_{\sigma \in \mathcal{O}(B, C)} N_{\mathrm{ext}}(\sigma) \le 2|\mathcal{O}(B, C)| = 6\binom{k + 2}{3}
$$
*(and $\sum_{\mathcal{O}} N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) \le |\mathcal{O}(B, C)|$).*

*In particular, for **all** cyclic orders simultaneously (implying $M_4(A, B, C) \le 4$ unconditionally for all $A \in \Delta_2$ at $k = 4$), $M_4(A, B, C) \le 4$ holds whenever the sorted lengths $b_{(1)} \le b_{(2)} \le b_{(3)} \le b_{(4)}$ and $c_{(1)} \le \dots \le c_{(6)}$ satisfy*
$$
b_{(3)} < c_{(1)} + c_{(2)}, \qquad
b_{(2)} + b_{(3)} < c_{(1)} + c_{(2)} + c_{(3)}, \qquad
b_{(1)} + b_{(2)} + b_{(3)} < c_{(1)} + c_{(2)} + c_{(3)} + c_{(4)}
\;\;(\iff b_{(4)} > c_{(5)} + c_{(6)}).
$$

**Proof.** Every $r = 1$ wall along the radial homotopy $B(t)$ has the form $t B(S) = C(T)$ with $S \subseteq \{1, \dots, k-1\}$ contiguous and $|T| = |S| + 1$; every $r = 2$ wall has $|T'| = |S| + 2$, so $C(T') > C(T)$ for a sub-arc $T \subset T'$ of length $|S| + 1$. Thus the hypothesis guarantees that **no $r = 1$ or $r = 2$ wall is ever crossed** for $t \in (0, 1]$. Every wall crossed along $B(t)$ is therefore an $r = 0$ wall, where $\Delta N_{\mathrm{ext}}(\sigma) \le 0$ and $\Delta N_{\mathrm{ext}}^{\mathrm{even}}(\sigma) \le 0$ by Theorem 5 of `014`. For small positive $t$ every small $B$-step is shorter than every $C$-step. Theorem 3 of `013` then counts exactly one surviving rotation for each alignment of the $A$-labels to each triple of $C$-blocks. In this regime the empty-gap heights strictly decrease in traversal order and the first hit of the higher gap's height after the lower one lies on $b_0$, so the extension adds zero. Restricting to the three even alignments leaves one rotation per alignment because cycling three labels preserves parity. This gives the starting values $2|\mathcal{O}|$ and $|\mathcal{O}|$ for the two orbit sums. Only generic crossings are needed: perturb the target weights within the strict arc inequalities to avoid simultaneous unrelated wall equations. The integer count of actual simple placements cannot decrease under sufficiently small perturbations, by openness of simplicity. This gives the claimed $M_4$ bound at ties as well. $\square$

The sorted inequalities strictly extend the dominant-$B$ condition. For example, $B=(600,110,130,160)/1000$ and $C=(50,120,140,180,240,270)/1000$ satisfy them while all three smaller $B$-steps exceed the smallest $C$-step. The checker gives $N_{\mathrm{ext}}=90$ and $N_{\mathrm{ext}}^{\mathrm{even}}=45$ on the indicated orbit for $A=(211,337,452)/1000$.

---

## 3. Single Cross-Arc Repair (`N_ext_even`) and Diagnosis of Branch-and-Bound / MILP

1. **Single cross-arc condition repairs the `015` 3-threshold obstruction**: On the exact $k = 4$ witness from `015` where `3-thresh (even) = 61 > 60` (`dbl + noAB = simple = 58`), adding **only** the single cross-arc condition $C_1^{\mathrm{ext}}$ (dropping both backward-return cutoffs and the second cross-arc condition) gives `N_ext_even = 59 <= 60` and `N_ext = 116 <= 120` (`verify_four_run_progress.py`). On the `013` F5 witness at $k = 3$, `N_ext_even = 29 <= 30` and `N_ext = 57 <= 60`.
2. **Targeted stress tests.** The supplied tester samples four regimes, including one biased toward $r=1$ return drops. Across 501,000 evaluations per objective and size, the observed maxima for $k=3,4$ were $60,120$ for the total and $30,60$ for the even count. The exact checker sampled 872 wall times across 25 radial homotopies at $k=4$. It found 66 individual-cycle increases with $r=1$, 14 with $r=2$, and none with $r=0$. It also checks the even count where the transition lemmas control it, and checks the explicit example and 100 sampled orbits in the stated region.
3. **Branching and the remaining bound.** The handoff reports that preliminary big-M and partial-assignment LP bounds pruned too little to resolve the problem. It did not include the solver drivers. For the total $N_{\mathrm{ext}}$ bound the transition analysis localizes possible increases to $r=1,2$ return drops away from the distinguished maximum. A proof by charging still needs to control their cumulative gains. A peak flip leaves the total unchanged and therefore does not itself create a deficit. The unrestricted even-count bound also needs to handle parity changes at $r=1$ peak flips.
