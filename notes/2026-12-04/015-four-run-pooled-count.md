Status: REVIEW (Gemini 4 Neon, independently audited). The reductions and dominance cases are PROVED-INFORMAL. The unrestricted four-run pooled bound remains open.

# Four-Run Pooled Count on $(3, 4, 6)$: Decoupled Relaxation, Boundary Theorems, Scaling Barrier, and $(3, 4, b)$ Payoff

The [exact certificate](024-four-run-count-certificate.md) now proves the pooled bound required by Theorem 5.1 below.

- **Baseline commit**: `1f730e959835393f7f172f3c72bc2bbb55465a73`
- **Target**: Prove $M_4 \le 4$ on normalized zero-sum three-ray step lists $s(A, B, C)$ with labeled populations $(|A|, |B|, |C|) = (3, 4, 6)$ ($\sum A = \sum B = \sum C = 1$), conditional on all four $B$ labels being isolated ($k = 4$, $|\mathcal{R}_4| = 43{,}200$ rooted residual cycles, target $\le 172{,}800$ simple placements out of $43{,}200 \times 12$).
- **Reproducibility**:
  - Pure-Python exact verification suite (zero third-party dependencies, exact integer/rational arithmetic):
    ```bash
    python3 notes/scripts/four-run-pooled-count/verify_four_run.py
    ```
  - Fast C adversarial simulated-annealing stress tester (2,000,000 evaluations on `WORDS_720` `dbl + noAB`):
    ```bash
    gcc -O3 notes/scripts/four-run-pooled-count/stress_720.c -lm -o stress_720 && ./stress_720
    ```

---

## 1. Exact Model, Orbit Reduction to $\mathrm{WORDS}_{720}$, and Transfer to Ties

By $\mathrm{GL}_2(\mathbb{R})$ invariance, place $A = (a_0, a_1, a_2)$ on $(-a_i, -a_i)$, $B = (b_0, b_1, b_2, b_3)$ on $(+b_j, 0)$, and $C = (c_0, \dots, c_5)$ on $(0, +c_r)$ in $(x, y)$ (normalized to $\sum A = \sum B = \sum C = 1$), with transverse height $v = x - y$ and $(u, v) = (x + y, x - y)$.

In the $k = 4$ stratum $\mathcal{R}_4(B, C)$ of residual $(B, C)$ cycles rooted at $B_0$ where all four $B$ labels are isolated, there are $3! = 6$ cyclic orders of $B$, $\binom{5}{2} = 10$ compositions of $6$ into $4$ positive parts, and $6! = 720$ permutations of $C$, giving $|\mathcal{R}_4(B, C)| = 6 \cdot 10 \cdot 720 = 43{,}200$. Each $\sigma \in \mathcal{R}_4$ has exactly $m - 2k = 10 - 8 = 2$ interior $C \to C$ gaps $\{g_1, g_2\}$ and (for generic heights) unique global extrema $g_{\max}(\sigma)$ ($B \to C$) and $g_{\min}(\sigma)$ ($C \to B$).

### Proposition 1.1 (Transfer to Ties and Orbit Reduction to $\mathrm{WORDS}_{720}$)

1. *(Transfer to ties)* Call $(A, B, C) \in \Delta_2 \times \Delta_3 \times \Delta_5$ **fully generic** if all residual $(B, C)$ and $(A, C)$ transverse gap heights are distinct, all $24$ cyclic $C$-interval sums $\mathcal{I}_{24}(C)$ (defined in §2) are distinct, and none of $\{a_0, a_1, a_2, b_0, b_1, b_2, b_3, b_0 + b_1, b_0 + b_3\}$ equals any element of $\mathcal{I}_{24}(C)$ for any cyclic ordering of $C$. By the identical openness-and-perturbation argument as Lemma 1.1 of `012-eleven-step-pooled-count.md`, if $\sum_{\sigma \in \mathcal{R}_4} c(\sigma) \le 172{,}800$ holds for all fully generic $(A, B, C)$, then the same bound holds for **all** positive step lengths (including repeated lengths and tied transverse heights, under any tie-breaking rule or even summing over all tied extrema).
2. *(Orbit reduction)* Partition $\mathcal{R}_4(B, C)$ into $3! \cdot 5! = 720$ fixed-cyclic-order orbits $\mathcal{O}(B, C)$ of size $4\binom{6}{2} = 60$. By $180^\circ$ rotation $(x, y) \mapsto (-x, -y)$ + reversal (Theorem 2(1) of `013`), CW assignments on $\mathcal{O}(B, C)$ are in bijection with CCW assignments on $\mathcal{O}(B^{\mathrm{rev}}, C^{\mathrm{rev}})$. Splitting the $60 \times 6 = 360$ CCW assignments by the cyclic order $\pi_A \in \{(a_0, a_1, a_2), (a_0, a_2, a_1)\}$ of $A$ embeds each $180$-assignment half into the set $\mathrm{WORDS}_{720}$ of **$720$** cyclic $13$-step words formed by placing into the $6$ cyclic gaps of $(c_0, \dots, c_5)$:
   - one adjacent pair $B_j A_i$ at $g_{ba} \in \mathbb{Z}_6$ ($6$ choices),
   - three single $B$-steps in $B_{\mathrm{only}}$ and two single $A$-steps in $A_{\mathrm{only}}$ ($\binom{5}{2} = 10$ choices),
   - cyclic shifts $r_B \in \mathbb{Z}_4$ of $(b_0, b_1, b_2, b_3)$ ($4$ choices) and $r_A \in \mathbb{Z}_3$ of $(a_0, a_1, a_2)$ ($3$ choices): $6 \times 10 \times 4 \times 3 = 720$.

   Proving that at most **$60$** words in $\mathrm{WORDS}_{720}$ are simple for every fully generic $(A, B, C)$ implies $M_4(A, B, C) \le 4$ ($\le 60 \times 2 \times 2 \times 720 = 172{,}800$).

### Symmetry Audit at $(3, 4, 6)$

- **$\mathbb{Z}_6$ cyclic shift of $C$**: **EXACT SYMMETRY** of $\mathrm{WORDS}_{720}$ and `dbl + noAB` (simply shifts all gap indices $g \mapsto (g - 1) \bmod 6$).
- **$C$-reversal ($D_6$)**: **FAILS** at $(3, 4, 6)$! Unlike $(3, 3, 5)$ where $|A| = |B| = 3$ gave an exact $D_5$ reversal symmetry via the linear swap $A \leftrightarrow B$, at $(3, 4, 6)$ we have $|A| = 3 \ne 4 = |B|$. Reversing $C$ without swapping $A \leftrightarrow B$ reverses walk orientation ($\mathrm{CCW} \leftrightarrow \mathrm{CW}$), so $\mathrm{WORDS}_{720}$ is **not** invariant under $C$-reversal (verified by exact counterexample in `verify_four_run.py`: `dbl+noAB` takes value $31$ on $(A, B, C)$, $45$ on $(A, B, C^{\mathrm{rev}})$, and $34$ on $(A^{\mathrm{rev}}, B^{\mathrm{rev}}, C^{\mathrm{rev}})$).

---

## 2. Decoupled `dbl + noAB` Bilinear Relaxation at $(3, 4, 6)$

For any $W \in \mathrm{WORDS}_{720}$ rooted at $P_0 = (0, 0)$ between $B_{\mathrm{top}}$ and $A_{\mathrm{top}}$ at $g_{ba}$:

### Proposition 2.1 (Decoupled Two-Ray Bilinear Relaxation)

1. *(Necessary condition)* Every simple walk $W \in \mathrm{WORDS}_{720}$ satisfies `dbl` ($g_{ba}$ is the unique global maximum of $v = x - y$ on $\sigma_{BC}$ and of $y$ on $\sigma_{AC}$) and `noAB` (none of the $2 \times 3 = 6$ non-extremal pairs $(A_i, B_j)$ intersect, where $A_i \cap B_j \ne \emptyset \iff v(A_i) \in [v_{\min}(B_j), v_{\max}(B_j)] \land y(B_j) \in [y_{\min}(A_i), y_{\max}(A_i)]$).
2. *(Exact two-ray linear forms — zero mixed forms)* Let $\mathcal{I}_{24}(C)$ be the $24$ cyclic $C$-interval sums of lengths $1, 2, 3, 4$. Symbolic compilation over all $60$ gap-patterns (`verify_four_run.py`) proves that `dbl + noAB` depends **exclusively** on:
   - **$108$ $(B, C)$ comparisons** of the $6$ functionals $\{b_0, b_1, b_2, b_3, b_0 + b_1, b_0 + b_3\}$ against $\mathcal{I}_{24}(C)$ (note: two-label $B$-sums $b_0 + b_1$ and $b_0 + b_3$ enter both `ok1` and $M_v$, while $b_2 + b_3 = 1 - (b_0 + b_1)$ and $b_1 + b_2 = 1 - (b_0 + b_3)$ complement into $\mathcal{I}_{24}(C)$), and
   - **$72$ $(A, C)$ comparisons** of $\{a_0, a_1, a_2\}$ against $\mathcal{I}_{24}(C)$,
   with **$0$** mixed $A$-vs-$B$ comparisons.
3. *(Bilinear form and conservation laws)* Indexing the $60$ gap-patterns $P = (g_{ba}, B_{\mathrm{only}}, A_{\mathrm{only}})$ by $P \in \{1, \dots, 60\}$ and the $6$-bit inclusion masks by $m, m' \in \{0, 1\}^6$,
   $$
   \mathrm{dbl{+}noAB}(A, B, C) = \sum_{P=1}^{60} \sum_{m \,\&\, m' = 0} u_B(P, m; B, C)\, u_A(P, m'; A, C),
   $$
   with exact conservation laws $\sum_{g_{ba} \in G_B} d_B(P) = 4$ for every $4$-subset $G_B \subset \mathbb{Z}_6$ ($\sum_P d_B(P) = 60$) and $\sum_{g_{ba} \in G_A} d_A(P) = 3$ for every $3$-subset $G_A \subset \mathbb{Z}_6$ ($\sum_P d_A(P) = 60$).

---

## 3. Proved Analytic Boundary Theorems (via `dbl` Alone)

Let $c_{(1)} \le c_{(2)} \le \dots \le c_{(k+2)}$ denote the sorted $C$-lengths and $a_{(1)} \le a_{(2)} \le a_{(3)}$ the sorted $A$-lengths.

### Theorem 3.1 (Universal Dominant-$A$ Theorem for All $k \ge 1$)

*For every $k \ge 1$, every generic $C \in \Delta_{k+1}$, every generic $B \in \Delta_{k-1}$, and every generic $A \in \Delta_2$ satisfying $a_{(2)} < c_{(1)}$ (which also implies $a_{(1)}+a_{(2)}<c_{(1)}+c_{(2)}$), every gap-pattern $P$ in $\mathrm{WORDS}_{(3, k, k+2)}$ satisfies $d_A(P) = 1$, and therefore*
$$
\mathrm{dbl}(A, B, C) = \sum_{P=1}^{|\mathcal O|} d_B(P) \cdot 1 = |\mathcal O| = 3\binom{k + 2}{3}.
$$
*Consequently, $M_k(A, B, C) \le 4$ holds for all $k \ge 1$ and arbitrary $B \in \Delta_{k-1}$ whenever $a_{(2)} < c_{(1)}$.*

*Proof.* Relabel so $a_0 = a_{(3)}$. In any residual $(A, C)$ cycle $\sigma_{AC}$, the $C$-steps are partitioned into three nonempty cyclic runs $(R_0, R_1, R_2)$ with $R_0 + R_1 + R_2 = 1$ (where $R_0$ immediately precedes $a_0$, $R_1$ lies between $a_0$ and $a_1$, and $R_2$ lies between $a_1$ and $a_2$). Starting at $y = 0$ immediately before $a_0$, the other two local maxima of $y$ sit at heights $y_1 = R_1 - a_0 = (a_1 + a_2) - (R_0 + R_2)$ and $y_2 = R_1 + R_2 - a_0 - a_1 = a_2 - R_0$. Since $R_0 \ge c_{(1)} > a_{(2)} \ge a_2$ and $R_0 + R_2 \ge c_{(1)} + c_{(2)} > 2 c_{(1)} > a_{(1)} + a_{(2)} = a_1 + a_2$, both $y_1 < 0$ and $y_2 < 0$ hold unconditionally. Thus $g_{\max}(\sigma_{AC})$ is always the gap immediately before $a_0$, giving $d_A(P) = 1$ for every $P$ and $\mathrm{dbl}(A, B, C) = \sum_P d_B(P) = |\mathcal O|$. $\square$

### Theorem 3.2 (Sharpened Fixed-Order Dominant-$B$ Theorem at $k = 4$)

*For fixed cyclic order $(b_0, b_1, b_2, b_3)$, if*
$$
b_1 < c_{(1)}, \qquad b_1 + b_2 < c_{(1)} + c_{(2)}, \qquad b_1 + b_2 + b_3 < c_{(1)} + c_{(2)} + c_{(3)},
$$
*then $d_B(P) = 1$ for every $P \in \{1, \dots, 60\}$ and $\mathrm{dbl}(A, B, C) = \sum_{P=1}^{60} 1 \cdot d_A(P) = 60$ identically for generic $A \in \Delta_2$.*

*Proof.* In any residual $(B, C)$ cycle $\sigma_{BC}$ with cyclic order $(b_0, b_1, b_2, b_3)$, the $C$-steps form four nonempty runs $(R_0, R_1, R_2, R_3)$ where $R_1 \ge c_{(1)}$, $R_1 + R_2 \ge c_{(1)} + c_{(2)}$, and $R_1 + R_2 + R_3 \ge c_{(1)} + c_{(2)} + c_{(3)}$. Starting at $v = 0$ immediately after $b_0$, the heights after $b_1, b_2, b_3$ are $b_1 - R_1 < 0$, $(b_1 + b_2) - (R_1 + R_2) < 0$, and $(b_1 + b_2 + b_3) - (R_1 + R_2 + R_3) < 0$. Hence $g_{\max}(\sigma_{BC})$ is always right after $b_0$, giving $d_B(P) = 1$ for all $P$. $\square$

*(This strictly extends Theorem 3 of `013` on a fixed cyclic order because $b_2$ and $b_3$ may exceed $c_{(1)}$; verified in `verify_four_run.py` with $B = [650, 90, 115, 145]$ and $c_{(1)} = 100$.)*

---

## 4. Exact 3-Threshold Obstruction, Adversarial Stress Tests, and Scaling Barrier

### Exact 3-Threshold Obstruction at $k = 4$

Dropping the two cross-arc $AB$-non-crossing terms ($B_j \in \gamma_1$ vs. $A_2$, and $B_j \in \gamma_3$ vs. $A_1$) from `dbl + noAB` leaves the clean 3-threshold 1D condition $x > C_1$, $y < \min(C_1^{\mathrm{bwd}}, C_2^{\mathrm{fwd}})$, $z < \min(C_2^{\mathrm{bwd}}, C_3^{\mathrm{fwd}})$ on the three even permutations of $A$. While this 3-threshold bound survived $300{,}000$ SA evaluations at $k = 3$ (max $30/30$), it **fails** at $k = 4$ on the exact integer witness (`verify_four_run.py`):
$$
A = [98075613, 882163064, 19761323], \qquad B = [128435157, 60527286, 31478580, 779558977],
$$
$$
C = [370652074, 132725296, 104638526, 98340407, 88600757, 205042940],
$$
which gives `3-thresh (even) = 61 > 60`, whereas full `dbl + noAB (even) = 58 <= 60` and exact `simple (even) = 58 <= 60` (`dbl = 63`). Thus the cross-arc $AB$ conditions are genuinely necessary for the even-permutation bound $\le 60$ at $k = 4$.

### Adversarial Stress Tests of `dbl + noAB <= 60`

Across **$2{,}620{,}000$** simulated-annealing / hill-climbing evaluations of `WORDS_720` `dbl + noAB` (`stress_720.c`: $120{,}000$ initial HC + $500{,}000$ 6-regime SA + $2{,}000{,}000$ SA with $500$ restarts seeded at the `3-thresh = 61` witness, covering dominant-$B$ boundary, F5-like tiny-$C$, two-label $B$-sums, near-ties, log-uniform, and dominant-$A$ regimes), **`global_max = 60` with $0$ violations**.

### Quantified Scaling Barrier to a Naive Chamber-by-Chamber Certificate

| Parameter | $k = 3$ (`012`, `WORDS_270`) | $k = 4$ (`WORDS_720`) |
| :--- | ---: | ---: |
| Distinct $C$-interval sums | $15$ (lengths $1$–$3$) | $24$ (lengths $1$–$4$) |
| $C$-separating hyperplanes | $45$ in $\Delta_4$ | $99$ in $\Delta_5$ |
| $C$-symmetry group | $D_5$ (order $10$) | $\mathbb{Z}_6$ (order $6$) |
| Chambers in fundamental domain | $542$ (exact) | $> 26{,}091$ (unconverged at $10^5$ samples) |
| $B$-side linear functionals | $3$ in $\Delta_2$ | $6$ in $\Delta_3$ (incl. $b_0+b_1, b_0+b_3$) |
| Feasible $B$-rank cells per $C$ | $454$ exact ($152$ distinct $u_B$) | $112{,}436$ box-feasible ($\ge 11{,}898$ realizable) |

Extending the 542-leaf Farkas architecture naively to $k = 4$ multiplies total chamber $\times$ cell work by $\sim 10^5\times$ (from $\sim 8 \times 10^4$ to $\sim 10^{10}$). Settling $M_4 \le 4$ rigorously therefore requires either a structural/analytic proof of $\mathrm{dbl{+}noAB} \le M_k$ (or of the 1D forward-return inequality of `013`) or a fundamentally coarser/inductive certification scheme that avoids enumerating individual $\Delta_5 / \mathbb{Z}_6$ chambers.

---

## 5. Proved All-Length Payoff on the Full $(3, 4, b)$ Family ($b \ge 4$)

### Theorem 5.1 (Conditional Settlement of the Full $(3, 4, b)$ Family)

*Assume $M_4(A, B, C) \le 4$ for all generic $(3, 4, 6)$ lists. Then for every zero-sum three-ray step list $s = s(A, B, C)$ with $|A| = 3$, $|B| = 4$, $|C| = b \ge 4$ ($n = b + 7$, $m = b + 4$) and arbitrary positive step lengths (including repeated lengths and transverse ties):*
1. $p(s) \le \dfrac{2}{n - 1}$, and
2. $q_3(s) \le b_3 = \dfrac{2(m - 3)}{m(m - 1)}$ (`SEP-3Ray`).

*Proof.* By the openness transfer (`010` §1), assume $(A, B, C)$ is generic. For $m = b + 4$, placing $4$ $B$-labels in $\mathbb{Z}_m$ yields exact stratum probabilities (with $D := (b + 1)(b + 2)(b + 3)$):
$$
\Pr(k = 1) = \frac{24}{D}, \qquad
\Pr(k = 2) = \frac{36(b - 1)}{D}, \qquad
\Pr(k = 3) = \frac{12(b - 1)(b - 2)}{D}, \qquad
\Pr(k = 4) = \frac{(b - 1)(b - 2)(b - 3)}{D}.
$$
In the $k = 4$ stratum, every residual cycle has $\binom{b - 4}{2}$ interior $(CC, CC)$ pairs. By Theorem 1 of `013` (six-word collapse in the $k = 4$ stratum), $M_4 \le 4$ lowers Theorem C's expected $S_3$ bound in the $k = 4$ stratum by $2\binom{b - 4}{2} = (b - 4)(b - 5)$ (which also vanishes identically at $b = 4, 5$). Keeping only Theorems B and C on $k \in \{1, 2, 3\}$ and setting $u = b - 4 \ge 0$, exact polynomial algebra (`verify_four_run.py`) gives:
$$
D \cdot \mathbb{E}\bigl[m(m - 1)\Delta(\sigma)\bigr] \le -12 u^4 - 246 u^3 - 1{,}920 u^2 - 6{,}858 u - 8{,}820 < 0,
$$
and for `SEP-3Ray`:
$$
D \cdot \mathbb{E}\bigl[S_3(\sigma) - 2(m - 2)(m - 3)\bigr] \le -12 u^4 - 174 u^3 - 912 u^2 - 2{,}322 u - 2{,}340 < 0.
$$
Every coefficient in $u = b - 4 \ge 0$ is strictly negative, proving both $p(s) \le 2/(n - 1)$ and $q_3(s) \le b_3$ for all $b \ge 4$. $\square$

The general forward-return criterion discussed in the parallel work fails on exact fixtures, including at $k=4$. The [transition audit](014-forward-return-orbit-transitions.md) gives a stronger necessary condition. Neither this condition nor the 720-word relaxation has a general proof at $k=4$.
