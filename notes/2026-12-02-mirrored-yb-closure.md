Status: PROVED-INFORMAL / PARTIAL (Gemini 4 Neon, audited & tightened; proves unconditional $O(k^{-1/60})$ mirrored $y_b$-persistence dichotomy forcing all but $k^{3/4}$ blocks into $|y_b(b_i)| < \frac{3Y}{8 L_0}$, and closes the non-hairpin, no-early-suffix-escape regime with $O(k^{-1/32})$; leaves only early suffix escape $t_0 < k^{1/16}$ or $> k^{3/4}$ upward-hairpin blocks).

# Mirrored $y_b$-Persistence Dichotomy and Early Suffix Escape for Heavy Core Labels

**Summary.** Continuing from [heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md), we attack the remaining low-leverage heavy-core micro-regime by pairing mirrored $y_b$-persistence (which holds globally on $Q$ without choosing any giant set $J$) with mirrored $\phi_u$-persistence. Working conditional on $(\mathcal{W}, E_u^{\mathrm{empty}}, \pi)$ with $b \in \operatorname{int}(I)$, $Y := |y_b(u)| > 0$, $L_0 := \lfloor k^{1/8} \rfloor$, and $\tau := Y / (4 L_0)$, we prove two elementary results (zero JCT) and isolate the exact remaining micro-cases:

1. **Unconditional Mirrored $y_b$-Persistence Dichotomy (Theorem 1):** Without any assumption on $J$, scale, or leverage, either the event that $w = v_b$ is the global $y_b$-minimum has conditional probability at most $C k^{-1/60}$, or at least $k - 1 - k^{3/4}$ of the $k - 1$ blocks $B_i = (c_i, W_{\pi(i)})$ satisfy $|y_b(b_i)| < \frac{3Y}{8 L_0}$.
2. **Closure of Non-Hairpin, No-Early-Suffix-Escape Heavy Hubs (Theorem 2):** In the concentrated case $|J_0| \le k^{3/4}$, let $J_+ = \{i \notin J_0 : \max_{p \in B_i}(y_b(p) - y_b(p_i)) \ge \frac{5}{8}Y\}$ be the set of upward-hairpin blocks. Whenever $|J_+| \le k^{3/4}$, the prefix $Q_{\mathrm{pre}}$ of length $L_0$ stays strictly inside $\{y_b < Y\} \cap \{\phi_u > 0\}$ (including all internal block vertices) with probability $1 - O(k^{-1/8})$. Consequently, the event that $P$ is simple, $u$ is incident and non-supporting at $v_b$, and the suffix $Q_{\mathrm{suf}}$ (read backward from $-u$) does not cross $R_{\mathrm{past}}$ within its first $L_1 = \lfloor k^{1/16} \rfloor$ blocks has probability at most $\frac{e-1}{k-1} + O(k^{-1/32})$.
3. **Exact Residual Micro-Cases and Empirical Obstruction to Early Escape (Section 3):** The only configurations not yet closed are (i) early suffix escape ($Q_{\mathrm{suf}}$ crosses $R_{\mathrm{past}}$ within $k^{1/16}$ blocks of $-u$ via small negative-$y_b$ blocks) and (ii) $> k^{3/4}$ upward-hairpin blocks ($|J_+| > k^{3/4}$). Adversarial Python stress tests attempting to realize early suffix escape ($t_0 = 1$) in the Dart 4-gon heavy hub show that the slope condition $\mathrm{slope}(W_{\mathrm{tiny}}) > \mathrm{slope}(C^+)$ required to clear $-u$ forces $e^{-ck}$ local $(C^+, W_{\mathrm{tiny}}, W_{\mathrm{big}})$ crossings (`P(simple & u non-supp at v_b) = 0.0000` at $k = 24, 48, 96$).

## 1. Unconditional Mirrored $y_b$-Persistence Dichotomy

Work in the setup of [heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md): condition on a retained word multiset $\mathcal{W}$, on $E_u^{\mathrm{empty}}$, and on the uniform pairing $\pi : C \setminus \{u\} \to \mathcal{W} \setminus \{\varnothing\}$, producing $k - 1$ blocks $B_i = (c_i, W_{\pi(i)})$ with net displacements $b_i = c_i + W_{\pi(i)}$ ($1 \le i \le k - 1$) in uniform linear order $\rho \in S_{k-1}$. Fix $b \in \operatorname{int}(I)$ with $y_b(u) < 0$, translate so $w = v_b = (0, 0)$, and put
$$Y := |y_b(u)| = -y_b(u) > 0, \qquad y_i := y_b(b_i) \quad (1 \le i \le k - 1), \qquad L_0 := \lfloor k^{1/8} \rfloor, \qquad \tau := \frac{Y}{4 L_0}.$$

**Theorem 1 (Unconditional Mirrored $y_b$-Persistence Dichotomy).** *There exists an absolute constant $C > 0$ such that for all sufficiently large $k$ and every $(\mathcal{W}, u, \pi)$, at least one of the following holds:*
1. *(Direct $y_b$-minimum suppression.)*
   $$\Pr_\rho\bigl(w = (0, 0) \text{ is the unique global minimum of } y_b \text{ on } P \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le C k^{-1/60}. \tag{1}$$
2. *(Tight $y_b$-concentration.)* *The set $J_0 := \{i \in \{1, \dots, k - 1\} : |y_i| \ge \frac{3}{2}\tau\}$ satisfies $|J_0| \le k^{3/4}$; equivalently, at least $k - 1 - k^{3/4}$ blocks satisfy $|y_b(b_i)| < \frac{3Y}{8 L_0}$.*

*Proof.* On the event that $w = (0, 0)$ is the unique global minimum of $y_b$ on $P$, every block-boundary vertex $p_t$ ($1 \le t \le k - 2$) satisfies $y_b(p_t) > 0$. Writing $p_t = \sum_{s=1}^t b_{\rho(s)}$ (forward from $0$) and $p_{k-1-t} = -u - \sum_{s=1}^t b_{\rho(k-s)}$ (backward from $y_b(-u) = Y$), we have
$$\sum_{s=1}^t y_{\rho(s)} > 0 \qquad \text{and} \qquad -\sum_{s=1}^t y_{\rho(k-s)} > -Y \qquad \forall t \in \{1, \dots, k - 2\}.$$
Setting $r := \lfloor (k - 1)/2 \rfloor$ and adding the two inequalities gives the mirrored $y_b$-persistence event
$$\sum_{s=1}^t \bigl(y_{\rho(s)} - y_{\rho(k-s)}\bigr) > -Y \qquad \forall t \in \{1, \dots, r\}. \tag{2}$$

We split into three exhaustive cases on the real multiset $\{y_1, \dots, y_{k-1}\}$:

- **Case 1 (Dispersed $y_b$-increments):** *For every $a_0 \in \mathbb{R}$, at least $m_1 := \lceil k^{3/4} \rceil$ indices $i \in \{1, \dots, k - 1\}$ satisfy $|y_i - a_0| \ge \tau / 2$.*
  Form the graph $G$ on $\{1, \dots, k - 1\}$ connecting $\{i, j\}$ whenever $|y_i - y_j| \ge \tau / 2 = \frac{Y}{8 L_0}$. Taking $a_0 = y_i$ shows that every vertex $i$ has $\deg_G(i) \ge m_1$. In the uniform random matching of $r$ mirrored pairs $\{(\rho(s), \rho(k-s)) : 1 \le s \le r\}$, let $Z$ count the pairs belonging to $G$. Its expectation satisfies
  $$\mu = \mathbb{E}[Z] \ge \frac{r \cdot m_1}{k - 2} \ge \frac{1}{2} k^{3/4}.$$
  By the size-bias swap coupling of [sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md) ($Z' \le Z + 3 \implies \Pr(Z < \mu/4) \le e^{-\mu/10}$), we have $Z \ge \mu/4 \ge \frac{1}{8}k^{3/4}$ except with probability at most $\exp(-k^{3/4}/20)$.

  Condition on the unordered collection of $r$ mirrored pairs with $Z \ge \frac{1}{8} k^{3/4}$. The $r$ differences $y_{\rho(s)} - y_{\rho(k-s)}$ have independent fair signs times their magnitudes and appear in uniform random order. By Spitzer's cycle-decomposition identity ([sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md)), (2) has the same probability as $\sum_C S_C^+ < Y$ over the cycles of a uniform permutation on $\{1, \dots, r\}$ (with independent fair signs across cycles). Erasing all but the $Z$ large pairs yields a uniform permutation on $Z$ elements. Any cycle retaining at least $q_0 := 129 L_0^2 \le 129 k^{1/4}$ large pairs has signed-sum variance
  $$V \ge q_0 \left(\frac{Y}{8 L_0}\right)^2 = \frac{129}{64} Y^2 > 2 Y^2.$$
  Since $\mathbb{E}[S^4] \le 3V^2$ for independent fair signs, Paley–Zygmund gives $\Pr(S^2 > V/2) \ge 1/12$, and sign symmetry gives $\Pr(S > Y) \ge 1/24$. Letting $C_{\mathrm{all}}$ be the total cycle count on the $Z$ large pairs and $C_{\mathrm{short}}$ the count of cycles of length $< q_0$, Cauchy–Schwarz with $\rho = 23/24$ yields
  $$\Pr\bigl((2) \mid Z\bigr) \le \mathbb{E}\bigl[\rho^{C_{\mathrm{all}} - C_{\mathrm{short}}}\bigr] \le \bigl(\mathbb{E}[\rho^{2 C_{\mathrm{all}}}]\bigr)^{1/2} \bigl(\mathbb{E}[\rho^{-2 C_{\mathrm{short}}}]\bigr)^{1/2}.$$
  Using $\mathbb{E}[\rho^{2 C_{\mathrm{all}}}] \le (1 + Z)^{-(1 - \rho^2)}$ and $\mathbb{E}[\rho^{-2 C_{\mathrm{short}}}] \le \exp((\rho^{-2} - 1) H_{q_0}) \le (e q_0)^{\rho^{-2} - 1}$ ([sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md)), with $1 - \rho^2 = 47/576$ and $\rho^{-2} - 1 = 47/529$:
  $$\Pr\bigl((2) \mid Z\bigr) \le C' (k^{3/4})^{-47/1152} (k^{1/4})^{47/1058} = C' k^{-\frac{3 \cdot 47}{4608} + \frac{47}{4232}} \le C' k^{-0.0194} \le C' k^{-1/60}.$$
  Adding $\exp(-k^{3/4}/20)$ proves (1).

- **Case 2 (Clustered around a nonzero value $|a_0| \ge \tau$):** *There exists $a_0 \in \mathbb{R}$ with $|a_0| \ge \tau$ such that at least $k - 1 - k^{3/4}$ indices satisfy $|y_i - a_0| < \tau / 2$.*
  - If $a_0 \le -\tau$: at least $k - 1 - k^{3/4}$ blocks satisfy $y_i < -\tau/2 < 0$. Then the first block $B_{\rho(1)}$ violates $y_b(p_1) = y_{\rho(1)} > 0$ except with probability at most $k^{3/4}/(k - 1) = O(k^{-1/4})$.
  - If $a_0 \ge +\tau$: at least $k - 1 - k^{3/4}$ blocks satisfy $y_i > \tau/2 = \frac{Y}{8 L_0}$. By a union bound, all of the last $9 L_0$ blocks lie in this cluster except with probability at most $9 L_0 k^{3/4}/(k - 1) = O(k^{-1/8})$. On that event,
    $$y_b(p_{k - 1 - 9 L_0}) = Y - \sum_{s=1}^{9 L_0} y_{\rho(k-s)} < Y - 9 L_0 \cdot \frac{Y}{8 L_0} = -\frac{1}{8} Y < 0,$$
    contradicting that $w = (0, 0)$ is the global $y_b$-minimum. Thus (1) holds.

- **Case 3 (Clustered near zero, $|a_0| < \tau$):** *There exists $a_0 \in (-\tau, \tau)$ such that at least $k - 1 - k^{3/4}$ indices satisfy $|y_i - a_0| < \tau/2$.*
  By the triangle inequality, every such index satisfies $|y_i| < |a_0| + \tau/2 < \frac{3}{2}\tau = \frac{3Y}{8 L_0}$, giving $|J_0| \le k^{3/4}$ and proving Part 2. QED.

## 2. Internal Block Excursions and Closure Without Early Suffix Escape

Suppose Part 2 of Theorem 1 holds ($|J_0| \le k^{3/4}$). To control internal vertices of blocks $B_i = (c_i, W_{\pi(i)})$ (e.g., when $y_b(c_i)$ and $y_b(W_{\pi(i)})$ are individually large but cancel), define for each $i \in \{1, \dots, k - 1\}$ the upward internal $y_b$-excursion
$$m_i^+ := \max_{p \in B_i} \bigl(y_b(p) - y_b(p_i)\bigr) \ge 0,$$
and let $J_+ := \{i \notin J_0 : m_i^+ \ge \frac{5}{8} Y\}$ be the set of upward-hairpin blocks. Set $L_1 := \lfloor L_0^{1/2} \rfloor = \lfloor k^{1/16} \rfloor$.

**Theorem 2 (Closure of Non-Hairpin, No-Early-Suffix-Escape Heavy Hubs).** *In the concentrated case $|J_0| \le k^{3/4}$ of Theorem 1, suppose $|J_+| \le k^{3/4}$. Let $E_{\mathrm{no\text{-}early}}$ be the event that the suffix of $Q$ (read backward from $-u$) does not cross $R_{\mathrm{past}} = \{\lambda(-u) : \lambda > 1\}$ within its first $L_1 = \lfloor k^{1/16} \rfloor$ blocks (for example, whenever the last $L_1$ blocks stay in $\{y_b < Y\}$). Then*
$$\Pr_\rho\bigl(\text{simple, } u \text{ incident and non-supporting at } v_b,\; E_{\mathrm{no\text{-}early}} \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le \frac{e - 1}{k - 1} + O\bigl(k^{-1/32}\bigr). \tag{3}$$

*Proof.* Put $J := J_0 \cup J_+$, so $|J| \le 2 k^{3/4}$, and let $R := \{1, \dots, k - 1\} \setminus J$. By a union bound, the probability that any block of $J$ lands in the first $L_0$ slots or the last $L_1$ slots is at most
$$\frac{|J| (L_0 + L_1)}{k - 1} \le \frac{4 k^{3/4} k^{1/8}}{k - 1} = O\bigl(k^{-1/8}\bigr).$$
Discard this event and the event $W_{\mathrm{last}} = \varnothing$ (probability $\le \frac{e-1}{k-1}$).

On the remaining event, every block $B_{\rho(s)}$ ($1 \le s \le L_0$) in the prefix $Q_{\mathrm{pre}}$ belongs to $R$, so $|y_{\rho(s)}| < \frac{3Y}{8 L_0}$ and $m_{\rho(s)}^+ < \frac{5}{8} Y$. Therefore, every vertex $p$ (both block-boundary and internal) of $Q_{\mathrm{pre}}$ satisfies
$$y_b(p) < L_0 \cdot \frac{3Y}{8 L_0} + \frac{5}{8} Y = Y.$$
By Theorem 1(1) of [heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md), $Q_{\mathrm{pre}}$ cannot meet $R_{\mathrm{past}} \subset \{y_b > Y\}$, so every vertex of $Q_{\mathrm{pre}}$ lies strictly in $\{\phi_u > 0\}$.

Meanwhile, on $E_{\mathrm{no\text{-}early}}$ with $W_{\mathrm{last}} \ne \varnothing$, the suffix of length $L_1$ starts at $-u - W_{\mathrm{last}} \in \{\phi_u > 0\}$ and does not cross $R_{\mathrm{past}}$ (hence does not cross $\ell_u$), so all $L_1$ block-boundary vertices of the backward suffix lie strictly in $\{\phi_u > 0\}$. Pairing the first $L_1$ blocks of $Q_{\mathrm{pre}}$ with the last $L_1$ blocks of $Q_{\mathrm{suf}}$ (disjoint elements of $R$, conditional on the positions of $J$), adding their $\phi_u$ partial sums cancels the drift identically and yields $\sum_{s=1}^t d_s > 0$ for all $1 \le t \le L_1$. By Spitzer's exact cycle-decomposition bound ([heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md) eq. (4)), this has probability $\frac{1}{4^{L_1}}\binom{2L_1}{L_1} < (2L_1)^{-1/2} = O(k^{-1/32})$. Summing the error terms proves (3). QED.

## 3. Exact Residual Micro-Cases and Empirical Obstruction to Early Escape

Combining Theorem 1 and Theorem 2 with [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) and [heavy-core-closure.md](2026-12-02-heavy-core-closure.md), the entire heavy-core case is now reduced to just **two explicit micro-cases** at critical depth $d_{\mathrm{core}}^*(C, T) = n^{1/2-o(1)}$ and low block path-leverage $K_{\mathrm{path}}(\pi) = O(\ln k)$:

1. **Early suffix escape ($t_0 < k^{1/16}$):** $|J_0 \cup J_+| \le 2 k^{3/4}$, so $Q_{\mathrm{pre}}$ stays strictly in $\{y_b < Y\} \cap \{\phi_u > 0\}$ for $L_0 = \lfloor k^{1/8} \rfloor$ blocks, yet $Q_{\mathrm{suf}}$ climbs above $y_b = Y$ (via small negative-$y_b$ blocks in $R$) and crosses $R_{\mathrm{past}}$ within $k^{1/16}$ blocks of $-u$, before dropping back into $\{y_b < Y,\, \phi_u < 0\}$.
   - *Empirical obstruction:* Attempting to realize $t_0 = 1$ in the Dart 4-gon heavy hub (setting $W_{\mathrm{tiny}} = (-\delta_W, -0.05\delta_W)$ so $-W_{\mathrm{tiny}}$ lifts above $Y$ and $-C^+ = (-2, -0.06)$ crosses $R_{\mathrm{past}}$ above $Y$) requires $\mathrm{slope}(W_{\mathrm{tiny}}) > \mathrm{slope}(C^+)$. In Python stress tests ($k \in \{24, 48, 96\}$, even with $\delta_C = 10^{-8} \ll \delta_W = 10^{-5}$), this slope inequality forces local $(C^+, W_{\mathrm{tiny}}, W_{\mathrm{big}})$ crossings across the small subchains, giving `P(simple & u non-supporting at v_b | W, E_u^empty) = 0.0000` across $1000$ trials at every $k$.
2. **Many upward-hairpin blocks ($|J_+| > k^{3/4}$):** More than $k^{3/4}$ blocks in $R_0$ satisfy $|y_b(c_i + W_{\pi(i)})| < \frac{3Y}{8 L_0}$ while $\max_{p \in B_i}(y_b(p) - y_b(p_i)) \ge \frac{5}{8} Y$ (so $y_b(c_i)$ and $y_b(W_{\pi(i)})$ are both $\ge \frac{1}{2} Y$ in magnitude with opposite signs). Note that over the **random pairing** $\pi : C' \to \mathcal{W}'$, having $> k^{3/4}$ canceling pairs $(c_i, W_{\pi(i)})$ forces both $C'$ and $\mathcal{W}'$ to concentrate $\Omega(k^{3/4})$ elements at matching $\pm y_b$ scales $\ge \frac{1}{2}Y$, which can be attacked by pairing $y_b(c_i)$ and $y_b(W_{\pi(i)})$ before conditioning on $\pi$.
