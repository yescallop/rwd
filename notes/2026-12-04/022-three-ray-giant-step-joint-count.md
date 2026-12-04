# Full-Window Exact Bound for the Three-Ray Giant-Step Family via Joint Slot and Capture Counting

**Status:** `PROVED-INFORMAL` (Gemini 4 Neon, independently audited).
**Base commit:** `e9f98088b6265e2e8f417be37feb818442184bbf` (`yescallop/rwd`).
**Supersedes / closes:** Remaining logarithmic window of [005-three-ray-intermediate-scale.md](005-three-ray-intermediate-scale.md) §4, and repairs a Gap-0 oversight in Theorem 3 of that note.

---

## 0. Model and Summary of Results

Fix integers $d \ge 3$ and $m \ge 1$, set $n := m + 2d$, $r := d - 1$, and $M := m + d + 1$ (so $M + r - 1 = n - 1$). Fix closing generators $e_A + e_B + e_C = 0$ spanning $\mathbb{R}^2$. For $0 < \delta < 1$, consider the closed planar step list $s = s(m, d, \delta) \in \mathcal{A}_n$ consisting of:
- $m$ unit $A$-steps $e_A$,
- $d$ equal $C$-steps $(m/d) e_C$,
- $1$ giant $B$-step $u := (1 - \delta) m e_B$,
- $r = d - 1$ small $B$-steps $\left(\frac{\delta m}{d - 1}\right) e_B$.

Write $p(s)$ for the probability that a uniform labeled cyclic order of $[n]$ forms a simple closed polygon. Deleting the giant step $u$ and sampling a uniform residual cyclic order $R$ of $A \cup C \cup B_{\mathrm{small}}$, let $K(R)$ count the slots among the $n - 1$ gaps of $R$ whose reinsertion of $u$ yields a simple closed walk. By the exact insertion identity,
$$p(s) \;=\; \frac{\mathbb{E}[K(R)]}{n - 1},$$
so the exact conjecture $p(s) \le \frac{2}{n - 1}$ is equivalent to $\mathbb{E}[K(R)] \le 2$.

Note `005-three-ray-intermediate-scale.md` established $p(s) \le \frac{2}{n - 1}$ for $\delta \ge \frac{d - 1}{m}\left(\frac{68\,n\ln n}{3\,d^2} + 1\right)$ (Corollary 1, for $d \ge 45\ln n$, $m \ge 6d$) and for $0 < \delta < \min(\frac{d-1}{m}, \frac{1}{d})$ (Theorem 2), leaving open the logarithmic window
$$\frac{1}{d} \;\le\; \delta \;<\; \frac{d - 1}{m}\left(\frac{68\,n\ln n}{3\,d^2} + 1\right) \;\asymp\; \frac{\ln n}{d}$$
at the critical depth scale $d = \alpha\sqrt{n}$ ($\alpha > 0$ fixed, large $n$).

This note closes that entire window — and thereby proves **$p(s) \le \frac{2}{n - 1}$ (equivalently $\mathbb{E}[K(R)] \le 2$) for every $\delta \in (0, 1)$ at $d = \alpha\sqrt{n}$ for all sufficiently large $n$** — via four ingredients:

1. **Exact witness to a Gap-0 oversight in note 005 Theorem 3 (§1).** At $m = 7, d = 3, \delta = 3/10$ ($d\delta = 0.9 < 1$, $L = 1$), the polygon $u, A^6, C, C, B, A, B, C$ is simple in exact rational arithmetic with $s = 0$ and unique $v_{\min}$, yet contains a small $B$-step at distance $1$ after the internal step $C_2$ (shielded by a small $B$-step at distance $0$). Thus the claimed unconditional emptiness of gaps $1, \dots, \min(a_j, L)$ in note 005 §3 requires conditioning on Gap 0 being empty.
2. **Exact $y=0$ crossing dichotomy for all $\delta \le 1 - 1/d$ (Lemma A & Lemma B, §2).** Working in linear coordinates $e_B = (-1, 0)$, $e_A = (0, 1)$, $e_C = (1, -1)$ (the $a = 0$ limit of note 005 §2), every non-endpoint point $P$ on the open walk with $y(P) = 0$ satisfies $x(P) = t_C(P) - t_B(P)$. Consequently:
   - At $\delta \le 1/d$ (including the boundary $\delta = 1/d$ itself), no point on the mid-chain $[P_{\mathrm{start}}, P_{\mathrm{end}}]$ between $C_1$ and $C_d$ can cross $y = 0$, so the excursion/end-spill structure holds verbatim at $\delta = 1/d$.
   - For $\frac{1}{d} < \delta \le 1 - \frac{1}{d}$, any simple polygon that violates the $y$-excursion property (**Case B**) must place at least $t_* := \lfloor \frac{d-1}{\delta d} \rfloor + 1$ small $B$-steps into the first or last $g_{\max} := \lceil \delta m \rceil + \lceil \delta d \rceil - 1$ gaps of $A \cup C$. By stars-and-bars (Lemma B), this has probability at most $2\left(e\frac{d - 1 + \delta^2 d n}{n - 1}\right)^{t_*}$, which is at most $2\exp(-c\sqrt d)$ for an absolute $c>0$ at the critical depth scale all the way up to $\delta \le \frac{1}{4\sqrt{d}} \asymp n^{-1/4}$.
3. **Repaired & extended second-moment bound for $L \ge 1$ (Lemma C & Theorem 1, §3).** On **Case A** ($s = 0$ or $s' = 0$), simplicity forbids the Gap-0-aware short-gap capture event $A_j^\pm := \{N_{0,j}^\pm = 0 \text{ and } \sum_{b=1}^{\min(a_j, L)} N_{b,j}^\pm \ge 1\}$ at every internal $C$-step $C_j$. Rather than an unproved independent-product estimate (which fails with prefactor $1$, as reproduced from note 005 §4), Cauchy–Schwarz (Paley–Zygmund) on $F = \sum_{j=1}^{d-1} \mathbf{1}_{A_j^+}$ yields a completely elementary saving $\ge \frac{c_1^2}{c_1 + B} \frac{r\,\mathbb{E}[H(\sigma)]}{n - 1}$, where $B = \frac{r(d-1)L}{n-1}$. This replaces the argument of Theorem 3 on $\frac{d-1}{m} \le \delta < \frac{1}{d}$ and extends it to $\delta \le \min(\frac{1}{4\sqrt{d}}, \frac{1}{4}\sqrt{\frac{d}{n}}, \frac{1}{20})$, The proof compares a constant saving when $B\ge1$ and a saving proportional to $B$ when $B<1$ against all three costs.
4. **Extended $L = 0$ bound & full-window closure (Theorem 2 & Corollary 2, §4).** When $m < d(d-1)$ (which occurs at $d = \alpha\sqrt{n}$ for $\alpha > 1$), the interval $\frac{1}{d} \le \delta < \frac{d-1}{m}$ has $L = 0$. Pairing note 005's Theorem 2 (on Case A) with Lemma B (on Case B) closes this subinterval as well. Combining Theorems 1 and 2 with Corollary 1 of note 005 proves $\mathbb{E}[K(R)] \le 2$ for **all** $\delta \in (0, 1)$ at $d = \alpha\sqrt{n}$ for every fixed $\alpha > 0$ and all sufficiently large $n$.

---

## 1. Exact Gap-0 Witness and Reproduction of Note 005

In `005-three-ray-intermediate-scale.md` §3 (Theorem 3), it was claimed that when $s = 0$ (the giant step $u$ lies immediately after $C_d$) and $L = \lfloor \frac{\delta m}{d-1} \rfloor \ge 1$, all $H(\sigma) = \sum_{j=1}^{d-1} \min(a_j, L)$ gaps at distances $1, \dots, \min(a_j, L)$ $A$-steps after internal $C$-steps $C_j$ must be empty of small $B$-steps.

That claim overlooks the case where Gap $0$ (immediately after $C_j$, before the first $A$-step) contains one or more small $B$-steps: a small $B$-step at distance $0$ shifts the walk in the $-e_B$ direction before the $A$-steps begin, allowing a subsequent small $B$-step at distance $1 \le b \le L$ to clear $C_j$ without intersecting it.

**Exact witness below $\delta = 1/d$.** Take $m = 7$, $d = 3$, $\delta = 3/10$ ($d\delta = 9/10 < 1$, $\frac{\delta m}{d-1} = \frac{21}{20}$, so $L = 1$). In coordinates $e_B = (-1, 0)$, $e_A = (0, 1)$, $e_C = (1, -1)$, the steps are $u = (-\frac{49}{10}, 0)$, $b = (-\frac{21}{20}, 0)$, $A = (0, 1)$, $C = (\frac{7}{3}, -\frac{7}{3})$. Consider the cyclic order
$$u,\; A,\; A,\; A,\; A,\; A,\; A,\; C,\; C,\; B,\; A,\; B,\; C.$$
Here $s = 0$ ($u$ immediately follows $C_3$), $v_{\min}$ is the unique global $y$-minimum of $A \cup C$, every vertex on $[P_{\mathrm{start}}, P_{\mathrm{end}}]$ has $y > 0$, and yet the internal step $C_2$ is followed by $B, A, B$ — placing a small $B$-step at distance $1 \le L$ after $C_2$. Exact rational segment intersection testing confirms the polygon is simple. A second exact witness above $\delta = 1/d$ is $u, A^5, C, C, B, A, B, C$ at $m = 6, d = 3, \delta = 1/2$ ($L = 1$).

By contrast, if Gap $0$ immediately after $C_j$ is **empty**, then between $C_j$ and the first small $B$-step $z$ in gaps $1, \dots, \min(a_j, L)$ lie *only* $b \in \{1, \dots, L\}$ $A$-steps and no other steps, so $-W = b e_B + b e_C = \frac{b}{\delta m/(d-1)} z + \frac{b}{m/d} C_j$ has both coefficients in $(0, 1]$ and forces the nonadjacent edges $C_j$ and $z$ to intersect (including endpoint contact at ties).

---

## 2. Exact $y=0$ Crossing Dichotomy (Lemmas A and B)

Apply the unique invertible linear map sending
$$e_B \;\mapsto\; (-1, 0), \qquad e_A \;\mapsto\; (0, +1), \qquad e_C \;\mapsto\; (+1, -1).$$
Then $e_A + e_B + e_C = (0, 0)$ and $\det(e_A, e_B) = 1 \ne 0$. The steps of $s(m, d, \delta)$ are:
- giant $B$-step $u = (-(1 - \delta)m, 0)$,
- $r = d - 1$ small $B$-steps $(-\frac{\delta m}{d - 1}, 0)$,
- $m$ unit $A$-steps $(0, +1)$,
- $d$ equal $C$-steps $(\frac{m}{d}, -\frac{m}{d})$.

Root any closed walk of $s(m, d, \delta)$ immediately after $u$, so the remaining $n - 1$ steps form an open walk $W$ from $P_0 = (0, 0)$ to $P_{n-1} = ((1 - \delta)m, 0)$, closed by $u = [P_{n-1}, P_0] = [0, (1 - \delta)m] \times \{0\}$. For any point $P \in W$ (vertex or interior point of an edge), let $t_A(P) \in [0, m]$, $t_C(P) \in [0, m]$, and $t_B(P) \in [0, \delta m]$ be the cumulative $A$-length, $C$-drop, and small-$B$-length traversed from $P_0$ to $P$. Then
$$x(P) \;=\; t_C(P) - t_B(P), \qquad y(P) \;=\; t_A(P) - t_C(P). \tag{1}$$
In particular, whenever $y(P) = 0$, we have $t_A(P) = t_C(P)$ and $x(P) = t_C(P) - t_B(P)$.

### Lemma A (Universal Excursion / Crossing Dichotomy for $0 < \delta \le 1 - 1/d$)
Fix $d \ge 3$, $m \ge 1$, and $0 < \delta \le 1 - \frac{1}{d}$. Let $L := \lfloor \frac{\delta m}{d - 1} \rfloor = \lfloor \min(\frac{\delta m}{d-1}, \frac{m}{d}) \rfloor$. In any simple polygon of $s(m, d, \delta)$, let $C_1, \dots, C_d$ be the $C$-steps in order along the open walk $W$ after $u$, and let $\sigma$ be the induced cyclic order of $R^+ := A \cup C$. Then at least one of the following holds:

1. **(Case A+, Positive branch)** The vertex $v_{\min}$ immediately after $C_d$ is the unique global minimum of the cyclic $y$-heights of $\sigma$; $u$ lies $s \ge 0$ $A$-steps after $v_{\min}$ along the run of $A$-steps following $C_d$;
   - if $s \ge 1$, the number $t_{\mathrm{post}}$ of small $B$-steps between $C_d$ and $u$ satisfies
     $$t_{\mathrm{post}} \;\ge\; t_0(s) \;:=\; \left\lfloor \frac{(d - 1) s}{\delta m} \right\rfloor + 1; \tag{2}$$
   - if $s = 0$ and $L \ge 1$, then for every internal $C$-step $C_j$ ($j = 1, \dots, d - 1$) with following $A$-run length $a_j$, the event
     $$A_j^+ \;:=\; \left\{ N_{0, j}^+ = 0 \;\text{ and }\; \sum_{b=1}^{\min(a_j, L)} N_{b, j}^+ \ge 1 \right\}$$
     does **not** occur (where $N_{b, j}^+$ is the number of small $B$-steps at distance $b$ $A$-steps after $C_j$);
   - if $s = 0$ and $L = 0$ (i.e., $\delta < \frac{d-1}{m}$), then no internal $A$-$C$ or $C$-$A$ gap receives **exactly one** small $B$-step.
2. **(Case A-, Negative branch)** Symmetrically, the vertex $v_{\max}$ immediately before $C_1$ is the unique global maximum of the cyclic $y$-heights of $\sigma$; $u$ lies $s' \ge 0$ $A$-steps before $v_{\max}$ along the run of $A$-steps preceding $C_1$; with $t_{\mathrm{pre}} \ge t_0(s')$ if $s' \ge 1$, no $A_j^-$ occurring for $j = 2, \dots, d$ if $s' = 0$ and $L \ge 1$, and no internal $A$-$C$ or $C$-$A$ gap receiving exactly one small $B$-step if $s' = 0$ and $L = 0$.
3. **(Case B, Mid-chain $y=0$ crossing — empty for $\delta \le 1/d$)** We have $\delta > 1/d$, and either the first $g_{\max}$ $(A \cup C)$-gaps after $u$ or the last $g_{\max}$ $(A \cup C)$-gaps before $u$ contain at least $t_*$ small $B$-steps, where
   $$t_* \;:=\; \left\lfloor \frac{d - 1}{\delta d} \right\rfloor + 1, \qquad g_{\max} \;:=\; \lceil \delta m \rceil + \lceil \delta d \rceil - 1. \tag{3}$$

**Proof.** Let $P_{\mathrm{start}}$ be the end of $C_1$ and $P_{\mathrm{end}}$ be the start of $C_d$. Since $d \ge 3$, $C_1$ strictly precedes $C_d$, so the closed sub-arc $W_{\mathrm{mid}} := [P_{\mathrm{start}}, P_{\mathrm{end}}] \subset W \setminus \{P_0, P_{n-1}\}$.

First, observe that **no** point $P \in W \setminus \{P_0, P_{n-1}\}$ can lie on the closed segment $u = [0, (1-\delta)m] \times \{0\}$: any edge of $W$ not adjacent to $u$ must be disjoint from $u$ by simplicity; if the first edge $e_0$ after $u$ is an $A$- or $C$-step, then $y \ne 0$ on $e_0 \setminus \{P_0\}$, while if $e_0$ is a small $B$-step, it has $x < 0$ on $e_0 \setminus \{P_0\}$; symmetrically, the last edge $e_{n-2}$ before $u$ has $y \ne 0$ or $x > (1-\delta)m$ on $e_{n-2} \setminus \{P_{n-1}\}$. Hence every $P \in W \setminus \{P_0, P_{n-1}\}$ with $y(P) = 0$ satisfies either $x(P) < 0$ or $x(P) > (1 - \delta)m$.

*Case A ($y(P) \ne 0$ for all $P \in W_{\mathrm{mid}}$).* By connectivity, $y$ has a constant strict sign on $W_{\mathrm{mid}}$. Suppose $y(P) > 0$ for all $P \in W_{\mathrm{mid}}$ (the $y < 0$ case is symmetric under $(x, y) \mapsto ((1-\delta)m - x, -y)$ and path reversal). Because small $B$-steps have $\Delta y = 0$, the $y$-heights of vertices depend only on $\sigma$. Let $s \ge 0$ be the number of $A$-steps after $C_d$. Then $y(v_{\min}) = -s$, while every vertex of $W$ before $C_1$ has $y \ge 0$ (only $A$- and small $B$-steps precede $C_1$), every vertex on $W_{\mathrm{mid}}$ has $y > 0$, and every vertex strictly after $v_{\min}$ up to $P_{n-1}$ has $y \in \{-s, \dots, 0\}$ (with $-s$ repeated only across small $B$-steps before the first $A$-step, which collapse to $v_{\min}$ in $\sigma$). If $s \ge 1$, then $y(v_{\min}) = -s < 0$ is the unique global minimum of $\sigma$. If $s = 0$, then $v_{\min}$ coincides with the cut $P_0 \equiv P_{n-1}$ of $\sigma$ at height $0$; $C_1$ cannot be the first step of $\sigma$ (else $y(P_{\mathrm{start}}) = -m/d < 0$), so every vertex of $\sigma$ between $P_0$ and the start of $C_1$ has height $\ge 1 > 0$, again making $v_{\min}$ the unique global minimum of $\sigma$.

If $s \ge 1$, then $C_d$ starts at $P_{\mathrm{end}}$ with $y(P_{\mathrm{end}}) = \frac{m}{d} - s > 0$ (hence $s < \frac{m}{d}$) and ends at $y = -s < 0$, so $C_d$ crosses $y = 0$ at an interior point $P^*$ with $t_C(P^*) = m - s > (1 - \frac{1}{d})m$ and $t_B(P^*) = \delta m - t_{\mathrm{post}}\frac{\delta m}{d-1}$. Since $\delta \le 1 - \frac{1}{d}$, we have $x(P^*) = t_C(P^*) - t_B(P^*) > (1 - \frac{1}{d} - \delta)m \ge 0$. Avoiding $u$ therefore forces $x(P^*) > (1 - \delta)m$, i.e., $t_{\mathrm{post}}\frac{\delta m}{d-1} > s$, which is (2).

If $s = 0$ and $L \ge 1$, then $u$ sits immediately after $C_d$ in the order with the small $B$-steps removed, so none of the $A$-runs following the internal steps $C_1, \dots, C_{d-1}$ is split by $u$. If $A_j^+$ occurred for some $j \in \{1, \dots, d-1\}$, then letting $b \in \{1, \dots, \min(a_j, L)\}$ be the smallest positive distance with $N_{b, j}^+ \ge 1$ and $z$ be the first small $B$-step in that gap, only $b$ $A$-steps (and no other steps, since $N_{0, j}^+ = 0$) lie between $C_j$ and $z$. Hence $-W = b e_B + b e_C = \frac{b}{\delta m/(d-1)} z + \frac{b}{m/d} C_j$ has both coefficients in $(0, 1]$, forcing the nonadjacent edges $C_j$ and $z$ to intersect. If $s = 0$ and $L = 0$, then any internal $A$-$C$ or $C$-$A$ gap containing a single small $B$-step $z$ has $-z = \frac{\delta m}{d-1} e_A + \frac{\delta d}{d-1}(\frac{m}{d} e_C)$ with coefficients in $(0, 1) \times (0, 1]$ (since $\delta < \frac{d-1}{m}$ and $\delta \le 1 - \frac{1}{d}$), forcing its nonadjacent flanking $A$- and $C$-steps to intersect.

*Case B (there exists $P \in W_{\mathrm{mid}}$ with $y(P) = 0$).* For any $P \in W_{\mathrm{mid}}$, we have $\frac{m}{d} \le t_C(P) \le (1 - \frac{1}{d})m$ and $t_A(P) = t_C(P)$. Avoiding $u$ requires either (B1) $t_B(P) > t_C(P)$ or (B2) $\delta m - t_B(P) > m - t_C(P)$.
- If $\delta \le \frac{1}{d}$, then $t_B(P) \le \delta m \le \frac{m}{d} \le t_C(P)$ and $\delta m - t_B(P) \le \frac{m}{d} \le m - t_C(P)$, so neither (B1) nor (B2) can hold; thus Case B is empty for $\delta \le 1/d$.
- Suppose (B1) holds (so $\delta > 1/d$). Let $b_{\mathrm{pre}}$ be the number of small $B$-steps starting at or before $P$ along $W$. Then $b_{\mathrm{pre}}\frac{\delta m}{d - 1} \ge t_B(P) > t_C(P) \ge \frac{m}{d}$, so $b_{\mathrm{pre}} > \frac{d-1}{\delta d}$, hence $b_{\mathrm{pre}} \ge t_*$. For each such small $B$-step, its start vertex $Q$ precedes $P$, so the integer number of $A$-steps strictly before $Q$ is $t_A(Q) \le t_A(P) = t_C(P) < t_B(P) \le \delta m$, hence at most $\lceil \delta m \rceil - 1$; and the integer number $k_C$ of $C$-steps strictly before $Q$ satisfies $k_C \frac{m}{d} = t_C(Q) \le t_C(P) < \delta m$, hence $k_C \le \lceil \delta d \rceil - 1$. Thus every one of these $b_{\mathrm{pre}} \ge t_*$ small $B$-steps has at most $\lceil \delta m \rceil + \lceil \delta d \rceil - 2$ $(A \cup C)$-steps before it, so it lies in one of the first $g_{\max} = \lceil \delta m \rceil + \lceil \delta d \rceil - 1$ gaps of $A \cup C$ after $u$.
- Symmetrically, (B2) forces at least $t_*$ small $B$-steps into the last $g_{\max}$ gaps of $A \cup C$ before $u$. $\square$

### Lemma B (Case B Tail Bound)
For all $d \ge 3$, $m \ge 1$, and $\frac{1}{d} < \delta \le 1 - \frac{1}{d}$,
$$\Pr(\text{Case B}) \;\le\; 2 \binom{t_* + g_{\max} - 1}{t_*} \left(\frac{r}{n - 1}\right)^{t_*} \;\le\; 2 \left(e \cdot \frac{d - 1 + \delta^2 d n}{n - 1}\right)^{t_*}. \tag{4}$$

**Proof.** Generate a uniform cyclic order of $[n]$ by choosing a uniform cyclic order $\sigma$ of $A \cup C$, inserting $u$ uniformly into one of its $m + d$ gaps (yielding $M = m + d + 1$ gaps), and distributing the $r = d - 1$ small $B$-steps as a uniform weak composition into these $M$ gaps. Since $\delta > 1/d$, we have $1 \le t_* \le r$, and since $\delta < 1$, we have $g_{\max} \le m + d - 1 < M$. By Lemma 3 of note 005 (stars-and-bars tail bound) and a union bound over (B1) and (B2),
$$\Pr(\text{Case B}) \;\le\; 2 \binom{t_* + g_{\max} - 1}{t_*} \left(\frac{r}{n - 1}\right)^{t_*}.$$
Using $\binom{t_* + g_{\max} - 1}{t_*} \le \left(e(1 + \frac{g_{\max}}{t_*})\right)^{t_*}$, $g_{\max} = \lceil \delta m \rceil + \lceil \delta d \rceil - 1 < \delta m + \delta d + 1 < \delta(m + 2d) = \delta n$ (as $\delta d > 1$), and $t_* > \frac{r}{\delta d}$, we obtain
$$\left(1 + \frac{g_{\max}}{t_*}\right)\frac{r}{n - 1} \;<\; \left(1 + \frac{\delta^2 d n}{r}\right)\frac{r}{n - 1} \;=\; \frac{d - 1 + \delta^2 d n}{n - 1},$$
yielding (4). $\square$

---

## 3. Joint Second-Moment Bound for $L \ge 1$ (Lemma C and Theorem 1)

### Lemma C (Second-Moment Forbidden-Gap Bound)
Fix $d \ge 3$, $m \ge 1$, and $\frac{d-1}{m} \le \delta \le 1 - \frac{1}{d}$, so $L := \lfloor \frac{\delta m}{d-1} \rfloor \ge 1$. Conditional on a cyclic order $\sigma$ of $A \cup C$ with $u$ placed at $v_{\min}$ ($s = 0$), let $\ell_j := \min(a_j, L)$ for $j = 1, \dots, d - 1$, $H(\sigma) := \sum_{j=1}^{d-1} \ell_j$, and $F := \sum_{j=1}^{d-1} \mathbf{1}_{A_j^+}$. Set
$$c_1 \;:=\; \frac{1 - r/(n - 1)}{1 + r L / (n - 1)}, \qquad B \;:=\; \frac{r (d - 1) L}{n - 1}.$$
Then, over the uniform weak composition of the $r = d - 1$ small $B$-steps into the $M = m + d + 1$ gaps,
$$\Pr(F > 0 \mid \sigma) \;\ge\; \frac{c_1^2}{c_1 + B} \cdot \frac{r\, H(\sigma)}{n - 1}, \tag{5}$$
and averaging over $\sigma$,
$$\mathbb{E}_\sigma\bigl[\Pr(F > 0 \mid \sigma)\bigr] \;\ge\; \frac{c_1^2}{c_1 + B} \cdot \frac{r L}{n - 1}\left(d - 1 - \frac{d(d - 1)(L + 1)}{2(m + d - L)}\right). \tag{6}$$
The identical bound holds for $F^- := \sum_{j=2}^d \mathbf{1}_{A_j^-}$ on the negative branch ($s' = 0$).

**Proof.** Write $f(x) := \binom{r + M - x - 1}{r} / \binom{r + M - 1}{r} = \prod_{i=0}^{r-1}\left(1 - \frac{x}{n - 1 - i}\right)$ for the probability that $x$ specified gaps are empty. Notice that the $d - 1$ Gap-0 slots and the $H(\sigma)$ slots at distances $1, \dots, \ell_j$ after $C_j$ ($j = 1, \dots, d - 1$) are pairwise disjoint.

1. *Marginal lower bound.* For each $j \in \{1, \dots, d - 1\}$ with $\ell_j \ge 1$,
   $$\Pr(A_j^+ \mid \sigma) \;=\; f(1) - f(1 + \ell_j) \;=\; \left(1 - \frac{r}{n - 1}\right)\left(1 - \prod_{i=0}^{r-1}\left(1 - \frac{\ell_j}{n - 2 - i}\right)\right).$$
   Since $\ell_j \le L \le \frac{m}{d} < M - 1 = n - 1 - r$, every factor in the product lies in $(0, 1)$, so the product is at most $(1 - \frac{\ell_j}{n - 2})^r \le \exp(-\frac{r \ell_j}{n - 1})$. Using $1 - e^{-u} \ge \frac{u}{1 + u}$ ($u \ge 0$) and $\ell_j \le L$,
   $$\Pr(A_j^+ \mid \sigma) \;\ge\; \left(1 - \frac{r}{n - 1}\right)\frac{r \ell_j / (n - 1)}{1 + r \ell_j / (n - 1)} \;\ge\; c_1 \frac{r \ell_j}{n - 1}.$$
   Summing over $j = 1, \dots, d - 1$ gives $\mu := \mathbb{E}[F \mid \sigma] \ge c_1 S$, where $S := \frac{r H(\sigma)}{n - 1}$.

2. *Pairwise upper bound.* For $j \ne j'$, let $S_j := \sum_{b=1}^{\ell_j} N_{b, j}^+$. Then $A_j^+ \cap A_{j'}^+ \subseteq \{S_j \ge 1 \text{ and } S_{j'} \ge 1\}$. For any pair of distinct gaps, the probability that both are nonempty is $\frac{r(r-1)}{(n-1)(n-2)} \le \left(\frac{r}{n-1}\right)^2$. Union-bounding over all $\ell_j \ell_{j'}$ pairs gives
   $$\Pr(A_j^+ \cap A_{j'}^+ \mid \sigma) \;\le\; \frac{r \ell_j}{n - 1}\cdot\frac{r \ell_{j'}}{n - 1},$$
   hence $\mathbb{E}[F^2 \mid \sigma] = \mu + \sum_{j \ne j'} \Pr(A_j^+ \cap A_{j'}^+ \mid \sigma) \le \mu + S^2 \le \mu + \mu^2 / c_1^2$.

3. *Cauchy–Schwarz.* If $S = 0$, (5) is trivial. If $S > 0$, then $\mu \ge c_1 S > 0$, and Paley–Zygmund gives
   $$\Pr(F > 0 \mid \sigma) \;\ge\; \frac{\mu^2}{\mathbb{E}[F^2 \mid \sigma]} \;\ge\; \frac{\mu}{1 + \mu / c_1^2} \;=\; \frac{c_1^2 \mu}{c_1^2 + \mu} \;\ge\; \frac{c_1^2 S}{c_1 + S} \;\ge\; \frac{c_1^2}{c_1 + B} S,$$
   using that $x \mapsto \frac{c_1^2 x}{c_1^2 + x}$ is increasing and $S \le B$. This proves (5).

4. *Averaging over $\sigma$.* Write $H(\sigma) = H_{\mathrm{all}}(\sigma) - \min(a_0, L) \ge H_{\mathrm{all}}(\sigma) - L$, where $H_{\mathrm{all}}(\sigma) := \sum_{j=0}^{d-1} \min(a_j, L)$ is rotation-invariant and $(a_0, \dots, a_{d-1})$ is a uniform weak composition of $m$ into $d$ parts. For each $t \in \{1, \dots, L\}$,
   $$\Pr(a_1 \ge t) \;=\; \prod_{i=0}^{t-1}\left(1 - \frac{d - 1}{m + d - 1 - i}\right) \;\ge\; 1 - \frac{t(d - 1)}{m + d - L}.$$
   Summing over $t = 1, \dots, L$ gives $\mathbb{E}[\min(a_1, L)] \ge L\left(1 - \frac{(d - 1)(L + 1)}{2(m + d - L)}\right)$, and $\mathbb{E}_\sigma[H(\sigma)] \ge d\,\mathbb{E}[\min(a_1, L)] - L$ yields (6). $\square$

### Theorem 1 (Repaired & Extended Exact Bound for $L \ge 1$)
Assume $d \ge 80$, $m \ge 30 d$, and $\frac{d - 1}{m} \le \delta \le \min\!\left(\frac{1}{4\sqrt{d}},\, \frac{1}{20}\right)$, with $L := \lfloor \frac{\delta m}{d - 1} \rfloor \ge 1$ and $B := \frac{(d-1)^2 L}{n - 1}$. Assume further that:
- if $\delta > \frac{1}{d}$, then $d \ge (\ln(13 n))^2$ (and $d \ge (\ln(40 n^2))^2$ if $B < 1$);
- if $B < 1$, then $L \le \frac{d - 1}{10}$; if $B \ge 1$, then $(L + 1)(L + 2)\frac{d - 1}{n - 1} \le 0.16$.

Then
$$p(s) \;\le\; \frac{2}{n - 1} \qquad \bigl(\text{equivalently, } \mathbb{E}[K(R)] \le 2\bigr). \tag{7}$$

**Proof.** By Lemma A, decomposing by Case A+ ($s = 0$ and $s \ge 1$), Case A- ($s' = 0$ and $s' \ge 1$), and Case B, and factoring out $\frac{2}{m + d}$,
$$p(s) \;\le\; \frac{2}{m + d}\Bigl(1 - \mathrm{Saved} + \mathrm{Spill}_{\mathrm{low}} + \mathrm{Spill}_{\mathrm{high}} + \mathrm{Cost}_B\Bigr),$$
where $\mathrm{Saved} := \mathbb{E}_\sigma[\Pr(F > 0 \mid \sigma)]$, $\mathrm{Cost}_B := \frac{m + d}{2}\Pr(\text{Case B})$, and (exactly as in Theorem 3 of note 005, using Lemma 3 on the end-spill inequality (2)):
$$\mathrm{Spill}_{\mathrm{low}} \;=\; \frac{L(L + 3)}{2}\frac{r}{n - 1}, \qquad \mathrm{Spill}_{\mathrm{high}} \;=\; (L + 1)\frac{\rho^2}{1 - \rho}, \qquad \rho \;:=\; \frac{e(L + 2)r}{n - 1}.$$
It suffices to show $\mathrm{Saved} \ge \frac{r}{n - 1} + \mathrm{Spill}_{\mathrm{low}} + \mathrm{Spill}_{\mathrm{high}} + \mathrm{Cost}_B$, since $\frac{2}{m+d}(1 - \frac{r}{n-1}) = \frac{2}{n-1}$.

1. *Lower bound on $\mathrm{Saved}$.* Since $m \ge 30 d$ and $d \ge 80$, we have $\frac{r}{n-1} < \frac{1}{32}$, $\frac{r L}{n - 1} \le \frac{\delta m}{n - 1} < \delta \le \frac{1}{20}$, so $c_1 > \frac{31/32}{21/20} > 0.92$. Moreover, $m + d - L > m(1 - \frac{1}{d}) \ge \frac{79}{80} m$ and $(d - 1)(L + 1) \le \delta m + d - 1 \le (\frac{1}{20} + \frac{1}{30})m = \frac{1}{12} m$, so $\frac{(d - 1)(L + 1)}{2(m + d - L)} < \frac{1/12}{158/80} < \frac{1}{20}$. Hence $d - 1 - \frac{d(d-1)(L+1)}{2(m+d-L)} > d - 1 - \frac{d}{20} > 0.9(d - 1)$ (for $d \ge 80$). By Lemma C and $c_1 < 1$,
   $$\mathrm{Saved} \;>\; \frac{0.92^2 \cdot 0.9\, B}{1 + B} \;>\; \frac{0.76\, B}{1 + B}.$$
2. *Upper bound on denominator shift + spill.* Since $L r \le \delta m \le \frac{m}{20}$ and $2r < \frac{n-1}{16}$, we have $\rho < e(\frac{1}{20} + \frac{1}{16}) = \frac{9e}{80} < 0.31 < \frac{1}{3}$, so $\frac{\rho}{1 - \rho} < \frac{1}{2}$ and $\mathrm{Spill}_{\mathrm{high}} < \frac{e}{2}(L + 1)(L + 2)\frac{r}{n - 1}$. Combining with $\frac{r}{n-1} + \mathrm{Spill}_{\mathrm{low}} = \frac{(L+1)(L+2)}{2}\frac{r}{n-1}$ gives
   $$\frac{r}{n - 1} + \mathrm{Spill}_{\mathrm{low}} + \mathrm{Spill}_{\mathrm{high}} \;<\; \frac{1 + e}{2}(L + 1)(L + 2)\frac{r}{n - 1} \;<\; 1.86(L + 1)(L + 2)\frac{r}{n - 1}.$$
3. *Upper bound on $\mathrm{Cost}_B$.* If $\delta \le \frac{1}{d}$, then $\mathrm{Cost}_B = 0$ by Lemma A. If $\delta > \frac{1}{d}$, then since $\delta \le \frac{1}{4\sqrt{d}}$ and $m \ge 30d$, the base in Lemma B satisfies
   $$\beta \;:=\; e\frac{d - 1 + \delta^2 d n}{n - 1} \;\le\; e\left(\frac{1}{32} + \frac{n}{16(n - 1)}\right) \;<\; 0.27 \;<\; \frac{1}{3},$$
   and $t_* > \frac{d - 1}{\delta d} \ge 4\sqrt{d}\frac{d-1}{d} > 3.9\sqrt{d}$ (as $d \ge 80$). Hence $\mathrm{Cost}_B \le (m + d)\beta^{t_*} < n \cdot 3^{-3.9\sqrt{d}}$.
   - Since $3.9 \ln 3 > 4.28$, when $d \ge (\ln(13 n))^2$ we have $3.9\sqrt{d}\ln 3 > \ln(13 n)$, so $\mathrm{Cost}_B < \frac{1}{13} < 0.08$.
   - When $d \ge (\ln(40 n^2))^2$, we have $\mathrm{Cost}_B < \frac{1}{40 n} < 0.025\frac{r}{n - 1}$.
4. *Comparison.*
   - If $B < 1$: $\mathrm{Saved} > 0.38 B = 0.38(d - 1)L\frac{r}{n - 1}$. Since $1 \le L \le \frac{d-1}{10}$ and $d \ge 80$, $\frac{(L+1)(L+2)}{L} = L + 3 + \frac{2}{L} \le \max(6, \frac{d-1}{10} + 5)$, and $1.86(\frac{d-1}{10} + 5) = 0.186(d-1) + 9.3 < 0.355(d-1)$ (as $0.169 \cdot 79 = 13.351 > 9.3$), while $\mathrm{Cost}_B < 0.025\frac{r}{n-1} \le 0.025(d-1)L\frac{r}{n-1}$. Thus $\mathrm{Saved}$ exceeds the total cost.
   - If $B \ge 1$: $\mathrm{Saved} > 0.38$, while $1.86(L+1)(L+2)\frac{r}{n-1} \le 1.86 \cdot 0.16 = 0.2976 < 0.30$ and $\mathrm{Cost}_B < 0.08$, so total cost $< 0.38 < \mathrm{Saved}$. $\square$

---

## 4. Extended $L = 0$ Bound and Full Closure of $0 < \delta < 1$ at $d = \alpha\sqrt{n}$

### Theorem 2 (Extended $L = 0$ Bound Across $\delta = 1/d$)
Assume $d \ge 80$, $m \ge 30 d$, $d \ge (\ln(2 n^2))^2$, and $0 < \delta < \min\!\left(\frac{d - 1}{m},\, \frac{1}{4\sqrt{d}}\right)$. Then
$$p(s) \;\le\; \frac{2}{n - 1}. \tag{8}$$

**Proof.** On Case A, Lemma A gives the exact same $s = 0$ singleton-$B$ forbidden-gap condition and $s \ge 1$ end-spill condition $t_0(s) \ge s + 1$ as Theorem 2 of note 005 (since $\delta < \frac{d-1}{m}$ and $\delta < 1 - \frac{1}{d}$), yielding $\Pr(\text{Case A}) \le \frac{2}{m + d}\left(1 - 2.105\frac{r}{n - 1}\right)$. On Case B (empty if $\delta \le 1/d$), Lemma B gives $\mathrm{Cost}_B < n \cdot 3^{-3.9\sqrt{d}} < \frac{1}{2n} < \frac{r}{n - 1}$ since $3.9\sqrt{d}\ln 3 > \ln(2 n^2)$. Hence $p(s) < \frac{2}{m + d}(1 - 1.105\frac{r}{n - 1}) < \frac{2}{n - 1}$. $\square$

### Corollary 2 (Full Closure of $(0, 1)$ at the Critical Depth Scale $d = \alpha\sqrt{n}$)
Fix $0<\alpha_-\le\alpha_+<\infty$. Uniformly for $\alpha_-\sqrt n\le d\le\alpha_+\sqrt n$ and all sufficiently large $n$ depending on this band, with $m=n-2d$, the following holds for every $\delta\in(0,1)$:
$$p\bigl(s(m, d, \delta)\bigr) \;\le\; \frac{2}{n - 1} \qquad \bigl(\text{equivalently, } \mathbb{E}[K(R)] \le 2\bigr). \tag{9}$$

**Proof.** For all sufficiently large $n$:
1. $d \ge \max(80, 45\ln n, (\ln(40 n^2))^2)$ and $m \ge 30 d$.
2. $\frac{d - 1}{m}=O(n^{-1/2}) < \frac{1}{4\sqrt{d}} \asymp n^{-1/4}$, so Theorem 2 covers the entire $L = 0$ interval $0 < \delta < \frac{d - 1}{m}$.
3. Define $\delta_{\max} := \min\!\left(\frac{1}{4\sqrt{d}},\, \frac{1}{4}\sqrt{\frac{d}{n}},\, \frac{1}{20}\right) \asymp n^{-1/4}$. For every $\delta \in [\frac{d-1}{m}, \delta_{\max}]$, we have $L \ge 1$; if $B < 1$ then $L < \frac{n - 1}{(d - 1)^2} = O(1) \le \frac{d - 1}{10}$; if $B \ge 1$ then $(L + 1)(L + 2)\frac{d - 1}{n - 1} \le (\frac{\delta m}{d - 1} + 2)^2 \frac{d - 1}{n - 1} \le \frac{1}{16}+O(n^{-1/4}) < 0.16$. Hence Theorem 1 covers the entire interval $\frac{d - 1}{m} \le \delta \le \delta_{\max}$.
4. Corollary 1 of note 005 covers all $\delta \ge \delta_{\mathrm{cor1}} := \frac{d - 1}{m}\left(\frac{68\,n\ln n}{3\,d^2} + 1\right) \asymp \frac{\ln n}{\sqrt{n}}$. Since $\delta_{\mathrm{cor1}} = O(\frac{\ln n}{\sqrt{n}}) = o(n^{-1/4}) = o(\delta_{\max})$, we have $\delta_{\mathrm{cor1}} < \delta_{\max}$ for all sufficiently large $n$.

Thus Theorem 2, Theorem 1, and Corollary 1 of note 005 cover the entire interval $(0, 1)$. $\square$

---

## 5. Reproduction and Verification

Run `python3 notes/scripts/three-ray-giant-step-joint-count/verify_joint_count.py` (Python 3 standard library only). It verifies:
1. Both prefactor-one counterexamples from note 005 §4 in exact rational arithmetic.
2. Both exact Gap-0 witnesses to note 005 Theorem 3 ($m=7, d=3, \delta=3/10$ and $m=6, d=3, \delta=1/2$).
3. Exhaustive exact-rational verification of Lemma A (0 failures across 13 parameter sets, up to 27,720 multiset orders each, including $\delta = 1/d$ and integer ties) and $\mathbb{E}[K(R)] \le 2$ on all 8 note 005 fixtures plus 6 additional fixtures.
4. Exact rational verification of Lemma C's marginal and pairwise bounds across 1,160 parameter tuples.
5. Analytic margins of Theorem 1 and full-window overlap with Corollary 1 of note 005 across $\alpha \in \{0.2, 0.5, 1.0, 2.0, 5.0\}$.
