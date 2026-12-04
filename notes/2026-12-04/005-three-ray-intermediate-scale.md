# Intermediate-Scale Exact Bounds for the Three-Ray Giant-Step Family

Status: PROVED-INFORMAL (Gemini 4 Neon handoff, independently checked and corrected in this repository).

**Correction:** The forbidden-gap step in Theorem 3 below requires the gap immediately after the internal C-step to be empty. The [joint-count audit](022-three-ray-giant-step-joint-count.md) gives an exact witness, replaces that proof, and closes the entire window at the critical depth scale. Theorems 1 and 2 below are used in that audit. Theorem 3 and the window discussion are retained for context.

**Base commit**: `74b213e7cdd7cd99630180762cc77b73ee8014c2` (`yescallop/rwd`).
See the [three-ray target in the preceding note](002-triple-sparse-structure.md#a-three-ray-target-between-the-two-bounds).

---

## 0. Model and Summary of Results

Fix integers $d \ge 3$ and $m \ge 1$, set $n := m + 2d$, and fix closing generators $e_A + e_B + e_C = 0$ in $\mathbb{R}^2$ (spanning $\mathbb{R}^2$). For $0 < \delta < 1$, consider the closed planar step list $s = s(m, d, \delta) \in \mathcal{A}_n$ consisting of:
- $m$ unit $A$-steps $e_A$,
- $d$ equal $C$-steps $(m/d) e_C$,
- $1$ giant $B$-step $u := (1 - \delta) m e_B$,
- $r := d - 1$ small $B$-steps $(\frac{\delta m}{d - 1}) e_B$.

Write $p(s)$ for the probability that a uniform labeled cyclic order of $[n]$ forms a simple closed polygon. The audited dominance theorem (`002-triple-sparse-structure.md`, Theorem A and Section 5) establishes the exact bound $p(s) \le 2/(n-1)$ for $\delta < 1/(m + d)$.

At the critical depth scale, these estimates close two ranges within $1/(m+d) \le \delta < 1$, reducing the remaining open window at $d = \alpha\sqrt{n}$ to a pure logarithmic factor $\frac{1}{d} \le \delta < O(\frac{\ln n}{d})$:

1. **Theorem 1 (Finite Short-Gap MGF Bound & Upper Range)**: Using the $k = 2d$ labels on rays $B$ and $C$ as core and $L := \lfloor \min(\frac{\delta m}{d-1}, \frac{m}{d}) \rfloor$, we prove an explicit finite generating-function upper bound on $\mathbb{E}[\exp(-c X)]$ with justified capture coefficients $c_+ = \frac{d}{8(2d-1)} > \frac{1}{16}$ (for $\delta \le 1 - 1/d$) and $c_- = \frac{d-1}{8(2d-1)} \ge \frac{1}{20}$ (unconditionally). For $d \ge 45\ln n$ and $m \ge 6d$, this proves **$p(s) \le 2/(n-1)$ for all $\delta \ge \frac{d-1}{m}(\frac{68\,n\ln n}{3\,d^2} + 1)$** up to $\delta < 1$.
2. **Theorem 2 (Exact Lower-Intermediate Range $L = 0$)**: For all $d \ge 3$ and $m \ge 10d$, combining a giant-step $y$-excursion + end-spill lemma with singleton-$B$ forbidden gaps proves **$p(s) \le 2/(n-1)$ for all $0 < \delta < \min(\frac{d-1}{m}, \frac{1}{d})$**, extending the dominance bound by a factor of $\Theta(d)$.
3. **Theorem 3 (Exact Combined Range $L \ge 1, \delta < 1/d$)**: For all $d \ge 51$, $m \ge 30d$, and $\frac{d-1}{m} \le \delta < \frac{1}{d}$ with $L \le \frac{d-2}{6}$ (which holds automatically for all $\delta < 1/d$ whenever $m \le \frac{1}{6}d(d-1)(d-2)$, including all $d \asymp \sqrt{n}$), pairing the giant-step $y$-excursion with short-gap empty-run forbidden gaps after internal $C$-steps proves **$p(s) \le 2/(n-1)$ for all $\frac{d-1}{m} \le \delta < \frac{1}{d}$**. Together, Theorems 2 and 3 prove **$p(s) \le 2/(n-1)$ on the entire interval $0 < \delta < 1/d$** at $d \asymp \sqrt{n}$.
4. **Section 4 (Joint-Count Obstructions on $\frac{1}{d} \le \delta < O(\frac{\ln n}{d})$)**: We identify two limitations of the current counting arguments in the remaining logarithmic window $\frac{1}{d} \le \delta < \frac{d-1}{m}\left(\frac{68\,n\ln n}{3\,d^2}+1\right)$, and state the exact open problems left.

---

## 1. Finite Short-Gap MGF Bound and Gap-Capture Range (Theorem 1)

Use the $k := 2d$ labels on rays $B$ and $C$ as the core. In a uniform labeled cyclic order of $[n]$, the counts $(N_1, \dots, N_k)$ of $A$-labels in the $k$ cyclic core gaps form a uniform weak composition of $m$ ($\sum_{i=1}^k N_i = m$, $N_i \ge 0$), independent of the uniform cyclic core order (`019-lacunary-crossings.md`, §1). Set
$$L \;:=\; \left\lfloor \min\!\left(\frac{\delta m}{d - 1},\, \frac{m}{d}\right) \right\rfloor, \qquad X \;:=\; \#\bigl\{i \in [k] : 1 \le N_i \le L\bigr\}.$$

### Lemma 1 (Capture Coefficients)
Suppose $L \ge 1$. Conditional on $(N_1, \dots, N_k)$,
$$p(\text{simple} \mid N_1, \dots, N_k) \;\le\; \exp(-c X),$$
where:
- unconditionally (for all $0 < \delta < 1$), $c = c_- := \frac{d - 1}{8(2d - 1)} \ge \frac{1}{20}$ (since $d \ge 3$);
- whenever $(1 - \delta)m \ge L$ (in particular, for all $\delta \le 1 - \frac{1}{d}$ since $L \le m/d$), $c = c_+ := \frac{d}{8(2d - 1)} > \frac{1}{16}$.

**Proof.** Any gap $i$ with $1 \le N_i \le L$ has displacement $W_i = N_i e_A$, so $-W_i = N_i(e_B + e_C)$. An unordered core pair $\{b, c\}$ with $b$ on ray $B$ (length $\beta$) and $c$ on ray $C$ (length $m/d$) captures $-W_i \in [0, b] + [0, c]$ iff $\beta \ge N_i$ and $m/d \ge N_i$. By definition of $L$, every $C$-step ($d$ labels) and every small $B$-step ($d - 1$ labels) has length $\ge L \ge N_i$. Out of $\binom{2d}{2} = d(2d - 1)$ unordered core pairs, at least $d(d - 1)$ pairs capture $-W_i$, giving hit fraction $q_i \ge \frac{d - 1}{2d - 1}$. When $(1 - \delta)m \ge L$, the giant $B$-step also captures $-W_i$, giving all $d^2$ pairs in $B \times C$ and $q_i \ge \frac{d}{2d - 1}$. Applying the conditional size-bias gap-capture inequality $\Pr(\text{simple} \mid \text{words}) \le \exp(-\frac{1}{8}\sum_{i=1}^k q_i)$ (`notes/2026-12-02/019-lacunary-crossings.md`, §1, Eq. (1)) yields the stated exponents. $\square$

### Theorem 1 (Finite Generating-Function Bound on $\mathbb{E}[e^{-c X}]$)
Let $(N_1, \dots, N_k)$ be a uniform weak composition of $m \ge 1$ into $k \ge 2$ nonnegative integers, and let $X = \#\{i \in [k] : 1 \le N_i \le L\}$ for an integer $L \ge 1$. Set $n := m + k$ and $r_* := \frac{m}{m + k} = 1 - \frac{k}{n}$. Then for every $c > 0$,
$$\mathbb{E}\!\left[e^{-c X}\right] \;\le\; \frac{3n}{\sqrt{k}}\, \Bigl(1 - (1 - e^{-c})\, r_* (1 - r_*^L)\Bigr)^k \;\le\; \frac{3n}{\sqrt{k}}\, \exp\!\Bigl(-k (1 - e^{-c})\, r_* (1 - r_*^L)\Bigr). \tag{1}$$

**Proof.** By the ordinary generating function of weak compositions,
$$\mathbb{E}\!\left[e^{-c X}\right] \;=\; \frac{[z^m]\, g(z)^k}{\binom{m + k - 1}{k - 1}}, \qquad g(z) := 1 + e^{-c}\sum_{j=1}^L z^j + \sum_{j=L+1}^\infty z^j = \frac{1 - (1 - e^{-c})\, z(1 - z^L)}{1 - z}.$$
Since every power-series coefficient of $g(z)$ is strictly positive, for $r_* = \frac{m}{m+k} \in (0, 1)$ we have $[z^m]\, g(z)^k \le r_*^{-m} g(r_*)^k$. Factoring $(1 - r_*)^{-k}$ from $g(r_*)^k$ gives
$$\mathbb{E}\!\left[e^{-c X}\right] \;\le\; \frac{r_*^{-m} (1 - r_*)^{-k}}{\binom{m + k - 1}{k - 1}} \Bigl(1 - (1 - e^{-c})\, r_* (1 - r_*^L)\Bigr)^k.$$
Using $\binom{m+k-1}{k-1} = \frac{k}{m+k}\binom{m+k}{k}$, the prefactor equals $\frac{m+k}{k} \cdot \left[\binom{m+k}{k} r_*^m (1 - r_*)^k\right]^{-1}$. By Robbins's factorial bounds $\sqrt{2\pi N}(N/e)^N e^{1/(12N+1)} < N! < \sqrt{2\pi N}(N/e)^N e^{1/(12N)}$ (valid for all integers $N \ge 1$),
$$\binom{m+k}{k} \left(\frac{m}{m+k}\right)^m \left(\frac{k}{m+k}\right)^k \;>\; \sqrt{\frac{m+k}{2\pi m k}}\, \exp\!\left(-\frac{1}{12m} - \frac{1}{12k}\right) \;>\; \frac{e^{-1/8}}{\sqrt{2\pi k}} \;>\; \frac{1}{3\sqrt{k}},$$
since $m\ge1,k\ge2$ imply $\frac1{12m}+\frac1{12k}\le\frac18$, and $\sqrt{2\pi}e^{1/8}\le\sqrt{2\pi}\cdot8/7<3$ by $e^t\le(1-t)^{-1}$ for $0\le t<1$ and $\pi<22/7$. Hence the prefactor is strictly less than $\frac{3(m+k)}{\sqrt{k}} = \frac{3n}{\sqrt{k}}$. Applying $1 - x \le e^{-x}$ completes the proof. $\square$

### Corollary 1 (Explicit Parameter Range Closed by Gap Capture)
For the three-ray list $s(m, d, \delta)$ with $d \ge 45\ln n$ and $m \ge 6d$ (so $n = m + 2d \ge 8d$ and $r_* = m/n \ge 3/4$), we have $p(s) \le \frac{2}{n - 1}$ for every $\delta \in (0, 1)$ satisfying
$$L = \left\lfloor \min\!\left(\frac{\delta m}{d - 1},\, \frac{m}{d}\right) \right\rfloor \;\ge\; \left\lceil \frac{68\, n \ln n}{3\, d^2} \right\rceil, \tag{2}$$
and in particular for all
$$\delta \;\ge\; \frac{d - 1}{m}\left(\frac{68\, n \ln n}{3\, d^2} + 1\right). \tag{3}$$

**Proof.** For $d \ge 3$, $\frac{3n(n-1)}{2\sqrt{2d}} < \frac{3}{2\sqrt{6}} n^2 < n^2$, so $\ln\!\left(\frac{3n(n-1)}{2\sqrt{2d}}\right) < 2\ln n$. Thus by Lemma 1 and Theorem 1, $p(s) \le 2/(n-1)$ follows once $2d(1 - e^{-c}) r_* (1 - r_*^L) \ge 2\ln n$. Using $1 - r_*^L = 1 - (1 - 2d/n)^L \ge 1 - e^{-2dL/n}$:
- *Case 1: $\delta \le 1 - 1/d$ and $2dL \le n$.* Here $c = c_+ > 1/16$, so $1 - e^{-c_+} > 1 - e^{-1/16} > 1/17$. Using $1 - e^{-x} \ge \frac{x}{1 + x} \ge \frac{x}{2}$ for $0 \le x \le 1$, we have $1 - r_*^L \ge \frac{dL}{n}$, hence
  $$2d(1 - e^{-c_+}) r_* (1 - r_*^L) \;\ge\; 2d \cdot \frac{1}{17} \cdot \frac{3}{4} \cdot \frac{dL}{n} \;=\; \frac{3 d^2 L}{34 n} \;\ge\; 2\ln n$$
  by (2).
- *Case 2: $\delta \le 1 - 1/d$ and $2dL > n$.* Then $1 - r_*^L \ge 1 - e^{-1} > 0.632$, so $2d(1 - e^{-c_+}) r_* (1 - r_*^L) > 2d \cdot \frac{1}{17} \cdot \frac{3}{4} \cdot 0.632 > 0.055 d > 2\ln n$ since $d \ge 45\ln n$.
- *Case 3: $1 - 1/d < \delta < 1$.* Then $\frac{\delta m}{d - 1} > \frac{m}{d}$, so $L = \lfloor m/d \rfloor \ge \frac{m}{d} - 1 \ge \frac{5}{6}\frac{m}{d}$ (as $m \ge 6d$), giving $2dL/n \ge \frac{5}{3}\frac{m}{n} \ge \frac{5}{4}$ and $1 - r_*^L \ge 1 - e^{-5/4} > 0.713$. With $c = c_- \ge 1/20$, $1 - e^{-c_-} > 1/21$, so $2d(1 - e^{-c_-}) r_* (1 - r_*^L) > 2d \cdot \frac{1}{21} \cdot \frac{3}{4} \cdot 0.713 > 0.050 d > 2\ln n$ since $d \ge 45\ln n$.

Finally, if (3) holds and $\delta \le 1 - 1/d$, then $\frac{\delta m}{d-1} \ge \frac{68\, n\ln n}{3\, d^2} + 1$, while $\frac{m}{d} \ge \frac{68\, n\ln n}{3\, d^2} + 1$ holds automatically when $d \ge 45\ln n$ and $m \ge 6d$ (indeed $\frac{m}{d} \ge \frac{3n}{4d}$ and $\frac{68\, n\ln n}{3\, d^2} \le \frac{68}{135}\frac{n}{d} < \frac{3n}{4d} - 1$ for $n \ge 8d$, since $\frac{3}{4} - \frac{68}{135} = \frac{133}{540} > \frac{1}{5}$ and $\frac{n}{d} \ge 8$). Thus (2) holds. $\square$

---

## 2. Giant-Step $y$-Excursion, End-Spill Lemma, and Exact Bound for $L = 0$ (Theorem 2)

Choose linear coordinates sending $e_B \mapsto (-1, 0)$, $e_A \mapsto (a, +1)$, and $e_C \mapsto (1 - a, -1)$ for a parameter $a \in (0, 1)$ to be chosen below (note $e_A + e_B + e_C = (0, 0)$). Then:
- the giant $B$-step is $u = (-(1-\delta)m, 0)$;
- each of the $r = d - 1$ small $B$-steps is $(-\frac{\delta m}{d-1}, 0)$ (total horizontal travel $T_x = \delta m$, transverse travel $T_y = 0$);
- each $A$-step is $(a, +1)$ and each $C$-step is $(\frac{m}{d}(1 - a), -\frac{m}{d})$.

### Lemma 2 (Giant-Step $y$-Excursion and End-Spill Lemma for $\delta < 1/d$)
Assume $d \ge 3$ and $0 < \delta < 1/d$. Fix any simple polygon of $s(m, d, \delta)$, root just after $u$ (so the remaining $n - 1$ steps run from $(0, 0)$ to $((1-\delta)m, 0)$), and let $\sigma$ be the induced cyclic order of $R^+ := A \cup C$ ($k_+ := m + d$ steps, whose $y$-increments sum to $0$). Then at least one of the following holds:
1. **(Positive branch)** The vertex $v_{\min}$ immediately after the last $C$-step $C_{\mathrm{last}}$ is the **unique global minimum** of the cyclic $y$-heights of $\sigma$; the giant step $u$ lies $s \ge 0$ steps after $v_{\min}$ along the run of $A$-steps following $C_{\mathrm{last}}$; and if $s \ge 1$, the number $t_{\mathrm{post}}$ of small $B$-steps between $C_{\mathrm{last}}$ and $u$ satisfies
   $$t_{\mathrm{post}} \;\ge\; t_0(s) \;:=\; \left\lfloor \frac{(d - 1) s}{\delta m} \right\rfloor + 1. \tag{4}$$
2. **(Negative branch)** Symmetrically, the vertex $v_{\max}$ immediately before the first $C$-step $C_{\mathrm{first}}$ is the **unique global maximum** of the cyclic $y$-heights of $\sigma$; $u$ lies $s' \ge 0$ steps before $v_{\max}$ along the run of $A$-steps preceding $C_{\mathrm{first}}$; and if $s' \ge 1$, the number $t_{\mathrm{pre}}$ of small $B$-steps between $u$ and $C_{\mathrm{first}}$ satisfies $t_{\mathrm{pre}} \ge t_0(s')$.

**Proof.** Pick $a \in (0, 1 - \delta d)$ (possible since $\delta < 1/d$), so $x(C) = \frac{m}{d}(1 - a) > \delta m = T_x$. Since $d \ge 3$, $C_{\mathrm{first}}$ and $C_{\mathrm{last}}$ are distinct. Every vertex on the polygonal subchain from $P_{\mathrm{start}}$ (the end of $C_{\mathrm{first}}$) to $P_{\mathrm{end}}$ (the start of $C_{\mathrm{last}}$) has at least one complete $C$-step before it and at least one complete $C$-step after it, hence lies in the open strip $0 < x < (1 - \delta)m$. Simplicity forbids this subchain from crossing $u = [(0,0), ((1-\delta)m, 0)]$, so all vertices on $[P_{\mathrm{start}}, P_{\mathrm{end}}]$ have the same strict sign of $y$.

Suppose all vertices on $[P_{\mathrm{start}}, P_{\mathrm{end}}]$ have $y > 0$ (the negative case is symmetric under $(x, y) \mapsto ((1-\delta)m - x, -y)$ and path reversal). Because small $B$-steps have $\Delta y = 0$, the $y$-heights along the chain depend only on the $R^+$-steps. After $C_{\mathrm{last}}$, only $s \ge 0$ $A$-steps (and $t_{\mathrm{post}}$ small $B$-steps) occur before $((1-\delta)m, 0)$, so the end $v_{\min}$ of $C_{\mathrm{last}}$ has height $y(v_{\min}) = -s$. Every vertex strictly after $v_{\min}$ up to the cut has height in $\{-s,\dots,0\}$, with height $-s$ repeated only across small $B$-steps before the first $A$-step; every vertex from $(0,0)$ to the start of $C_{\mathrm{first}}$ has height $\ge 0$ (as only $A$-steps and small $B$-steps precede $C_{\mathrm{first}}$); and every vertex on $[P_{\mathrm{start}}, P_{\mathrm{end}}]$ has height $> 0$. Hence $v_{\min}$ is the unique global minimum of the cyclic $y$-heights of $\sigma$ (for $s = 0$, the induced $A\cup C$ cut is at $v_{\min}$, and all other vertices of $\sigma$ have height $> 0$ since the step leaving $(0,0)$ is an $A$-step if $C_{\mathrm{first}}$ is not first, and if $C_{\mathrm{first}}$ is first then $y(P_{\mathrm{start}}) = -m/d < 0$, contradiction).

If $s \ge 1$, then $C_{\mathrm{last}}$ starts at $P_{\mathrm{end}}$ ($y > 0$, $x > 0$) and ends at $Q_{\mathrm{after}}$ with $y = -s < 0$ and $x(Q_{\mathrm{after}}) = (1 - \delta)m + t_{\mathrm{post}}\frac{\delta m}{d-1} - s a$. Since $C_{\mathrm{last}}$ moves in direction $(1 - a, -1)$, it crosses $y = 0$ at
$$x_* \;=\; x(Q_{\mathrm{after}}) - s(1 - a) \;=\; (1 - \delta)m + t_{\mathrm{post}}\frac{\delta m}{d - 1} - s.$$
Because $x_* > x(P_{\mathrm{end}}) > 0$, avoiding the segment $[(0,0), ((1-\delta)m, 0)]$ requires $x_* > (1 - \delta)m$, i.e. $t_{\mathrm{post}} \frac{\delta m}{d - 1} > s$, which is equivalent to (4). $\square$

### Lemma 3 (Stars-and-Bars Tail Bound)
In a uniform weak composition of $r \ge 1$ into $M \ge 1$ gaps, for any $1 \le g \le M$ and $1 \le t_0 \le r$,
$$\Pr\!\left(\sum_{i=1}^g N_i \ge t_0\right) \;\le\; \binom{t_0 + g - 1}{g - 1} \frac{(r)_{\underline{t_0}}}{(r + M - 1)_{\underline{t_0}}} \;\le\; \binom{t_0 + g - 1}{g - 1} \left(\frac{r}{r + M - 1}\right)^{t_0}. \tag{5}$$

**Proof.** If the first $g$ gaps contain at least $t_0$ labels, they dominate some weak composition of $t_0$ into those gaps, coordinate by coordinate. There are $\binom{t_0+g-1}{g-1}$ such compositions. For each, subtract its entries from the specified gaps. This bijects the orders satisfying those lower bounds with the weak compositions of $r-t_0$ into $M$ gaps. The ratio of counts is $(r)_{\underline{t_0}}/(r+M-1)_{\underline{t_0}}$. Sum over the possible lower bounds and bound each factor of the ratio by $r/(r+M-1)$. This proves (5), including $g=M$. $\square$

### Theorem 2 (Exact Bound on the Entire $L = 0$ Regime Below $1/d$)
For all $d \ge 3$, $m \ge 10d$, and $0 < \delta < \min\!\left(\frac{d - 1}{m},\, \frac{1}{d}\right)$, we have
$$p(s) \;\le\; \frac{2}{n - 1}. \tag{6}$$

**Proof.** Generate a uniform cyclic order of $[n]$ by choosing a uniform cyclic order $\sigma$ of $R^+ = A \cup C$, choosing which of its $k_+ = m + d$ cyclic gaps receives $u$ (splitting it into two end gaps, for $M := m + d + 1$ gaps total), and distributing the $r = d - 1$ small $B$-steps as a uniform weak composition into these $M$ gaps (note $M + r - 1 = m + 2d - 1 = n - 1$).

Fix $\sigma$ and let $2R(\sigma) \ge 2$ be its number of cyclic $A$-$C$ / $C$-$A$ transitions. By Lemma 2, simplicity requires either the positive branch (at $s$ steps after $v_{\min}$) or the negative branch (at $s'$ steps before $v_{\max}$). Since $\delta < \frac{d-1}{m}$, we have $t_0(s) = \lfloor \frac{(d-1)s}{\delta m}\rfloor + 1 \ge s + 1$ for all $s \ge 1$.
1. *Zero-spill placements ($s = 0$ or $s' = 0$):* For $s = 0$, $u$ is fixed at $v_{\min}$ (probability $1/(m+d)$), leaving $2R(\sigma) - 1$ internal $A$-$C$ / $C$-$A$ gaps. If any internal $A$-$C$ or $C$-$A$ gap receives **exactly one** small $B$-step $z$, then $-z = \frac{\delta m}{d-1} e_A + \frac{\delta d}{d-1}(\frac{m}{d} e_C)$ has both coefficients strictly in $(0, 1)$ (since $\delta < \frac{d-1}{m}$ and $\delta < \frac{1}{d} \le \frac{d-1}{d}$), forcing its nonadjacent flanking $A$- and $C$-steps to intersect. When $R(\sigma) \ge 2$, there are at least $3$ internal sign-change gaps; letting $E_1, E_2, E_3$ be the events that the first three have size $1$, Bonferroni's inequality gives
   $$\Pr(E_1 \cup E_2 \cup E_3) \;\ge\; 3\Pr(E_1) - 3\Pr(E_1 \cap E_2),$$
   where $\Pr(E_1) = \frac{r(m+d)}{(n-1)(n-2)}$ and $\Pr(E_1 \cap E_2) = \frac{r(r-1)(m+d)(m+d-1)}{(n-1)(n-2)(n-3)(n-4)} < \frac{r(r-1)}{(n-1)(n-4)}$.
   Since $m \ge 10d$ and $d \ge 3$, $n \ge 12d \ge 36$, so $\frac{m+d}{n-2} > \frac{11}{12}$ and $\frac{r-1}{n-4} < \frac{1}{12}$, giving $3\Pr(E_1) - 3\Pr(E_1 \cap E_2) > (2.75 - 0.25)\frac{r}{n-1} = 2.50\frac{r}{n-1}$. Moreover, $\Pr_\sigma(R(\sigma)=1)=d/\binom{m+d-1}{d-1}$, because the composition of the $m$ unit steps into the $d$ cyclic gaps after labeled $C$-steps must have exactly one occupied gap. For fixed $m$, this probability decreases with $d$ (the ratio for $d+1$ versus $d$ is $(d+1)/(m+d)$), so it is at most $6/((m+2)(m+1))<0.007$. Averaging over $\sigma$ and including both branches ($s = 0$ and $s' = 0$) gives
   $$\Pr(s = 0 \text{ or } s' = 0 \text{ simple}) \;\le\; \frac{2}{m + d}\left(1 - 0.993 \cdot 2.50\,\frac{r}{n - 1}\right) \;<\; \frac{2}{m + d}\left(1 - 2.48\,\frac{r}{n - 1}\right).$$
2. *Nonzero-spill placements ($s \ge 1$ or $s' \ge 1$):* For each $s \ge 1$, placing $u$ at $s$ steps after $v_{\min}$ costs $1/(m+d)$, and requiring $t_{\mathrm{post}} \ge s + 1$ in the $g = s + 1$ gaps between $C_{\mathrm{last}}$ and $u$ costs at most $\binom{2s+1}{s}\left(\frac{r}{n-1}\right)^{s+1}$ by Lemma 3. Since $\binom{2s+1}{s} \le 3 \cdot 4^{s-1}$ for all $s \ge 1$ (by induction: $\frac{\binom{2s+3}{s+1}}{\binom{2s+1}{s}} = \frac{2(2s+3)}{s+2} < 4$) and $\frac{r}{n-1} < \frac{1}{12}$, summing over $s \ge 1$ (and doubling for both branches) gives
   $$\Pr(s \ge 1 \text{ or } s' \ge 1 \text{ simple}) \;\le\; \frac{2}{m + d} \cdot \frac{r}{n - 1} \cdot \frac{3r/(n-1)}{1 - 4r/(n-1)} \;<\; \frac{2}{m + d} \cdot 0.375\,\frac{r}{n - 1}.$$

Combining (1) and (2):
$$p(s) \;\le\; \frac{2}{m + d}\left(1 - 2.105\,\frac{r}{n - 1}\right) \;<\; \frac{2}{m + d}\left(1 - \frac{r}{n - 1}\right) \;=\; \frac{2}{m + d}\cdot \frac{m + d}{n - 1} \;=\; \frac{2}{n - 1}. \qquad \square$$

---

## 3. Combined Giant-Step + Short-Gap Exact Bound on $\frac{d-1}{m} \le \delta < \frac{1}{d}$ (Theorem 3)

When $\frac{d - 1}{m} \le \delta < \frac{1}{d}$, we have $L = \lfloor \frac{\delta m}{d-1} \rfloor \ge 1$ (and $L < \frac{m}{d(d-1)}$). Lemma 2 still holds, while the singleton-$B$ argument at sign-change gaps no longer applies; instead, **short-gap captures** between internal $C$-steps and small $B$-steps forbid entire blocks of $L$ consecutive gaps after each internal $C$-step from containing *any* small $B$-step.

### Theorem 3 (Exact Bound on $\frac{d-1}{m} \le \delta < \frac{1}{d}$)
Assume $d \ge 51$, $m \ge 30d$, and $\frac{d - 1}{m} \le \delta < \frac{1}{d}$ with $1 \le L := \lfloor \frac{\delta m}{d-1} \rfloor \le \frac{d - 2}{6}$. Then
$$p(s) \;\le\; \frac{2}{n - 1}. \tag{7}$$
In particular, whenever $d \ge 51$, $m \ge 30d$, and $m \le \frac{1}{6}d(d-1)(d-2)$ (which holds for all $d = \alpha\sqrt{n}$ at large $n$), Theorems 2 and 3 together prove **$p(s) \le \frac{2}{n - 1}$ on the entire interval $0 < \delta < \frac{1}{d}$**.

**Proof.** Fix a cyclic order $\sigma$ of $R^+ = A \cup C$, and let $(a_0, a_1, \dots, a_{d-1})$ be the $d$ runs of $A$-steps immediately following the $d$ $C$-steps in $\sigma$ (with $a_0$ following $C_{\mathrm{last}}$ when $\sigma$ has a unique $y$-minimum $v_{\min}$).
1. *Forbidden empty gaps for $s = 0$ (and $s' = 0$):* Suppose Case 1 of Lemma 2 holds with $s = 0$. For each of the $d - 1$ internal $C$-steps $C_j$ ($j = 1, \dots, d - 1$), consider the $\min(a_j, L)$ gaps located at distances $1, 2, \dots, \min(a_j, L)$ $A$-steps after $C_j$. If at least one of these gaps contains a small $B$-step, let $b \in \{1, \dots, \min(a_j, L)\}$ be the smallest such distance and let $z$ be the first small $B$-step in that gap. Between $C_j$ and $z$ lie exactly $b$ $A$-steps and no other steps, so $-W = b e_B + b e_C = \frac{b}{\delta m/(d-1)} z + \frac{b}{m/d} C_j$ has both coefficients in $(0, 1]$, forcing the nonadjacent edges $C_j$ and $z$ to intersect. Hence all $H(\sigma) := \sum_{j=1}^{d-1} \min(a_j, L)$ pairwise-disjoint specified gaps must be **empty** of small $B$-steps.

   In the uniform weak composition of $r = d - 1$ small $B$-steps into $M = m + d + 1$ gaps, the probability that $H(\sigma)$ specified gaps are empty is
   $$\frac{\binom{r + M - H(\sigma) - 1}{M - H(\sigma) - 1}}{\binom{r + M - 1}{M - 1}} \;=\; \prod_{i=0}^{r-1}\left(1 - \frac{H(\sigma)}{n - 1 - i}\right) \;\le\; \left(1 - \frac{H(\sigma)}{n - 1}\right)^r.$$
   Since $H(\sigma) \le (d - 1)L < \frac{m}{d}$ (as $\delta < 1/d$), we have $\frac{(r - 1) H(\sigma)}{2(n - 1)} < \frac{(d-2)m}{2d(n-1)} < \frac{1}{2}$. By the elementary inequality $(1 - x)^r \le 1 - r x + \binom{r}{2} x^2 = 1 - r x (1 - \frac{r-1}{2} x)$ (for $0 \le x \le 1$), **pointwise for every $\sigma$**,
   $$\left(1 - \frac{H(\sigma)}{n - 1}\right)^r \;\le\; 1 - \frac{r H(\sigma)}{2(n - 1)}.$$
   To avoid selection bias from choosing $v_{\min}$, use the symmetric total $H_{\mathrm{all}}(\sigma) := \sum_{j=0}^{d-1} \min(a_j, L)$ and the deterministic bound $H(\sigma) = H_{\mathrm{all}}(\sigma) - \min(a_0, L) \ge H_{\mathrm{all}}(\sigma) - L$. Since $(a_0, \dots, a_{d-1})$ is a uniform weak composition of $m$ into $d$ parts (up to rotation, which preserves $H_{\mathrm{all}}$), for each $t \in \{1, \dots, L\}$,
   $$\Pr(a_1 \ge t) \;=\; \frac{\binom{m - t + d - 1}{d - 1}}{\binom{m + d - 1}{d - 1}} \;=\; \prod_{i=0}^{t-1}\left(1 - \frac{d - 1}{m + d - 1 - i}\right) \;\ge\; 1 - \frac{L(d - 1)}{m + d - 1 - L}.$$
   Since $L \le \frac{d-2}{6} < d - 1$, we have $m + d - 1 - L > m$, so $\frac{L(d-1)}{m + d - 1 - L} < \frac{L(d-1)}{m} < \frac{1}{d}$. Hence $\mathbb{E}[\min(a_1, L)] = \sum_{t=1}^L \Pr(a_1 \ge t) > L(1 - \frac{1}{d})$, and
   $$\mathbb{E}_\sigma[H(\sigma)] \;\ge\; d\, \mathbb{E}[\min(a_1, L)] - L \;>\; (d - 2) L.$$
   The identical bound holds for the negative branch ($s' = 0$, looking at the $A$-runs immediately *preceding* each internal $C$-step). Thus
   $$\Pr(s = 0 \text{ or } s' = 0 \text{ simple}) \;\le\; \frac{2}{m + d}\left(1 - \frac{(d - 2) L}{2} \cdot \frac{r}{n - 1}\right).$$

2. *Nonzero-spill placements ($s \ge 1$ or $s' \ge 1$):*
   - For $1 \le s \le L$: $t_0(s)\ge1$, so Lemma 3 gives $\Pr(t_{\mathrm{post}} \ge 1 \text{ in } s + 1 \text{ gaps}) \le (s + 1)\frac{r}{n-1}$. Summing over $s = 1, \dots, L$ gives $\frac{L(L + 3)}{2}\frac{r}{n-1}$.
   - For $s \ge L + 1$: since $\frac{\delta m}{d-1} < L + 1$, we have $t_0(s) \ge \lfloor \frac{s}{L+1} \rfloor + 1 \ge 2$. Partitioning $s \ge L + 1$ into blocks $(t - 1)(L + 1) \le s \le t(L + 1) - 1$ for $t \ge 2$, each block has $L + 1$ values of $s$ with $g = s + 1 \le t(L + 1)$ and $t_0(s) \ge t$. Using $\binom{t + g - 1}{t} \le \left(\frac{e(t + g - 1)}{t}\right)^t < (e(L + 2))^t$ and Lemma 3, each term is at most $\rho^t$, where $\rho := \frac{e(L + 2) r}{n - 1}$. Because $L r < m/d$, $d \ge 51$, and $m \ge 30d$,
     $$\rho \;<\; \frac{e m / d + 2 e d}{m + 2d - 1} \;<\; \frac{e}{51} + \frac{2e}{32} \;<\; 0.23 \;<\; \frac{1}{3}.$$
     Hence $\sum_{s \ge L + 1} \Pr(t_{\mathrm{post}} \ge t_0(s)) \le (L + 1)\frac{\rho^2}{1 - \rho} < \frac{3}{2}(L + 1)\rho^2 < \frac{e}{2}(L + 1)(L + 2)\frac{r}{n-1}$.

Adding the denominator shift $\frac{r}{n-1}$ and both spill terms gives total relative cost less than $\frac{1 + e}{2}(L + 1)(L + 2)\frac{r}{n-1} < 1.86(L + 1)(L + 2)\frac{r}{n-1}$. Since $d \ge 51$ and $1 \le L \le \frac{d-2}{6}$, we have $\frac{(L+1)(L+2)}{L} = L + 3 + \frac{2}{L} \le \max(6, \frac{d-2}{6} + 5)$, and $3.72(\frac{d-2}{6} + 5) = 0.62(d-2) + 18.6 \le d - 2$ (as $0.38 \cdot 49 = 18.62 > 18.6$). Thus $\frac{1}{2}(d - 2) L > 1.86(L + 1)(L + 2)$, which forces
$$p(s) \;<\; \frac{2}{m + d}\left(1 - \frac{r}{n - 1}\right) \;=\; \frac{2}{n - 1}. \qquad \square$$

---

## 4. Remaining logarithmic window

At the critical scale $d = \alpha\sqrt{n}$ ($\alpha > 0$ fixed, large $n$), Theorems 1, 2, and 3 prove the exact conjecture $p(s) \le \frac{2}{n - 1}$ for **every** $\delta \in (0, 1)$ outside the purely logarithmic window
$$\frac{1}{d} \;\le\; \delta \;<\; \frac{d-1}{m}\left(\frac{68\,n\ln n}{3\,d^2}+1\right) \;\asymp\; \frac{\ln n}{d}. \tag{8}$$

A natural proposal to close (8) is a **delete-and-reinsert joint count**: delete the giant $B$-step $u$, sample a uniform cyclic order of $R = A \cup C \cup B_{\mathrm{small}}$ (core size $k' = 2d - 1$, weak composition $(M_1, \dots, M_{2d-1})$ of $m$, short-gap count $X'$, captured-gap count $Y'$), and insert $u$ into one of the $n - 1$ slots of $R$. Since $u$ splits at most one captured gap, simplicity requires $Y' \le 1$, which conditional on $(M_1, \dots, M_{2d-1})$ has probability $\le 2^{1/8} e^{-X'/32}$ (by Markov on $\mathbb{E}[e^{-\lambda Y'}]$ with $\lambda = \frac{1}{8}\ln 2$ in the size-bias coupling). This can be combined with the exact insertion identity
\[
p(s)=\frac{\mathbb E[K(R)\mathbf 1_{\{Y'\le1\}}]}{n-1},
\]
where $K(R)$ is the number of insertions that give a simple closed walk in the residual order $R$. The gap-capture estimate alone does not control this joint expectation tightly enough. The prefactor $3n/\sqrt{2d-1}$ from Theorem 1 would still require a logarithmic-size exponent after multiplication by a putative $O(1/n)$ insertion bound.

The independent-product bound with prefactor one also fails for general weak compositions. With $m=4,k=2,L=1,e^{-c}=1/2$, two of the five compositions have one short occupied part, so the exact transform is $4/5$. The geometric-product expression in Theorem 1 without its prefactor is $(1-\tfrac12\cdot\tfrac23\cdot\tfrac13)^2=64/81<4/5$. Replacing the geometric success probability with the true marginal is insufficient in general as well. With $m=2,k=2,L=1,e^{-c}=1/2$, the three compositions give $X=0,2,0$, so the transform is $3/4>(5/6)^2=25/36$. A constant-prefactor exponential bound with a suitable rate remains a separate question.

On the geometric side, once $\delta\ge1/d$, a single $C$-step cannot dominate the total backward travel $\delta m$ in the longitudinal coordinates of Lemma 2. Using $q=\lfloor\delta d\rfloor+1$ such steps is a possible way to recover the strip argument. Even below $1/d$, the necessary end-spill inequality can allow many candidate slots when small $B$-steps accumulate near an end. Counting these candidates is weaker than counting simple insertions. A useful next result would control the actual joint expectation above, accounting for both the end-spill candidates and elsewhere-captured gaps.

## 5. Reproduction and audit

Run `python3 notes/scripts/three-ray-intermediate-scale/verify_three_ray_intermediate.py`. It checks the composition estimates numerically and enumerates all 1,260 multiset orders on each of eight small fixtures using exact rational segment tests. It also checks the two prefactor-one counterexamples in exact arithmetic. The audit corrected the single-run probability in Theorem 2 and kept the same stated parameter ranges.
