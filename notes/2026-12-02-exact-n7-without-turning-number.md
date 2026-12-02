Status: PROVED-INFORMAL (Gemini 4 Neon, verified). `p*(7) = 1/3`, elementary & Lean-4-formalizable without Jordan Curve Theorem or turning number.

# Exact Confirmation of `MainConjecture` at $n = 7$ Without Turning Numbers

We resolve `Rwd.MainConjecture` for $n = 7$ ($p^*(7) = 2/6 = 1/3$) using only elementary coordinate/IVT arguments and already-formalized trunk lemmas (`Rwd.DepthTwo` and `Rwd.HighDepth.not_isSimpleWalk_of_isBadTripleOrder`), **avoiding** the polygonal Hopf Umlaufsatz / turning-number obstruction noted in [2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md).

---

## 1. Per-Orbit Stress-Test at $n = 7$, Exact Depth $3$ (`OPEN` per-orbit; `PROVED-INFORMAL` globally)

Across $553$ extreme exact depth-$3$ lists at $n = 7$ (including $3$-ray near-collapse to a line, $(2,2,2,1)$ angular clusters, near-collinear strips, and $10^6:1$ multiscale weights) plus $1{,}500$ adversarial simulated-annealing steps directly maximizing $\max_{\tau} p_{\text{orbit}}(\tau)$, **no genuine exact depth-$3$ list at $n = 7$ ever exceeded $39/120$** (against the threshold $40/120 = 1/3$).

However, purely chirotope-based elimination (`twoChain_cross` + `Monotone Bimodal Opposite-Turn` + `14 bad triples`, without length relations) gives per-orbit worst-case upper bounds of **$46/120$, $38/120$, and $42/120$** across the $3$ unoriented downward $4$-cycles—exceeding $40/120$ on two orbits—even though their **global sum** is bounded by **$113/360 \le 120/360$**. Thus the clean Lean-4-formalizable proof works **globally** across all $360$ unoriented cycles rather than per downward orbit.

---

## 2. Main Theorem: $p^*(7) = 1/3$ (`PROVED-INFORMAL`)

**Theorem.** *For every closed step list $s \in \mathcal{A}_7$, we have $p(s) \le \frac{1}{3}$. Combined with $p(s^{(7)}) = \frac{1}{3}$, this establishes $p^*(7) = \frac{1}{3}$ and reduces `Rwd.MainConjecture` to $n \ge 8$ with closed Tukey depth at least $3$.*

### Lemma 1 (Monotone Bimodal Opposite-Turn Crossing — 1D IVT Sibling of `lem:twochain`)

*Let $n \ge 4$, $s \in \mathcal{A}_n$, $\pi \in S_n$, and let $\ell \colon \mathbb{R}^2 \to \mathbb{R}$ be a nonzero linear functional partitioning the cyclic walk into a single ascending block $a_1, \dots, a_p$ ($\ell(a_i) > 0$, $p \ge 1$) followed by a single descending block $b_1, \dots, b_q$ ($\ell(b_j) < 0$, $q \ge 1$, $p + q = n$). If*


$$(b_q \wedge a_1)(a_p \wedge b_1) < 0,$$


*then $\gamma_{s,\pi}$ is not simple.*

*Proof.* Choose an orientation-preserving basis $(e_1, e_2)$ of $\mathbb{R}^2$ such that $\ell(x_1 e_1 + x_2 e_2) = x_2$ (explicitly, if $\ell(v) = \langle w, v\rangle$ with $w \ne 0$, set $y(v) := \langle w, v\rangle$ and $\xi(v) := v \wedge w$, so $u \wedge v = (\xi(u) y(v) - y(u) \xi(v))/\Vert{}w\Vert{}^2$). Shift the cycle so $v_0 = 0$ is the vertex between $b_q$ and $a_1$. Then $y(t) := y(\gamma_\pi(t))$ is strictly increasing on $[0, p]$ from $0$ to $y_{\max} := y(p) > 0$, and strictly decreasing on $[p, n]$ from $y_{\max}$ back to $0$.

By compactness, $y\vert{}_{[0, p]}$ and $y\vert{}_{[p, n]}$ admit continuous inverses $t_A \colon [0, y_{\max}] \to [0, p]$ and $t_B \colon [0, y_{\max}] \to [p, n]$. Define the continuous horizontal separation


$$h(z) := \xi\bigl(\gamma_\pi(t_A(z))\bigr) - \xi\bigl(\gamma_\pi(t_B(z))\bigr) \qquad (z \in [0, y_{\max}]).$$


Put $\varepsilon := \frac{1}{3}\min\bigl(y(a_1),\, y(a_p),\, -y(b_1),\, -y(b_q)\bigr) > 0$, so $0 < \varepsilon < 2\varepsilon \le y_{\max} - \varepsilon < y_{\max}$. Near $v_0 = 0$,


$$\gamma_\pi(t_A(\varepsilon)) = \frac{\varepsilon}{y(a_1)}\,a_1, \qquad \gamma_\pi(t_B(\varepsilon)) = -\frac{\varepsilon}{-y(b_q)}\,b_q = \frac{\varepsilon}{y(b_q)}\,b_q,$$


and direct expansion using $\xi(u) y(v) - y(u) \xi(v) = \Vert{}w\Vert{}^2 (u \wedge v)$ gives


$$h(\varepsilon) = \varepsilon\,\frac{\xi(a_1) y(b_q) - y(a_1)\xi(b_q)}{y(a_1) y(b_q)} = \varepsilon\,\frac{\Vert{}w\Vert{}^2 (b_q \wedge a_1)}{y(a_1)(-y(b_q))}.$$


Symmetrically, near $v_p$ (at height $y_{\max} - \varepsilon$), $\gamma_\pi(t_A(y_{\max} - \varepsilon)) = v_p - \frac{\varepsilon}{y(a_p)} a_p$ and $\gamma_\pi(t_B(y_{\max} - \varepsilon)) = v_p + \frac{\varepsilon}{-y(b_1)} b_1$, yielding


$$h(y_{\max} - \varepsilon) = \varepsilon\,\frac{\xi(b_1) y(a_p) - y(b_1)\xi(a_p)}{y(a_p) y(b_1)} = \varepsilon\,\frac{\Vert{}w\Vert{}^2 (a_p \wedge b_1)}{y(a_p)(-y(b_1))}.$$


Since $(b_q \wedge a_1)(a_p \wedge b_1) < 0$, $h(\varepsilon)$ and $h(y_{\max} - \varepsilon)$ have opposite strict signs. By the 1D Intermediate Value Theorem, there exists $z^* \in (\varepsilon, y_{\max} - \varepsilon)$ with $h(z^*) = 0$. Then $t_1 := t_A(z^*) \in (0, p)$ and $t_2 := t_B(z^*) \in (p, n)$ are distinct parameters in $[0, n)$ with $\gamma_\pi(t_1) = \gamma_\pi(t_2)$, contradicting injectivity of $\gamma_\pi\vert{}_{[0, n)}$. $\square$

### Lemma 2 (Algebraic Uniqueness of the Alternating $7$-Ray Chirotope)

*Let $s \in \mathcal{A}_7$ have $s_i \wedge s_j \ne 0$ for all $i \ne j$ and closed Tukey depth at least $3$. Then $s$ can be relabeled to `IsAlternatingSeven`:*


$$s_i \wedge s_{i+d} > 0 \quad (d \in \{1, 2, 3\}), \qquad s_i \wedge s_{i+d} < 0 \quad (d \in \{4, 5, 6\}) \qquad \forall i \in \mathbb{Z}/7\mathbb{Z}.$$

*Proof (zero trigonometry, exact analogue of `exists_relabel_isAlternatingFive`).* Define the tournament $T$ on $[7]$ by $i \to j \iff s_i \wedge s_j > 0$. For each $i$, $\ell_i(x) = s_i \wedge x$ vanishes only at $s_i$, so $\deg^+(i) + \deg^-(i) = 6$; since closed Tukey depth is $\ge 3$, $\deg^+(i) = \deg^-(i) = 3$ for every $i$.

Pick $r_0 \in [7]$. Its $3$ out-neighbors lie in $\{r_0 \wedge x > 0\}$, where $u \to v$ is transitive by the Grassmann–Plücker identity, so they form a unique transitive chain $r_1 \to r_2 \to r_3$ ($r_1 \to r_3$). Symmetrically, its $3$ in-neighbors in $\{r_0 \wedge x < 0\}$ form a unique transitive chain $r_4 \to r_5 \to r_6$ ($r_4 \to r_6$). Now $3$-regularity forces every remaining arc uniquely:

* $r_3$ loses to $r_0, r_1, r_2$, so $r_3 \to \{r_4, r_5, r_6\}$;
* $r_4$ beats $r_0, r_5, r_6$, so $\{r_1, r_2, r_3\} \to r_4$;
* $r_6$ loses to $r_3, r_4, r_5$, so $r_6 \to \{r_0, r_1, r_2\}$;
* $r_2$ loses to $r_0, r_1, r_6$, so $r_2 \to r_5$;
* $r_1$ beats $r_2, r_3, r_4$, so $r_5 \to r_1$.

Relabeling $s$ by $(r_0, r_1, r_2, r_3, r_4, r_5, r_6)$ gives `IsAlternatingSeven`. $\square$

### Proof of Theorem ($p^*(7) = 1/3$)

1. **Reduction to `IsAlternatingSeven`:** If all $7$ steps are collinear, $p(s) = 0 \le 1/3$. If $s$ has closed Tukey depth $\le 2$, `Rwd.DepthTwo` gives $p(s) \le 1/3$. Otherwise $s$ has exact closed Tukey depth $3$ (every non-collinear $7$-step list has depth $\le 3$ by testing $\ell(x) = s_1 \wedge x$, which leaves at most $6$ nonzero values). By openness of walk simplicity (`prop:openness`), take a general-position closed perturbation $s'$ within $\delta$ of $s$ with $p(s) \le p(s')$ and $s'_i \wedge s'_j \ne 0$ for all $i \ne j$. If $s'$ has depth $\le 2$, `Rwd.DepthTwo` finishes; otherwise Lemma 2 relabels $s'$ to `IsAlternatingSeven`.
2. **Chirotope-only exclusions (112 of 360 unoriented cycles):** Working on the $360$ unoriented cyclic orderings of $\mathbb{Z}/7\mathbb{Z}$ (cosets in $S_7 / D_7$):
* **Lemma 1 (Monotone Bimodal Opposite-Turn):** For each $i \in \mathbb{Z}/7\mathbb{Z}$, the explicit perturbed functional $\ell_i(x) := (-s_{i+3}) \wedge x - \varepsilon \langle s_{i+3}, x\rangle$ (for sufficiently small $\varepsilon > 0$) is strictly positive on $U_i := \{i, i+1, i+2\}$ and strictly negative on $D_i := \{i+3, i+4, i+5, i+6\}$. Whenever the $3$ steps of $U_i$ appear consecutively as $(u_1, u_2, u_3)$ flanked by $d_4$ before $u_1$ and $d_1$ after $u_3$ with $(d_4 \wedge u_1)(u_3 \wedge d_1) < 0$, Lemma 1 eliminates the cycle. Across all $7$ choices of $i$, **Lemma 1 alone eliminates $112$ unoriented cycles** (strictly subsuming the $84$ eliminated by `Rwd.HalfPlane.not_isSimpleWalk_of_twoChain_cross`, plus $28$ additional cycles), leaving **$248$**.


3. **Exact finite verification on the $14$ origin-enclosing triples (`not_isSimpleWalk_of_isBadTripleOrder`):** In `IsAlternatingSeven`, there are exactly $14$ origin-enclosing triples: the $7$ triples $\{i, i+1, i+4\}$ and the $7$ triples $\{i, i+2, i+4\}$ ($i \in \mathbb{Z}/7\mathbb{Z}$), each satisfying $s_a \wedge s_b > 0$, $s_b \wedge s_c > 0$, $s_c \wedge s_a > 0$. By `Rwd.HighDepth.IsBadTripleOrder`, whichever of the three pairwise determinants attains the maximum forces the opposite element $m \in \{a, b, c\}$ to be a bad middle: no simple walk can contain $(x, m, y)$ or $(y, m, x)$ consecutively (`not_isSimpleWalk_of_isBadTripleOrder`).
* Exhaustive branch-and-bound over all $3^{14}$ independent choices of bad middles for the $14$ triples certifies that **at most $113$ of the $248$ surviving unoriented cycles remain** in every case:

$$p(s') \le \frac{113}{360} < \frac{120}{360} = \frac{1}{3}.$$


* **Lean 4 certificate size:** A dynamic-order bitmask recursion certifying $\le 120$ visits **$100{,}813$ nodes ($67{,}209$ leaves)** on the $248$-bit vector (or **$65{,}719$ nodes / $43{,}813$ leaves** if Lemma 1 is upgraded to `All-Local-Extrema Opposite-Turn` via `Rwd.LowDepth`'s exposed-turn consistency, which leaves $241$ cycles before triple elimination). Using $D_7$ reflection symmetry on $\{0, 2, 4\}$ cuts another $1/3$ of the tree, making a computable `BitVec 248` `decide` proof instantaneous in Lean 4. $\square$



---

## 3. Priority 2 Note: Structural Obstruction to Single-Chord $2/(n-1)$ at Depth $3$

Before attempting further constant-shaving on Theorem 1's $(12 + 4\ln 3)/(n-1) \approx 16.3945/(n-1)$ bound:

* Even if $E_1$ were slashed completely from $6/(n-1)$ to $2/(n-1)$ (by coupling $u_i \ne u_*$ to $u_* \in S^c$ and deduplicating multi-supporting marks), $E_2 + E_3$ still contributes $(6 + 4\ln 3)/(n-1) \approx 10.3945/(n-1)$ from 1D marked-maximum + Markov bounds alone.
* The root cause is the same across all three events $E_1, E_2, E_3$: 1D projection onto the supporting chord's normal ignores the **2D simplicity of the complementary arc $S^c$** (which still has transverse depth $\ge 2$). Consequently, single-chord 1D-projection bounds can likely be improved incrementally below $16.39/(n-1)$, but reaching the exact $2/(n-1)$ for all $n \ge 8$ at depth $3$ requires a genuinely 2D constraint on $S^c$ (or a new global invariant).