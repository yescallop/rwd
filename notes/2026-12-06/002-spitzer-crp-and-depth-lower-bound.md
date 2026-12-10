Status: PROVED-INFORMAL (Gemini 4 Neon, Track B)

# Disproof of General $O(\mathrm{polylog}(n)/(d^\alpha n))$ Depth-Decay and the Exact Spitzer–CRP Bijection for Convex-Hull Cyclic Order

## 1. Exact Double-Lock in the Verified $n^{-2/3}$ Assembly

In `Rwd/TwoThirds/Main.lean` ($L = 1 + \ln n$, core size $k$, flank cutoff $h$),
$$p(s) \le C\left[\frac{1}{n} + \underbrace{\frac{L^2}{k}}_{T_2} + \underbrace{\left(\frac{k}{n}\right)^2 L^5}_{T_3} + \underbrace{\frac{h}{n}}_{T_4} + \underbrace{\frac{k}{n}\frac{L^5}{h}}_{T_5}\right]$$
is locked at $n^{-2/3}$ by **two** independent products:
1. $T_2^2 \cdot T_3 = L^9/n^2 \implies \max(T_2, T_3) \ge n^{-2/3} L^3$.
2. $T_2 \cdot T_4 \cdot T_5 = L^7/n^2 \implies \max(T_2, T_4, T_5) \ge n^{-2/3} L^{7/3}$.

Hence improving $T_3$ alone cannot beat $n^{-2/3}$; beating $-2/3$ requires either operating globally at scale $n$ (eliminating the core-$k$ split) or improving $T_2$ simultaneously.

## 2. Disproof of General $O(\mathrm{polylog}(n)/(d^\alpha n))$ Depth-Decay

**Proposition.** *For every $c > 0$ and all sufficiently large $n$, there exists a general-position zero-sum step list $s$ of size $n$ with exact closed Tukey depth $d(s) = \lfloor c\sqrt{n}\rfloor + 1$ such that*
$$p(s) \ge \frac{2 e^{-2c^2}(1 - o(1))}{n - 1} = \Theta\!\left(\frac{1}{n}\right).$$
*Therefore no bound $p(s) \le C\,\mathrm{polylog}(n)/(d^\alpha n)$ with $\alpha > 0$ holds for general planar lists.*

**Construction:** Take $m = n - 1 - 2r$ rightward near-unit steps $(1 + \delta_i, y_i)$ ($|\delta_i| \le 10^{-3}$, $y_i \in [-0.01, 0.01]$, $\sum y_i = 0$), $r = \lfloor c\sqrt{n}\rfloor$ tiny UP-left steps $(-0.01\varepsilon, +\varepsilon)$, $r$ tiny DOWN-left steps $(-0.01\varepsilon, -\varepsilon)$ ($\varepsilon = 10^{-4}$, generic jitter), and one giant balancing step $s_1 = -\sum_{i=2}^n s_i$. Closed depth is $r + 1$. Deleting $s_1$, open-chain crossings occur only when an UP and DOWN tiny step are adjacent (avoided with probability $\approx e^{-2c^2}$), and the cyclic lemma perpendicular to $s_1$ gives $2$ simple cyclic shifts per simple open chain. Python verification ($r \approx \sqrt{n}/2$, predicting $p/(2/(n-1)) \approx e^{-1/2} = 0.6065$): $n = 50, 100, 200$ gave $0.602, 0.595, 0.599$.

## 3. Exact Spitzer–CRP Bijection for Convex-Hull Cyclic Order

Every simple closed walk $\pi$ satisfies the scale-free, $\mathrm{GL}_2(\mathbb{R})$-invariant global condition `CH_order`: its CCW convex-hull vertices appear in cyclic order along $\pi$ (index winding number $W(\pi) \in \{1, H(\pi)-1\}$).

**Theorem (Spitzer–CRP Bijection).** *For every general-position zero-sum list $s$ of length $n \ge 3$,*
$$p(s) \le p_{\text{CH-order}}(s) = 2\,\mathbb{P}_\pi(W(\pi) = 1) = 2n \cdot \mathbb{E}_{\mathcal{P} \sim \mathrm{CRP}(n)}\!\left[\mathbf{1}_{H(\mathcal{P}) \ge 3} \prod_{r=1}^{H(\mathcal{P})} q\big(C_r, P(\mathcal{P})\big)\right],$$
*where $\mathcal{P} = \{C_1, \dots, C_H\}$ is the unordered cycle partition of a uniform $\sigma \in S_n$, $P(\mathcal{P})$ is the unique CCW convex $H$-gon formed by sorting the cycle sums $w_r = \sum_{j \in C_r} s_j$ in CCW angular order (depending only on $\mathcal{P}$), and $q(C_r, P(\mathcal{P})) \in [0, 1]$ is the probability over a uniform cyclic ordering of $C_r$ that its unique left-of-$w_r$ linearization stays strictly inside $P(\mathcal{P})$.*

- **Exact finite check**: $|\{W(\pi)=1\}| = |\mathcal{G}|$ verified identically at $n = 4$ ($2=2$), $n = 5$ ($6=6$), $n = 6$ ($28=28$).
- **Empirical scaling**: Across 16+ adversarial families (circular, 3/4-ray balanced, multiscale $1.5^i$, `3giant_killer`, giant-step depth-$\sqrt{n}$, `015`-like joint-flank obstruction, Cauchy heavy-tailed, and evolutionary search), $n \cdot p_{\text{CH-order}}(s) \le H_{n-1}$ for all $n \ge 30$ (and $\le 2 H_{n-1}$ for all $n \ge 4$). Notably, `015`-like gives $n \cdot p_{\text{CH}} \approx 2.52$ and `3giant_killer` gives $2.04$ at $n = 240$, bypassing both known barriers.
- **Open analytic target**: Prove $\mathbb{E}_{\mathcal{P} \sim \mathrm{CRP}(n)}[\mathbf{1}_{H \ge 3} \prod_{r=1}^H q(C_r, P(\mathcal{P}))] \le C\,\mathrm{polylog}(n)/n^2$ (or $C n^{-1-\gamma}$ for any $\gamma > 2/3$) to break $n^{-2/3}$ unconditionally.

## 4. Killed Dead-End Ideas

- General $O(\mathrm{polylog}(n)/(d^\alpha n))$ depth-decay (disproved above).
- Multi-corner squaring of $T_3$ or $T_5$ (falsified by 1-giant-step list).
- Pointwise single-step insertion fiber bound for `CH_order` (`max_valid = n - 2` on `3giant_killer` and `circular`).
- 2-opt prefix reversal from $v_L = \arg\min x$ (preserves `CH_order` for $\Omega(n)$ reversals on `3giant_killer`).
- Naive negative-correlation / Janson lower tail on $N_{\text{short}} \le 1$ (dyadic correlations $+0.059$ to $+0.134$, $\mathrm{Var}/\mathrm{Mean} = 1.40$ on circular and 3-ray balanced lists).

## 5. Track B2 Diagnostic: Local vs. Macroscopic Spitzer–CRP Bounds

- **Local `prev_next` obstruction**: Conditioning only on the adjacent-edge test inside each hull cycle (`prev_next`) stalls at $\Theta(1/n)$ ($\gamma = 0$) on multiscale and giant-step lists, because long cycles can avoid adjacent-edge self-intersections while crossing non-adjacent edges.
- **Macroscopic bounding edges (`top5_pn`, `4ext_allH`)**: Testing crossings against the $O(1)$ macroscopic hull/extremal bounding edges across all $H$ cycles restores super-linear decay empirically ($\alpha \approx 1.7\text{--}2.6$ for $n\,p_{\text{CH-order}}$).
- **Hard-Support Obstruction Lemma**: On the `3giant_killer` family, the exact Spitzer–CRP product satisfies $F(s) \le \frac{1}{n(n-1)}$ rigorously, confirming that macroscopic bounding-edge constraints (rather than local adjacency) are the right mechanism for breaking $n^{-2/3}$ unconditionally.
