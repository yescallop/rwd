Status: REVIEW / HANDOFF (synthesis of the 2026-12-02 $J_0$ closure & heavy-core reduction chain).

# Synthesis: Single Remaining Lemma to Break $1/\sqrt{n}$ Unconditionally

This short index distills the five detailed notes from `2026-12-02` ([non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md), [2d-halfspace-persistence.md](2026-12-02-2d-halfspace-persistence.md), [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md), [heavy-core-closure.md](2026-12-02-heavy-core-closure.md), [heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md), and [heavy-core-complete-attempt.md](2026-12-02-heavy-core-complete-attempt.md)) into a single standalone problem statement.

## 1. The Exact Remaining Target Lemma

Work in the general-position low-triple setup of [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md):
- $B = O(n^2\ln n)$ enclosing triples, $d = O(\sqrt{n\ln n})$ positive-$x$ steps;
- $\varepsilon \in (0, 1/2)$, $\alpha \in (0, \varepsilon/576)$, $t = \lceil n^{1/2+\alpha}\rceil$, core $C$ of size $k = d + 2t \asymp n^{1/2+\alpha}$, tail $T$ in $-I$ (width $< \pi$), boundary tangents $b_-, b_+ \in \operatorname{int}(I)$ with $\det(b_+, v) > 0 > \det(b_-, v)$ for all $v \in T$;
- retained unordered multiset $\mathcal{W}$ of $k$ tagged tail gap words with $e = O(n^{2\alpha})$ empties and random-gap hit sum $D \le 16\ln n$;
- heavy core set $H_{\mathrm{core}} = \{u \in C : W_u > k^{1-\varepsilon}\}$, which satisfies $|H_{\mathrm{core}}| \le 2 k^\varepsilon D = O(n^{\varepsilon/2 + \varepsilon\alpha}\ln n)$ and $W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$ for every $u \in H_{\mathrm{core}}$.

By [2d-halfspace-persistence.md](2026-12-02-2d-halfspace-persistence.md) Theorem 3, **$J_0$, light-light $I$-arc corners, and heavy strictly supporting flanks are all completely closed** ($O(n^{-1/2-\varepsilon/192})$). Unconditional $p^*(n) \le C n^{-1/2-\delta}$ now follows immediately from proving, for **any** $\alpha$-independent constant $\beta > 0$ and every fixed $u \in H_{\mathrm{core}}$:
$$
\Pr\bigl(\text{simple, and } u \text{ is incident and non-supporting at an } I\text{-arc exposed vertex } v_b \text{ for some } b \in \operatorname{int}(I) \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le C_0 k^{-\beta},
$$
where $E_u^{\mathrm{empty}}$ fixes the gap immediately after $u$ (or before $u$) to be empty.
(Equivalently, any $k^{-\beta}$ improvement over the already-proved baseline $O(d \ln k / k)$ in Theorem 1 of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) suffices, since summing the baseline over $H_{\mathrm{core}}$ already gives $O(n^{-1/2 + \varepsilon/2 + \varepsilon\alpha}(\ln n)^{5/2})$.)

## 2. Proved Black-Box Tools Already Available

1. **Exact 2D Minimax Spitzer Identity & Persistence** ([2d-halfspace-persistence.md](2026-12-02-2d-halfspace-persistence.md) Thms 1--2):
   $\min_{\theta\in[0,1]}\max_{0\le m\le r} f_\theta(S_m(\pi)) \stackrel{d}{=} \min_{\theta\in[0,1]}\sum_C \max(0, f_\theta(V_C))$ on $S_r$, giving 2D half-space persistence $\le 25(1+z)^{-1/48}$ for arbitrary multiscale word perturbations.
2. **Unconditional Alternating-Walk Supporting-Chord Bound** ([heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Thm 1):
   $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}) \le (6 + 16 H_{k-2}) d_\phi(C)/(k-1)$ for every $\phi \ne 0$ with $\phi \le 0$ on $T$ (closes all $d_{\mathrm{core}}^*(C, T) \le n^{1/2-\delta_0}$).
3. **Heavy-Hub Geometry & Block Path-Leverage** ([heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Thm 3, [heavy-core-closure.md](2026-12-02-heavy-core-closure.md) Thms 1--2):
   - $|\mathcal{B}'| \ge \frac{1}{8}k^{1-\varepsilon}$ words $W$ each have $|A_W| \ge \frac{1}{4}k^{1-\varepsilon}$ partners $c_j$ with $-W \in (0, u) + (0, c_j)$, coverage bound $\le 12 k^{(1+\varepsilon)/2}\sqrt{\ln n}$, and $u$-side exclusion $|C \cap R_1| \le 256 k^{2\varepsilon}\ln n$.
   - Conditional on the block pairing $\pi : C \setminus \{u\} \to \mathcal{W} \setminus \{\varnothing\}$, $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi) \le 32 \exp(-c K_{\mathrm{path}}(\pi))$ (plus deletion form).
4. **Double-Pass Past-Endpoint Geometry & Mirrored Persistence** ([heavy-core-final-gap.md](2026-12-02-heavy-core-final-gap.md) Thms 1--2, [mirrored-yb-closure.md](2026-12-02-mirrored-yb-closure.md) Thms 1--2, [heavy-core-complete-attempt.md](2026-12-02-heavy-core-complete-attempt.md) Thms 1 & 3):
   - Non-supporting $u$ at $v_b = (0,0)$ forces every crossing of $\ell_u$ by $Q$ onto $R_{\mathrm{past}} = \{\lambda(-u) : \lambda > 1\} \subset \{y_b > |y_b(u)|\}$ (at least twice when $W_{\mathrm{last}} \ne \varnothing$, killing strip-confined $Q$ identically).
   - Mirrored $y_b$-persistence forces either direct $O(k^{-1/60})$ failure or tight concentration $|y_b(b_i)| < 3Y/(8L_0)$ for $\ge k-1-k^{3/4}$ blocks (lifted uniformly over $\operatorname{int}(I)$ via 2D box clustering); mirrored $\phi_u$-persistence then closes all non-hairpin, no-early-suffix-escape ($t_0 \ge k^{1/16}$) configurations in $O(k^{-1/32})$.

## 3. Verified Dead Ends (Do Not Re-Attempt)

- **Testing crossings against $u$ alone**: fails at $\Omega(n^{-1/2})$ ([non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md) Thm 3).
- **Naive 3-block bad triples on contracted $b_i = c_i + W_{\pi(i)}$**: 3 positively spanning blocks can have all 6 concatenations strictly simple ([heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Thm 4(1)).
- **Open-chain crossings on $Q$ without closure or non-support**: $Q$ can be deterministically simple with probability $1$ ([heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md) Thm 4(2)).
- **Forcing $u$-side labels outside $R_1$ to be tiny, or hull-carrying range Markov on Case 1, or pure 1D $y_b$-counting against early suffix escape**: all have sharp counterexamples ([heavy-core-closure.md](2026-12-02-heavy-core-closure.md) Thms 3--4, [heavy-core-complete-attempt.md](2026-12-02-heavy-core-complete-attempt.md) Thm 2(1)).

## 4. What Still Remains Open

Either:
- **(A) Direct global bypass:** a cleaner all-in-one argument for the target lemma in Section 1 (e.g., scale-aware supporting chords, heavy-word crossings $(W, c^-, c^+)$, or avoiding conditioning on a single $u$ altogether); or
- **(B) Closing the two micro-cases of the mirrored-$y_b$/$\phi_u$ route:** (i) early suffix escape ($t_0 < k^{1/16}$ across $R_{\mathrm{past}}$ via negative-$y_b$ blocks, where 2D $(W, c^-, c^+)$ crossings apply), and (ii) completing the 2D-dispersed / hybrid $\theta \in [0, 1]$ handoff of [heavy-core-complete-attempt.md](2026-12-02-heavy-core-complete-attempt.md) Thm 3(2).
