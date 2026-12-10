# Wave 55B: Unconditional Break of $O(n^{-2/3}(1+\ln n)^3)$ to $O(n^{-2/3}(1+\ln n)^{7/3})$

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Unconditional Planar Upper Bound)
**Status**: `GO` for Stage 3 Lean 4 formalization (~150 lines in `Rwd/TwoThirds/ContractedChord.lean`). Shaves a full $L^{2/3}$ factor off `Rwd/TwoThirds/Main.lean`'s unconditional $O(n^{-2/3}(1+\ln n)^3)$ bound to **$O(n^{-2/3}(1+\ln n)^{7/3})$**.

## 1. Triple-Contracted `HasMarkedSupportingChord J` (Attack 1 — `GO`)
In `Rwd/TwoThirds/Main.lean`, Term 2 is $\frac{216 L^2}{k}$ because `AngularAlternative` drops `IsSimpleWalk π` before bounding `HasMarkedSupportingChord J π`, while separately bounding $B \le 3 n^2 L$.

Applying `Rwd/RangeRetaining.lean`'s triple-contraction coupling directly to `IsSimpleWalk π ∧ HasMarkedSupportingChord J π` with $t_0 = \lfloor n/12 \rfloor$ contracted triples ($N = n - 2 t_0 \ge \frac56 n$):
1. **Shift survival ($\ge n - 6 t_0$)**: A marked supporting chord $(p, q)$ ($\pi(p), \pi(q-1) \in J$) survives into the contracted walk `sCon` whenever the **2 positions** $p+r$ and $(q-1)+r$ avoid the $3 t_0$ positions inside contracted triples. By union bound, $\ge n - 6 t_0$ cyclic shifts $r \in \mathrm{Fin}\,n$ preserve both $p$ and $q$ as supporting vertices of `sCon` with both forward ends in $J_{\mathrm{con}}$ ($|J_{\mathrm{con}}| \le |J|$). (Verified across 778 random instances in `scratch/wave55b/verify_wave55b.cpp`: `chord_survive_fail = 0`, exact tightness `n - 6*t_0`.)
2. **Product bound**: Combining `card_hasMarkedSupportingChord_le` on `sCon` with `card_block_avoid_le` and `sum_two_thirds_pow_badBlockCount_le` yields:
   $$\Pr(\mathrm{IsSimpleWalk}\,\pi \land \mathrm{HasMarkedSupportingChord}\,J\,\pi) \le \frac{n}{n - 6 t_0} \cdot \frac{2|J| + 4|J| H_{N-2}}{N - 1} \cdot \exp\!\left(-\frac{65 t_0 B}{54 n(n-1)(n-2)}\right) \le \frac{24 |J| L}{n} e^{-B/(20 n^2)}.$$
3. **Eliminating a full $L$ factor**: Using $|J| \le \frac{6 B}{k n}$ (`exists_tailInterval_and_marked_triple_bound`) and $\beta e^{-\beta/20} \le \frac{20}{e} < 8$ for $\beta = B/n^2 \ge 0$:
   $$\Pr(\mathrm{IsSimpleWalk}\,\pi \land \mathrm{HasMarkedSupportingChord}\,J\,\pi) \le \frac{144 L}{k}\cdot \left(\frac{B}{n^2} e^{-B/(20 n^2)}\right) \le \frac{1152 L}{k}.$$
4. **Re-optimized five-term bound**: Setting $t = \lceil n^{2/3}/L^{4/3}\rceil$, $h = \lceil n^{1/3} L^{11/6}\rceil$ balances Term 2 ($O(L/k) = O(n^{-2/3} L^{7/3})$), Term 3 ($O((k/n)^2 L^5) = O(n^{-2/3} L^{7/3})$), and Terms 4+5 ($O(n^{-2/3} L^{11/6})$), giving **$p^*(n) \le C \cdot n^{-2/3}(1+\ln n)^{7/3}$ unconditionally**.

## 2. Why Exponent $-2/3$ Persists & Attack 2 (`NO-GO`)
- All three competing terms in `TwoThirds/Main.lean` meet at $k = n^{2/3}$; shrinking $k = n^{2/3-\delta}$ leaves $B = \Theta(n^2)$ on `TrimAdversary` with $>85\%$ of unconditioned supporting-chord hits at $r = 1$ ($\frac{2|J|}{n-1} = \Theta(n^{-2/3+\delta})$).
- Attack 2 (`B ≤ 3 n² L` circular-interval identity $B = \binom{n}{3} - \sum_i \binom{c_i}{2}$) adds no new combinatorial concentration beyond `TwoThirds` in $d < 4\sqrt{n L}$, and `TwoGiants+UnitDust` has scale ratio $R^2 \approx n^{0.58} \gg d = n^{0.42}$ violating `ConicalTail`'s threshold.
