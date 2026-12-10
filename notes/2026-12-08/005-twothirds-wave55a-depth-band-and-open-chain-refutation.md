# Wave 55A: Exact Depth-Band Gap & Refutation of Open-Chain / 2-Disjoint-Block Reductions

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Breaking Unconditional $O(n^{-2/3}(1+\ln n)^3)$)
**Status**: `NO-GO` on open-chain simplicity and 2-disjoint-block reductions (refuted in C++ at high depth $d = \lfloor N^{0.42}\rfloor$ via `TwoGiants+UnitDust`). Isolated the **exact** sole open band for $o(n^{-2/3})$ already left by Lean 4: **$\frac{n^{1/3}}{L^2} < d < 4\sqrt{n\ln n}$ with $B \le 3 n^2 L$** strict origin-enclosing triples.

## 1. Exact Depth-Band Gap Already Proved in Lean 4
- `Rwd/HalfPlane.lean`, `Rwd/DepthTwo.lean`: exact $\frac{2}{n-1}$ for $d \in \{1,2\}$.
- `Rwd/LowDepth.lean` (`treatProb_le_fixedDepth`): $p(s) \le \frac{2d(3+\ln(d(d-1)))}{n-1} \implies$ **$d \le \frac{n^{1/3}}{L^2}$ already gives $O(n^{-2/3} L^{-1})$** (killing all $O(1)$-depth obstructions including `FiveHoriz+DriftingY` and `TwoGiants+DriftingDust`).
- `Rwd/HighDepth.lean`: $d \ge 4\sqrt{n\ln n}$ already gives $\frac{2}{n-1}$.
- `Rwd/RangeRetaining.lean` (`treatProb_le_two_div_of_strictEnclosingTriples`): $B \ge 20 n^2 \ln(12 F(d))$ already gives $\frac{2}{n-1}$.
- **Sole open band**: $\frac{n^{1/3}}{L^2} < d < 4\sqrt{n\ln n}$ and $B \le 3 n^2 L$.

## 2. Three Refutations Verified in C++ (`scratch/wave55a/`)
At $d = \lfloor N^{0.42}\rfloor$ ($N = 64 \to 512$):
1. **`TwoGiants+UnitDust (j=G1)`**: $P(\text{open } S') \approx 0.37$, $P(\le 1\text{ disj. blk}) \approx 0.79$, $P(\text{shiftToMax}) \approx 0.39$ (no decay as $N \to \infty$ because removing $G_1$ breaks zero-sum balance and `shiftToMax` places $G_1$ adjacent to $G_2$).
2. **`TwoGiants+UnitDust (j=light)` & `OneGiantU2+dGiantsU1 (j=u1)`**: $P(\text{open } S') \to 0$, **but** $P(\le 1\text{ disj. blk}) \approx 0.53$ and $0.37$ (all crossings use the single giant edge).
3. **Two hidden Stage-2 gaps**:
   - `Rwd/TwoThirds/Main.lean` sums `HasMarkedSupportingChord(J)` over **all** forward arc lengths $r \in \{1,\dots,n-1\}$, so controlling $r = 1$ alone leaves $r > n/2$ at $\Theta(L^2/k)$.
   - Wave 54C's Branch A repair fails on `TwoGiants+UnitDust` when $|O| \le N^{1/3}$ because $R_T$ is strictly monotone along $u_3$ and $\mathcal{U}_+(R_T)$ is hidden behind $G_1, G_2$.

## 3. Positive Gains & Wave 55B Pivot
- **2-Line High-Depth Zero-Drift Lemma**: Setting Branch A's cutoff to $|O| < d$ forces $R_T$ to have Tukey depth $\ge 1$, giving $\|\bar v_T\|_{\Sigma_T^{-1}} \le 2/\sqrt{|R_T|}$ automatically.
- **Heavy-step peeling**: Peeling top $h = \lfloor n^{1/3}/L^2\rfloor$ steps of $J$ costs only $O(n^{-2/3} L^{-1})$.
- **Wave 55B**: Attack the sole open band $d \in (n^{1/3}/L^2, 4\sqrt{n\ln n})$, $B \le 3 n^2 L$ directly on the **closed zero-sum walk $S$** (or by upgrading `TwoThirds` Term 2 for all $r \in [1, n-1]$).
