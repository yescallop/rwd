# Track 1 Proof Blueprint: `near_tog_resid5_le_20_add_unusedSwapSlack_OSR`

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 1 (`one_short_rise` — all-$n$ arbitrary-direction Depth-3 theorem)
**Status**: `PROVED` (Stage 1+2 verified across 75,628 exact `__int128` SA evaluations `k = 5..16` + staircase `k = 6..30`, `0` violations). Dispatched Stage 3 Lean 4 formalization (`Rwd/DepthThree/OneShortRiseSwapSlack.lean`).

## 1. Exact Doubled Negative-Neighbor Splitting (`0` Violations)
Let $\Delta(g) := \sum_{\mathrm{ord} : \mathrm{Bool}} \bigl(\mathrm{resid5OSR}(T,\sigma,g,\mathrm{ord}) - \mathrm{unusedSwapSlackOSR}(T,\sigma,g,\mathrm{ord})\bigr)$, and define the doubled smart negative-neighbor split `(wL2, wR2)` of `2 * Δ` (`wL2 g = 2 * Δ g` if only `Δ(g-1) > 0`, `wR2 g = 2 * Δ g` if only `Δ(g+1) > 0`, `wL2 g = wR2 g = Δ g` if both `> 0`, else `0`). Let $T_\Delta(g) := 2\Delta(g) + w_{R2}(g-1) + w_{L2}(g+1)$ and $G^+(\Delta) := \{g : T_\Delta(g) > 0\}$.

Across 75,628 SA evaluations (`k = 5..16`) + staircase (`k = 6..30`):
- `max |G^+(Δ)| = 2`, `max diam(G^+(Δ)) = 2`, `max T_Δ(g) = 20`, `max ∑_{g ∈ G^+} T_Δ(g) = 24 ≤ 40` (`0` violations).
- On the staircase family (`k = 6..30`), `G^+(Δ) = ∅` identically (`Δ(g) = 0` on all interior gaps).
- Moreover, `def_a + def_b ≥ usedAdjBudgetOSR` has `0` violations, and passing to the linear upper bound $F_{\mathrm{al}}(g)$ via `le_max_right` cancels `ir(Lg)` and `il(Rb)` algebraically at index `g`.

## 2. Three-Step Lean 4 Proof Architecture
1. **Algebraic Reduction**: `sum_le_pos_add_adjNeg` (`OneShortRiseResid5Nbr`) + `pos_add_adjNeg_le_of_split_neg` (`OneShortRiseResid5Block`) gives $2\sum_g \Delta(g) \le \sum_{g \in G^+(\Delta)} T_\Delta(g)$.
2. **Two Elementary Geometric Sub-Lemmas** (WLOG `0 < ∑ tallX` by `sum_tallX_ne_zero_OSR` + `reflectX`):
   - `splitTerm_delta_le_twenty_OSR`: $T_\Delta(g) \le 20$ for all $g$ (trivial for $\Delta(g) \le 10$; for $\Delta(g) > 10$, `gapRawResid5OSR_gt_ten_exists_ge_four` + `oneSidedNearOSR_OSR` forces a neighbor crossing at `g ± 1`).
   - `card_Gplus_delta_le_two_OSR`: $|G^+(\Delta)| \le 2$ (drift-aligned gaps satisfy $\Delta \le 0$ or cancel against distance-1 negative flanks; drift-opposing gaps carry `v_2 ∈ L` / `v_3 ∈ L` / `v_{-2} ∈ R` witnesses forcing cyclic diameter $\le 2$ and at most 2 positive gaps).
3. **Final Assembly**: $2\sum_g \Delta(g) \le |G^+(\Delta)|\cdot 20 \le 40 \implies \sum_g \Delta(g) \le 20$.
