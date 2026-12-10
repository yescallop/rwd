# Track 1 Audit: `deltaGapOSR` Refuted at $k = 18$ & Pivot to Aligned `F_al`

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 1 (`one_short_rise` — all-$n$ arbitrary-direction Depth-3 theorem)
**Status**: `card_Gplus_delta_le_two_OSR` for unaligned `deltaGapOSR` is **REFUTED** at $k = 18$ (`|GplusDeltaOSR| = 4` and `5`, verified in exact `__int128`). Passing via `OneShortRiseSwapSlack.sum_deltaGapOSR_le_linear_OSR` to the **aligned linear upper bound `F_al`** eliminates all misaligned ripples (`|G^+(F_al)| = 0` on the $k=18$ counterexample) and holds with **0 violations** across 132,882 adversarial evaluations (`k = 5..18`).

## 1. Exact $k = 18$ Counterexample to `card_Gplus_delta_le_two_OSR`
Because `swapDefB_OSR(g, ord)` lives geometrically at gap `g + 1`, `deltaGapOSR(g)` suffers a 1-index misalignment that produces `[0, 2, 2, 0, -4]` ripples on long staircases (`k ≥ 18`), buffering `-4` valleys with `0`s so `|GplusDeltaOSR|` grows linearly in `k`.
- Verified `k = 18` witness (`scratch/osr_swap_close/dump_counterexample.cpp`, `STRICT VALID = 1`, `sum(tallX) = 15835180 > 0`):
  - `Δ = [0, 2, 2, 0, -7, 0, -8, -4, -6, -12, -3, -7, -4, 0, 2, 2, 0, -4]`
  - `GplusDeltaOSR = {1, 2, 14, 15}` (`card = 4 > 2`; `sa_rep5_k18.cpp` also reached `card = 5`).
- On the exact same instance, aligned `F_al` gives `F_al = [0, 0, 0, 0, -2, -1, -6, -6, -6, -11, -4, -5, -6, 0, 0, 0, 0, 0]`, so **`G^+(F_al) = ∅`**.

## 2. Aligned Linear Upper Bound `F_al` (`0` Violations, `k = 5..18`)
$$F_{\mathrm{al}}(T,\sigma,g) := \sum_{\mathrm{ord} : \mathrm{Bool}} \Bigl(\mathrm{resid5OSR}(g,\mathrm{ord}) - \mathrm{swapDefA\_OSR}(g,\mathrm{ord}) - \mathrm{swapDefB\_OSR}(g-1,\mathrm{ord}) + \mathrm{usedAdjBudgetOSR}(g,\mathrm{ord})\Bigr).$$
Across 132,882 adversarial evaluations (`k = 5..18`, including `REP5_3`):
- `max |G^+(F_al)| = 2` (`0` violations),
- `max ∑_{g ∈ G^+(F_al)} splitTerm(F_al, g) = 24 ≤ 40` (`0` violations),
- `max ∑_g F_al(g) = 8 ≤ 20` (`0` violations).
- Note: a single gap can reach `splitTerm(F_al, g) = 24 > 20` (due to `+8` from `usedAdjBudgetOSR`), so the clean split is `card ≤ 2` plus `splitTerm(F_al, g) ≤ 40` (for `card ≤ 1`) and `splitTerm(F_al, g₁) + splitTerm(F_al, g₂) ≤ 40` (for `card = 2`).
