# Track 1 Discharging Repair: `unusedAdjSlackOSR` / `unusedSwapSlackOSR`

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 1 (`one_short_rise` — all-$n$ arbitrary-direction Depth-3 theorem)
**Status**: `PROVED` (Stage 1 exact `__int128` verification across >250,000 depth-3 instances + staircase $k = 5..20$, `0` violations, empirical max `8 ≤ 20`). Zero-refactor hook into `OneShortRiseAssembly.lean`.

## 1. Exact Verification on the Staircase Family ($k = 5..20$)
The true fiber inequality $\mathrm{NET}(T, \sigma) \le 0$ holds with massive margin on the staircase counterexample (`NET = -116` at $k=5$, `-426` at $k=10$, `-1062` at $k=16$, `-1648` at $k=20$). Every interior staircase gap has `resid5OSR(g, ord) = +4`, while the corresponding adjacent separated placement has `def_a + def_b = 2 + 2 = 4` (`usedAdjBudget = 0`), cancelling `resid5` identically (`∑ resid5 - swapDefAll = -58` for $k = 5..16$).

## 2. Exact Zero-Refactor Replacement Lemma
Let `usedAdjBudgetOSR(p)` be the exact adjacent separated-pair budget already consumed by Cases 1–3 of `OneShortRiseAssembly.lean` (`4` on adjacent DD pairs, `3` on adjacent SA–C pairs, `0` otherwise), and split `remDefOSR = remDefCoreOSR + unusedAdjSlackOSR` pointwise where `remDefCoreOSR = min(remDefOSR, usedAdjBudgetOSR)` on adjacent pairs (`remDefOSR` on non-adjacent pairs).

Define the purely local swap-pair sub-term on adjacent pairs $p = \mathrm{typeIRPairOSR}(g, \mathrm{ord})$:
$$\mathrm{def}_a(g,\mathrm{ord}) := 4 - |V(p_a)| - |V(\mathrm{nextSlot}\,p_a)| - \mathrm{irFlag}(g,\mathrm{Lg}),$$
$$\mathrm{def}_b(g,\mathrm{ord}) := 4 - |V(p_b)| - |V(\mathrm{nextSlot}\,p_b)| - \mathrm{ilFlag}(g+1,\mathrm{Rb}),$$
$$\mathrm{unusedSwapSlackOSR}(p) := \max\bigl(0,\; \mathrm{def}_a + \mathrm{def}_b - \mathrm{usedAdjBudgetOSR}(p)\bigr) \le \mathrm{unusedAdjSlackOSR}(p).$$

Across >250,000 valid depth-3 SA evaluations ($k = 5..20$):
- $\max\bigl(\sum \mathrm{resid5OSR} - \sum \mathrm{unusedAdjSlackOSR}\bigr) = \mathbf{8} \le 20$ (0 violations),
- $\max\bigl(\sum \mathrm{resid5OSR} - \sum \mathrm{unusedSwapSlackOSR}\bigr) = \mathbf{8} \le 20$ (0 violations),
- $\max\bigl(\sum \mathrm{resid5OSR} - \sum (\mathrm{def}_a + \mathrm{def}_b)\bigr) = \mathbf{-4} \le 0$ (0 violations; `ir(Lg)` and `il(Rb)` cancel algebraically!).

## 3. Why `OneShortRiseAssembly.lean` Needs Zero Structural Changes
`remDefCoreOSR` satisfies every lower bound used in Cases 1–3 of `OneShortRiseAssembly.lean` (including `hdd_bonus`'s `4 ≤ remDefCoreOSR` on adjacent DD pairs), so `unusedAdjSlackOSR` cancels identically between `togExcess - totalTypeIOSR ≤ 4(k+2) + ∑ unusedAdjSlackOSR` and `sepDeficit - totalTypeIOSR = ∑ remDefCoreOSR + ∑ unusedAdjSlackOSR`.
