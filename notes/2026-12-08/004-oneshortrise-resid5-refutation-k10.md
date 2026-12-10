# Track 1 Refutation: `near_tog_resid5_le_20_OSR` Fails Starting at $k = 10$

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 1 (`one_short_rise` — all-$n$ arbitrary-direction Depth-3 theorem)
**Status**: `near_tog_resid5_le_20_OSR` (`∑ g, ∑ ord, resid5OSR T σ g ord ≤ 20`) and even the combined per-$\sigma$ together ceiling `farNetExcessOSR + resid5OSR ≤ 4(k + 2)` (at $k \ge 16$) are **REFUTED** by an explicit depth-3 monotone-staircase family verified in exact `__int128` arithmetic (`scratch/resid5_neighbor/verify_k10_12_16.cpp`).

## 1. Explicit Counterexample Family ($k \ge 10$, $\sigma = \mathrm{id}$)
- $t_1 = (-10{,}818{,}531,\ -6886)$, $t_2 = (-14{,}278,\ -7442)$, $S = (2{,}889{,}288,\ 1000)$, $D := -(t_{1,x}+t_{2,x}+S_x) = 7{,}943{,}521$.
- Three second-quadrant tall rises: $T_0 = (-50{,}001, 7500)$, $T_1 = (-40{,}003, 7513)$, $T_2 = (-30{,}007, 7526)$.
- $k-3$ first-quadrant tall rises ($j=3,\dots,k-1$): $T_{j,x} = \lfloor (D+120{,}011)/(k-3)\rfloor + 137(j - \lfloor k/2\rfloor)$ (remainder on $T_3$), $T_{j,y} = 7500 + 13j > 7442 = \max(\delta_1, \delta_2)$.
- $u = (0, -H)$ balancing $\sum s_i = (0,0)$.
- All `NormOneShortRise` axioms + `¬ s.HasClosedDepthTwo` verified exhaustively for $k \in \{10, 12, 16\}$ (`verify_full = 1`): $S_y/S_x \approx 0.000346 < \delta_1/|t_{1,x}| \approx 0.000637$ puts $\{u, t_2, S\}$ strictly below $t_1$ while $\{T_0, T_1, T_2\}$ lie in Q2, giving Tukey depth $\ge 3$.

## 2. Exact Values (`__int128`)
| $k$ | $\sum \mathrm{rawResid5OSR}$ | $\sum \mathrm{resid5OSR}$ | $\sum \mathrm{farNetExcessOSR}$ | Combined | $4(k + 2)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 30 | 20 | 0 | 20 | 44 |
| 10 | 40 | **28** ($> 20$) | 0 | 28 | 48 |
| 12 | 60 | **44** ($> 20$) | 0 | 44 | 56 |
| 16 | 100 | **76** ($> 20$) | 0 | **76** ($> 72$) | 72 |
| 20 | 136 | **105** ($> 20$) | 0 | **105** ($> 88$) | 88 |

Each interior gap $g \in \{4,\dots,k-3\}$ has `[Lp,Lg,M,Rb,Rn] = [3,0,4,4,4]` (`ord=false`) and `[4,4,4,0,3]` (`ord=true`), contributing $+8$ to $\sum\mathrm{resid5OSR}$ (linear growth $8k - 52 \to \infty$). Because `M, Rb, Rn` have `card = 4` (with $T_{g+1}$ staying below $t_1$ and $T_{g+2}$ crossing $t_1$), `nearTypeICountOSR` (which only fires on `card = 3`) does not cancel them, and there are no negative neighbor gaps.

## 3. Why Earlier Checks Missed It & Repair Direction
- `wave50a_verify.cpp` only tested $k \in \{5, 6, 7, 8\}$; the threshold `20` is first crossed at $k = 10$ and `4(k+2)` at $k = 16$.
- **Repair direction**: Charge the `card = 4` near-block excess against the separated-drop (`t₁, t₂` non-adjacent) deficit (which is $\Omega(k^2)$ on the staircase family) or expand Type-I / local separated-pair cancellation to absorb `card = 4` near-block slots (`M, Rb, Rn` vs `(g, g+2)` / separated slots).
