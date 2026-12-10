Status: EXACT-FINITE (Gemini 4 Neon, Track C adversarial search)

# Adversarial Counterexample Search, Extremal Depth-3/4 Geometries, and Wall-Crossing Analysis

## 1. Summary

No counterexample to $T(s) = (n-1)p(s) \le 2$ was found across exact 128-bit integer DFS simulated annealing ($n = 9, 10, 11$; depths $d = 3, 4$) or $10^6$-sample Monte Carlo optimization ($n = 12, 15, 20, 25, 30$; depths $d = 3, 4$).

| $n$ | $d$ | Method | Max $T(s)$ | Exact $C(s)/(n-2)!$ or Hits/$10^6$ | Winning Family |
|---:|---:|---|---:|---|---|
| 9 | 3 | Exact DFS | $157/105 \approx 1.495238$ | $7536 / 5040$ | Perturbed 3-ray & near-1D ballot |
| 9 | 4 | Exact DFS | $983/840 \approx 1.170238$ | $5898 / 5040$ | Alternating multiscale |
| 10 | 3 | Exact DFS | $1301/840 \approx 1.548810$ | $62448 / 40320$ | Perturbed 4-ray & multiscale 3-ray |
| 10 | 4 | Exact DFS | $1561/1440 \approx 1.084028$ | $43708 / 40320$ | Near-1D multiscale ballot |
| 11 | 3 | Exact DFS | $43/27 \approx 1.592593$ | $577920 / 362880$ | Near-1D ballot + 2 ultra-tiny return steps |
| 11 | 4 | Exact DFS | $9983/9072 \approx 1.100419$ | $399320 / 362880$ | Near-1D multiscale ballot |
| 12 | 3 | MC ($10^6$) | $1.5526 \pm 0.0075$ | $141{,}148 / 10^6$ | Near-1D ultra-tiny-backtrack ballot |
| 15 | 3 | MC ($10^6$) | $1.6497 \pm 0.0088$ | $117{,}835 / 10^6$ | Near-1D ultra-tiny-backtrack ballot |
| 20 | 3 | MC ($10^6$) | $1.7096 \pm 0.0107$ | $89{,}980 / 10^6$ | Near-1D ultra-tiny-backtrack ballot |
| 25 | 3 | MC ($10^6$) | $1.6952 \pm 0.0121$ | $70{,}632 / 10^6$ | Near-1D ultra-tiny-backtrack ballot |
| 30 | 3 | MC ($10^6$) | $1.7174 \pm 0.0134$ | $59{,}222 / 10^6$ | Perturbed 5-ray multiscale (collapsed near-1D) |
| 30 | 4 | MC ($10^6$) | $1.3760 \pm 0.0121$ | $47{,}448 / 10^6$ | Perturbed 5-ray multiscale |

## 2. Exact Champion Coordinates ($d = 3$)

- **$n = 9, d = 3$ ($C = 7536, T = 157/105$)**:
  `[(-206250,1066091), (129226,-198096), (1276241,208834), (2304341,2139601), (1283857,297558), (425784,-94006), (-226528,72747), (540636,-4145883), (-5527307,653154)]`
- **$n = 10, d = 3$ ($C = 62448, T = 1301/840$)**:
  `[(1457147,28567), (-2288168,1886920), (-494816,-9582), (43405,-116926), (25589,-197695), (1046959,-856199), (-80129,6689), (24502,-105004), (192722,-636309), (72789,-461)]`
- **$n = 11, d = 3$ ($C = 577920, T = 43/27$)**:
  `[(4867699,44461), (402,-55), (4956,-156951), (40456,62), (6639280,-6643), (-17,466), (1402640,-342), (59,-42), (29673500,26169), (-254,65), (-42628721,92810)]`

## 3. Wall-Crossing & Absorption Structure

1. **Strict chamber maxima & quantized jumps**: All $37/37$ isolated same-depth codimension-1 walls around the $n = 9$ champion decrease $C$ ($\Delta C \in \{-36, -132, -228\}$); all $41/41$ around the $n = 10$ champion decrease $C$ ($\Delta C \in \{-144, -672, -1392\}$).
2. **Absorption dichotomy**:
   - Every depth-preserving absorption ($d = 3 \to 3$) on the $n = 9$ and $n = 10$ champions strictly decreases $T(s)$; all four $d = 3 \to 3$ absorptions of the $n = 10$ champion ($C = 62448$) land on the exact $n = 9$ champion value ($C = 7536, T = 157/105$).
   - Depth-dropping absorptions ($d = 3 \to 2$) yield large upward jumps toward $2^-$ ($T \in [1.80, 1.95]$) on $5/6$ marked rays, while $1/6$ slightly decreases $T$.
3. **Extremal geometry**: Hardest $d = 3$ lists converge to a near-1D ballot arch with $1$ giant return step, $2$ tiny return steps, and $n-3$ forward steps—directly matching the tall-rise / few-short-rise depth-3 regime.
