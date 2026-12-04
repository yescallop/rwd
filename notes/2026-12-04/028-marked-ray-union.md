# Union-average and coefficient-selection counterexamples

**Attribution:** Gemini 4 Neon handoff, independently audited and
extended with the coefficient-selection counterexample.
**Handoff base:** `7f6a67173ba00bb5f1fdd2f0f3812e4d0fbb1181`.
**Status:** EXACT-FINITE counterexamples. Existence of a winning
marked move remains OPEN.

Consider zero-sum lists of exact closed Tukey depth three on distinct
non-antipodal singleton rays. Let $U(s)$ be the union of all minimum
markings, $s'_k$ the absorption of $k$ into its angular neighbors, and
$T(s)=(n-1)p(s)$. All $k\in U(s)$ are eligible and their targets have
depth at most two by the [eligibility result](025-marked-ray-absorption.md).
The previous [per-marking counterexamples](027-pooled-marked-ray-absorption.md)
still satisfied the union average. The new fixtures disprove it.

## Union average

The two fixtures have exactly the four counterclockwise markings
$(3,6,8)$, $(5,2,3)$, $(4,5,2)$, $(2,3,6)$ and the same marked union
$\{2,3,4,5,6,8\}$. The exact sources and all six marked targets of each
fixture satisfy proper-union determinant general position. Every marked
target has exact closed depth two.

| Fixture | $C(s)$ | $\sum_{k\in U(s)} C(s'_k)$ | Union margin | Mean $T'/T$ | Best $T'/T$ | Mean over markings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| U9_union_ce | 7,024 | 5,980 | $-284$ | $10465/10536$ | $595/439$ | $7175/7024$ |
| U10_union_ce | 56,552 | 41,916 | $-3{,}984$ | $6986/7069$ | $9672/7069$ | $21548/21207$ |

The margin is $(n-2)\sum_{k\in U(s)} C(s'_k)-|U(s)|C(s)$, where $C$
counts simple cyclic orders. Both fixtures have two winning moves,
at $3$ and $5$, and four losing moves. Ray $3$ occurs in three markings
and ray $5$ in two, so weighting by marking multiplicity gives a
different result. These fixtures leave the multiplicity-weighted
average open.

## Minimizing $\alpha+\beta$

Write $s_k=\alpha_k s_i+\beta_k s_j$ for immediate neighbors $i,j$.
An invertible linear map preserves these coefficients by uniqueness
in the neighbor basis. The proposed rule selects the marked ray
minimizing $\alpha_k+\beta_k$. It succeeds on all eight reported
benchmarks. A targeted exact search during the audit refuted it
at $n=9$, with a unique minimizer.

The witness S9_selector_ce has precisely the minimum markings
$(8,7,6)$ and $(0,2,5)$, and $C(s)=4{,}552$. The source and every
marked target satisfy proper-union determinant general position.
All marked targets have exact depth two.

| Ray $k$ | $\alpha_k+\beta_k$ | $C(s'_k)$ | $T(s'_k)/T(s)$ |
| ---: | ---: | ---: | ---: |
| 0 | $2975/3319$ | 816 | $714/569$ |
| 2 | $39017/48305$ | 864 | $756/569$ |
| 5 | $24793/200$ | 1,008 | $882/569$ |
| 6 | $94/35$ | 744 | $651/569$ |
| 7 | $12142/29961$ | 648 | $567/569$ |
| 8 | $29359/1205$ | 1,008 | $882/569$ |

Ray $7$ is the unique minimizer and the only losing marked
move. Hence a minimum coefficient sum does not guarantee a winning
absorption, even with a strict minimum and generic source and targets.

## Reproduce

Run `python3 notes/scripts/marked-ray-absorption/verify_union_counterexamples.py`,
with optional `--json PATH` for exact source vectors, targets' counts
and selection scores. The generated records for the eight archived
cases match the archive. An independent half-plane enumeration and
pure Python half-open segment checks also reproduce the three
counterexamples' markings and counts. The verifier covers the archived
unique-marking finalists at both lengths and the best-move finalist
at $n=9$.

The included `search_union_repro.py` reproduces the three short
$n=9$ smoke runs. The longer annealing runs, the reported $n=10$
best-move finalist, and the original selector search are not supplied
by that driver. The exact fixtures by themselves give no universal
lower bound on the best-move ratio.
