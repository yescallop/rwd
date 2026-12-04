# Counterexamples to averaging the absorptions in one marking

**Attribution:** Gemini 4 Neon, independently audited.
**Handoff base:** `654b8b77b0ec9492952a3ab554e0f2160277c520`.
**Status:** EXACT-FINITE counterexamples to the per-marking average.
Existence of a winning marked move remains OPEN.

For a zero-sum singleton list of exact closed Tukey depth three on
distinct non-antipodal rays, let $M$ be a minimum marking and absorb
$k\in M$ into its angular neighbors to obtain $s'_k$. The
[eligibility result](025-marked-ray-absorption.md) applies to every such
$k$. Write $C(s)$ for the number of simple cyclic orders and
$T(s)=(n-1)p(s)$. The proposed sufficient inequality
$\sum_{k\in M}T(s'_k)\ge3T(s)$ is equivalent to
$(n-2)\sum_{k\in M}C(s'_k)-3C(s)\ge0$.

## Exact witnesses

The verifier enumerates all minimum markings and counts all eligible
moves. Both fixtures have exact closed depth three and exactly the
markings $(6,8,7)$, $(0,4,2)$ and $(7,0,4)$ in counterclockwise order.
The sources and all three targets of the failing marking $(6,8,7)$
are in proper-union determinant general position. Every marked
absorption in the table's fixtures drops the depth to two.

| Fixture | $C(s)$ | Target counts in $(6,8,7)$ order | Pooled margin | Mean $T'/T$ | Best $T'/T$ in that marking |
| --- | ---: | --- | ---: | ---: | ---: |
| P9 | 6,008 | 696, 648, 1,056 | $-1{,}224$ | $700/751$ | $924/751$ |
| P10 | 44,256 | 4,656, 4,416, 7,200 | $-2{,}592$ | $452/461$ | $600/461$ |

Each of the other two markings has mean ratio $994/751$ on P9 and
$1868/1383$ on P10. Over the distinct marked labels
$\{0,2,4,6,7,8\}$, the mean ratios are $847/751$ and $1612/1383$.
Averaging marking means, which weights each label by its marking
multiplicity, instead gives $896/751$ and $5092/4149$. Both averaged
inequalities remain open, as does the assertion that every list
has some winning marked ray. In these fixtures every marking contains
a winning ray.

## Where the per-marking average fails

On P9, set $L_k=C(s)-C(s_k(1^-))$ along the absorption deformation and
$B_k=\sum_{P'}(b(P';-s_k)-1)$ over the simple target orders.
The [endpoint identity](021-singleton-conical-absorption.md) gives
$B_k-L_k=(n-2)C(s'_k)-C(s)$. The exact scans track individual orders at
all rational event parameters and in each intervening open interval.
The blocked-slot counts are computed separately in Python.

| Ray | Candidate roots | Set events / count changes | Orders gained | Orders lost | $L_k$ | $B_k$ | $B_k-L_k$ |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 6 | 251 | 42 / 42 | 1,012 | 2,844 | 1,832 | 696 | $-1{,}136$ |
| 8 | 78 | 42 / 42 | 788 | 2,908 | 2,120 | 648 | $-1{,}472$ |
| 7 | 69 | 30 / 26 | 1,776 | 2,296 | 520 | 1,904 | $+1{,}384$ |
| Total | | | | | 4,472 | 3,248 | $-1{,}224$ |

The two losing moves each average exactly two blocked slots per simple
target order. Their combined deficit exceeds the gain of absorbing ray
$7$. Ray $7$ also has four events that exchange simple orders while
leaving the count fixed. There were no isolated point contacts in
the three scans.

## Reproduce

Run `python3 notes/scripts/marked-ray-absorption/verify_pooled_counterexample.py`.
Add `--json PATH` for the exact fixture records and event table.
The two sources are embedded in the verifier. The separate
`search_pooled_repro.py` reproduces the archive's seeded smoke search
of ten starts and at most 30 proposals per start, recording its score
only on unique-marking lists. Its minimum ratio was $11081/8175$.
The longer discovery and unique-marking
searches reported in the handoff were not supplied by this driver.
