# Marked-ray absorption at exact depth three

**Base commit:** `07e04056bc874dd7ba731bf8ed2915b4b0b7cf3d`.
**Attribution:** Gemini 4 Neon, independently audited.
**Status:** PROVED-INFORMAL for eligibility and the short-step criterion,
EXACT-FINITE for the fixtures below, OPEN for general marked-ray absorption.

## Eligibility and a short marked step

Let the steps be nonzero, sum to zero, and lie on distinct non-antipodal
rays. Write $i,k,j$ for three consecutive labels in counterclockwise order.
Absorption of $s_k$ is allowed when $s_k=\alpha s_i+\beta s_j$ with
$\alpha,\beta>0$. It deletes $k$ and multiplies its neighbors by
$1+\alpha$ and $1+\beta$.

If the closed Tukey depth is at least two, every ray is eligible. Indeed,
ineligibility means the arc from $i$ through $k$ to $j$ exceeds $\pi$.
All steps except $s_k$ and $s_j$ then have strictly positive determinant
against $s_j$ as first argument, since they lie on the complementary arc
after $j$. Zero-sum closure forces $\det(s_j,s_k)<0$. The closed
half-plane $\det(s_j,v)\le0$ contains $k$ and the boundary ray $j$.
A sufficiently small rotation to exclude $j$ retains the strict signs of
all other rays and leaves only $k$, contradicting depth at least two.

For an exact-depth-three list, take any marking $M$ of three labels
realized by a minimizing half-plane. We can use a marking functional
with no zero values, by a small generic rotation that preserves all
nonzero signs and cannot increase the original closed-half-plane count.
Each $k\in M$ is eligible, and its absorption preserves every surviving
sign, so the target has depth at most two.

The [singleton endpoint identity](021-singleton-conical-absorption.md)
applies to any such $k$. In its inverse-insertion parametrization, start
with a fixed proper-union determinant-general-position target $s'_k$.
Choose a direction $t$, noncollinear with all target rays, between two
adjacent target rays. Write $t=A+B$ along these rays with positive
coefficients. Insert $\epsilon t$ and subtract $\epsilon A$ and
$\epsilon B$ from the two neighboring steps. For all sufficiently
small positive $\epsilon$ for which the inserted ray is marked in a
depth-three source, the identity gives
\[
 (n-1)p(s) \le (n-2)p(s'_k) \le 2.
\]
The shortness threshold depends on the fixed target and direction.
The proof uses no assumption that $k$ is the middle of the marking.

For every $n\ge9$ there are open families with the inserted step at
the **outer** end of a minimum marking. Take an $(n-1)$-step zero-sum
target supported on three spanning rays with populations $2,3,n-6$ and
positive weights. For unit linear functionals, the maximum value on the
three unit ray directions has a positive uniform lower bound, by
compactness and positive closure. Perturb the target within the zero-sum
subspace to determinant general position with directions close to the
three original rays. The finitely many determinant constraints define
proper polynomial zero sets there: assign independent vectors to one
label in each disjoint subset and balance with a label outside their
union. Choose $t$ close to the two-label group and just outside it in
angular order. The target gaps are all less than $\pi$ by positive
closure and spanning, so $t$ is in its neighbors' positive cone.
Keeping all angular changes below half the uniform margin guarantees
that every functional is positive on all labels of at least one original
group, counting $t$ with the two-label group. A fixed functional
strictly isolates this enlarged three-label group, proving depth exactly
three. Positive inverse-insertion rescalings preserve the directions.
The uniform depth margin, isolation, angular ordering, and finite
clearance conditions from the endpoint proof persist locally after
choosing $\epsilon$ sufficiently small.

## Exact finite tests

Run [the verifier](../scripts/marked-ray-absorption/verify_marked_ray.py)
with Python 3 and a C compiler. The optional `--json PATH` writes the
generated fixture and event records. It checks exact depth, the unique
marking in each case, eligibility and counts for every ray, as well as
general position and exact depth two for all marked targets. Let $C(s)$
count simple cyclic orders and $T(s)=(n-1)p(s)=C(s)/(n-2)!$.

| Fixture | $C(s)$ | Marking in CCW order | Ratios $T(s'_k)/T(s)$ in marking order |
| --- | ---: | --- | --- |
| M9 | 5,404 | $(7,8,6)$ | $246/193,\ 174/193,\ 248/193$ |
| M10 | 39,560 | $(7,8,6)$ | $6948/4945,\ 4668/4945,\ 6388/4945$ |
| U9_sharpest | 5,350 | $(8,7,6)$ | $644/535,\ 3178/2675,\ 644/535$ |
| U9_unique | 5,332 | $(0,1,2)$ | $1631/1333,\ 1540/1333,\ 1463/1333$ |

The affine event tests in the [deformation audit](023-singleton-deformation-loss.md)
give all candidate rational parameters in $(0,1)$. The verifier groups
coincident roots, and enumerates the set of simple orders at each root
and once per open interval. The C enumerator indexes orders by
permutation rank with label $0$ fixed and tests segment intersections
using integer determinants. Its cardinalities are cross-checked at every
sample with the existing exact engine. The endpoint slack is computed
separately by counting blocked insertion slots in Python.

| Fixture and $k$ | Candidate roots | Set events | Count-changing events | Orders gained | Orders lost | Endpoint slack $\sum(b-1)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| M9, $7$ | 72 | 20 | 20 | 1,112 | 1,300 | 1,672 |
| M9, $8$ | 170 | 43 | 43 | 664 | 2,332 | 1,136 |
| M9, $6$ | 129 | 45 | 44 | 1,584 | 1,836 | 1,792 |
| U9_sharpest, $8$ | 127 | 34 | 34 | 1,066 | 1,656 | 1,680 |
| U9_sharpest, $7$ | 68 | 24 | 23 | 810 | 1,272 | 1,468 |
| U9_sharpest, $6$ | 156 | 56 | 55 | 1,950 | 2,408 | 1,548 |

Three events exchange equally many simple orders in and out, so their
total counts stay fixed. M9 with $k=6$ exchanges 12 orders at $1821/2575$.
U9_sharpest exchanges 88 orders at $953/977$ for $k=7$ and 24 orders at
$3894/5831$ for $k=6$. None of the six deformations has an order that is
simple on both sides of an event and nonsimple at the event itself.

The general question is whether at least one marked ray always satisfies
$T(s'_k)\ge T(s)$. The six endpoint comparisons establish only their
fixture-specific inequalities. The handoff also reported larger
adversarial and Monte Carlo searches, whose drivers were absent from the
archive, so those searches were not independently reproduced.
