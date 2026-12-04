# Five-run pooled count on `(3,5,7)`

**Status:** PROVED-INFORMAL for the reductions and dominance cases,
EXACT-FINITE for the certified regions, OPEN for unrestricted $M_5\le4$.
**Attribution:** Gemini 4 Neon, independently audited.
**Handoff base:** `07e04056bc874dd7ba731bf8ed2915b4b0b7cf3d`.

## Fixed-order count and conditional payoff

Use the normalized $(A,B,C)$ coordinates and orientation reduction in
[the four-run model](015-four-run-pooled-count.md). At $k=5$ there are
$4!\binom{6}{2}7!=1{,}814{,}400$ residual cycles rooted at a fixed $B$
label. They split into $4!6!=17{,}280$ fixed-cyclic-order orbits of 105
cycles. For each orbit and each cyclic order of the three $A$ labels,
build $105\cdot5\cdot3=1{,}575$ words. Choose the shared $BA$ gap, the
two $A$-only gaps, and then the rotations of $B$ and $A$. This includes
every simple counterclockwise placement by the double-extremum test:
the shared gap must maximize $x-y$ on the residual $BC$ cycle and
$y$ on the residual $AC$ cycle. A crossing of non-extremal $A$ and $B$
edges is exactly simultaneous overlap in those two coordinates.

The comparison compiler uses 10 cyclic $B$ functionals (five singles
and five adjacent pairs) against 28 cyclic $C$ sums of lengths 1 through
4, and three $A$ singles against 35 cyclic $C$ sums of lengths 1 through
5. It subtracts nested partial sums and uses the common total to
complement longer $A$ and $B$ intervals. This gives 210 distinct $BC$
comparisons and 105 $AC$ comparisons, without any mixed forms. Cyclic
shifts of $B$ reindex rotations and cyclic shifts of $C$ reindex gaps.
Reversing $C$ alone changes the relaxation score in an exact fixture
(21 versus 15).

A ceiling of 105 passing words for **every** fixed cyclic order and
$A$ parity bounds total simple placements by $105\cdot4\cdot17{,}280$.
The factor of four accounts for the two $A$ cyclic orders and both
orientations, using reversal over the complete collection of orbits.
This gives $M_5\le4$.

For the **conditional** all-length payoff, assume this reduced $M_5$
bound. On $(3,5,b)$, let $m=b+5$, $u=b-5$, and
$D=(b+1)(b+2)(b+3)(b+4)$. The probability of $k$ runs is
$120\binom4{k-1}\binom{b-1}{k-1}/(kD)$, by counting cyclic run
compositions with a marked start and dividing by $k$. The
[collapse bijection](013-pooled-count-beyond-three-runs.md) saves
$2\binom{b-5}{2}=(b-5)(b-6)$ on the separated placement count $S_3$
in stratum five. Use the original [Theorems B and C](010-compensated-three-run-count.md)
in the other strata. The compensated upper numerator after clearing $D$
is
$-12u^5-480u^4-6540u^3-44160u^2-150408u-201600$.
The separated upper numerator is
$-12u^5-384u^4-4140u^3-22080u^2-62088u-72576$.
The verifier checks the identities by seven exact evaluations, since
before cancellation each side has degree at most six. Both bounds are
strict for $u\ge0$. This would give $p(s)\le 2/(n-1)$ and
$q_3(s)\le 2(m-3)/(m(m-1))$ on $(3,5,b)$, with ties covered by
openness of each simple placement.

## Analytic regions

- **Fixed-order dominant $A$, every $k$.** Write $c_{(r)}$ for the
  $r$-th smallest $C$ length. The conditions $a_2<c_{(1)}$ and
  $a_1+a_2<c_{(1)}+c_{(2)}$ force the unique $AC$ maximum just before
  $a_0$. Relative to that gap the two other candidate heights are
  $a_2-R_0$ and $a_1+a_2-R_0-R_2$, with $R_0,R_2$ disjoint nonempty
  $C$ runs. Each gap pattern has exactly one allowable $A$ rotation.
  For every choice of the $k$ occupied $B$ gaps, each $B$ rotation
  contributes once, at its unique $BC$ maximum. Thus the
  double-extremum count is $k\binom{k+2}{2}$. The hypotheses concern
  the stated $A$ order.
- **Two-sided giant $C$, every $k$.** Index the gaps starting just
  after $c_0$. If $c_0>1-\min(a_{(1)},b_{(1)})$, each $BC$ maximum
  is the last $B$ gap before $c_0$, since crossing $c_0$ loses more
  height than all $B$ steps between two candidate maxima can regain.
  Likewise the $AC$ maximum is the first $A$ gap after $c_0$. The
  shared gap must be both, so the only pattern is $k-1$ $B$-only
  gaps, the shared gap, and two $A$-only gaps. All $3k$ rotations
  pass the extremum tests. The bound is uniform over orbit orders.
- **One-sided giant $C$, $k=5$.** If $c_0>1-a_{(1)}$, the $AC$
  maximum is still the first $A$ gap. Let $e_1<e_2$ be the two
  $A$-only gaps, with $e_1=m$. A $BC$ maximum in the first $m$
  gaps must exceed the last $B$-gap height, so the first $m$
  consecutive $B$ lengths sum to more than $c_0$: the cyclic
  traversal from the last $B$ gap to this candidate crosses $c_0$.
  For each $B$ rotation there is at most one choice of shared
  maximum gap. Let $N_m$ count cyclic $B$ intervals of length $m$
  exceeding $c_0$. Then $\mathrm{dbl}/3\le\sum_{m=0}^5(6-m)N_m$.
  Since $c_0>2/3$, complementary intervals give
  $N_1+N_4,N_2+N_3\le5$. The total length of the five $m$-intervals
  is $m$, giving $N_1\le1$, $N_2\le2$, $N_3\le4$.
  With $N_0=0$ and $N_5=5$, the sum is at most
  $(5+8)+(8+9)+5=35$. Hence $\mathrm{dbl}\le105$ for every
  cyclic order and $A$ parity in this regime.

## Exact partial certificate

The certificate bounds the 1,575-word score by 105 for arbitrary
generic $A,B$ when the **fixed cyclic order** of $C$ has
$c_0>1/2$ and $c_0>c_1>\cdots>c_6>0$, up to cyclic rotation.
It also verifies the bound at the single exact $C$ vector of the
[note 014 witness](014-forward-return-orbit-transitions.md), for
arbitrary generic $A,B$. The handoff labeled the latter a chamber
certificate, but its input contains just that vector. The sorted cone
covers one order of the smaller coordinates after the maximum. A
list with a giant $C$ step still presents other cyclic orders in
the full pooled mean.

For the sorted cone, the verifier intersects the prefix-ray cone
with $c_0-\sum_{i>0}c_i\ge0$, then clips along both signs of each
split. Opposite-sign ray pairs generate the new boundary rays and
the active inequalities must have rank six at an extreme ray.
The independently recomputed 26 sets of leaf rays match the archive.

On each leaf the generating rays determine a partial order on the
35 or 28 interval sums. Ordered pairs with a strict inequality on
at least one ray are strictly ordered in the leaf interior. Strict comparisons
with a particular step or pair sum produce an up-set. The checker
prunes tuples using positive step lengths, pair-sum identities, and
the $A$ and $B$ totals. The five $B$ normalization tests use the
five cyclic decompositions into two adjacent pairs and the remaining
singleton. Each pruning test excludes a strict linear inequality
only when its required sign is absent on every ray. Necessary
tests may retain jointly unrealizable tuples.

Each actual $A$ or $B$ profile has exactly 105 extremum slots. On
the $A$ side there are $\binom73$ occupied-gap sets with three
rotations, and on the $B$ side $\binom75$ sets with five rotations.
Every occupied-gap set and rotation produces exactly one maximum.
Partial $B$ masks can only lose slots as comparisons are added.
A profile with one pass in every pattern contributes at most 105.
For the other profiles, group by the exact $B$ extremum mask
and intersect the $B$ crossing masks over each group. This weakens
the crossing exclusion. Pair every resulting upper envelope with
every surviving $A$ profile. The checker reports its imposed
ceiling of 105 unless it finds an envelope exceeding that value.

## Reproduce

```bash
python3 notes/scripts/five-run-pooled-count/verify_certificate_k5.py
```

This generates the comparison header in a temporary directory and
runs the integer leaf checker using GCC. The header matched the
archive byte for byte. Use `--jobs N` to set verification parallelism.
Use `--rays-only` for the fast model, ray and polynomial checks.
The checker also reproduces the exact note 014 witness with
$N_{\rm fwd}=214$, $N_{\rm ext}=200$ and 190 simple CCW placements.

The two C stress programs give numerical evidence. The audited runs
found no violations in 400,000 evaluations of the compiled relaxation,
or in 240,000 evaluations each of the extended forward-return count
and its even-parity half. To rerun them from the repository root:

```bash
five_run_dir=notes/scripts/five-run-pooled-count
five_run_build=$(mktemp -d)
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$five_run_dir" python3 -c \
  'import sys; from pathlib import Path; from verify_certificate_k5 import compile_model; Path(sys.argv[1]).write_text(compile_model())' \
  "$five_run_build/k5_data.h"
gcc -O3 -I "$five_run_build" "$five_run_dir/stress_1575.c" -lm -o "$five_run_build/stress_1575"
gcc -O3 "$five_run_dir/stress_next_k5.c" -lm -o "$five_run_build/stress_next_k5"
"$five_run_build/stress_1575"
"$five_run_build/stress_next_k5"
```
