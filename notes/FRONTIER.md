# Research Frontier

`Rwd.MainConjecture` asks whether $p^*(n)=2/(n-1)$ for every $n\ge3$.
The Lean reduction leaves $n\ge9$ and closed Tukey depth
$3\le d\le\lfloor4\sqrt{n\ln n}\rfloor$.
[Verified reduction](../Rwd/Eight.lean#L13671)

This page tracks established bounds, the next proof obligations, and
obstructions that affect current work. See the [dated logs](README.md#research-logs)
for chronology and the [relay map](2026-12-03/026-relay-handoff-map.md) for
older proof dependencies. Claims in the 55-note Astra archive from
`5cfef79` have draft status until a later audit or Lean result establishes
their scope.

## 1. Current Verified Frontier

| Regime | Lean-verified result | Source |
| --- | --- | --- |
| All $n\ge3$ | $p^*(n)\ge2/(n-1)$, with an open family attaining $2/(n-1)$ | [Lower bound](../Rwd/Conjecture.lean#L436), [open half-plane family](../Rwd/HalfPlane.lean#L732) |
| $3\le n\le8$ | $p^*(n)=2/(n-1)$ | [SmallCases](../Rwd/SmallCases.lean), [Seven](../Rwd/Seven.lean#L2545), [Eight](../Rwd/Eight.lean#L13640) |
| Closed depth at most two | $p(s)\le2/(n-1)$ | [DepthTwo](../Rwd/DepthTwo.lean#L3849) |
| Closed depth $d\ge4\sqrt{n\ln n}$ | $p(s)\le2/(n-1)$ for $n\ge4$ | [HighDepth](../Rwd/HighDepth.lean#L1718) |
| Closed depth at most $d$ | $p(s)\le(2d+4dH_{n-2})/(n-1)$ for $d\ge1$. Also $p(s)\le2F(d)/(n-1)$ for $d\ge3$, where $F(d)=d(3+\ln(d(d-1)))$. | [LowDepth](../Rwd/LowDepth.lean#L5618), [fixed-depth bound](../Rwd/LowDepth.lean#L9472) |
| Triple-rich lists, $n\ge24$, depth at most $d$, $d\ge3$ | $p(s)\le2/(n-1)$ when the strict enclosing-triple count $B$ satisfies $B/((n-1)(n-2))\ge20\ln(12F(d))$ | [RangeRetaining](../Rwd/RangeRetaining.lean#L1982) |
| Three rays, populations $(3,a,b)$, $3\le a\le b$ | Exact upper bound for $b\le7a-2$. On normalized lists the separated three-run bound also holds for $b\le7a-6$. Both include tied lengths. | [Total bound](../Rwd/ThreeRay/Bound.lean#L748), [separated bound](../Rwd/ThreeRay/Bound.lean#L619) |
| Unconditional upper bound | $p^*(n)\le Cn^{-2/3}(1+\ln n)^3$ for all $n\ge3$ | [TwoThirds](../Rwd/TwoThirds/Main.lean#L1069) |

The [centered-bridge persistence theorem](../Rwd/TwoThirds/CenteredBridge.lean#L3940)
bounds adaptive-direction persistence by
$C(B_0,c_0,\gamma)(1+\ln K)^4/|G|$ for disjoint core sets $G,D$
satisfying the separation hypothesis and $|D|\ge c_0K$. It is one
input to the verified two-thirds bound.

## 2. Open Targets (Prioritized)

### Three-ray lists at depth three

**Proved informally.** Both the total bound $p(s)\le2/(n-1)$ and
the separated bound $q_3(s)\le b_3=2(m-3)/(m(m-1))$, where $m=a+b$,
hold for the entire $(3,3,b)$ and $(3,4,b)$ families, including ties.
The proofs use the [eleven-step certificate](2026-12-04/012-eleven-step-pooled-count.md)
and the [four-run certificate](2026-12-04/024-four-run-count-certificate.md),
respectively.

The [three-run Lean handoff](2026-12-05/001-three-three-ray-formalization.md)
is archived in exploration. Its local build was stopped during certificate
evaluation after an overlong, memory-intensive verification attempt.

The [all-population giant-$C$ result](2026-12-04/030-giant-c-and-circle-count.md)
gives both bounds for every $(3,a,b)$ list with
$\max C>1-\max(\min A,\min B)$ after normalizing the three ray totals.
It also gives a circle-count proof of the two-label orbit bound.

**Open.** For $a\ge5$, the total bound remains open beyond $b=7a-2$,
and the separated bound beyond $b=7a-6$. Proving $M_k\le4$ for all
$k\ge5$ on reduced populations $(3,k,k+2)$ would close both ranges.
Here $M_k$ is the pooled mean number of simple placements over the
residual orders with isolated $B$ steps. The [marked-word collapse](2026-12-04/013-pooled-count-beyond-three-runs.md)
transfers this mean to pairs of interior gaps on the larger ray,
which is all the [compensation argument](2026-12-04/010-compensated-three-run-count.md)
needs. The first unresolved reduced count is $M_5$ on $(3,5,7)$. The
[five-run audit](2026-12-04/026-five-run-pooled-count.md) certifies a
descending fixed cyclic-order cone with $c_0>1/2$ and verifies that the
unrestricted $M_5$ bound would settle all $(3,5,b)$ lists. Other cyclic orders and the
general no-giant regime remain open.
For an all-$k$ proof, the
[extended forward-return count](2026-12-04/017-four-run-homotopy-and-branching.md)
has only two types of possible positive jumps in the total count.
The [two-large-$B$ audit](2026-12-04/029-all-k-return-drops.md) gives
an exact cumulative formula and pays for all jumps when the small
$B$ tail is shorter than every $C$ step and $b_1+b_2$ is shorter
than every three-step $C$ interval. The general charging bound remains
open.

The [forward-only crossing count](2026-12-04/030-giant-c-and-circle-count.md)
gives another sufficient orbit bound. It has an analytic proof with
two labels on one ray, and remains open for unrestricted three-label
orbits.

### Arbitrary lists at depth three

**Reduction to depth two.** The [marked-ray audit](2026-12-04/025-marked-ray-absorption.md)
shows that all three rays in any minimum marking of a singleton list
are eligible and each absorption drops the depth to at most two.
The endpoint identity gives the exact bound when any marked step is
sufficiently short relative to its target, including outer steps.
The two [middle-ray counterexamples](2026-12-04/023-singleton-deformation-loss.md)
leave open whether some marked choice always preserves or increases
$(n-1)p(s)$. The [pooled counterexamples](2026-12-04/027-pooled-marked-ray-absorption.md)
rule out averaging the three moves within every minimum marking at
$n=9,10$. The [union audit](2026-12-04/028-marked-ray-union.md)
also refutes averaging over distinct marked rays and selecting the ray
with the smallest sum of absorption coefficients. The multiplicity-weighted
average and existence of a winning marked move remain open.
Singleton absorption over all eligible rays and the combined
[absorption-or-same-ray-merge reduction](2026-12-04/019-conical-absorption-depth-three.md)
also remain open.

**Direct counting with three descents.** Audited results cover
sufficiently large lists under the [individual-drop hypothesis](2026-12-03/056-individual-drop-theorem.md),
[one short rise with two tall rises in each outer tail](2026-12-03/058-one-short-rise.md),
[one short rise at ranks $(1,1)$ or $(1,j),(j,1)$ for $j=2,3$](2026-12-04/003-one-short-rise-one-one.md), and
[two short rises at ranks $(1,1)$](2026-12-04/004-two-short-rise-one-one.md).
The remaining targets are smaller lengths under these hypotheses and
unrestricted short rises. The [tall-rise](2026-12-03/042-three-descents-tall-rises.md)
and [common-width six-drop](2026-12-03/034-six-variable-drops.md)
arguments remain drafts, as does the
[leading-constant bound for sublinearly many short rises](2026-12-03/035-sparse-short-rises-leading-constant.md). The [run-reversal audit](2026-12-03/027-run-reversal-audit.md)
identifies a fiber whose surplus needs an averaged count.

### Intermediate depth and the unconditional exponent

**Exact bounds at critical depth.** The audited
[equal-step one-giant family](2026-12-04/022-three-ray-giant-step-joint-count.md)
satisfies the exact bound for the full parameter range $0<\delta<1$
when $d\asymp\sqrt n$ and $n$ is sufficiently large. The proof handles
small steps immediately following a $C$-step and then counts the
possible slots for the giant step. Extend that count to unequal
lengths, multiple giant steps, or nonparallel families beyond the
already [covered cone-dominated cases](2026-12-04/002-triple-sparse-structure.md).
That note also supplies a gap-capture estimate for diffuse flanks.

**Improve the two-thirds power.** With $L=1+\ln n$ and core size $k$,
the marked-chord and adjacent-empty-gap terms in the
[verified assembly](2026-12-04/008-two-thirds-formalization.md)
are $L^2/k$ and $(k/n)^2L^5$. Improving the flagged-flank term alone
leaves this balance. A power gain needs a sharper bound on the chord
or empty-gap contribution, or a count that treats them jointly. The
[audited separator estimate](2026-12-04/020-separated-return-audit.md)
gives a product bound for disjoint first-return witnesses. The remaining
count must also control clustered, overlapping, or long witnesses.
The [literature audit](2026-12-04/018-literature-bridges.md) gives an
additional product bound for fixed arcs with a common ordering of
their projected labels.

## 3. Known Barriers & Dead Ends

- **Fiberwise depth-three charging.** A single downward orbit can
  exceed the target even at exact depth three. The excess can persist
  in every fixed-radius adjacent-transposition ball as $n$ grows.
  Fiberwise insertion and unweighted symmetric move graphs also have
  exact counterexamples. [Orbit obstructions](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md)
  · [Finite recheck](2026-12-03/053-frontier-cross-check.md)
- **Overly strong three-ray counts.** The original forward-return
  orbit bound fails at $k=3,4,5$. Uniform allocation to cyclic root
  records and path switching within the isolated-ray stratum also
  fail. The extended forward-return relaxation remains open outside
  its proved region. [Transition audit](2026-12-04/014-forward-return-orbit-transitions.md)
  · [Rooting and switching](2026-12-04/018-literature-bridges.md#switching-and-cyclic-rooting-in-the-three-ray-model)
- **Prescribed absorption moves.** All eligible moves can decrease the
  normalized count on [populated rays at exact depth three](2026-12-04/019-conical-absorption-depth-three.md).
  Even with singleton rays, the unique [middle ray can lose](2026-12-04/023-singleton-deformation-loss.md)
  at $n=9,10$. The [per-marking average can also lose](2026-12-04/027-pooled-marked-ray-absorption.md)
  at both lengths even when that marking contains a winning ray. The
  [union average and minimum-coefficient rule can also lose](2026-12-04/028-marked-ray-union.md).
- **Local and hull-only tests at $d\asymp\sqrt n$.** After deleting
  one giant step, the [multiscale list](../paper/rwd.tex#L1740)
  has an almost always simple open chain when $d=o(\sqrt n)$.
  Combining bounded windows and turning, a marked supporting chord,
  or even several supporting edges can still leave too many candidates
  at critical depth. [Local tests](2026-12-01/001-barriers-and-finite-exploration.md)
  · [Single chord](2026-12-02/007-disjoint-triples-and-supporting-chords.md)
  · [Chord and bad triples](2026-12-02/020-marked-maximum-gap-swap.md)
  · [Three supporting edges](2026-12-02/026-three-supporting-edges.md)
- **Separating two returns.** A restricted subevent of probability
  $\Theta(1/n)$ has exactly two cone-test cuts, adjacent and with
  overlapping long return arcs. Thus averaging their separated gap
  product over candidate pairs can give zero. The obstruction has
  bounded macroscopic flanks, leaving rank-dependent aggregate
  estimates open. [Audited obstruction](2026-12-04/020-separated-return-audit.md#3-an-obstruction-to-universal-averaging-of-cone-test-cuts)
- **Projection and peeling limits.** The isolated one-dimensional
  marked-seam bound $(u-1)/(k-1)$ is attained. Sparse seam graphs
  can still have a dominant hub. Leverage or drift peeling can leave
  every spanning remainder difficult in the multiscale and
  strip-collapse examples. [Sharp seam count](2026-12-02/020-marked-maximum-gap-swap.md)
  · [Sparse seams](2026-12-02/024-sparse-seams-at-an-extremum.md)
  · [Drift](2026-12-02/008-drift-windows-and-depth-two.md)
  · [Strip collapse](2026-12-02/019-lacunary-crossings.md)
- **Short-rise draft warnings.** Review the archived examples before
  using unequal-width slices, cap-area flux, or uniform same-gap
  capacity. [Unequal widths](2026-12-03/051-unequal-width-slice-obstruction.md)
  · [Cap area](2026-12-02/003-cap-occupation-obstruction.md)
  · [Four same-sense cuts](2026-12-03/013-four-same-sense-cuts.md)
  · [Opposite-tail drift](2026-12-03/023-opposite-tail-drift-obstruction.md)

## 4. Lean Formalization Queue

1. **Three-ray collapse and certificates.** Formalize the shared
   collinear word-collapse and compensation layer first. Then verify
   the $(3,3,5)$ and $(3,4,6)$ certificates in the kernel to obtain
   both all-$b$ theorems. The verifiers use different finite proof
   formats. Coordinate the definitions with
   [ThreeRay/Bound](../Rwd/ThreeRay/Bound.lean).
   [Three-run handoff](2026-12-04/012-eleven-step-pooled-count.md)
   · [Four-run handoff](2026-12-04/024-four-run-count-certificate.md)
2. **Exact $n=9$.** The [nine-chirotope note](2026-12-02/011-exact-n9-exploration.md)
   reports an independently checked C bound of $1/4$. Recover or
   regenerate the finite checker for replay, and reuse the
   [Eight](../Rwd/Eight.lean) geometry for the Lean proof. The
   nine-step certificate would raise the verified cutoff by one.
3. **Reusable analytic lemmas.** The
   [separated-return product](2026-12-04/020-separated-return-audit.md)
   extends [UniqueCut](../Rwd/UniqueCut.lean) with a finite separator
   count. For the [giant-step bound](2026-12-04/022-three-ray-giant-step-joint-count.md),
   start with the affine crossing dichotomy and exact occupancy
   identities. These are useful components for extending their
   respective methods.
4. **Other proved informal results.** The
   [sharper depth-three bound](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md)
   is $(12+4\ln3)/(n-1)$. The
   [depth-two strictness theorem](2026-12-02/008-drift-windows-and-depth-two.md)
   gives an explicit gap for $n\ge6$. The
   [directional-variance estimate](2026-12-01/002-directional-variance.md)
   gives $p(s)\le32e^{-cK}$ for spanning lists with effective
   leverage parameter $K$.
