# Research Frontier

`Rwd.MainConjecture` asks whether $p^*(n)=2/(n-1)$ for every $n\ge3$.
The Lean reduction leaves $n\ge9$ and exact closed Tukey depth
$3\le d\le\lfloor4\sqrt{n\ln n}\rfloor$ on $x$-separated general-position
step lists avoiding heavy-core, linear-$K$ conical-tail, and $K$-free
$n^{1/3}(\ln n)^{2/3}$ three-cone obstructions.
[Verified reduction](../Rwd/MainConjectureReduction.lean)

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
| All depth-$\le 3$ three-ray lists | Exact $p(s)\le2/(n-1)$ for every $(n_A,n_B,n_C)$ with $\min(n_A,n_B,n_C)\le 3$ on arbitrary rays (including ties); separated three-run bound for $3\le a\le b\le 7a-6$ | [All depth-3](../Rwd/ThreeRay/Unbalanced.lean), [synthesis](../Rwd/ThreeRay/Synthesis.lean), [separated bound](../Rwd/ThreeRay/Bound.lean#L619) |
| General-$k$ unbalanced & dominant-pair three-ray lists | Exact $p(s)\le2/(n-1)$ for $4k^2\min(n_B,n_C)\le\max(n_B,n_C)$ ($k\ge3$), triple-rich $\frac{162}{65}n(n-1)\ln n\le n_A n_B n_C$, dominant-pair, multi-tiny-$C$, and two-cone dominant-pair lists | [General-$k$](../Rwd/ThreeRay/GeneralKPoly.lean), [synthesis](../Rwd/ThreeRay/Synthesis.lean), [cone dominant-pair](../Rwd/ThreeRay/ConeDominantPair.lean) |
| All $(n-3)$-parallel lists ($n\ge 4$) | Exact $p(s)\le2/(n-1)$ for $n-3$ positive steps on one ray and $3$ arbitrary planar vectors | [ParallelUGeneral](../Rwd/DepthThree/ParallelUGeneral.lean) |
| All-depth bounded-spread giant-step three-ray lists | Exact $p(s)\le2/(n-1)$ for all $n\ge N_0(R)$, every depth $3\le d\le n/3$, spread $\le R$, and every $\delta\in(0,1)$ | [AllDepth](../Rwd/GiantStep/AllDepth.lean), [PolylogBand](../Rwd/GiantStep/PolylogBand.lean) |
| Heavy-core, linear-$K$ conical-tail, and $K$-free $n^{1/3}(\ln n)^{2/3}$ three-cone / three-ray partitions | Exact $p(s)\le2/(n-1)$ under heavy robust-triple core, linear-$K$ conical tail, and lower-bound-free outlier-tolerant upper-bounded $n^{1/3}(\ln n)^{2/3}$ three-cone/three-ray bands | [ConicalTail](../Rwd/ConicalTail/GeneralConicalTailLinear.lean), [ThreeCone](../Rwd/ConicalTail/ThreeConeUpperBoundedLinear.lean), [Outlier](../Rwd/ConicalTail/ThreeConeOutlierLinear.lean), [ThreeRayPolyBand](../Rwd/ThreeRay/UpperBoundedPolyBand.lean) |
| Unconditional upper bound | $p^*(n)\le Cn^{-2/3}(1+\ln n)^3$ for all $n\ge3$ | [TwoThirds](../Rwd/TwoThirds/Main.lean#L1069) |

The [centered-bridge persistence theorem](../Rwd/TwoThirds/CenteredBridge.lean#L3940)
bounds adaptive-direction persistence by
$C(B_0,c_0,\gamma)(1+\ln K)^4/|G|$ for disjoint core sets $G,D$
satisfying the separation hypothesis and $|D|\ge c_0K$. It is one
input to the verified two-thirds bound.

## 2. Open Targets (Prioritized)

### 1. General arbitrary lists at depth three (Top Priority)

All three-ray depth-$\le 3$ lists ([Unbalanced](../Rwd/ThreeRay/Unbalanced.lean))
and all $(n-3)$-parallel lists ([ParallelUGeneral](../Rwd/DepthThree/ParallelUGeneral.lean))
are now formally closed in Lean without finite certificates. The top open target
at depth three is therefore **general non-three-ray planar lists** with arbitrary
directions and unrestricted short rises.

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

### 2. Low constant depth $4 \le d \ll n^{1/3}$ on three-ray lists (Top Priority)

Depth-$\le 3$ three-ray lists are now 100% closed in Lean, as are unbalanced
populations $4d_{\min}^2 d_{\mathrm{mid}} \le d_{\max}$, triple-rich lists
($\frac{162}{65}n(n-1)\ln n \le n_A n_B n_C$ or `RangeRetaining`, covering
balanced lists for $d_{\min} \ge 6000$), high depth $d_{\min} \ge 4\sqrt{n\ln n}$,
upper-bounded lists with $d_{\min} \gtrsim C(R)n^{1/3}(\ln n)^{2/3}$, and
all-depth bounded-spread giant-step three-ray lists.

**Open.** Even on equal-weight or general-weight balanced three-ray lists
$(m, m, d)$ with low constant depth $4 \le d < 6000$ (and general-weight
three-ray lists below $n^{1/3}(\ln n)^{2/3}$ without $4d_{\min}^2 d_{\mathrm{mid}} \le d_{\max}$),
the exact bound remains open. Closing arbitrary-weight three-ray lists for
$d = 4$ (and all constant $4 \le d < 6000$) is the cleanest laboratory for an
all-depth mechanism. *(Note: the separated three-run bound $q_3(s) \le b_3$ beyond
$b = 7a - 6$ also remains open for $a \ge 5$, though the total conjecture bound
for all $(3,a,b)$ is now proved.)*

### 3. Intermediate depth, non-three-ray giant steps, and the unconditional exponent

**Beyond three-ray giant steps.** The bounded-spread giant-step three-ray family
is now completely closed in Lean across all depths $3 \le d \le n/3$ and all
$\delta \in (0,1)$ ([AllDepth](../Rwd/GiantStep/AllDepth.lean)). The next step
is lifting giant-step closure to general non-three-ray / multi-scale planar
lists (plugging directly into [MainConjectureReduction](../Rwd/MainConjectureReduction.lean)),
rather than generating further incremental variations of bounded-ratio conical-tail
corollaries.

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

1. **Audited depth-three individual-drop & short-rise theorems.**
   Formalize the audited [individual-drop theorem](2026-12-03/056-individual-drop-theorem.md)
   and the [one/two-short-rise extensions](2026-12-04/004-two-short-rise-one-one.md)
   under `Rwd/DepthThree/`, alongside auditing the tall-rise draft
   ([042-three-descents-tall-rises.md](2026-12-03/042-three-descents-tall-rises.md))
   to advance general depth $d = 3$ beyond three-ray and $(n-3)$-parallel lists.
2. **Low-depth three-ray balanced closure ($4 \le d < 6000$).**
   Target balanced three-ray lists $(m, m, d)$ at $d = 4$ and general constant $d$
   (e.g., via ballot/hypergeometric or crossing-charge methods) under `Rwd/ThreeRay/`.
3. **Exact $n=9$.** The [nine-chirotope note](2026-12-02/011-exact-n9-exploration.md)
   reports an independently checked C bound of $1/4$. Reuse the
   [Eight](../Rwd/Eight.lean) 4-extremum geometry for the Lean proof to raise
   the unconditional cutoff from $n \ge 9$ to $n \ge 10$.
4. **Reusable analytic & sharpening lemmas.**
   Formalize the [separated-return product](2026-12-04/020-separated-return-audit.md)
   (extending [UniqueCut](../Rwd/UniqueCut.lean)), the
   [sharper depth-three bound](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md)
   $(12+4\ln3)/(n-1)$, the [depth-two strictness theorem](2026-12-02/008-drift-windows-and-depth-two.md)
   for $n \ge 6$, and the [directional-variance estimate](2026-12-01/002-directional-variance.md)
   $p(s) \le 32 e^{-cK}$.
