# Settled: the exact probability for all planar step lists

**Lean-verified on 2026-12-11:** `Rwd.mainConjecture : Rwd.MainConjecture`.
For every `n ≥ 3`, `maxTreatProb n = 2 / ((n : ℝ) - 1)`.
No general-position, depth, or distinct-vector assumptions. The proof is exported
by `import Rwd` in a pruned 17-file (8,510-line) purely algebraic Lean library
retaining the four byte-for-byte audited core files, the 3,977-line ray-winding
and characteristic-2 Lie-bracket proof spine, and five compact maximizer-support
modules; see [initial settlement (`2341f69`)](2026-12-11/001-main-conjecture-positive-bracketing.md)
and [Phase 1 compact pruning](2026-12-11/002-phase1-compact-proof-pruning.md).
Phase 2 (`paper/rwd.tex`, `README.md`, `AGENTS.md`, and `scripts/check.py` synchronization)
is pending.

The frontier below is retained as the **historical state before settlement**
(its superseded partial-bound Lean modules are preserved in Git history at `2341f69`).
Its previously open cases are now covered by the general theorem.

---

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
| All-$n$ arbitrary-direction tall-rise & individual-drop depth-3 lists ($n\ge 3$) | Exact $p(s)\le2/(n-1)$ for arbitrary planar directions/weights whenever $\ell$ has $3$ negative steps $u,t_1,t_2$ and every other step $j$ satisfies $\ell(s_j) > \max(-\ell(s_{t_1}),-\ell(s_{t_2}))$ (strictly strengthening the certificate-free tall-rise case $\ell(s_j) > -(\ell(s_{t_1})+\ell(s_{t_2}))$) | [IndividualDrop](../Rwd/DepthThree/IndividualDrop.lean), [TallRises](../Rwd/DepthThree/TallRises.lean) |
| All-depth bounded-spread giant-step three-ray lists | Exact $p(s)\le2/(n-1)$ for all $n\ge N_0(R)$, every depth $3\le d\le n/3$, spread $\le R$, and every $\delta\in(0,1)$ | [AllDepth](../Rwd/GiantStep/AllDepth.lean), [PolylogBand](../Rwd/GiantStep/PolylogBand.lean) |
| Heavy-core, linear-$K$ conical-tail, and $K$-free $n^{1/3}(\ln n)^{2/3}$ three-cone / three-ray partitions | Exact $p(s)\le2/(n-1)$ under heavy robust-triple core, linear-$K$ conical tail, and lower-bound-free outlier-tolerant upper-bounded $n^{1/3}(\ln n)^{2/3}$ three-cone/three-ray bands | [ConicalTail](../Rwd/ConicalTail/GeneralConicalTailLinear.lean), [ThreeCone](../Rwd/ConicalTail/ThreeConeUpperBoundedLinear.lean), [Outlier](../Rwd/ConicalTail/ThreeConeOutlierLinear.lean), [ThreeRayPolyBand](../Rwd/ThreeRay/UpperBoundedPolyBand.lean) |
| All planar lists, arbitrary depth (JCT-free fiber & absorption toolkits) | Universal planar fiber dichotomy ($f_x\le n-2$; $=2$ if both extrema simple), sharp non-simple fiber ($f_x=n-2\implies g_x=n-1$), signed distance-$(m-1)$ zero-sum ($\sum I_{\mathbb{Z}}=0$), adjacency implication, near-max outer-stretch exclusion; plus marked-ray deletion-fiber, Plücker reciprocity, Whitney-parity cone-failure, and reflex-coverage conservation identities | [Rwd/Fiber/](../Rwd/Fiber/UniversalDichotomy.lean), [NonSimpleFiber](../Rwd/Fiber/NonSimpleFiber.lean), [SignedZeroSum](../Rwd/Fiber/SignedZeroSum.lean), [AdjacencyImplication](../Rwd/Fiber/AdjacencyImplication.lean), [NearMaxFiber](../Rwd/Fiber/NearMaxFiber.lean), [MarkedRayFiber](../Rwd/DepthThree/MarkedRayFiber.lean), [PluckerReciprocity](../Rwd/DepthThree/PluckerReciprocity.lean), [ConeFailFiber](../Rwd/DepthThree/ConeFailFiber.lean), [ReflexConservation](../Rwd/DepthThree/ReflexConservation.lean) |
| Planar / three-ray structural reductions (arbitrary weights & depths) | Exact adjacent-split bijection (`treatProb_le_of_sum_adjPairSubset`), cyclic minimum-step sandwich lemma (`not_isSimpleWalk_of_sandwich`), exact run-slot reduction, circle-arc Vandermonde reduction (`treatProb_le_of_circleArc_vandermonde`), and 1D `3H` triple-extremum locking | [AdjacentSplit](../Rwd/ThreeRay/AdjacentSplit.lean), [MinStepSandwich](../Rwd/ThreeRay/MinStepSandwich.lean), [RunSlot](../Rwd/ThreeRay/RunSlot.lean), [CircleArc](../Rwd/ThreeRay/CircleArc.lean), [XRay3H](../Rwd/ThreeRay/XRay3H.lean) |
| Planar sparse backtracking at a giant step | Under the metric and transverse nonzero-subsum conditions, $p(s) \le 2/N+2(t)_2/(N)_2-(t)_4/(N)_4$ for $N=n-1\ge4$ and $t$ retreats. At most one retreat gives the conjectured bound. | [GiantSeamBound](../Rwd/TwoThirds/GiantSeamBound.lean), [hypotheses](2026-12-10/005-wave4-seam-and-anchored-hall-audits.md) |
| Three rays with one dominant B step | Exact upper bound $2/(n-1)$ if each original A/C weight strictly exceeds the total of B weights other than a fixed B step. Includes arbitrary ray populations and ties; no second dominant step. | [OneDominantRay](../Rwd/ThreeRay/OneDominantRay.lean) |
| Planar random-location two-flank scan | Explicit finite exponential bound on simplicity for $n\ge10$ and $8m\le M=n-m$, counting width-qualified strict straddlers at $m$ designated centers, with the proven crowding correction. | [FlankScan](../Rwd/TwoThirds/FlankScan.lean), [full bound](2026-12-10/006-wave5-one-star-and-local-scans.md) |
| Planar closed-slab drift at a fixed closing segment | Closed-slab bound via exact negative-longitudinal-subset counts and tied-extremum rank bands. Nonnegative residual coordinates give $p(s)\le 2/(n-1)$ with transverse ties allowed. | [ClosedSlabDrift](../Rwd/TwoThirds/ClosedSlabDrift.lean), [scope](2026-12-10/007-wave6-closed-slab-three-window-and-barriers.md) |
| Width-free planar three-window scan | For $n\ge10$, $8m\le M=n-m$ and opposite strict longitudinal signs on the two classes, $p(s)\le\exp(-\tfrac32\sum_j r_js_j/M^2+[16+4(e^{3/2}-1)]m^2/M)$ using strict slope strata, no width test. | [ThreeWindowScan](../Rwd/TwoThirds/ThreeWindowScan.lean) |
| Planar quantile-width seam | Explicit one-polygon probability bound from longitudinal quantiles and retreat tails, with a geometric-series correction if every nonretreat has a lower width bound. No transverse genericity. | [QuantileSeam](../Rwd/TwoThirds/QuantileSeam.lean) |
| Width-free planar stopped scan | Full finite three-window bound at coefficient $3/2$ with actual stopped sampling and weighted crowding, not a global birthday correction. Size and depletion hypotheses apply; no formal unconditional rate improvement. | [StoppedWindowScan](../Rwd/TwoThirds/StoppedWindowScan.lean), [hypotheses](2026-12-10/008-wave7-stopped-scan-quantile-seam-and-audits.md) |
| Unconditional upper bound | $p^*(n)\le Cn^{-2/3}(1+\ln n)^2$ for all $n\ge3$ (improving $O(n^{-2/3}(1+\ln n)^3)$ via `ContractedChord` + `CenteredBridgeCube`) | [CenteredBridgeCube](../Rwd/TwoThirds/CenteredBridgeCube.lean), [ContractedChord](../Rwd/TwoThirds/ContractedChord.lean), [TwoThirds](../Rwd/TwoThirds/Main.lean#L1069) |

The upgraded [centered-bridge persistence theorem](../Rwd/TwoThirds/CenteredBridgeCube.lean)
(improving [CenteredBridge](../Rwd/TwoThirds/CenteredBridge.lean#L3940)) bounds adaptive-direction
persistence by $C(B_0,c_0,\gamma)(1+\ln K)^3/|G|$ for disjoint core sets $G,D$
satisfying the separation hypothesis and $|D|\ge c_0K$. Together with the triple-contracted
supporting-chord bound in [ContractedChord](../Rwd/TwoThirds/ContractedChord.lean), it drives
the verified $O(n^{-2/3}(1+\ln n)^2)$ bound.

## 2. Open Targets (Prioritized)

### 1. General arbitrary lists at depth three (Top Priority)

All three-ray depth-$\le 3$ lists ([Unbalanced](../Rwd/ThreeRay/Unbalanced.lean)),
all $(n-3)$-parallel lists ([ParallelUGeneral](../Rwd/DepthThree/ParallelUGeneral.lean)),
all arbitrary-direction tall-rise depth-3 lists ([TallRises](../Rwd/DepthThree/TallRises.lean)),
and all arbitrary-direction individual-drop depth-3 lists ([IndividualDrop](../Rwd/DepthThree/IndividualDrop.lean))
are now formally closed in Lean for all $n\ge 3$. The top open target
at depth three is therefore **general non-three-ray planar lists** with arbitrary
directions and unrestricted short rises.

**Reduction to depth two.** The [marked-ray audit](2026-12-04/025-marked-ray-absorption.md)
shows that all three rays in any minimum marking of a singleton list
are eligible and each absorption drops the depth to at most two.
Exact `__int128` counterexamples by $n = 10$ now refute **all** natural local weighted
averages on the marked union `MU`: per-marking average ([027](2026-12-04/027-pooled-marked-ray-absorption.md)),
union average and minimum-coefficient rule ([028](2026-12-04/028-marked-ray-union.md)),
`w_mult` (`15941/15984 = 0.9973` at $n=10$), `w_prod` (`0.9145`/`0.9488`),
`w_sqrt` (`0.9216`/`0.9514`), `w_int_prod` (`0.9981`/`0.8872`), and `MU`-internal
`w_int`/`w_mult_int` (`0.9541` at $n=10$;
[Wave 39B](2026-12-07/049-depth3-fulltc-wmult-disproof-and-wint.md),
[Wave 40B](2026-12-07/053-depth3-wint-disproof-and-oneshortrise-pivot.md)).
Only the existence of a single winning marked move ($\max_{r \in MU} \mathrm{FullTC}(r) \ge 1.176$
at $n=9$, $\ge 1.211$ at $n=10$) remains open; Lean-verified infrastructure includes
`MarkedRayFiber`, `PluckerReciprocity`, `ConeFailFiber`, and `ReflexConservation`
under `Rwd/DepthThree/`.
Singleton absorption over all eligible rays, all-pairs merging ($\mathrm{avg}_{\mathrm{all}} R_{xy} \ge 1$,
[Wave 9](2026-12-07/006-all-pairs-merging-and-sandwich-lemma.md), `Gated-B` 100% flow through $n=8$
in [Wave 14](2026-12-07/011-gated-b-n8-and-3h-psi-bounds.md)), and the combined
[absorption-or-same-ray-merge reduction](2026-12-04/019-conical-absorption-depth-three.md)
also remain open.

**Direct counting with three descents.** Both the tall-rise case ($R_y > \delta_1 + \delta_2$;
[TallRises](../Rwd/DepthThree/TallRises.lean)) and the strictly stronger individual-drop case
($R_y > \max(\delta_1, \delta_2)$; [IndividualDrop](../Rwd/DepthThree/IndividualDrop.lean))
are now Lean-verified for all $n \ge 3$.
Audited informal results cover sufficiently large lists under
[one short rise with two tall rises in each outer tail](2026-12-03/058-one-short-rise.md),
[one short rise at ranks $(1,1)$ or $(1,j),(j,1)$ for $j=2,3$](2026-12-04/003-one-short-rise-one-one.md), and
[two short rises at ranks $(1,1)$](2026-12-04/004-two-short-rise-one-one.md).
For all-$n$ arbitrary-direction `one_short_rise`, a massive six-pillar Lean 4 formalization attempt
(147 `OneShortRise*.lean` files / 371,916 lines; 3 of 6 pillars complete upstream, 3 partial across 5 tracks)
is archived outside the verified trunk in [2026-12-10 archive](2026-12-10/001-one-short-rise-formalization.md).
Because local near-slot case trees explode on tight $k = 5..8$ boundary configurations, future
progress beyond `IndividualDrop` should seek global invariants or automated LP/Farkas certificates.
The [common-width six-drop](2026-12-03/034-six-variable-drops.md) and
[leading-constant bound for sublinearly many short rises](2026-12-03/035-sparse-short-rises-leading-constant.md)
arguments remain drafts.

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
the exact bound remains open. The cleanest surviving all-depth mechanism is the
**Circle-Arc Vandermonde / Pure 1D `3H` reduction**
([CircleArc](../Rwd/ThreeRay/CircleArc.lean), [XRay3H](../Rwd/ThreeRay/XRay3H.lean),
[Wave 25](2026-12-07/023-circle-arc-3h-vandermonde.md)), where the purely 1D fixed-cyclic-order
bound $W_r^{3H}(\pi_A, \pi_B, \pi_C) \le \frac{(m-1)!}{(n_B-1)!(n_C-1)!}\binom{m-2}{r-1}$
has zero counterexamples across all shapes through $(4,4)$ and reduces the full arbitrary-weight
all-depth three-ray conjecture to proving at most a $1/r$ fraction of candidate words satisfy `3H`.
*(Note: the separated three-run bound $q_3(s) \le b_3$ beyond $b = 7a - 6$ also remains open for
$a \ge 5$, though the total conjecture bound for all $(3,a,b)$ is now proved.)*

### 3. Intermediate depth, non-three-ray giant steps, and the unconditional exponent

**Beyond three-ray giant steps.** The bounded-spread giant-step three-ray family
is now completely closed in Lean across all depths $3 \le d \le n/3$ and all
$\delta \in (0,1)$ ([AllDepth](../Rwd/GiantStep/AllDepth.lean)). The next step
is lifting giant-step closure to general non-three-ray / multi-scale planar
lists (plugging directly into [MainConjectureReduction](../Rwd/MainConjectureReduction.lean)),
rather than generating further incremental variations of bounded-ratio conical-tail
corollaries.

**Improve the two-thirds power.** [ContractedChord](../Rwd/TwoThirds/ContractedChord.lean)
and [CenteredBridgeCube](../Rwd/TwoThirds/CenteredBridgeCube.lean) now improve the unconditional
planar upper bound to $O(n^{-2/3}(1+\ln n)^2)$ by removing one log factor from the marked-chord
term (via range-retaining triple contraction) and one log factor from centered-bridge persistence
($L^4/|G| \to L^3/|G|$). Combining with `LowDepth.lean` and `HighDepth.lean` isolates the **sole
remaining open band** for any $o(n^{-2/3})$ bound as $n^{1/3}/L^2 < d < 4\sqrt{n\ln n}$ with
$B \le 3n^2 L$ ([Wave 55A](2026-12-08/005-twothirds-wave55a-depth-band-and-open-chain-refutation.md),
[Wave 57A](2026-12-08/011-twothirds-wave57a-exponent-wall-and-heavy-light-split.md)).
Seven reusable Lean-verified building blocks under `Rwd/TwoThirds/` (`ChordTrap`, `DyadicShellSplit`,
`UniversalBallot`, `LowerHullExclusion`, `CyclicShiftBridge`, `HalfPlaneDepth`, `WhitenedDrift`)
collapse Terms 4+5 to $O(L^6/n)$ and formalize exact unconditioned cyclic-shift equivalence for
`SupportingChord(j)`. Breaking the $-2/3$ polynomial exponent requires either a full-hull
contraction / interior-crossing mechanism (since single-pairing $2^{-U_{\mathrm{cw}}}$ caps at
$m^{-0.33\text{ to }-0.42}$; [Wave 53B](2026-12-07/076-twothirds-wave53b-reset-falsified-and-exponent-ceiling.md)),
an improved joint chord/empty-gap count (the [audited separator estimate](2026-12-04/020-separated-return-audit.md)
handles disjoint first-return witnesses), or turning the **exact Spitzer–CRP bijection**
([Track B](2026-12-06/002-spitzer-crp-and-depth-lower-bound.md)) with macroscopic bounding-edge
constraints into a global proof.

## 3. Known Barriers & Dead Ends

- **Wave 2 audited (informal, not Lean).** The [short-cloud count and
  conditional full-reserve Hall test](2026-12-10/003-wave2-audited-reductions.md)
  give a finite leading-coefficient criterion for a simultaneous marked loss,
  not a winning-move theorem. The same note records the independently audited
  global anchored hull-order bijection and the limitations of replacing true
  anchors by short displacements, or of testing only predetermined pairs.
  A separate finite 3H obstruction rules out transport preserving the
  A-labeled, C-unlabeled projection in the specified residual destination.

- **Three Wave 1 finite shortcuts.** Exact fixtures refute a per-skeleton 3H count
  and a tail-unrestricted splice injection, one-swap charging after locally
  cancelling orphan demand against capacity, and the short-rise Q3 implication
  when only the four Rn hits (not the Lg premise) are required.
  [Finite barriers](2026-12-10/002-wave1-finite-barriers.md).
  The corresponding global statements remain open.

- **General $O(\mathrm{polylog}(n)/(d^\alpha n))$ depth-decay.** Disproved for all
  $\alpha > 0$ by an explicit general-position depth-$\Theta(\sqrt{n})$ family
  achieving $p(s) \ge \frac{2e^{-2c^2}(1-o(1))}{n-1}$
  ([Track B disproof](2026-12-06/002-spitzer-crp-and-depth-lower-bound.md)).
- **Local-only Spitzer–CRP (`prev_next`).** Conditioning only on adjacent edges inside
  each hull cycle stalls at $\Theta(1/n)$ ($\gamma = 0$) on multiscale/giant-step lists;
  macroscopic bounding-edge constraints are required
  ([Track B2 diagnostic](2026-12-06/002-spitzer-crp-and-depth-lower-bound.md)).
- **Fiberwise depth-three charging.** A single downward orbit can
  exceed the target even at exact depth three. The excess can persist
  in every fixed-radius adjacent-transposition ball as $n$ grows.
  Fiberwise insertion and unweighted symmetric move graphs also have
  exact counterexamples. [Orbit obstructions](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md)
  · [Finite recheck](2026-12-03/053-frontier-cross-check.md)
- **Same-ray adjacent-split / Run-Slot fiber induction on three-ray lists.**
  Universal $\bar{R} \le T$ fails on $(d,2,2)$ ($d \ge 9$) and $(8,3,3)$; per-ray
  $\mathbb{E}[r_k] \le T_k$ fails on $(4,2,3)$ and $(5,2,2)$; minimum-weight-ray
  $\mathbb{E}[r_{k^*}] \le T_{k^*}$ fails on $(5,2,2)$; and the minimum-step Run-Slot
  inequality $\sum_\sigma \Phi(\sigma) \ge 0$ fails on $(d,2,2)$ for all $d \ge 8$
  ($\sum \Phi = (-2d^2 + 20d - 36)(d-1)! < 0$).
  [Wave 21](2026-12-07/019-rbar-counterexample-and-single-step-lean.md)
  · [Wave 24 disproof](2026-12-07/022-run-slot-disproof-and-circle-arc.md)
- **Overly strong three-ray counts.** The original forward-return
  orbit bound fails at $k=3,4,5$. Uniform allocation to cyclic root
  records and path switching within the isolated-ray stratum also
  fail. The extended forward-return relaxation remains open outside
  its proved region. [Transition audit](2026-12-04/014-forward-return-orbit-transitions.md)
  · [Rooting and switching](2026-12-04/018-literature-bridges.md#switching-and-cyclic-rooting-in-the-three-ray-model)
- **Prescribed absorption moves & all local weighted `MU` averages.** All eligible moves can decrease
  the normalized count on [populated rays at exact depth three](2026-12-04/019-conical-absorption-depth-three.md).
  Even with singleton rays, the unique [middle ray can lose](2026-12-04/023-singleton-deformation-loss.md)
  at $n=9,10$. The [per-marking average](2026-12-04/027-pooled-marked-ray-absorption.md),
  [union average and minimum-coefficient rule](2026-12-04/028-marked-ray-union.md),
  and all natural local weighted averages on `MU` (`w_mult`, `w_prod`, `w_sqrt`, `w_int`,
  `w_mult_int`, `w_int_prod`) are refuted by exact `__int128` counterexamples by $n=10$
  ([Wave 39B](2026-12-07/049-depth3-fulltc-wmult-disproof-and-wint.md)
  · [Wave 40B](2026-12-07/053-depth3-wint-disproof-and-oneshortrise-pivot.md)).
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
- **Single-pairing hull contraction & adversarial-$\mathcal{F}_{jL}$ $O(1)$-reset.**
  $K$ blocks at $d = 0$ force $\mathbb{E}[S_{\mathrm{prox}}^{\mathrm{oth}}((j+1)L)] = \Theta(2^{-L/2}\sqrt{\ln K}) \to \infty$,
  and any single fixed 2-step pairing captures only $\sim 1/3$ of hull vertices, capping
  $2^{-U_{\mathrm{cw}}}$ at $m^{-0.33\text{ to }-0.42} \gg m^{-2/3}$ and
  $(11/12)^{G_{\mathrm{zono}}^{(4)}}$ at $m^{-0.058\text{ to }-0.073}$
  ([Wave 53B](2026-12-07/076-twothirds-wave53b-reset-falsified-and-exponent-ceiling.md)).
- **Short-rise draft warnings & local case-tree scaling.** Review the archived examples before
  using unequal-width slices, cap-area flux, or uniform same-gap capacity
  ([Unequal widths](2026-12-03/051-unequal-width-slice-obstruction.md)
  · [Cap area](2026-12-02/003-cap-occupation-obstruction.md)
  · [Four same-sense cuts](2026-12-03/013-four-same-sense-cuts.md)
  · [Opposite-tail drift](2026-12-03/023-opposite-tail-drift-obstruction.md)),
  and note that hand-authored local near-slot casework for `one_short_rise` exceeded 370k Lean lines
  due to tight $k = 5..8$ boundary counterexamples
  ([2026-12-10 archive](2026-12-10/001-one-short-rise-formalization.md)).

## 4. Lean Formalization Queue

**Wave 7 (final overnight).** Verified the quantile seam and stronger stopped three-window probability bounds. The split-heavy interpolation and projection-changing 3H claims passed scoped independent mathematical audits. The six-cycle selected-face estimate and orientation-split H1 countermodel remain Stage 1. [Exact boundaries and remaining obligations](2026-12-10/008-wave7-stopped-scan-quantile-seam-and-audits.md).

**Wave 6.** The finite closed-slab drift and width-free three-window probability bounds are verified. Independent audits passed the five-cycle selected-face mass on its diffuse family and the depth-three angular-only obstruction. Exact open continuations are stopped exposure, stronger insertion constraints, and $H\ge6$, not the omitted-face containment shortcut. [Wave 6 evidence and remaining gaps](2026-12-10/007-wave6-closed-slab-three-window-and-barriers.md).

**Wave 5.** The all-run one-dominant three-ray theorem and the unconditioned two-flank scan are now fully formalized. Independent audits passed the width-free three-window and heterogeneous closed-slab drift estimates, without implying universal improvement. The five-cycle selected-face bound and signed angular cardinality obstruction are Stage 1 pending independent review. [Precise scopes and barriers](2026-12-10/006-wave5-one-star-and-local-scans.md).

**Wave 4.** The finite giant-seam bound is verified. The filtered Hall transfer and genuine four-face mass on the specified diffuse family passed independent mathematical audits, not formal verification. [Wave 4 scope](2026-12-10/005-wave4-seam-and-anchored-hall-audits.md).

**Wave 3 additions.** [ShortCloudNewton](../Rwd/DepthThree/ShortCloudNewton.lean)
and [HullCycleCuts](../Rwd/ThreeRay/HullCycleCuts.lean) verify the bounded
histogram and ordered-cycle kernels respectively, not their complete geometric
probability applications. The audited one-dominant three-ray theorem, general
two-sided scan and finite giant-seam bound are now formalization priorities.
[Exact scopes and remaining obligations](2026-12-10/004-wave3-integrated-kernels-and-audits.md).


1. **General depth-three closure (beyond individual-drop).**
   With both tall-rise ([TallRises](../Rwd/DepthThree/TallRises.lean)) and all-$n$ individual-drop
   ([IndividualDrop](../Rwd/DepthThree/IndividualDrop.lean)) now Lean-verified, pursue a structural
   global invariant (e.g., winning marked-ray move or all-pairs merging) or automated LP/Farkas
   certificates to handle unrestricted short rises without massive hand-authored case trees.
2. **Low-depth three-ray balanced closure ($4 \le d < 6000$).**
   Target balanced three-ray lists $(m, m, d)$ via the pure 1D `3H` / Circle-Arc Vandermonde
   reduction ([CircleArc](../Rwd/ThreeRay/CircleArc.lean), [XRay3H](../Rwd/ThreeRay/XRay3H.lean)).
3. **Breaking $n^{-2/3}$ unconditionally.**
   Attack the sole open band $n^{1/3}/L^2 < d < 4\sqrt{n\ln n}$ with $B \le 3n^2 L$ via
   full-hull contraction / interior crossings or the exact Spitzer–CRP bijection with macroscopic
   bounding edges.
4. **Exact $n=9$.** The [nine-chirotope note](2026-12-02/011-exact-n9-exploration.md)
   reports an independently checked C bound of $1/4$. Reuse the
   [Eight](../Rwd/Eight.lean) 4-extremum geometry for the Lean proof to raise
   the unconditional cutoff from $n \ge 9$ to $n \ge 10$.
5. **Reusable analytic & sharpening lemmas.**
   Formalize the [separated-return product](2026-12-04/020-separated-return-audit.md)
   (extending [UniqueCut](../Rwd/UniqueCut.lean)), the
   [sharper depth-three bound](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md)
   $(12+4\ln3)/(n-1)$, the [depth-two strictness theorem](2026-12-02/008-drift-windows-and-depth-two.md)
   for $n \ge 6$, and the [directional-variance estimate](2026-12-01/002-directional-variance.md)
   $p(s) \le 32 e^{-cK}$.
