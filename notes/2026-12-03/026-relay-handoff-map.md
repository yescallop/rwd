# Relay Handoff Map: Navigating the 55-Note Astra Archive (Windows B–F)

**Purpose.** Commit `5cfef79` archived 55 exploratory notes from Astra Windows B–F, all tagged `UNVERIFIED-DRAFT` in [FRONTIER.md](../FRONTIER.md) until independently audited. This map separates **active flagship chains** from **superseded stepping stones** so a fresh local session (GPT-6.2 Sol or Astra) can jump straight to the right files without burning context.

---

## Track A: Unconditional $O(n^{-2/3}(1+\log n)^3)$ (Audit & Formalization)

The two-thirds bound is now FORMALIZED in [Rwd.TwoThirds](../../Rwd/TwoThirds.lean#L1069). Start with the [formalization report](../2026-12-04/008-two-thirds-formalization.md). The proof builds on the [exposure-free unique-cut lemma](054-unique-cut-formalization.md), [minimax Spitzer identity](057-minimax-spitzer-formalization.md), and [centered-bridge estimate](../2026-12-04/001-centered-bridge-formalization.md).

For the original derivation and proof history, read [050-two-thirds-handoff.md](050-two-thirds-handoff.md), [049-two-thirds-bound.md](049-two-thirds-bound.md), [005-cut-without-exposure.md](005-cut-without-exposure.md), [004-cut-and-rank-audit.md](004-cut-and-rank-audit.md), and [037-sub-sqrt-n-audit.md](037-sub-sqrt-n-audit.md). The [alternating endpoint audit](001-alternating-endpoint-audit.md) records the endpoint issue in the older heavy-core argument.

Beyond $2/3$, the [separated-return draft](030-separated-return-cuts.md) proposes a product bound when return arcs leave separating gaps. Test extensions against the [joint-flank obstruction](015-joint-flank-obstruction.md), where unseparated deletions can co-occur at cost $1/n$. A gain for separated returns alone leaves clustered returns and adjacent empty gaps to handle.

---

## Track B: Exact Depth-3 $p(s) \le 2/(n-1)$ Families (High-Value Audit → Lean)

Three clean, self-contained exact theorems worth auditing first for potential formalization:
1. **Tall rises ($> \delta_1 + \delta_2$), arbitrary directions**:
   - Start at [042-three-descents-tall-rises.md](042-three-descents-tall-rises.md), backed by [045-tilted-run-reversal.md](045-tilted-run-reversal.md) and [009-dominant-drop-run-reversal.md](009-dominant-drop-run-reversal.md) (with [047-two-occupied-gap-budget.md](047-two-occupied-gap-budget.md), [008-dominant-drop-one-empty.md](008-dominant-drop-one-empty.md), [007-dominant-drop-endpoint-equalities.md](007-dominant-drop-endpoint-equalities.md)).
   - **Read first alongside it**: [027-run-reversal-audit.md](027-run-reversal-audit.md) (notes 3 simple preimages on one residual cycle; check the averaging step carefully).
2. **Six variable drops at common width** ($3\times(1,-a_i)$, $3\times(-1,-b_i)$, $m\times(0,h_j)$):
   - Start at [034-six-variable-drops.md](034-six-variable-drops.md) (supersedes [044-three-strip-comparisons.md](044-three-strip-comparisons.md), [038-three-by-three-rays.md](038-three-by-three-rays.md), [018-horizontal-strip-ballot.md](../2026-12-02/018-horizontal-strip-ballot.md), [010-extreme-gap-budget.md](010-extreme-gap-budget.md), [048-two-sided-downward-runs.md](048-two-sided-downward-runs.md), [002-buffered-strip-ballot.md](../2026-12-02/002-buffered-strip-ballot.md), [025-strand-partner-switches.md](../2026-12-02/025-strand-partner-switches.md)).
   - Sharpness & barriers: [020-one-empty-sharpness.md](020-one-empty-sharpness.md), [051-unequal-width-slice-obstruction.md](051-unequal-width-slice-obstruction.md), [003-cap-occupation-obstruction.md](../2026-12-02/003-cap-occupation-obstruction.md).
3. **Three parallel descents under individual-drop threshold**:
   - [043-three-parallel-secondary-switches.md](043-three-parallel-secondary-switches.md).

---

## Track C: Depth-3 Individual-Drop ($> \max(\delta_1, \delta_2)$) & Short-Rise Frontier

The [unified individual-drop theorem](056-individual-drop-theorem.md) is
`PROVED-INFORMAL` for all slope regimes, including ties, when
$m\ge261{,}800{,}000{,}005{,}768$. It incorporates the
[noncentered opposite-tail $(1,1)$ proof](055-opposite-tail-one-one-proof.md)
and the other rank, centering, and parallel branches. The older proofs and
dependency chain are referenced in its audit table. The
[sparse-short-rise draft](035-sparse-short-rises-leading-constant.md) retains
the leading constant when $q=o(m)$ arbitrary short rises are allowed.
The [one-short-rise theorem](058-one-short-rise.md) is PROVED-INFORMAL.
It gives the exact bound for sufficiently large lists with two tall rises
in each outer slope tail and in several other rank regimes. The
[paired-cut proof](../2026-12-04/003-one-short-rise-one-one.md) also
settles opposite tall-rise ranks $(1,1),(1,2),(2,1),(1,3),(3,1)$ for
sufficiently large lists. The [two-short-rise theorem](../2026-12-04/004-two-short-rise-one-one.md)
settles opposite tall-rise ranks $(1,1)$ with two short rises for
sufficiently large lists, including parallel secondaries. Other
one-short-rise and two-short-rise rank regimes remain open.

**Obstructions to simpler counting arguments:**
- [013-four-same-sense-cuts.md](013-four-same-sense-cuts.md): at opposite tail ranks $(1,1)$, a single same-gap order can admit 4 same-sense cuts.
- [023-opposite-tail-drift-obstruction.md](023-opposite-tail-drift-obstruction.md): at opposite tail ranks $(1,1)$, two rare rises can span the entire transverse range.

---

## Track D: Already-Audited `PROVED-INFORMAL` Queue (Ready for Lean Anytime)

- Exact $n=8$ is now formalized in [Rwd.Eight](../../Rwd/Eight.lean). The [exact $n=9$ proof](../2026-12-02/011-exact-n9-exploration.md) of $p^*(9)=1/4$ remains in the Lean queue and can reuse the four-extremum and corner-rectangle lemmas.
- All-$n$ depth-3 bound $(12 + 4\ln 3)/(n-1)$: [006-depth-three-bounds-and-orbit-obstructions.md](../2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md).
- Depth-2 strictness for $n \ge 6$: [008-drift-windows-and-depth-two.md](../2026-12-02/008-drift-windows-and-depth-two.md).
- $\mathrm{GL}_2(\mathbb{R})$-invariant directional-variance bound: [002-directional-variance.md](../2026-12-01/002-directional-variance.md).

---

## Local Hygiene Checklist (Especially When Things Get Messy)

1. **Keep verified trunk sacred**: do not mix exploratory edits into `Rwd/`, `Rwd.lean`, or `paper/rwd.tex`. Every trunk commit must pass `python3 scripts/check.py` (all 4 gates: `--sync`, `--lean`, `--axioms`, `--paper`).
2. **Use git branches or clean commits before risky refactors**: if a formalization or proof audit starts sprawling, keep `main` green and commit exploration notes separately from Lean trunk commits.
3. **Never touch Mathlib toolchain/cache**: precompiled `.olean` caches are warm on `v4.37.0-rc1`; iterate with `lake -q build Rwd.<Module>` and finalize with `lake -q --wfail build`.
4. **Update `notes/FRONTIER.md` honestly**: only promote an `UNVERIFIED-DRAFT` note to `PROVED-INFORMAL` (or `FORMALIZED` / `BUG-FOUND`) after personally checking every step.
