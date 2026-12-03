# Relay Handoff Map: Navigating the 55-Note Astra Archive (Windows B–F)

**Purpose.** Commit `5cfef79` archived 55 exploratory notes from Astra Windows B–F, all tagged `UNVERIFIED-DRAFT` in [FRONTIER.md](../FRONTIER.md) until independently audited. This map separates **active flagship chains** from **superseded stepping stones** so a fresh local session (GPT-6.2 Sol or Astra) can jump straight to the right files without burning context.

---

## Track A: Unconditional $O(n^{-2/3}(1+\log n)^3)$ (Audit & Formalization)

The [unique-cut lemma and its block corollary](054-unique-cut-formalization.md) are formalized in `Rwd.UniqueCut`. The two-thirds assembly still needs independent verification.

**Minimal reading order to audit the full claimed proof:**
1. [050-two-thirds-handoff.md](050-two-thirds-handoff.md) — final parameter optimization giving $p^*(n) \le C n^{-2/3}(1+\log n)^3$.
2. [049-two-thirds-bound.md](049-two-thirds-bound.md) — main assembly of the five-term estimate.
3. [005-cut-without-exposure.md](005-cut-without-exposure.md) — **core geometric gem**: exposure-free unique-cut lemma (at most 1 cut per orientation sign, no hull selection needed; generalizes [052-unique-first-return-cut.md](052-unique-first-return-cut.md)).
4. [004-cut-and-rank-audit.md](004-cut-and-rank-audit.md) — Astra's internal audit of sign, boundary-ray, and conditioning subtleties.
5. [037-sub-sqrt-n-audit.md](037-sub-sqrt-n-audit.md) — end-to-end assembly and parameter lemmas used by `049-two-thirds-bound.md`.
6. Supporting probabilistic/combinatorial lemmas:
   - [002-centered-bridge-persistence.md](002-centered-bridge-persistence.md) & [036-square-root-projection-persistence.md](036-square-root-projection-persistence.md) (building on [014-hybrid-projection-persistence.md](014-hybrid-projection-persistence.md)),
   - [025-range-retaining-triples.md](025-range-retaining-triples.md),
   - [001-alternating-endpoint-audit.md](001-alternating-endpoint-audit.md) (**important**: catches and repairs an empty-endpoint-word bug in Cases 2 & 4 of Theorem 1 of [016-heavy-core-suppression.md](../2026-12-02/016-heavy-core-suppression.md)).

**Superseded stepping stones (skip unless tracing history):**
- [012-first-return-heavy-core.md](012-first-return-heavy-core.md), [011-first-return-audit.md](011-first-return-audit.md), [032-seven-twelfths-bound.md](032-seven-twelfths-bound.md), [046-triple-budget-for-protected-pairs.md](046-triple-budget-for-protected-pairs.md).

**Audit & Lean hotspots:**
- Use `Rwd.UniqueCut` for the deterministic deletion count. Its proof uses finite-segment parity with a local cancellation at each vertex.
- Check every conditioning step and boundary-ray convention in `049-two-thirds-bound.md` and `037-sub-sqrt-n-audit.md`.
- **Next frontier past $2/3$**: [030-separated-return-cuts.md](030-separated-return-cuts.md) (product bound for separated first-return arcs), constrained by [015-joint-flank-obstruction.md](015-joint-flank-obstruction.md) (unseparated two-flank deletions can still co-occur at cost $1/n$).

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

The [noncentered opposite-tail $(1,1)$ case](055-opposite-tail-one-one-proof.md) is now `PROVED-INFORMAL` for sufficiently large $m$. The other individual-drop branches still need independent audits.

**Active headline results:**
- [039-three-descents-cubic-error.md](039-three-descents-cubic-error.md): uniform $p(s) \le \frac{2}{n-1} + O(n^{-3})$ (supersedes [040-three-descents-leading-constant.md](040-three-descents-leading-constant.md); sharpness in [041-three-descents-sparse-sharpness.md](041-three-descents-sparse-sharpness.md)).
- [021-one-one-angular-remainder.md](021-one-one-angular-remainder.md): exact $p(s) \le 2/(n-1)$ for all sufficiently large $m$ **except** possibly opposite secondary tail ranks $(1,1)$.
  - Dependency chain: [031-separated-secondary-gaps.md](031-separated-secondary-gaps.md) → [022-one-secondary-rank-cutoff.md](022-one-secondary-rank-cutoff.md) + [018-moving-singleton-defect.md](018-moving-singleton-defect.md) + [006-distinguished-slope-deficits.md](006-distinguished-slope-deficits.md) + [016-last-level-slope-test.md](016-last-level-slope-test.md) + [028-same-tail-support.md](028-same-tail-support.md) + [017-middle-sector-close-crossings.md](017-middle-sector-close-crossings.md) + [024-outside-slope-close-crossings.md](024-outside-slope-close-crossings.md) + [019-near-extremal-secondary-drift.md](019-near-extremal-secondary-drift.md) + [029-secondary-drift-scales.md](029-secondary-drift-scales.md).
- [003-centered-secondary-clusters.md](003-centered-secondary-clusters.md): exact $p(s) \le 2/(n-1)$ for $t_1 + t_2 \parallel u$ and $m \ge 10^5$ (no slope restriction).
- [035-sparse-short-rises-leading-constant.md](035-sparse-short-rises-leading-constant.md) (extending [033-short-rises-and-double-crossings.md](033-short-rises-and-double-crossings.md)): leading constant $2/(n-1)$ survives $q = o(m)$ arbitrary short rises.

**Obstructions pinpointing the exact remaining walls:**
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
