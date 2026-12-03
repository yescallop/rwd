# Relay Handoff Map: Navigating the 55-Note Astra Archive (Windows B–F)

**Purpose.** Commit `5cfef79` archived 55 exploratory notes from Astra Windows B–F, all tagged `UNVERIFIED-DRAFT` in [FRONTIER.md](FRONTIER.md) until independently audited. This map separates **active flagship chains** from **superseded stepping stones** so a fresh local session (GPT-6.2 Sol or Astra) can jump straight to the right files without burning context.

---

## Track A: Unconditional $O(n^{-2/3}(1+\log n)^3)$ (Audit & Formalization)

**Minimal reading order to audit the full claimed proof:**
1. [two-thirds-handoff.md](2026-12-03-two-thirds-handoff.md) — final parameter optimization giving $p^*(n) \le C n^{-2/3}(1+\log n)^3$.
2. [two-thirds-bound.md](2026-12-03-two-thirds-bound.md) — main assembly of the five-term estimate.
3. [cut-without-exposure.md](2026-12-03-cut-without-exposure.md) — **core geometric gem**: exposure-free unique-cut lemma (at most 1 cut per orientation sign, no hull selection needed; generalizes [unique-first-return-cut.md](2026-12-03-unique-first-return-cut.md)).
4. [cut-and-rank-audit.md](2026-12-03-cut-and-rank-audit.md) — Astra's internal audit of sign, boundary-ray, and conditioning subtleties.
5. [sub-sqrt-n-audit.md](2026-12-03-sub-sqrt-n-audit.md) — end-to-end assembly and parameter lemmas used by `two-thirds-bound.md`.
6. Supporting probabilistic/combinatorial lemmas:
   - [centered-bridge-persistence.md](2026-12-03-centered-bridge-persistence.md) & [square-root-projection-persistence.md](2026-12-03-square-root-projection-persistence.md) (building on [hybrid-projection-persistence.md](2026-12-03-hybrid-projection-persistence.md)),
   - [range-retaining-triples.md](2026-12-03-range-retaining-triples.md),
   - [alternating-endpoint-audit.md](2026-12-03-alternating-endpoint-audit.md) (**important**: catches and repairs an empty-endpoint-word bug in Cases 2 & 4 of Theorem 1 of [heavy-core-suppression.md](2026-12-02-heavy-core-suppression.md)).

**Superseded stepping stones (skip unless tracing history):**
- [first-return-heavy-core.md](2026-12-03-first-return-heavy-core.md), [first-return-audit.md](2026-12-03-first-return-audit.md), [seven-twelfths-bound.md](2026-12-03-seven-twelfths-bound.md), [triple-budget-for-protected-pairs.md](2026-12-03-triple-budget-for-protected-pairs.md).

**Audit & Lean hotspots:**
- Check whether the ray-parity argument in `cut-without-exposure.md` / `cut-and-rank-audit.md` is airtight *and* whether it can be replaced by a pure 1D-IVT / segment-intersection proof (avoiding Jordan Curve Theorem in Lean 4).
- Check every conditioning step and boundary-ray convention in `two-thirds-bound.md` and `sub-sqrt-n-audit.md`.
- **Next frontier past $2/3$**: [separated-return-cuts.md](2026-12-03-separated-return-cuts.md) (product bound for separated first-return arcs), constrained by [joint-flank-obstruction.md](2026-12-03-joint-flank-obstruction.md) (unseparated two-flank deletions can still co-occur at cost $1/n$).

---

## Track B: Exact Depth-3 $p(s) \le 2/(n-1)$ Families (High-Value Audit → Lean)

Three clean, self-contained exact theorems worth auditing first for potential formalization:
1. **Tall rises ($> \delta_1 + \delta_2$), arbitrary directions**:
   - Start at [three-descents-tall-rises.md](2026-12-03-three-descents-tall-rises.md), backed by [tilted-run-reversal.md](2026-12-03-tilted-run-reversal.md) and [dominant-drop-run-reversal.md](2026-12-03-dominant-drop-run-reversal.md) (with [two-occupied-gap-budget.md](2026-12-03-two-occupied-gap-budget.md), [dominant-drop-one-empty.md](2026-12-03-dominant-drop-one-empty.md), [dominant-drop-endpoint-equalities.md](2026-12-03-dominant-drop-endpoint-equalities.md)).
   - **Read first alongside it**: [run-reversal-audit.md](2026-12-03-run-reversal-audit.md) (notes 3 simple preimages on one residual cycle; check the averaging step carefully).
2. **Six variable drops at common width** ($3\times(1,-a_i)$, $3\times(-1,-b_i)$, $m\times(0,h_j)$):
   - Start at [six-variable-drops.md](2026-12-03-six-variable-drops.md) (supersedes [three-strip-comparisons.md](2026-12-03-three-strip-comparisons.md), [three-by-three-rays.md](2026-12-03-three-by-three-rays.md), [horizontal-strip-ballot.md](2026-12-02-horizontal-strip-ballot.md), [extreme-gap-budget.md](2026-12-03-extreme-gap-budget.md), [two-sided-downward-runs.md](2026-12-03-two-sided-downward-runs.md), [buffered-strip-ballot.md](2026-12-02-buffered-strip-ballot.md), [strand-partner-switches.md](2026-12-02-strand-partner-switches.md)).
   - Sharpness & barriers: [one-empty-sharpness.md](2026-12-03-one-empty-sharpness.md), [unequal-width-slice-obstruction.md](2026-12-03-unequal-width-slice-obstruction.md), [cap-occupation-obstruction.md](2026-12-02-cap-occupation-obstruction.md).
3. **Three parallel descents under individual-drop threshold**:
   - [three-parallel-secondary-switches.md](2026-12-03-three-parallel-secondary-switches.md).

---

## Track C: Depth-3 Individual-Drop ($> \max(\delta_1, \delta_2)$) & Short-Rise Frontier

**Active headline results:**
- [three-descents-cubic-error.md](2026-12-03-three-descents-cubic-error.md): uniform $p(s) \le \frac{2}{n-1} + O(n^{-3})$ (supersedes [three-descents-leading-constant.md](2026-12-03-three-descents-leading-constant.md); sharpness in [three-descents-sparse-sharpness.md](2026-12-03-three-descents-sparse-sharpness.md)).
- [one-one-angular-remainder.md](2026-12-03-one-one-angular-remainder.md): exact $p(s) \le 2/(n-1)$ for all sufficiently large $m$ **except** possibly opposite secondary tail ranks $(1,1)$.
  - Dependency chain: [separated-secondary-gaps.md](2026-12-03-separated-secondary-gaps.md) → [one-secondary-rank-cutoff.md](2026-12-03-one-secondary-rank-cutoff.md) + [moving-singleton-defect.md](2026-12-03-moving-singleton-defect.md) + [distinguished-slope-deficits.md](2026-12-03-distinguished-slope-deficits.md) + [last-level-slope-test.md](2026-12-03-last-level-slope-test.md) + [same-tail-support.md](2026-12-03-same-tail-support.md) + [middle-sector-close-crossings.md](2026-12-03-middle-sector-close-crossings.md) + [outside-slope-close-crossings.md](2026-12-03-outside-slope-close-crossings.md) + [near-extremal-secondary-drift.md](2026-12-03-near-extremal-secondary-drift.md) + [secondary-drift-scales.md](2026-12-03-secondary-drift-scales.md).
- [centered-secondary-clusters.md](2026-12-03-centered-secondary-clusters.md): exact $p(s) \le 2/(n-1)$ for $t_1 + t_2 \parallel u$ and $m \ge 10^5$ (no slope restriction).
- [sparse-short-rises-leading-constant.md](2026-12-03-sparse-short-rises-leading-constant.md) (extending [short-rises-and-double-crossings.md](2026-12-03-short-rises-and-double-crossings.md)): leading constant $2/(n-1)$ survives $q = o(m)$ arbitrary short rises.

**Obstructions pinpointing the exact remaining walls:**
- [four-same-sense-cuts.md](2026-12-03-four-same-sense-cuts.md): at opposite tail ranks $(1,1)$, a single same-gap order can admit 4 same-sense cuts.
- [opposite-tail-drift-obstruction.md](2026-12-03-opposite-tail-drift-obstruction.md): at opposite tail ranks $(1,1)$, two rare rises can span the entire transverse range.

---

## Track D: Already-Audited `PROVED-INFORMAL` Queue (Ready for Lean Anytime)

- `Rwd/Eight.lean` (`p*(8) = 2/7`) and `Rwd/Nine.lean` (`p*(9) = 1/4`): [exact-n8](2026-12-02-exact-n8-without-turning-number.md), [exact-n9](2026-12-02-exact-n9-exploration.md) (zero turning numbers, zero ray parity; an external `Rwd/Eight.lean` draft may already be incoming).
- All-$n$ depth-3 bound $(12 + 4\ln 3)/(n-1)$: [depth-three-bounds-and-orbit-obstructions.md](2026-12-02-depth-three-bounds-and-orbit-obstructions.md).
- Depth-2 strictness for $n \ge 6$: [drift-windows-and-depth-two.md](2026-12-02-drift-windows-and-depth-two.md).
- $\mathrm{GL}_2(\mathbb{R})$-invariant directional-variance bound: [directional-variance.md](2026-12-01-directional-variance.md).

---

## Local Hygiene Checklist (Especially When Things Get Messy)

1. **Keep verified trunk sacred**: do not mix exploratory edits into `Rwd/`, `Rwd.lean`, or `paper/rwd.tex`. Every trunk commit must pass `python3 scripts/check.py` (all 4 gates: `--sync`, `--lean`, `--axioms`, `--paper`).
2. **Use git branches or clean commits before risky refactors**: if a formalization or proof audit starts sprawling, keep `main` green and commit exploration notes separately from Lean trunk commits.
3. **Never touch Mathlib toolchain/cache**: precompiled `.olean` caches are warm on `v4.37.0-rc1`; iterate with `lake -q build Rwd.<Module>` and finalize with `lake -q --wfail build`.
4. **Update `notes/FRONTIER.md` honestly**: only promote an `UNVERIFIED-DRAFT` note to `PROVED-INFORMAL` (or `FORMALIZED` / `BUG-FOUND`) after personally checking every step.
