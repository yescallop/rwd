# Problem-Statement Formalization Audits

Three independent audits of the Lean 4 problem statement and main conjecture ([Rwd/Basic.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Basic.lean), [Rwd/Conjecture.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Conjecture.lean), [Rwd/Equivalences.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Equivalences.lean), [Rwd/Symmetries.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Symmetries.lean)) against the informal problem in [README.md](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/README.md#L5-L13) and [paper/rwd.tex](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/paper/rwd.tex#L112-L512), performed on **2026-12-08** at revision `accf7ca`.

## Scope of the Audits

These reports concern the **problem statement at `accf7ca`**, not the later proofs of the bound or the classification of all maximizers. The individual reports are unchanged since `bec2ebe`. The findings and post-audit changes recorded below refer to those revisions. The informal wording and companion lemmas have since changed, so the original verdicts do **not** automatically transfer to this checkout.

For the current [formalization status](../README.md#formalization-status), see [the step lists and walks](../Rwd/Basic.lean), [the conjecture](../Rwd/Conjecture.lean), and [both proofs](../Rwd/MainLie/Main.lean). Run `python3 scripts/check.py` at the repository root. Its separate [Lean comparison](../scripts/Reference.lean) checks the walk, event, probability, geometric conditions and both results against a later reference that already includes the classification. The proof library does not import this test.

## Individual Reports

| Auditor | Report | Independent Checks Run | Verdict |
| :--- | :--- | :--- | :--- |
| **Claude Opus 5.5** | [AUDIT-OPUS55.md](AUDIT-OPUS55.md) | Compiled scratch `Audit.lean` (`#print axioms`, $n = 0$, `‖(3,4)‖ = 4`), exact Python distinct-value sampling ($n = 4, 5, 6, 8$), blueprint `\leanok` audit | **Sound & faithful** (no discrepancy affecting truth of `Rwd.MainConjecture`) |
| **Gemini 4 Carbon** | [AUDIT-4CARBON.md](AUDIT-4CARBON.md) | Phrase-by-phrase audit, boundary/type audit, `scripts/check.py --sync` (325 declarations, 99 Lean files) | **Sound & faithful** (zero exploitable loopholes for $n \ge 3$) |
| **GPT-6.2 Astra** | [AUDIT-62ASTRA.md](AUDIT-62ASTRA.md) | `lake -q --wfail build Rwd.Conjecture`, `#print axioms`, Lean checks of norm, $n = 0, 1$, 4-step crossing, distinct-value sampling ($n = 4$) | **Sound & faithful** (full README conjecture captured via companion lemmas) |

---

## Executive Consensus

**Unanimous 3/3 pass.** For every integer $n \ge 3$ in $\mathbb{R}^2$, `Rwd.Basic` and `Rwd.Conjecture` faithfully formalize the informal problem and conjecture with **zero exploitable Lean/Mathlib loopholes**:

- **Literal base definition**: `StepList.IsSimpleWalk` directly encodes the exact "home visited twice, every other path point once" preimage-cardinality rule in `ℕ∞` (`Set.encard`) on the continuous piecewise-affine walk (`StepList.walk`), and proves equivalence to injectivity on `[0, n)`, circle embeddings (`Topology.IsEmbedding`), disjoint half-open segments, and closed-segment intersections (`Rwd/Equivalences.lean`).
- **Complete conjecture equivalence**: Although `Rwd.MainConjecture` itself states only the optimal-value equation `∀ n, 3 ≤ n → maxTreatProb n = 2 / ((n : ℝ) - 1)`, `Rwd/Conjecture.lean` unconditionally proves `(conjecturedList n hn).treatProb = 2 / ((n : ℝ) - 1)`, attainment (`isGreatest_maxTreatProb`), and the equivalences `mainConjecture_iff_conjecturedList` and `mainConjecture_iff_forall_le`.
- **Clean Lean/Mathlib foundations**: Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), exact finite counting (`Nat.card` on `Equiv.Perm (Fin n)` with positive denominator `n!`), real subtraction in `2 / ((n : ℝ) - 1)`, and `Set.encard` avoiding `Nat.card = 0` on infinite preimages.

---

## Validity & Invariance Conditions

The original carry-over test was conditional: these verdicts remain valid on a later commit—**regardless of additions, refactors, or deletions in downstream proof modules** (e.g., `Rwd/DepthThree/`, `Rwd/ThreeRay/`, `Rwd/TwoThirds/`, `Rwd/ConicalTail/`, `Rwd/GiantStep/`, `Rwd/Fiber/`, `notes/`)—provided all four conditions below hold:

1. **Core formal statement files are unchanged** (or change only comments/proof bodies without altering definitions or theorem signatures):
   - Minimal statement kernel: [Rwd/Basic.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Basic.lean), [Rwd/Conjecture.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Conjecture.lean)
   - Companion equivalence chain imported by `Conjecture.lean`: [Rwd/Equivalences.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Equivalences.lean), [Rwd/Symmetries.lean](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/Rwd/Symmetries.lean)
2. **Informal problem & conjecture text is unchanged**:
   - [README.md](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/README.md#L5-L13) (*Informal Problem* & *Conjecture*) and Sections 1–4 of [paper/rwd.tex](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/paper/rwd.tex#L112-L512) (plus Table 1 if re-checking `\leanok` tags).
3. **Toolchain and Mathlib pins are unchanged**:
   - [lean-toolchain](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/lean-toolchain) and [lake-manifest.json](https://github.com/yescallop/rwd/blob/accf7ca57b84948de1395dbfddf0807b97aadfb6/lake-manifest.json) (ensuring identical semantics for `Set.encard`, `Nat.card`, `sSup`, `Equiv.Perm`, and `Prod.norm`).
4. **Standard-axiom, sorry-free verification holds**:
   - Any theorem proving, refuting, or reducing `Rwd.MainConjecture` passes `python3 scripts/check.py` (zero `sorry`, zero warnings, and only `[propext, Classical.choice, Quot.sound]` in `#print axioms`).

Quick check against the audited revision `accf7ca`:

```bash
git diff accf7ca -- Rwd/Basic.lean Rwd/Equivalences.lean Rwd/Symmetries.lean Rwd/Conjecture.lean lean-toolchain lake-manifest.json
```

If that diff is empty (and the informal statement in `README.md` / `paper/rwd.tex` §1–4 is unchanged and `scripts/check.py` passes), the formalization verdicts above carry over without re-auditing.

---

## Consolidated Findings Matrix

### 1. Interpretive & Modeling Choices (Informal Story $\to$ Lean)

Every auditor agreed that the informal story leaves a few choices implicit and that the formalization selects the intended reading—in the first three cases, the **only** reading consistent with the stated conjecture:

| Topic | Consensus Summary | Flagged By |
| :--- | :--- | :--- |
| **Uniform sampling by list entry (index)** | `treatProb` samples permutations of indices uniformly (`1/n!`), not uniformly over distinct remaining step *values*. Both Astra and Opus verified that distinct-value sampling changes $p(s^{(n)})$ away from $2/(n-1)$ (e.g., `13/18` vs. `2/3` at $n = 4$; `65/108` vs. `1/2` at $n = 5$; `355/648` vs. `2/5` at $n = 6$; `11923/23328` vs. `2/7` at $n = 8$). The elementary bridge from sequential draws without replacement to `Unif(S_n)` is informal. | Carbon (A4), Astra, Opus (F2) |
| **Home visited twice = departure + return** | Counting $t = 0$ and $t = n$ as the two visits makes simplicity a strict Jordan curve (forbidding self-tangencies while permitting same-direction collinear subdivisions). The alternative "figure-eight" reading (excluding departure as a visit) gives $p(s^{(n)}) = 0 \neq 2/(n-1)$, ruling it out. | Carbon (A6), Astra, Opus (F1) |
| **Closure as a hard input constraint** | "Should be back home" is baked into `StepList.sum_eq_zero`. Treating it as part of the treat condition gives the same maximum ($p^*(n) \ge 2/(n-1) > 0$), whereas omitting it allows open "lasso" walks to visit home twice and every other point once. | Carbon (A5), Astra, Opus (F3) |
| **Ambient space $\mathbb{R}^2$ & origin at home** | The README prose leaves the dimension implicit (fixed by 2D coordinates in the conjecture and `paper/rwd.tex` §1(a) / Remark 3.2). The problem degenerates in $\mathbb{R}^1$ ($p^* = 0$), $\mathbb{R}^{\ge 3}$ ($p^* = 1$), or curved surfaces like $S^2$ (non-commutative holonomy). Translating home to `(0, 0)` is WLOG. | Carbon (A1, A7), Astra, Opus (F4) |
| **Zero-dwell parametrization & speed** | `walk` uses unit time per step with no pauses, so `IsSimpleWalk` counts time-instant preimages (`encard`). Physical pauses would give `encard = ⊤`, though connected-component visit counts for pause-allowed positive-speed walks coincide with `IsSimpleWalk`. `isSimpleWalk_iff_reparam` covers abstract bijections on `[0, n]` without constructing physical variable-speed / Euclidean arclength maps. | Carbon (A3), Astra, Opus (F5) |

### 2. Technical & Boundary Details (No Impact on `MainConjecture`)

| Topic | Consensus Summary | Flagged By |
| :--- | :--- | :--- |
| **`Plane := ℝ × ℝ` has Mathlib's $\ell_\infty$ sup-norm** | All three auditors independently flagged that `‖(x, y)‖` on `Rwd.Plane` is $\max(\lvert x\rvert, \lvert y\rvert)$ (e.g., `‖(3, 4)‖ = 4`, `‖(1, 1)‖ = 1`), **not** the Euclidean $\ell_2$ norm. Core definitions never use `‖·‖`, `treatProb` is $\mathrm{GL}_2(\mathbb{R})$-invariant, and both norms induce the same topology—so `MainConjecture` is unaffected. However, calling `‖v‖` on `Plane` while meaning Euclidean length is a real future API hazard. | Carbon (A2), Astra, Opus (F6) |
| **Boundaries $n \in \{0, 1, 2\}$ & totalization** | `StepList 1` is empty so `maxTreatProb 1 = sSup ∅ = 0` is a Mathlib junk value (unattained); `StepList 0` has one empty list with `IsSimpleWalk = False` while `InjOn [0, 0)` is vacuously `True` (making `0 < n` sharp); at $n = 2$, `dihedralSubgroup 2` collapses to order `2` and adjacent/wrap-around closed-segment cases collide (making `3 ≤ n` sharp). Also `walk` clamps to `0` outside `[0, n)` (continuous at $t = n$ only via `sum_eq_zero`), `waypoint` clamps to `0` for `k ≥ n`, and `halfOpenSeg a a = {a}` (never hit under `s.nonzero`). | Carbon (D3, E1–E5), Astra, Opus (F7, F8, F11) |
| **Value vs. witness split in `MainConjecture`** | `MainConjecture` states only `maxTreatProb n = 2 / ((n : ℝ) - 1)`; equivalence to attainment by `conjecturedList` is proved separately in `mainConjecture_iff_conjecturedList` (neither `mainConjecture_iff_conjecturedList` nor `mainConjecture_iff_forall_le` is tagged in `paper/rwd.tex` / Table 1). | Carbon (D1), Astra, Opus (F7) |

### 3. Minor Documentation & Blueprint Scope Nits

| Topic | Consensus Summary | Flagged By |
| :--- | :--- | :--- |
| **Blueprint `\leanok` scope on remarks & Problem 2.7** | In `paper/rwd.tex`, Remark 2.4 (`\leanok`) leaves the variable-speed-to-bijection bridge informal; Remark 2.6 (`\leanok`) formalizes only the opposite-direction half (`not_isSimpleWalk_of_opposite_adj`), leaving the same-direction half informal; and open Problem 2.7 carries `\leanok` for definition + attainment (`maxTreatProb`, `isGreatest_maxTreatProb`) rather than solution. Also Proposition 2.5 `(i)↔(ii)↔(iii)` and Proposition 3.1 hold in Lean under weaker `n` hypotheses (`0 < n` / all `n`) than the paper's `n ≥ 3`. | Carbon (D2, D4), Opus (F10) |
| **Minor wording precision** | `paper/rwd.tex` §1(d) says same-direction consecutive steps *"preserve simplicity"* (more precisely, *"are compatible with simplicity"*); `Rwd/Basic.lean`'s docstring calls `maxTreatProb` a *"maximum"* without qualifying `n ≥ 3` (since `n = 1` is unattained). | Astra, Opus (F10) |

---

## Post-Audit Polish Applied

The non-blocking polish items surfaced across the three audits were subsequently applied on top of `accf7ca` **without modifying any definition body or theorem statement** in the `Rwd.MainConjecture` kernel (`Rwd/Basic.lean`, `Rwd/Conjecture.lean`):

1. **Docstrings in [Rwd/Basic.lean](https://github.com/yescallop/rwd/blob/bec2ebebbd3553db563de09657a6247380b29772/Rwd/Basic.lean)**: Documented that `Rwd.Plane := ℝ × ℝ` inherits Mathlib's $\ell_\infty$ sup-norm while core definitions are norm-free, and qualified `Rwd.maxTreatProb`'s docstring for $n \ge 3$ vs. `n = 1`.
2. **Same-direction collinear lemmas in [Rwd/Equivalences.lean](https://github.com/yescallop/rwd/blob/bec2ebebbd3553db563de09657a6247380b29772/Rwd/Equivalences.lean)**: Formalized `StepList.closedStepSeg_inter_of_pos_smul_adj` and `StepList.disjoint_halfOpenStepSeg_of_pos_smul_adj` so both halves of Remark 2.6 are Lean-verified.
3. **Clarifications in [README.md](https://github.com/yescallop/rwd/blob/bec2ebebbd3553db563de09657a6247380b29772/README.md) and [paper/rwd.tex](https://github.com/yescallop/rwd/blob/bec2ebebbd3553db563de09657a6247380b29772/paper/rwd.tex)**: Added a brief formalization note under the verbatim informal quote in `README.md`, linked `audits/README.md`, refined §1(d) (*"compatible with simplicity"*) and Remark 2.4's scope, and synchronized `mainConjecture_iff_forall_le`, `mainConjecture_iff_conjecturedList`, and the Remark 2.6 lemmas across `\lean{...}`, Table 1, and `README.md`.
