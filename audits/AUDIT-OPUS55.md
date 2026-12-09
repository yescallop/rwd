# Audit: Formal Problem Statement & Main Conjecture vs. the Informal Problem

**Auditor:** Claude Opus 5.5
**Date:** 2026-12-08
**Revision:** `accf7ca`
**Scope:** `Rwd/Basic.lean`, `Rwd/Conjecture.lean`, `Rwd/Equivalences.lean` (plus the supporting `Rwd/Symmetries.lean` declarations they use: `cyclicShift`, `relabel`, `mapLinear`, `isEmpty_one`, `treatProb_two_eq_zero`), checked against the informal problem in `README.md` and Sections 1–4 of `paper/rwd.tex`.

## 1. Verdict

The formalization faithfully captures the informal problem **under the natural reading**. I found **no discrepancy that changes the truth value of `Rwd.MainConjecture`** relative to the intended problem. The trusted statement is small and transparent:

```lean
def Rwd.MainConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → maxTreatProb n = 2 / (↑n - 1)
```

where `maxTreatProb n = sSup (range treatProb)`, `treatProb s = #{π | IsSimpleWalk s π} / n!`, and `IsSimpleWalk` is the literal "home twice, everything else once" preimage-cardinality condition on the continuous piecewise-affine walk over `[0, n]`.

The informal text, however, leaves several choices open. The formalization (and paper §1, items (a)–(d)) settles each one in a specific way. Three of these choices change the answer if made differently (findings F1–F3). Two of them are confirmed by the conjecture itself. All are listed below with a severity tag:

| Tag | Meaning |
| :-- | :-- |
| **[I] Interpretive** | The informal text is ambiguous, and the formalization picks one reading |
| **[H] Hidden assumption** | A modeling assumption the formal definitions make without stating it in the informal text |
| **[T] Technical** | A Lean encoding detail (junk values, conventions) that has no effect on the conjecture |
| **[D] Documentation** | A paper/README claim marked as formalized that is only partly formalized |

## 2. Clause-by-clause correspondence

| Informal clause | Formal counterpart | Faithful? |
| :-- | :-- | :-- |
| "a list of `n` steps" | `StepList n` with `steps : Fin n → Plane` (an indexed tuple; duplicates allowed) | Yes |
| "each being a positive distance with a direction" | `nonzero : ∀ i, steps i ≠ 0` (polar ↔ Cartesian bijection on `ℝ² \ {0}`) | Yes |
| (implicit) ambient space | `Plane := ℝ × ℝ` | Yes, but see F4 and F6 |
| "start from home" | `waypoint π 0 = 0`, `walk π 0 = 0` | Yes |
| "pick a random step … drop it", repeated `n` times | uniform `π : Equiv.Perm (Fin n)`, counting measure `/ n!` | Yes, under uniform-by-index (F2) |
| "walk the step in a straight line" | `walk` affine on each `[k, k+1]`, unit time per step | Yes (F5) |
| "should be back home" | `sum_eq_zero` hard constraint on `StepList` | Yes (F3) |
| "visited home exactly twice" | `(preimageInWalk π 0).encard = 2`, times taken in `Icc 0 n` | Yes (F1) |
| "all other points on their continuous path exactly once" | `∀ x ∈ walk π '' Icc 0 n, x ≠ 0 → encard = 1` | Yes |
| "probability of earning a treat" | `treatProb` | Yes |
| "For fixed `n ≥ 3`, find a list that maximizes" | `maxTreatProb` as `sSup`; attainment `isGreatest_maxTreatProb` | Yes (F7) |
| Conjecture: max is `2/(n-1)` | `MainConjecture` | Yes |
| Conjecture: attained by `s₁=(2-n,0)`, `s₂=(0,2-n)`, `sᵢ=(1,1)` | `conjecturedList` (0-based indices `0`, `1`), `treatProb_conjecturedList` | Yes (F9) |

The informal statement is quoted word for word in both `README.md` (line 7) and `paper/rwd.tex` (line 116), so the two sources agree.

## 3. Findings

### F1 [I] — "Visited home exactly twice" counts the start and the finish

The formalization counts the departure (`t = 0`) and the return (`t = n`) as the two visits. Simplicity therefore means the closed walk is a Jordan curve (`isSimpleWalk_iff_injOn_Ico`, `isSimpleWalk_iff_isEmbedding_circleWalk`).

*Alternative reading.* Someone could argue that standing at home at the start is not a "visit". Then "exactly twice" would require one return to home mid-walk plus the final return, which describes a **figure-eight** (two loops meeting only at home).

*Resolution.* The conjecture rules this reading out. In the waypoints of `s^(n)` (see the private lemma `conjecturedList_waypoint`), `v_k = (k,k) + [A placed] (1-n,-1) + [B placed] (-1,1-n)`, and `v_k ≠ 0` for every `0 < k < n` when `n ≥ 3`. Under the figure-eight reading, `s^(n)` would therefore have treat probability **0**, which contradicts the conjectured value `2/(n-1)`. The Jordan-curve reading is the only one consistent with the stated conjecture. **No action needed.**

### F2 [I/H] — "Pick a random step": uniform over list *entries*, not over distinct values

The informal text says "random" without saying "uniform", and it does not say how repeated steps are treated. The formal `treatProb` counts permutations of **indices** uniformly, so a step that appears several times is proportionally more likely to be drawn. Paper §1(b) makes this explicit; the README's informal text does not.

This choice affects the conjectured value. Take `s^(n) = (A, B, U, …, U)`. Suppose instead that each draw picks uniformly among the **distinct values still remaining**. Then the probability that `A` and `B` end up cyclically adjacent (which is exactly what simplicity means for `s^(n)`, by `isSimpleWalk_conjecturedList_iff`) is different. Exact values computed with a scratch Python script (`alt_sampling.py`):

| `n` | formal model (uniform by index) | `2/(n-1)` | uniform over distinct remaining values |
| --: | :-- | :-- | :-- |
| 4 | 2/3 | 2/3 | 13/18 ≈ 0.722 |
| 5 | 1/2 | 1/2 | 65/108 ≈ 0.602 |
| 6 | 2/5 | 2/5 | 355/648 ≈ 0.548 |
| 8 | 2/7 | 2/7 | 11923/23328 ≈ 0.511 |

The conjectured value `2/(n-1)` matches the uniform-by-index model, which supports the formal choice. The paper also states, without formalizing it, that sequential uniform draws without replacement give each permutation probability `1/n!` (the sentence after Definition 2.2). The argument is elementary, but it is a trusted modeling bridge rather than a Lean theorem. **Suggestion:** add a one-line interpretive note below the README's informal statement (without editing the quote), such as "random = uniform over the remaining list entries".

### F3 [I] — "They should be back home" is a hard constraint on the list

The formalization reads this sentence as a constraint on which lists the dog may submit (`StepList.sum_eq_zero`). There are two other readings:

* *As part of the treat condition* (a treat requires ending at home). This is equivalent to the formal model: if `∑ sᵢ ≠ 0`, no ordering ever ends at home, so `p(s) = 0`. The maximum does not change, because `p*(n) ≥ 2/(n-1) > 0`.
* *As incidental narration* (the visit-count condition alone decides the treat). This reading **would differ**. For example, with `n = 4`, take a triangle `a + b + c = 0` and a fourth step `d` pointing out of the triangle's cone at home. The ordering `(a, b, c, d)` visits home twice (at `t = 0, 3`) and every other point once, so a "lasso" walk would earn a treat.

The formal reading is the natural one ("should" = requirement), and the conjecture is stated for closed lists only. Note that `walk` is also continuous only because of `sum_eq_zero`: it is defined to be `0` for `t ≥ n`. So `IsSimpleWalk` would not mean anything sensible for non-closed tuples, but such tuples are excluded by the type. **No action needed.**

### F4 [I] — The dimension is never stated in the informal problem

"A positive distance with a direction" does not fix the dimension. The formalization uses `ℝ²`. This is pinned down by the conjecture's 2D coordinates and by Remark 3.2: in `d = 1`, `p ≡ 0`, and for `d ≥ 3`, `n ≥ 4`, `p* = 1`. The `d ≠ 2` observations are informal and deliberately not in Lean. **No action needed.**

### F5 [H] — Visits are counted as time-preimages under a fixed, pause-free parametrization

`IsSimpleWalk` counts parameter values `t ∈ [0, n]` with `γ(t) = x`. Each step is walked at constant velocity `s_{π(k)}` in unit time, so the dog never pauses or moves backward within a step. Because every step is nonzero, `walk` is injective on each `[k, k+1]` (`walk_injOn_Icc_step`). As a result, every preimage is finite (at most one point per step), and "number of times visited" is unambiguous: counting time points agrees with counting connected components of time.

Independence from walking speed is covered by `isSimpleWalk_iff_reparam`. That lemma is stated for any bijection `φ : [0,T] → [0,n]`, which is stronger than the paper needs. What Lean does *not* contain is the bridge "a walk at arbitrary positive speeds has the form `γ ∘ φ`" (for example, the unit-speed walk on `[0, ∑‖sᵢ‖]`). That remains informal (Remark 2.4). A model in which the dog may pause would break the time-preimage count (preimages become intervals), but the informal problem does not suggest pauses. **Low severity.**

### F6 [H/T] — `Plane = ℝ × ℝ` carries Mathlib's sup norm, not the Euclidean norm

In Mathlib, `ℝ × ℝ` has the product (ℓ∞) norm. I confirmed this in Lean: `‖((3:ℝ), (4:ℝ))‖ = 4`. None of the trusted definitions (`StepList`, `walk`, `IsSimpleWalk`, `treatProb`, `maxTreatProb`, `MainConjecture`) mention a norm or a distance:

* "positive distance" becomes `≠ 0`, which holds for every norm;
* segments are affine;
* the topology used in `isSimpleWalk_iff_isEmbedding_circleWalk` is the product topology, which equals the Euclidean one.

So the statement is unaffected. The risk is for the future: any statement that relies on `‖·‖` on `Plane` while the paper means Euclidean length (angles, unit directions, "bounded spread") would silently use ℓ∞. Right now `‖·‖` on `Plane` appears only as an internal proof tool (e.g. in `ConicalTail/DeterministicMarkovCore.lean`), where the choice of norm does not matter. **Suggestion:** add a docstring remark on `Rwd.Plane` noting that the norm is sup and that the core definitions are norm-free.

### F7 [T] — `maxTreatProb` is an `sSup` on `ℝ`; its junk values are harmless

`sSup` on `ℝ` returns `0` for empty or unbounded sets. The values come out as:

* `n = 1`: `StepList 1` is empty (`isEmpty_one`), so `maxTreatProb 1 = sSup ∅ = 0` (junk).
* `n = 0`: the empty list is never simple, because home is visited only once (at `t = 0 = n`). I checked this in Lean. So `maxTreatProb 0 = 0`.
* `n = 2`: `treatProb_two_eq_zero` gives `maxTreatProb 2 = 0`.
* `n ≥ 3`: the range is finite (`range_treatProb_finite`) and nonempty (`conjecturedList`), and `isGreatest_maxTreatProb` proves that `maxTreatProb n` is a **true maximum**.

Since `MainConjecture` only quantifies over `n ≥ 3`, junk values never come into play. The conjecture's second clause ("achievable by `s^(n)`") is missing from `MainConjecture`, but it is a proved theorem (`treatProb_conjecturedList`), and `mainConjecture_iff_forall_le` / `mainConjecture_iff_conjecturedList` give the equivalent "upper bound" and "attainment" forms. The cast `2 / ((n : ℝ) - 1)` uses real subtraction, so there is no `ℕ`-truncation issue. **No action needed.**

### F8 [T] — `walk` is extended by `0` outside `[0, n)`

`StepList.walk` is defined on all of `ℝ`, with value `0` off `[0, n)`. `IsSimpleWalk` and `preimageInWalk` look only at `Icc 0 n`, so the extension only matters for `continuous_walk`, where it is consistent. On `[k, k+1)` the formula uses `⌊t⌋`, and at `t = n` the value `0` equals `v_n` thanks to `sum_eq_zero`. **No action needed.**

### F9 [T] — Index conventions

Lean is 0-based and the paper is 1-based. `waypoint π k = ∑_{i < k} steps (π i)`, so `π` sends **time slot to step index**, matching the paper's `v_k = ∑_{j ≤ k} s_{π(j)}`. The direction of `π` does not affect the uniform measure anyway. `conjecturedList` places `(2-n, 0)` at index `0` and `(0, 2-n)` at index `1`, which correspond to the paper's `s₁` and `s₂`, and puts `(1,1)` everywhere else. For `n = 3` this gives `((-1,0), (0,-1), (1,1))`, as expected. The characterization `isSimpleWalk_conjecturedList_iff` uses `cyclicShift n = finRotate n`, which is the correct cyclic successor (wrap-around included). **Faithful.**

### F10 [D] — Paper statements tagged `\leanok` with unformalized sub-claims

These are all elementary, but they overstate how much is formalized:

1. **Remark 2.4** (speed independence): only the abstract reparametrization lemma is in Lean; the claim that variable-speed walks have the form `γ ∘ φ` is not (see F5).
2. **Sentence after Definition 2.2**: "sequential uniform picking ⇔ `π ~ Unif(S_n)`" is not formalized (see F2). It is not inside a `\leanok` environment, but the README's "every … is machine-checked" wording reads broadly.
3. **Remark 2.6** (collinear consecutive steps): only the *opposite-direction* half is in Lean (`not_isSimpleWalk_of_opposite_adj`). The *same-direction* half ("half-open segments disjoint, closed segments meet only at the shared waypoint") has no Lean counterpart.
4. **§1 item (d)** says same-direction consecutive steps "preserve simplicity". Strictly, they only *do not by themselves break* simplicity; whether the walk is simple still depends on the other steps. Suggested wording: "are compatible with simplicity".

**Suggestion:** either formalize the same-direction half of Remark 2.6 (a short lemma), or split each remark into its formalized and informal parts.

### F11 [T] — Minor observations (no issue)

* Both `closedSeg a a` and `halfOpenSeg a a` collapse to `{a}`, but this never comes up: every step segment has `v_k ≠ v_{k+1}` because steps are nonzero.
* `Nat.card` of the (classically decidable) subtype of `Equiv.Perm (Fin n)` is the honest finite count. `treatProb_le_one` and the `n!` denominator are consistent with `Fintype.card_perm`.
* The Lean versions of Proposition 2.5 (i)⇔(ii)⇔(iii) need only `0 < n`, a weaker hypothesis than the paper's `n ≥ 3`. Item (iv) needs `n ≥ 3`, which is correct: for `n = 2` the "adjacent" and "wrap-around" cases coincide.
* The informal "find a list" asks for a maximizer, not for all maximizers. The formal problem matches this (`isGreatest_maxTreatProb`), and the paper correctly notes that maximizers are not unique (Remark 4.3).

## 4. Lean checks performed

I compiled a scratch Lean file (`Audit.lean`) against the built `Rwd` library:

```text
def Rwd.MainConjecture : Prop := ∀ (n : ℕ), 3 ≤ n → maxTreatProb n = 2 / (↑n - 1)
'Rwd.isGreatest_maxTreatProb'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.two_div_sub_one_le_maxTreatProb'               depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.treatProb_conjecturedList'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.mainConjecture_iff_forall_le'                  depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.mainConjecture_iff_conjecturedList'            depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.StepList.isSimpleWalk_iff_injOn_Ico'           depends on axioms: [propext, Classical.choice, Quot.sound]
'Rwd.StepList.isSimpleWalk_iff_closedStepSeg_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file also proved two sanity examples: (a) for `n = 0` no walk is simple (F7), and (b) `‖((3:ℝ),(4:ℝ))‖ = 4` on `Plane` (F6).

## 5. Recommendations (none affect correctness)

1. In `README.md`, add a short "Interpretation" note below the verbatim informal problem that points to paper §1(a)–(d). It should name the uniform-by-index sampling (F2), the hard closure constraint (F3), and start and finish counting as the two home visits (F1).
2. Add a docstring note on `Rwd.Plane` about the sup norm (F6).
3. Fix the `\leanok` scope of Remark 2.6 and Remark 2.4, and the "preserve simplicity" wording in §1(d) (F10).
