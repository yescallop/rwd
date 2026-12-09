# Formalization Audit: Problem Statement and Main Conjecture (`Rwd`)

**Auditor:** Gemini 4 Carbon
**Date:** 2026-12-08
**Revision:** `accf7ca`
**Scope:**
- **Formal Lean 4 definitions and conjecture:** `Rwd/Basic.lean`, `Rwd/Conjecture.lean`, `Rwd/Equivalences.lean`, `Rwd/Symmetries.lean` (plus downstream equivalence linkage in `Rwd/MainConjectureReduction.lean`)
- **Informal problem and blueprint statements:** `README.md` (lines 5–14, 68–74) and `paper/rwd.tex` (Sections 1–4, lines 112–477, and Section 7 / Table 1, lines 1850–1940)

---

## 1. Executive Verdict

**Overall Assessment: Sound and Faithful (Zero Exploitable Loopholes for $n \ge 3$ in $\mathbb{R}^2$).**

For the intended two-dimensional Euclidean problem ($n \ge 3$), the Lean 4 formalization in `Rwd/Basic.lean` and `Rwd/Conjecture.lean` **faithfully and rigorously captures** the informal problem and conjecture in `README.md` and `paper/rwd.tex`, free of Mathlib "junk-value" exploits (`sSup ∅ = 0`, `Nat.card` on infinite sets, division by zero, or truncated `ℕ` subtraction).

Two architectural decisions give the formalization unusually high semantic assurance:
1. **Literal base definition rather than a pre-digested combinatorial proxy:** Instead of defining simplicity via segment-intersection casework or unoriented cyclic orderings, `Rwd/Basic.lean` directly formalizes the continuous piecewise-affine trajectory (`StepList.walk`) and its exact point-preimage cardinalities in `ℕ∞` (`StepList.IsSimpleWalk`), then *proves* the equivalences to injectivity on `[0, n)`, topological circle embeddings (`Topology.IsEmbedding`), pairwise disjoint half-open step segments, closed-segment intersections (`Rwd/Equivalences.lean`), and cyclic orderings modulo $D_n$ (`Rwd/Symmetries.lean`).
2. **Bidirectional `↔` reductions anchored to `Rwd.MainConjecture`:** Both the elementary upper-bound reformulation (`mainConjecture_iff_forall_le` in `Rwd/Conjecture.lean`) and the deep structural frontier reduction (`mainConjecture_iff_gp_xsep_no_sharp_conicalTail` in `Rwd/MainConjectureReduction.lean`) are kernel-verified `↔` equivalences with `Rwd.MainConjecture` verbatim on the left-hand side, using zero `sorry`s and no axioms beyond `[propext, Classical.choice, Quot.sound]`.

At the same time, a strict audit surfaces **seven implicit modeling assumptions** bridging the natural-language story in `README.md` to Lean, **four minor clause/specification discrepancies** between `README.md` / `paper/rwd.tex` and individual Lean declarations, and **five boundary or definitional edge cases** (at $n \in \{0, 1, 2\}$, $a = b$, and $t \notin [0, n)$) that callers extending or reusing `Rwd` declarations outside $n \ge 3$ should know.

### Summary Table of Findings

| ID | Category | Location | Severity | Summary |
| :--- | :--- | :--- | :--- | :--- |
| **A1** | Hidden Assumption | `README.md:7–9` vs. `Basic.lean:37` | Contextual | Ambient space $\mathbb{R}^2$ is unstated in the *Informal Problem* prose (inferred only from 2D coordinates in the *Conjecture*); problem degenerates in $\mathbb{R}^1$ ($p^*=0$), $\mathbb{R}^{\ge 3}$ ($p^*=1$), or curved surfaces ($S^2$, where step addition fails to commute). |
| **A2** | Type / Norm Gotcha | `Basic.lean:10, 37` vs. `rwd.tex:142, 196` | Low (API hazard) | `Plane := ℝ × ℝ` inherits Mathlib's **$\ell_\infty$ sup-norm** $\max(\lvert x\rvert, \lvert y\rvert)$, not the Euclidean $\ell_2$ norm $\lVert s_i\rVert_2$. Does not affect `MainConjecture` (`‖·‖` is unused and `treatProb` is $\mathrm{GL}_2(\mathbb{R})$-invariant), but is a trap if `‖s.steps i‖` is later called as Euclidean distance. |
| **A3** | Semantic Gap | `Basic.lean:235, 365, 371` vs. `README.md:7` | Philosophical / Benign | `IsSimpleWalk` counts *time-instant* preimages (`encard`), assuming zero dwell time (no pausing at waypoints or home). A physical pause gives `encard = ⊤`; however, connected-component visit counts of positive-speed walks with pauses coincide identically with `IsSimpleWalk`. |
| **A4** | Hidden Assumption | `Basic.lean:156, 390` vs. `README.md:7–9` | Benign | Formalizes "list ... drop the step" as index-based sampling without replacement (allowing duplicates), "random" as i.i.d. uniform (`Unif(S_n)`), and optimization over deterministic lists (mixed dog strategies across days cannot exceed $p^*(n)$ by linearity). |
| **A5** | Modeling Coupling | `Basic.lean:162, 365` vs. `README.md:7` | Structural | "Should be back home" is modeled as an input constraint (`sum_eq_zero`). Without `sum_eq_zero`, `IsSimpleWalk`'s two-visit condition on `0` could be satisfied by an open walk passing through `0` mid-walk and ending elsewhere. |
| **A6** | Geometric Semantics | `Basic.lean:365`, `Equivalences.lean:240` | Verified Alignment | Informal visit-count phrasing unambiguously requires strict Jordan simplicity (forbidding self-tangencies / kissing vertices) while permitting $0^\circ$-turn collinear same-direction steps; Lean matches both exactly. |
| **A7** | Hidden Assumption | `Basic.lean:207, 366` | Benign (WLOG) | Home is fixed at `(0, 0)` (WLOG by translation invariance) and dog/person/home are idealized as zero-radius points. |
| **D1** | Clause Scope | `Conjecture.lean:443` vs. `README.md:9, 13`, `rwd.tex:327` | Minor Discrepancy | Informal problem asks to *"find a list"*, and Conjecture 4.1 states *both* $p^*(n)=2/(n-1)$ *and* attainment by $s^{(n)}$. `MainConjecture` states only the value equation; equivalence to attainment by `conjecturedList` is proved separately in `mainConjecture_iff_conjecturedList` (untagged in `rwd.tex`). |
| **D2** | Blueprint Tagging | `rwd.tex:250–260` | Cosmetic | Open `Problem 2.7` carries `\leanok` (referring only to definition of `maxTreatProb` and existence of a maximizer `isGreatest_maxTreatProb`, not a solution to Problem 2.7). |
| **D3** | Totalization Quirk | `Basic.lean:235–240, 360` vs. `rwd.tex:163` | Low (Reuse hazard) | `walk` has type `ℝ → Plane` and evaluates `walk π n = 0` via the `else 0` fallback rather than `waypoint π n`; continuity at $t = n$ relies on `sum_eq_zero`, and global `(walk π) ⁻¹' {0}` is infinite without `preimageInWalk`'s restriction to `[0, n]`. |
| **D4** | Hypothesis Scope | `Equivalences.lean:37–155`, `Symmetries.lean:393` vs. `rwd.tex` | Benign Discrepancy | Lean proves Proposition 2.5 `(i)↔(ii)↔(iii)` for `0 < n` and Proposition 3.1's quotient ratio for all `n : ℕ`, whereas `rwd.tex` states $n \ge 3$ globally for both propositions. |
| **E1** | Edge Case ($n = 1$) | `Basic.lean:409`, `Symmetries.lean:424` | Low (Boundary) | `StepList 1` is empty, so `maxTreatProb 1 = 0` holds only via Mathlib's junk value `sSup (∅ : Set ℝ) = 0`; `isGreatest_maxTreatProb` is false at $n = 1$. |
| **E2** | Edge Case ($n = 0$) | `Basic.lean:156, 365`, `Equivalences.lean:37` | Low (Boundary) | `StepList 0` has 1 element; `IsSimpleWalk` is `False` (`encard {0} = 1 ≠ 2`), whereas `InjOn (walk π) (Ico 0 0)` is vacuously `True` (showing `0 < n` in `Equivalences.lean` is sharp). |
| **E3** | Edge Case ($n = 2$) | `Symmetries.lean:52, 380`, `Equivalences.lean:155` | Low (Boundary) | At $n = 2$, `cyclicShift 2 = reversePerm 2`, collapsing `Nat.card (dihedralSubgroup 2)` to `2` (not $2n = 4$), and adjacent/wrap-around branches in `isSimpleWalk_iff_closedStepSeg_inter` collide. |
| **E4** | Edge Case ($a = b$) | `Basic.lean:169, 187` vs. `rwd.tex:199` | Low (API quirk) | `halfOpenSeg a a = {a}` (not `∅`, since `0 ∈ Ico 0 1`); `s.nonzero` prevents degenerate step segments in `StepList`. |
| **E5** | Totalization Quirk | `Basic.lean:203` | Benign | `waypoint π k` accepts arbitrary `k : ℕ` (not `Fin (n + 1)`), clamping to `0` for all `k ≥ n`. |

---

## 2. Phrase-by-Phrase Correspondence Matrix

| Informal Phrase (`README.md:7–13`) | Paper Formalization (`paper/rwd.tex`) | Lean 4 Formalization (`Rwd/*.lean`) | Alignment |
| :--- | :--- | :--- | :--- |
| *"a list of $n$ steps"* | $n$-tuple $s = (s_1, \dots, s_n)$ (`Definition 2.1`) | `StepList.steps : Fin n → Plane` (`Basic.lean:158`) | Exact ($0$-indexed `Fin n` vs. $1$-indexed $[n]$) |
| *"each being a positive distance with a direction"* | $s_i \in \mathbb{R}^2 \setminus \{\mathbf{0}\}$ (`Definition 2.1`) | `Plane := ℝ × ℝ` (`Basic.lean:37`); `nonzero : ∀ i, steps i ≠ 0` (`Basic.lean:160`) | Polar $(0,\infty) \times S^1 \cong \mathbb{R}^2 \setminus \{0\}$; see **A1**, **A2** |
| *"They start from home"* | $v_0 = \mathbf{0} = (0,0)$ (`Definition 2.2`) | `waypoint_zero : s.waypoint π 0 = 0`, `walk_zero : s.walk π 0 = 0` (`Basic.lean:207, 251`) | WLOG translation to `0`; see **A7** |
| *"repeat $n$ times: (1) pick a random step; ... (3) drop the step"* | $\pi \sim \mathrm{Unif}(S_n)$, $v_k = \sum_{j=1}^k s_{\pi(j)}$ (`Definition 2.2`) | `π : Equiv.Perm (Fin n)` weighted by `1 / (Nat.factorial n : ℝ)` (`Basic.lean:203, 391`) | Exact distribution equivalence; see **A4** |
| *"(2) walk the step in a straight line"* | Piecewise-affine $\gamma_{s,\pi} : [0, n] \to \mathbb{R}^2$ (`Definition 2.2`, `Remark 2.4`) | `StepList.walk : Equiv.Perm (Fin n) → ℝ → Plane` (`Basic.lean:235`); `isSimpleWalk_iff_reparam` (`Basic.lean:371`) | Constant per-step time; see **A3**, **D3** |
| *"When all steps are done, they should be back home."* | $\sum_{i=1}^n s_i = \mathbf{0}$ (`Definition 2.1`), $v_n = \mathbf{0}$ | `sum_eq_zero : ∑ i, steps i = 0` (`Basic.lean:162`); `waypoint_self` (`Basic.lean:226`) | Exact in $\mathbb{R}^2$ by commutativity; see **A1**, **A5** |
| *"earns a treat if they visited home exactly twice"* | $\lvert \gamma_{s,\pi}^{-1}(\mathbf{0}) \rvert = 2$ (`Definition 2.3`) | `(s.preimageInWalk π 0).encard = 2` (`Basic.lean:366`) | Exact for zero-dwell walks; see **A3**, **A5** |
| *"and all other points on their continuous path exactly once."* | $\forall x \in \gamma_{s,\pi}([0,n]) \setminus \{\mathbf{0}\},\ \lvert \gamma_{s,\pi}^{-1}(x) \rvert = 1$ (`Definition 2.3`) | `∀ x ∈ s.walk π '' Set.Icc (0 : ℝ) n, x ≠ 0 → (s.preimageInWalk π x).encard = 1` (`Basic.lean:367`) | Exact Jordan curve condition; see **A3**, **A6** |
| *"For fixed $n \ge 3$, find a list of $n$ steps that maximizes the probability of earning a treat."* | $p^*(n) := \max_{s \in \mathcal{A}_n} p(s)$ and find attaining $s \in \mathcal{A}_n$ (`Problem 2.7`) | `maxTreatProb n := sSup (Set.range StepList.treatProb)` (`Basic.lean:409`); `isGreatest_maxTreatProb` (`Conjecture.lean:424`) | Value vs. witness distinction; see **D1**, **D2**, **E1** |
| *"Conjecture: For every integer $n \ge 3$, the maximum probability ... is $2/(n-1)$, achievable by $(2-n,0), (0,2-n), (1,1), \dots, (1,1)$."* | `Conjecture 4.1` (`conj:main`) & `Proposition 4.2` (`prop:lower`) | `MainConjecture` (`Conjecture.lean:443`), `conjecturedList` (`:54`), `treatProb_conjecturedList` (`:393`), `mainConjecture_iff_conjecturedList` (`:460`) | Split across `MainConjecture` + proved Proposition 4.2; see **D1** |

---

## 3. Hidden Assumptions and Subtle Semantic Gaps (Informal Story $\to$ Lean Model)

### A1. Unstated Ambient Space ($\mathbb{R}^2$ vs. $\mathbb{R}^d$ or Curved Surfaces)
- **Observation:** The two-paragraph *Informal Problem* in `README.md` (lines 7–9) never mentions the plane $\mathbb{R}^2$ or dimension $2$. Only the *Conjecture* (`README.md` line 13) implicitly reveals $\mathbb{R}^2$ by writing explicit ordered pairs $(2-n, 0)$, $(0, 2-n)$, and $(1, 1)$. `Rwd/Basic.lean` (line 37) hardcodes `abbrev Plane := ℝ × ℝ`.
- **Why it matters:** Both the dimensionality and the flatness of the ambient space are load-bearing:
  - In $d = 1$ ($\mathbb{R}$), every zero-sum walk with $n \ge 2$ reverses direction and backtracks, giving $p^*(n) = 0$.
  - In $d \ge 3$ ($\mathbb{R}^d$), $p^*(n) = 1$ for every $n \ge 3$ (`paper/rwd.tex` Remark 3.2 notes $n \ge 4$ by generic skew-line avoidance; $n = 3$ also has $p^*(3) = 1$ via any non-collinear zero-sum triple).
  - On a curved surface such as a sphere $S^2$ (a literal reading of walking on the Earth by picking a "distance with a direction [compass bearing]" and walking "in a straight line [geodesic]"), Levi-Civita parallel transport has non-trivial holonomy. Step composition would no longer commute, so whether the walker returns to home after $n$ steps would depend on the random permutation $\pi$ rather than reducing to a permutation-invariant constraint $\sum_i s_i = 0$.
- **Status:** `paper/rwd.tex` explicitly documents the $\mathbb{R}^2$ modeling choice in Section 1(a) and Remark 3.2.

### A2. "Positive Distance with a Direction" and the `ℝ × ℝ` Sup-Norm Gotcha
- **Observation:** Informally, a step is specified in polar coordinates: a positive scalar distance $r_i > 0$ and a direction $\theta_i \in S^1$. Lean represents a step in Cartesian coordinates as `v : Plane` (`ℝ × ℝ`) satisfying `v ≠ 0` (`Basic.lean:158–160`).
- **Subtle Mathlib trap:** `Rwd/Basic.lean` imports `Mathlib.Analysis.Normed.Module.Basic` (line 10) and defines `abbrev Plane := ℝ × ℝ` (line 37) rather than `EuclideanSpace ℝ (Fin 2)`. In Mathlib, the canonical `Norm` instance on `ℝ × ℝ` (`Prod.norm`) is the **$\ell_\infty$ sup-norm** `‖(x, y)‖ = max |x| |y|`, *not* the Euclidean $\ell_2$ norm $\sqrt{x^2 + y^2}$!
- **Impact on `MainConjecture`:** **None.** Neither `Rwd/Basic.lean`, `Rwd/Equivalences.lean`, nor `Rwd/Conjecture.lean` ever invokes `‖·‖` on `Plane`: `nonzero` checks `steps i ≠ 0`, segments are defined affinely via `a + t • (b - a)`, and `StepList.treatProb_mapLinear` (`Symmetries.lean:226`) proves that `treatProb` is invariant under all of $\mathrm{GL}_2(\mathbb{R})$ (and hence independent of any inner product or norm on $\mathbb{R}^2$). Nonetheless, `paper/rwd.tex` writes $\|s_i\|$ for Euclidean step length in Definition 2.1 (line 142) and Remark 2.4 (line 196); any contributor translating a metric argument into Lean using `‖s.steps i‖` on `Rwd.Plane` would silently get $\max(|x|, |y|)$ instead of $\sqrt{x^2 + y^2}$.

### A3. Pausing / Dwell Time vs. Point-Preimage Cardinality ("Visited ... Twice / Once")
- **Observation:** In `Rwd/Basic.lean` (lines 235–240, 360–367), `walk` traverses each step at constant velocity over a unit interval $[k, k+1]$ with **zero dwell time** at waypoints, and `IsSimpleWalk` counts the exact cardinality (`Set.encard` in `ℕ∞`) of time instants $t \in [0, n]$ at which `s.walk π t = x`:
  ```lean
  def IsSimpleWalk (π : Equiv.Perm (Fin n)) : Prop :=
    (s.preimageInWalk π 0).encard = 2 ∧
    ∀ x ∈ s.walk π '' Set.Icc (0 : ℝ) n, x ≠ 0 → (s.preimageInWalk π x).encard = 1
  ```
- **Semantic gap with physical walks:** In the informal story—*"repeat $n$ times: (1) pick a random step from the list; (2) walk the step in a straight line; (3) drop the step"*—a physical walker who **pauses** for $\Delta t > 0$ seconds at a waypoint $v_k$ while picking the next step (or pauses mid-step to tie a shoelace without backtracking) has *visited* that point **once** in ordinary English, yet the time preimage $\tilde{\gamma}^{-1}(v_k)$ contains an interval $[t_0, t_0 + \Delta t]$ of uncountable cardinality (`encard = ⊤ ≠ 1`).
- **Comparison with `Remark 2.4` (`isSimpleWalk_iff_reparam`, `Basic.lean:371–387`):**
  - `isSimpleWalk_iff_reparam` proves invariance under any bijection `hφ : Set.BijOn φ (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) n)`.
  - On one hand, `Set.BijOn` is *more* permissive than physical speed changes: $\varphi$ need not be continuous or monotone (indeed, `Symmetries.lean:334` applies it to the time-reversing $\varphi(t) = n - t$).
  - On the other hand, `Set.BijOn` *excludes* monotone continuous surjections $\varphi : [0, T] \to [0, n]$ with flat plateaus (pauses), and Lean does not separately construct the constant-unit-speed parameterization on $[0, \sum_{i=1}^n \|s_i\|_2]$ cited as an example in `paper/rwd.tex` Remark 2.4.
- **Why the formalization remains completely faithful:** Because `s.walk π` is injective on each closed step interval $[k, k+1]$ (`walk_injOn_Icc_step`, `Basic.lean:348`), `s.preimageInWalk π x` is always a **finite** subset of $[0, n]$ (of size at most $n + 1$), so its point cardinality equals its number of connected components. For any monotone continuous surjection $\varphi : [0, T] \to [0, n]$ (modeling arbitrary positive walking speeds and arbitrary finite pauses between or within steps, with no mid-step backtracking), preimages under $\varphi$ of points are nonempty compact intervals, so the number of **connected components** ("distinct visits") of $(\gamma \circ \varphi)^{-1}(x)$ in $[0, T]$ equals `(s.preimageInWalk π x).encard` identically (counting any dwell at home across $t = 0$ and $t = T$ as two distinct start/end visits when $n \ge 1$).

### A4. List Multiplicity, Uniform Sampling, and Deterministic vs. Mixed Dog Strategies
- **List vs. set ("drop the step from the list"):** If "list" were modeled as a `Finset Plane` or if "drop the step" deleted all occurrences of a vector value, repeated steps could not exist (or the walk would terminate in fewer than $n$ draws). Formalizing `steps : Fin n → Plane` and permuting indices via `Equiv.Perm (Fin n)` (`Basic.lean:158, 203`) allows duplicate vectors with multiplicity and drops a single index per step—the unique interpretation compatible with the informal conjecture's $n - 2$ copies of $(1, 1)$.
- **"Pick a random step":** Formalized directly as the uniform distribution over `Equiv.Perm (Fin n)` (`treatProb`, `Basic.lean:390–391`) rather than constructing an explicit $n$-step sequential Markov chain. Because sequential uniform draws without replacement from an $n$-element indexed list assign probability $\frac{1}{n}\cdot\frac{1}{n-1}\cdots\frac{1}{1} = \frac{1}{n!}$ to every ordering, the induced law on trajectories is identical.
- **Daily repetition ("walks their dog every day"):** The problem asks to *"find a list of $n$ steps that maximizes the probability of earning a treat."* Even if the dog were allowed a randomized (mixed) strategy $\mu$ over $\mathcal{A}_n$ across days, linearity of expectation yields $\mathbb{E}_{s \sim \mu}[p(s)] \le \sup_{s \in \mathcal{A}_n} p(s) = p^*(n)$, so deterministic optimization loses no generality.

### A5. Coupling Between "Back Home" (`sum_eq_zero`) and "Visited Home Exactly Twice"
- **Observation:** In `Rwd/Basic.lean`, returning home at the end of the walk is enforced as an admissibility field on the input list (`sum_eq_zero : ∑ i, steps i = 0`, line 162) rather than as part of the winning predicate `IsSimpleWalk` (lines 365–367).
- **Subtle interaction:** Notice that `IsSimpleWalk` by itself only requires `|(γ|_{[0,n]})⁻¹(0)| = 2` and `|(γ|_{[0,n]})⁻¹(x)| = 1` for $x \neq 0$. If `sum_eq_zero` were *not* imposed on the step list (and if `walk` at $t = n$ evaluated `waypoint π n` rather than clamping to `0`; see **D3**), an open walk starting at $0$, passing through $0$ once at an interior time $t_0 \in (0, n)$, and terminating at $v_n = \sum s_i \neq 0$ would visit home **exactly twice** and every other path point **exactly once** without ending at home!
- Because vector addition in $\mathbb{R}^2$ commutes, every permutation of a list $s$ ends at the same point $\sum_{i=1}^n s_i$: if $\sum s_i \neq 0$, **zero** permutations end back home. Baking `sum_eq_zero` into `StepList n` accurately enforces *"When all steps are done, they should be back home"* and ensures that for $n \ge 1$, `{0, n} ⊆ s.preimageInWalk π 0`, so `encard = 2` means precisely that home is never visited at any intermediate time $t \in (0, n)$.

### A6. Strict Simplicity (Forbidding Self-Tangency) vs. Same-Direction Collinear Steps
- In computational geometry, "non-self-intersecting walk" is often ambiguous between *strict simplicity* (a Jordan curve, forbidding tangential vertex/edge contact) and *weak simplicity* (forbidding only transverse crossings), as well as whether $180^\circ$ straight pass-throughs (collinear consecutive steps in the same direction) are allowed.
- Here, the informal problem's phrasing—*"visited home exactly twice and all other points on their continuous path exactly once"*—leaves zero ambiguity on either count:
  1. **Self-tangencies fail:** Any figure-8 corner touch or vertex-on-edge T-junction visits the contact point at $\ge 2$ distinct times (or $\ge 3$ if at home), violating `encard = 1` (or `2`).
  2. **Same-direction collinear consecutive steps succeed:** If step $k$ ends at $v_k \neq 0$ at time $t = k$ and step $k+1$ continues in the same direction, $v_k$ is visited only at the single instant $t = k \in [0, n]$, so `encard = 1` holds (as along the $(1,1)$ hypotenuse of `conjecturedList`), whereas opposite-direction consecutive steps overlap on a non-degenerate segment and fail (`not_isSimpleWalk_of_opposite_adj`, `Equivalences.lean:240`).
  3. *(Note on `Rwd/Umlaufsatz/`):* Downstream modules such as `Rwd/Umlaufsatz/PolygonTurning.lean` require no collinear consecutive edges on `SimplePoly`, which is soundly bridged when applied to `StepList` walks by merging maximal same-direction step runs into single polygon edges.

### A7. Translation Normalization and Point-Mass Idealization
- Fixing home at `(0, 0) : Plane` (`waypoint_zero`, `Basic.lean:207`) is strictly WLOG because translating a walk by $h \in \mathbb{R}^2$ shifts every preimage lookup from $x$ to $x + h$ without changing any preimage cardinality or displacement vector. Likewise, modeling the walker/dog/home as dimensionless points is standard for mathematical walk problems.

---

## 4. Discrepancies Between `README.md`, `paper/rwd.tex`, and Lean Declarations

### D1. Value Equation vs. Explicit Maximizer in `Rwd.MainConjecture`
- **Informal Problem (`README.md:9`):** *"For fixed $n \ge 3$, **find a list of $n$ steps** that maximizes the probability of earning a treat."*
- **Informal Conjecture (`README.md:13`) & Conjecture 4.1 (`paper/rwd.tex:323–337`, tagged `\lean{Rwd.MainConjecture}`):** Asserts *both* that $p^*(n) = 2/(n-1)$ *and* that *"this maximum is attained by the admissible list $s^{(n)}$..."*
- **Lean Definition (`Rwd/Conjecture.lean:443–444`):**
  ```lean
  def MainConjecture : Prop :=
    ∀ n : ℕ, 3 ≤ n → maxTreatProb n = 2 / ((n : ℝ) - 1)
  ```
- **Assessment:** Taken in isolation, `Rwd.MainConjecture` formalizes only the optimal-value equation $p^*(n) = 2/(n-1)$ and does not mention `conjecturedList`. However, `Rwd/Conjecture.lean` unconditionally proves `(conjecturedList n hn).treatProb = 2 / ((n : ℝ) - 1)` (`treatProb_conjecturedList`, line 393) and proves the equivalence:
  ```lean
  lemma mainConjecture_iff_conjecturedList :
      MainConjecture ↔ ∀ (n : ℕ) (hn : 3 ≤ n), (conjecturedList n hn).treatProb = maxTreatProb n
  ```
  (`Conjecture.lean:460–466`, alongside `mainConjecture_iff_forall_le` at lines 447–457). Thus, within the module `Rwd.Conjecture`, `MainConjecture` is formally equivalent to `conjecturedList` being a global maximizer of value $2/(n-1)$. A minor documentation gap is that neither `mainConjecture_iff_conjecturedList` nor `mainConjecture_iff_forall_le` is listed in `\lean{...}`, Table 1, or `README.md`.
- **Note on non-uniqueness:** Both `README.md` (*"find **a** list"*, *"achievable by"*) and `paper/rwd.tex` (`Problem 2.7`, `Remark 4.3`) properly use indefinite phrasing rather than claiming uniqueness. As formally verified in `HalfPlane.lean` (`treatProb_eq_of_openHalfPlane_generic`) and `SmallCases.lean` (`depthTwoPentagon`), maximizers for $n \ge 4$ form at least a full-dimensional open cone and for $n = 5$ even exist at Tukey depth $2$ outside the half-plane cone.

### D2. `\leanok` Blueprint Tag on Open `Problem 2.7` (`paper/rwd.tex:250–260`)
- In `paper/rwd.tex` (lines 250–260), `\begin{problem}[The Randomly Walked Dog]` asks to *"determine the maximum treat probability $p^*(n) := \max_{s \in \mathcal{A}_n} p(s)$ and find an admissible step list $s \in \mathcal{A}_n$ that attains $p^*(n)$"*, and carries `\lean{Rwd.maxTreatProb, Rwd.isGreatest_maxTreatProb}` together with **`\leanok`**.
- While Table 1 (`paper/rwd.tex:1889`, *"Verified (defined, attained)"*) and `README.md` (lines 70, 73) clarify that `\leanok` certifies only that all declarations listed in `\lean{...}` (the definition of $p^*(n)$ and existence of an attaining list) are sorry-free, placing `\leanok` on an open `problem` environment contrasts slightly with omitting `\leanok` on `Conjecture 4.1`.

### D3. Totalization and `else 0` Endpoint Fallback in `StepList.walk`
- In `paper/rwd.tex` Definition 2.2 (lines 163–166), $\gamma_{s,\pi} : [0, n] \to \mathbb{R}^2$ has domain $[0, n]$ and is defined on every $[k-1, k]$ by the affine interpolation formula.
- In `Rwd/Basic.lean` (lines 235–240), `StepList.walk` is totalized to `ℝ → Plane`:
  ```lean
  noncomputable def walk (π : Equiv.Perm (Fin n)) (t : ℝ) : Plane :=
    if h : 0 ≤ t ∧ t < (n : ℝ) then
      have hk : Nat.floor t < n := by exact_mod_cast (Nat.floor_lt h.1).mpr h.2
      s.waypoint π (Nat.floor t) + (t - (Nat.floor t : ℝ)) • s.steps (π ⟨Nat.floor t, hk⟩)
    else
      0
  ```
- **Two subtleties for reuse:**
  1. At $t = n$, the condition `0 ≤ t ∧ t < (n : ℝ)` is **false**, so `s.walk π n` evaluates to `0` **by the `else 0` fallback**, not by evaluating `s.waypoint π n`. It agrees continuously with the affine formula on `[n - 1, n]` (`walk_eq_on_Icc`, `Basic.lean:275`; `continuous_walk`, `Basic.lean:290`) *only* because `s.sum_eq_zero` guarantees `s.waypoint π n = 0`. Anyone adapting `walk` to open (non-zero-sum) chains would get a discontinuous jump to `0` at $t = n$.
  2. Because `s.walk π t = 0` for all $t < 0$ and all $t \ge n$, the unrestricted preimage `(s.walk π) ⁻¹' {0}` in `ℝ` is always uncountably infinite; `IsSimpleWalk` depends essentially on `preimageInWalk` (`Basic.lean:360–361`) intersecting with `Set.Icc (0 : ℝ) n`.

### D4. Minor Hypothesis Differences Between `paper/rwd.tex` and Lean
- **Proposition 2.5 (`rwd.tex:212` vs. `Equivalences.lean:37, 98, 106, 115, 155`):** The paper assumes $n \ge 3$ upfront for all four equivalences `(i) ↔ (ii) ↔ (iii) ↔ (iv)`. Lean proves `(i) ↔ (ii)` (`isSimpleWalk_iff_injOn_Ico`, `isSimpleWalk_iff_injective_circleWalk`, `isSimpleWalk_iff_isEmbedding_circleWalk`) and `(i) ↔ (iii)` (`isSimpleWalk_iff_pairwise_disjoint_halfOpen`) under the weaker hypothesis `0 < n`, requiring `3 ≤ n` only for `(i) ↔ (iv)` (`isSimpleWalk_iff_closedStepSeg_inter`).
- **Proposition 3.1 (`rwd.tex:273` vs. `Symmetries.lean:187, 226, 351, 393`):** The paper states $n \ge 3$ upfront, whereas Lean proves `treatProb_relabel`, `treatProb_mapLinear`, `isSimpleWalk_comp_dihedral`, and `treatProb_eq_cyclicOrdering_ratio` for **all** `n : ℕ` (requiring `3 ≤ n` only for `card_dihedralSubgroup` and `card_cyclicOrdering`).
- **Segment endpoints (`rwd.tex:199` vs. `Basic.lean:165–170`):** The paper defines $[a, b]$ and $[a, b)$ *"For any two distinct points $a, b \in \mathbb{R}^2$"*, while `closedSeg` and `halfOpenSeg` in Lean accept arbitrary `a b : Plane` (see **E4**).

---

## 5. Boundary and Degenerate Edge Cases ($n \in \{0, 1, 2\}$, $a = b$, $k \ge n$)

Although `MainConjecture` restricts to `3 ≤ n`, most core definitions in `Rwd/Basic.lean` and `Rwd/Symmetries.lean` are polymorphic over arbitrary `(n : ℕ)`. Auditing their behavior at $n \in \{0, 1, 2\}$ tests the robustness of the definitions:

### E1. $n = 1$: `maxTreatProb 1 = 0` via Mathlib's `sSup ∅ = 0` Junk Value
- By `StepList.isEmpty_one` (`Symmetries.lean:424`), no single nonzero vector can sum to `0`, so `StepList 1` is empty and `Set.range (StepList.treatProb (n := 1)) = ∅`.
- Because `maxTreatProb n` is defined as `sSup (Set.range (StepList.treatProb (n := n)))` (`Basic.lean:409–410`), `maxTreatProb 1` evaluates in Lean to `0 : ℝ` solely via Mathlib's junk-value convention `Real.sSup_empty : sSup (∅ : Set ℝ) = 0` (whereas in extended-real optimization, $\sup \emptyset = -\infty$, and `IsGreatest (Set.range (StepList.treatProb (n := 1))) (maxTreatProb 1)` is **false**).
- **Why $n \ge 3$ is completely unaffected:** For every $n \ge 3$, `conjecturedList n hn` proves `StepList n` is nonempty, `range_treatProb_finite n` (`Conjecture.lean:405`) proves the range is finite (hence `BddAbove`), and `isGreatest_maxTreatProb` (`Conjecture.lean:424`) proves `maxTreatProb n` is a genuine attained maximum.

### E2. $n = 0$: Nonempty `StepList 0` and Breakdown of `InjOn [0, 0)`
- At $n = 0$, `StepList 0` is **nonempty** (the unique empty map `Fin 0 → Plane` vacuously satisfies `nonzero` and has empty sum `0`).
- On `Set.Icc (0 : ℝ) 0 = {0}`, `s.walk π 0 = 0`, so `s.preimageInWalk π 0 = {0}` has `encard = 1 ≠ 2`. Thus `s.IsSimpleWalk π` is `False`, `s.treatProb = 0 / 0! = 0`, and `maxTreatProb 0 = 0` (attained).
- By contrast, `Set.Ico (0 : ℝ) 0 = ∅` and `Fin 0` is empty, so `Set.InjOn (s.walk π) (Set.Ico 0 0)` and `Pairwise (Function.onFun Disjoint (s.halfOpenStepSeg π))` are vacuously **`True`** at $n = 0$! This confirms that the `hn : 0 < n` hypothesis on `isSimpleWalk_iff_injOn_Ico` and `isSimpleWalk_iff_pairwise_disjoint_halfOpen` (`Equivalences.lean:37, 115`) is sharp and indispensable.

### E3. $n = 2$: Collapse of `dihedralSubgroup 2` and `closedStepSeg` Branch Collision
- At $n = 2$, `StepList 2` consists of pairs `(v, -v)` with `v ≠ 0`, and `treatProb_two_eq_zero` (`Symmetries.lean:428`) proves `s.treatProb = 0`.
- Notice that on `Fin 2`, `cyclicShift 2` and `reversePerm 2` are the **exact same transposition** `(0 1)`, so `Nat.card (dihedralSubgroup 2) = 2` (rather than $2n = 4$) and `Nat.card (CyclicOrdering 2) = 1` (while $(n-1)!/2 = 1/2 \notin \mathbb{N}$). Because `treatProb_eq_cyclicOrdering_ratio` (`Symmetries.lean:393`) divides by `(Nat.card (CyclicOrdering n) : ℝ)` rather than `(n - 1)! / 2`, it remains valid even at $n = 2$ (and $n = 0, 1$), while `card_dihedralSubgroup` (`:160`) and `card_cyclicOrdering` (`:380`) properly require `3 ≤ n`.
- In `isSimpleWalk_iff_closedStepSeg_inter` (`Equivalences.lean:155–161`), the `if k.val = j.val + 1` branch and the `else if j.val = 0 ∧ k.val + 1 = n` branch collide when $n = 2$ and $(j, k) = (0, 1)$ (where a 2-gon shares *both* endpoints `0` and `v₁` along `[0, v₁]`); `hn : 3 ≤ n` cleanly separates consecutive pairs from the wrap-around pair `(0, n - 1)`.

### E4. `halfOpenSeg a a = {a}` Rather Than `∅`
- In `Rwd/Basic.lean` (lines 169–170), `halfOpenSeg a b` is defined as `(fun t : ℝ => a + t • (b - a)) '' Set.Ico 0 1`.
- When $a = b$, because `0 ∈ Set.Ico (0 : ℝ) 1`, the image of `[0, 1)` under the constant map `t ↦ a` is **`{a}`**, not `∅` (unlike order intervals `Set.Ico a a = ∅`). Consequently, `b ∉ halfOpenSeg a b` fails when $a = b$, which is why `right_notMem_halfOpenSeg` (`Basic.lean:187`) explicitly requires `hab : a ≠ b`. Inside `StepList`, `s.nonzero` guarantees `s.waypoint π k.val ≠ s.waypoint π (k.val + 1)`, so `halfOpenStepSeg` is never called with equal endpoints.

### E5. Out-of-Bounds Indices `k > n` in `StepList.waypoint`
- `StepList.waypoint` (`Basic.lean:203–204`) takes `(k : ℕ)` rather than `Fin (n + 1)` and sums over `{i : Fin n | i.val < k}`. For every `k ≥ n`, this filter equals `Finset.univ`, so `s.waypoint π k = 0` for all `k ≥ n` (agreeing with `s.walk π k = 0` for natural `k ≥ n`).

---

## 6. Lean 4 / Mathlib Soundness & Hygiene Verification

We audited `Rwd/Basic.lean`, `Rwd/Equivalences.lean`, `Rwd/Symmetries.lean`, `Rwd/Conjecture.lean`, and `Rwd/MainConjectureReduction.lean` against standard Lean 4 / Mathlib formalization pitfalls:

1. **`Set.encard` (`ℕ∞`) vs. `Nat.card` (`ℕ`) on potentially infinite preimages:**  
   `IsSimpleWalk` (`Basic.lean:365–367`) uses `Set.encard`, which takes values in `ℕ∞` and maps infinite sets to `⊤`. Had `Nat.card` been used instead, an infinite preimage (such as an overlapping segment) would have evaluated to `Nat.card = 0` (avoiding `= 1` or `= 2` here, though dangerous in inequalities like `≤ 1`), whereas `Set.encard` represents cardinalities faithfully without finiteness side conditions.
2. **`Nat.card` finiteness and denominator positivity in `treatProb`:**  
   In `treatProb` (`Basic.lean:390–391`), `{π : Equiv.Perm (Fin n) // s.IsSimpleWalk π}` is a subtype of the finite type `Equiv.Perm (Fin n)`, so `Nat.card` counts the exact number of simple permutations in `{0, …, n!}`, and `(Nat.factorial n : ℝ) ≥ 1 > 0` for all `n : ℕ`, preventing real division-by-zero (`x / 0 = 0`).
3. **Real subtraction vs. truncated `ℕ` subtraction:**  
   In `MainConjecture` (`Conjecture.lean:444`), `2 / ((n : ℝ) - 1)` coerces `n` to `ℝ` prior to subtracting `1` (and restricts to `3 ≤ n`), avoiding both `ℕ` truncation and `x / 0 = 0` at $n = 1$.
4. **Permutation composition order (`Equiv.Perm` multiplication):**  
   Mathlib defines `(f * g) x = f (g x)`.
   - `relabel σ` (`Symmetries.lean:172, 181`) sets `(s.relabel σ).steps i = s.steps (σ i)`, giving `(s.relabel σ).walk π = s.walk (σ * π)` (left action on `S_n`), matching `paper/rwd.tex` Proposition 3.1(1).
   - `isSimpleWalk_comp_dihedral` (`Symmetries.lean:351`) acts on the right via `π * g` (`g ∈ dihedralSubgroup n`), shifting/reversing the *time slots* `k : Fin n`, and `CyclicOrdering n := Equiv.Perm (Fin n) ⧸ dihedralSubgroup n` (`:366`) quotients by `QuotientGroup.leftRel` (`π₁⁻¹ * π₂ ∈ D_n`, i.e., left cosets `π D_n`), matching `paper/rwd.tex` Proposition 3.1(3).
5. **Axiom, `sorry`, and sync audit:**  
   Static audit (`python3 scripts/check.py --sync`) confirms zero `sorry`s, zero `axiom` declarations, line lengths $\le 100$, and 1-to-1 synchronization across all 325 `\lean`-tagged declarations in `paper/rwd.tex`, Table 1, `README.md`, and the 99 Lean files under `Rwd/`.
