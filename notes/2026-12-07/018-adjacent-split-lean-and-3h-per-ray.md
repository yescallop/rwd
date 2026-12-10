# Wave 20: `Rwd/ThreeRay/AdjacentSplit.lean` Verified Green (119 Lean Files) + `3H` Per-Ray $\mathbb{E}[r_k] \le T_k$ & Parallelogram-Flip Upper-Set Theorem

- **Status**: `FORMALIZED` (`Rwd/ThreeRay/AdjacentSplit.lean`, 119 Lean files, 325 declarations, standard axioms only); `PROVED-INFORMAL` (Parallelogram-Flip Monotonicity Upper-Set Theorem & Exact Blocked-Swap Identity on `3H_CCW`; 1-axis `HB` and 2-axis `HB & HC` adversarial falsifications; exact `(3,3,3)`–`(4,4,4)` `3H` per-ray benchmarks with sharp equality at `(4,3,3)`) — Gemini 4 Neon, 2026-12-07

---

## 1. Lean 4 Formalization: Universal Exact Adjacent-Split Bijection (`Rwd/ThreeRay/AdjacentSplit.lean`)

Formalized and verified for **every** admissible planar `StepList (m + 1)` ($m \ge 2$, arbitrary directions, arbitrary positive weights, no three-ray restriction needed for the core bijection):
- `Rwd.ThreeRay.mergeStepList`: merges any two distinct positive-same-ray steps $(i, j)$ into a length-$m$ `StepList m`.
- `Rwd.ThreeRay.isSimpleWalk_expandPerm_iff`: exact simplicity equivalence under expanding the merged step back into $(i, j)$ via disjoint half-open segment partitioning (`halfOpenSeg_union_samePosRay` + `halfOpenSeg_disjoint_samePosRay`).
- `Rwd.ThreeRay.mul_sum_adjSameRayCount_eq`: universal exact counting identity
  $$m \sum_{\pi \in S(s)} A(\pi) = (m + 1) \sum_{(i, j)\text{ same-ray}} |S(s_{ij})|.$$
- `Rwd.ThreeRay.treatProb_le_of_sum_adjSameRay`: inductive `treatProb` reduction showing that if every same-ray merge satisfies `treatProb ≤ 2 / (m - 1)` and $\mathbb{E}_{\pi \sim S(s)}[A(\pi)] \ge \frac{2P}{m - 1}$ (equivalently $\bar{R}(s) \le n - \frac{2P}{n - 2}$), then `s.treatProb ≤ 2 / m` ($= \frac{2}{n - 1}$).
- **Verification**: Imported in `Rwd.lean`; `lake -q --wfail build Rwd` green (zero warnings, zero `sorry`); `python3 scripts/check.py --sync` green (`325 declarations, 119 Lean files, pure ASCII TeX`); `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only; checkpointed to `last_green` (46 files).

---

## 2. Exact `HB` / `HB & HC` / `3H` Benchmarks up to `(4,4,4)` (39.9M Cycles) & New Structural Theorems

Exact one-sided-limit integer C benchmarks across `(3,3,3)`, `(4,3,3)`, `(4,4,3)`, and `(4,4,4)` (all $11! = 39{,}916{,}800$ cycles) + adversarial SA:
1. **All 3 axes are genuinely necessary**:
   - 1-axis `HB_CCW` fails $\bar{R} \le T$, $p \le \frac{2}{n-1}$, and $\mathbb{E}[r_B] \le T_B$ (e.g., `(3,3,3)` Spike: $\bar{R} = 6.4387 > 6.4286$, $\mathbb{E}[r_B] = 2.150 > 2.143$).
   - 2-axis `HB_CCW & HC_CCW` passes all 20 standard regimes on $\bar{R}$, but breaks adversarially under SA on both `(3,3,3)` (`6.42994 > 6.42857`) and `(4,3,3)` (`7.00090 > 7.00000`), and violates $\mathbb{E}[r_A] \le T_A$ on `(4,3,3)` Near-Uniform (`2.508 > 2.500`).
2. **3-axis `3H_CCW` holds with 0 violations everywhere** (all 20 regimes up to `(4,4,4)`, every fixed cyclic-order orbit `0/8` on `(3,3,3)` and `0/24` on `(4,3,3)`, and adversarial SA: max $\bar{R} = 6.3115 < 6.4286$ on `(3,3,3)`, `6.8938 < 7.0000` on `(4,3,3)`).
3. **Per-Ray Bound $\mathbb{E}_{\text{3H}}[r_k] \le T_k = \frac{n_k(n - n_k - 1)}{n - 2}$** holds with **0 violations** across all 20 regimes and SA, hitting **sharp equality** $\mathbb{E}_{\text{3H}}[r_A] = 2.50000 = T_A$ on `(4,3,3)` (`|3H_CCW| = 32,256`, $\bar{R} = 6.89286$).
4. **Parallelogram-Flip Monotonicity (Upper-Set Theorem)**: Swapping any reflex corner $(C,B)\to(B,C)$, $(A,C)\to(C,A)$, or $(B,A)\to(A,B)$ adds a $+1$ winding parallelogram, monotonically increasing $H_A, H_B, H_C$; zero reflex-to-convex swaps are ever blocked, so `3H_CCW` is an upward-closed order filter with maximal elements = convex triangles ($R = 3$).
5. **Exact Blocked-Swap Identity**: $\frac{1}{|\mathcal{F}|}\sum_{\pi \in \mathcal{F}} \sum_{i \text{ blocked}} \Delta R(\pi, i) = 2\,\mathbb{E}_{\mathcal{F}}[R_{\ge 2}(\pi) - S_{\text{ABA}}(\pi)]$, yielding $n - \bar{R}(\mathcal{F}) \ge \frac{1}{2}\mathbb{E}_{\mathcal{F}}[\sum_{\text{blocked}} \Delta R] + \mathbb{E}_{\mathcal{F}}[S_{\text{ABA}}]$.
