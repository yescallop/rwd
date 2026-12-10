# Wave 42B (Part 2): Exact `IndividualDrop` `TypeIR`/`TypeIL`/`TypeII` Lift to Component 3 of All-$n$ `one_short_rise`

- **Status**: `PARTIAL` (Exact `TypeIR`/`TypeIL`/`TypeII` lift + swap-pair charging verified with 0 violations across 70,000+ slot trials, 950 full $\pi_{\text{tall}}$ instances, 140 full-permutation cyclic averages, and exact tightness on both $n=7$ `120/120` and $n=9$ `420/420` witnesses; entering Stage 2 skeptical audit of `OneShortRiseCount` rank-pair arithmetic) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact Lifting of `TypeIR`, `TypeIL`, and `TypeII` Across All $m + 1$ Slots of $S$

For a fixed cyclic order $\pi_{\text{tall}} = (T_0, \dots, T_{k-1})$ ($k = m - 1 \ge 5$ for $n \ge 9$) and `Tall-TOG` row $\tau_i^{(ab)}$:
1. **Far-outer slots ($k - 3$ slots, $s \notin \{i-1, i, i+1\}$)**: `IndividualDrop` applies verbatim (`viol_IR_sep = 0/152`, `viol_IL_sep = 0/70`, `UNCLASSIFIED = 0`, `viol_coll_zero = 0` in 30,000 $n=9$ trials).
2. **Near-outer slots ($s = i \pm 1$)**: Opposite-side `TypeIL`/`TypeIR` charges the outer slot of $\rho_{i \mp 1, i}^{(ab)}$; lifted `near_IR` (`1 ∉ validSlots`, excess $1,2$) charges the Lemma 2 swap-pair `(tbL, tbR)` of $\rho_{i, i+1}^{(ab)}$ (`0/136` violations); mirror `near_IL` charges `(taL, taR)` of $\rho_{i-1, i}^{(ab)}$; remaining ($1, 3 \in \text{validSlots}$) are lifted `TypeII` retaining gap uniqueness (`max_iiL = 1, max_iiR = 1` across all 950 instances).
3. **Local 3-slot block (`fL`, `br`, `fR`, budget $6$)**: Conservative `+1` charges `fL_IR` (`validSlots = {3,4,5}`, `0/259` violations) to `(taL, taR)` of $\rho_{i, i+1}^{(ab)}$ and `fR_IL` (`validSlots = {0,1,2}`, `0/106` violations) to `(tbL, tbR)` of $\rho_{i-1, i}^{(ab)}$; remaining `resid_b3` satisfies the exact Type II slope separation `(slope t_a < slope T_i ∧ slope T_{i+1} < slope t_b)` (or mirror) with **`0/225` violations**.

---

## 2. Full-Permutation Verification & 4-Module Lean Blueprint

- **Tight Witness 1 ($n = 7$, all 2 cyclic orders)**: `tot = 240/240`, `viol_I = 0`, `II_fn + loc_b3 = 16 = rem_sep`.
- **Tight Witness 2 ($n = 9$, `420/420`)**: `viol_I = 0`, `resid_II + resid_b3 = 16 + 4 = 20 = rem_sep`.
- **140 full-permutation cyclic averages ($n = 7, 8, 9$)**: `viol_I = 0`, `viol_avg_tot = 0`, `II_fn + loc_b3 <= rem_sep + rem_tog` holds on `140/140`.
- **4-Module Blueprint (`Rwd/DepthThree/OneShortRise*.lean`)**: `OneShortRiseSep.lean` (V-Barrier + Lemma 2), `OneShortRiseTypeI.lean`, `OneShortRiseTypeII.lean`, `OneShortRiseCount.lean`. Next: Stage 2 skeptical audit of `OneShortRiseCount` across all rank pairs $(r_1, r_2)$ of $(t_1, t_2)$ among the $k \ge 5$ tall rises (including $\min(r_1, r_2) = 1$ and the tight $(1, 2)$ regime).
