Status: PROVED-INFORMAL (Stage 2 Skeptical Auditor passed; 300k+ exact __int128 rational tests, 0 counterexamples).

# All-$n$ Elementary Proof of the Depth-Three Individual-Drop Theorem ($R_y > \max(\delta_1, \delta_2)$)

- **Base commit**: `accf7ca57b84948de1395dbfddf0807b97aadfb6`
- **Target**: Prove `Rwd.treatProb_le_of_three_descents_individual_drop` for all $n \ge 3$ (using `SmallCases`/`Seven`/`Eight` for $n \le 8$ and $m = n - 3 \ge 6$ for $n \ge 9$), replacing the $m \ge 2.6 \times 10^{14}$ threshold of `056-individual-drop-theorem.md` with $m \ge 6$.
- **Stage 2 Audit Fixes Applied**:
  1. **Lemma 1 (Case 1b)**: Fixed $R_b$ height shift; proved Unilaterality and $\{Q_k, Q_{k+3}\}$ opposite-side exclusion via $t_1 \cap (t_2 \cup R_c) \neq \emptyset$ and $t_1 \cap t_2 \neq \emptyset$.
  2. **Lemma 3 (Type I cancellation)**: Replaced $t_b^* \cap t_a$ with sandwich 1D IVT $t_b^* \cap (t_a \cup R_i) \neq \emptyset$, $v_0.x > v_3.x$, and slope inequality $\sigma(R_{i+1}) > \sigma(t_b)$ forcing $R_{i+1}^* \cap R_{i+2} \neq \emptyset$ when $v_2^*$ is Right-valid.
  3. **Lemma 4 (At most 2 Type II gaps for all $w \in \mathbb{R}$)**: Replaced periodic prefix-sum claim with the exact complementarity identity $W(c_1; c_2).x + W(c_2; c_1).x = w$.
  4. **Lemma 5 (Boundary $\min(r_1, r_2) = 1$ for $m \ge 6$)**: Closed all boundary cases (`(1, >=2)` and opposite-tail `(1, 1)`) via Double-Crossing Zero + Same-Sign Single-Crossing + $v_1$ Slope Condition + Config 1 $R_*$-plunge (note $E_{\text{II}} \le 4$ is false on $\min(r_1, r_2) = 1$; exact comparison against $\mathbb{E}[D_{\text{nonnbr}}]$ holds for all $m \ge 6$).

---

## Architecture for Lean 4 Formalization (`Rwd/DepthThree/`)

1. `IndividualDropModel.lean`: `NormIndDrop m` ($m \ge 6$, $u = (0, -H)$, $h_j > \max(\delta_1, \delta_2)$, distinct slopes and rising partial $x$-sums, `¬ HasClosedDepthTwo` slope-rank bounds $r_1, r_2 \ge 1$ and not same-tail $(1,1)$), 1D IVT segment crossing helper, `IsLeftValid`/`IsRightValid`.
2. `IndividualDropSep.lean`: Lemma 1 (`separated_valid_le_two`) + Lemma 5 building blocks (Crossing Criterion & One-Sidedness, Same-Sign Single-Crossing Deficit, $v_1$ Slope Condition).
3. `IndividualDropTog.lean`: Lemma 2 (Together classification $T \le 4$, 5 contiguous subsets), Lemma 3 (exact 1-to-1 Type I cancellation + collisions), Lemma 4 (at most 2 Type II gaps, $E_{\text{II}} \le 8$ and $\le 8 - 4/(m-1)$ in Subcase 3c).
4. `IndividualDropCount.lean`: Lemma 5 permutation counting over $\pi_R$ for $m \ge 6$ across Bulk ($r_1, r_2 \ge 2$), Opposite-tail $(1, 1)$, and $(1, \ge 2)$ (Subcases 3a, 3b, 3c Config 1 & 2) $\implies$ `treatProb_le_of_normIndDrop`.
5. `IndividualDrop.lean`: Coordinate-free `Rwd.treatProb_le_of_three_descents_individual_drop` for all $n \ge 3$.
