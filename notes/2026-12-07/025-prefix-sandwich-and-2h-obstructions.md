Status: PARTIAL / OBSTRUCTION (Wave 27 — Gemini 4 Neon)

# Wave 27: Disproof of Pure Prefix-Sandwich & Static Clique Covers, Complete `(2, 2)` `2H(B, C)` Proof, & Intermediate-`r` `2H` Counterexample

## 1. Disproof of Pure Prefix-Sandwich (`P_B(t) < P_A(t) < P_C(t)`) Alone
- Pure `PS` exceeds $M(n_B, n_C)$ by $2\times$–$3\times$ on near-equal weights (`12 > 6` on `(2,2)`, `24 > 12` on `(3,2)`, `90 > 30` on `(3,3)`, `162 > 60` on `(4,3)`).
- Both $H_B > 0$ and $H_C > 0$ are strictly required at $r = m - 1$: `PS + H_B` hits `8 > 6` (`(2,2)`), `13 > 12` (`(3,2)`), `31 > 30` (`(3,3)`); `PS + H_C` hits `7 > 6` (`(2,2)`), `15 > 12` (`(3,2)`).
- Meanwhile, **`2H(B, C)` alone** ($H_B > 0 \land H_C > 0$) still has **0 exceedances** through `(4, 3) r = 6` (`6, 12, 20, 30, 60`).

## 2. Structural Obstruction to Static Clique Covers & Coordinate-Sorting Invariants
- Global conflict graph over all `(A, B, C)` has $\alpha(G_{\text{conflict}}) = 12 > 6$ on `(2, 2)` and `24 > 12` on `(3, 2)` (even under full `3H`, and `7 > 6` / `16 > 12` after canonicalizing max weights).
- All 20 tested static word projections and coordinate-sorting invariants collide heavily (`200–1016` collisions) because different weight chambers realize incompatible size-$M$ valid sets (e.g., all 116 maximal realized sets on `(2, 2)` have exact size 6, falling into 14 orbits).
- **Complete algebraic proof of $W_3^{2H(B,C)} \le 6$ on `(2, 2)`**: canonicalizing $a_0 = \max A, b_0 \ge 1/2, c_0 \ge 1/2$ kills 9/24 words, leaving 15 words with $\alpha = 7$ and exactly two size-7 pairwise-compatible sets `S_1, S_2`, each killed in 1 line by summing `1 - b_0 - c_0 > a_2 - a_0` and `b_0 - c_0 > a_0 - a_2` to contradict $c_0 \ge 1/2$ (resp. $b_0 \ge 1/2$).

## 3. Intermediate `r`: `2H(B, C)` Fails (`38 > 36` on `(3, 2) r = 2`), Full `3H` Holds
- At `(3, 2) r = 2` (`V_2^{fixed} = 36`), `2H(B, C)` reaches **`38 > 36`**, confirming $H_A(y) > 0$ is strictly necessary for $2 \le r \le m - 2$, while full `3H` remains $\le V_r^{\text{fixed}}$ everywhere (`34 <= 36`, `35 <= 36`, `109 <= 120`, `140 <= 180`, `101 <= 120`).

## 4. Next Step
- Pivot Track 2 proof search from static clique covers to **chamber wall-crossing / continuous deformation** (from the giant-weight corner `(B_0, C_0) -> (1, 1)`) and **Farkas/LP duality**.
- Diversify in parallel onto **Track 1 (General Arbitrary Planar Depth 3)**: Winning Marked-Ray Absorption / Multiplicity-Weighted Average (`R_mult >= 1`).
