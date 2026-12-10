Status: OBSTRUCTION / DEAD-END (Wave 29B — Gemini 4 Neon)

# Wave 29B: Certified Disproof of `2H(B,C) + Boundary H_A` (`(3,3) r=4: 144 > 120`) & Universal 2+3-Hyperedge Obstruction ($\alpha(H_{2,3}) > M$)

## 1. Disproof of `2H(B, C) + Boundary H_A` at Intermediate `r`
- **Smallest certified counterexample (`(3, 3) r = 4`, $V_4^{\text{fixed}} = 120$, exact `Fraction` verified)**:
  $$X = (249, 251, 252, 248),\quad B = (331, 333, 336),\quad C = (337, 334, 329).$$
  Gives `2H(B, C) + Boundary H_A = 144 > 120` (`+24`, `120.0%`), while **`3H = 0`** (all 144 words violate the interior $H_A(y) > 0$ integral).
- Second counterexample at `(4, 3) r = 5`: `314 > 300` (`3H = 72`).
- Conclusion: The interior $H_A(y) > 0$ integral cannot be eliminated for general $r$.

## 2. Universal 2+3-Hyperedge Conflict Obstruction at $r = m - 1$
- Exact MILP-certified global `2H(B, C)` conflict hypergraphs:
  - `(2, 2) r = 3` (`24` words, $M = 6$): `102` PS pairs, `12` PS triples, `48` MILP-certified integral triples (100% killed by `H_B > 0` alone).
  - `(3, 2) r = 4` (`72` words, $M = 12$): `864` PS pairs, `936` PS triples, `1,608` MILP-certified integral triples (`71.6%` pure `H_B`-integral, `28.4%` doubly-infeasible, `0%` pure `H_C` or coupled).
- **Exact LP & ILP optima**:
  - Literal 2+3 LP: `12.0` (`(2,2)`) and `36.0` (`(3,2)`).
  - Clique-reinforced 2+3 LP: `28/3 ≈ 9.333` (`(2,2)`) and `156/7 ≈ 22.286` (`(3,2)`).
  - **Exact integer optimum $\alpha(H_{2,3})$**: **`8 > 6`** on `(2, 2)` and **`14 > 12`** on `(3, 2)`.
- Conclusion: No universal (weight-independent) 2+3-hyperedge charging proof exists for $W_{m-1}^{2H(B,C)} \le M(n_B, n_C)$; any proof requires either size-$\ge 4$ global cores or weight-dependent chamber arguments.
